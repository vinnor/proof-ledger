import Conjectures.LamWeiBase
import Conjectures.LamWeiGirth34
import Conjectures.LamWeiGirth56

set_option autoImplicit false

open SimpleGraph

/-!
# Lam–Wei (2007) Theorem 3 from Lemma 6 — Girth `t ≥ 7` and Main Induction
-/

/-! ## Section 10: Claim for girth `t ≥ 7` -/

private lemma no_sixCycle_nodup {V : Type*} {G : SimpleGraph V}
    {t : ℕ} (ht : 7 ≤ t) (hmin : ∀ t' (c' : Fin t' → V), IsSimpleCycle G t' c' → t ≤ t')
    {v0 v1 v2 v3 v4 v5 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h50 : G.Adj v5 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5] : List V).Nodup) : False := by
  let L : List V := [v0, v1, v2, v3, v4, v5]
  let f : Fin 6 → V := fun i => L[i.1]'(by simp [L])
  have hf : IsSimpleCycle G 6 f := by
    refine ⟨by omega, fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), ?_⟩
    intro i; fin_cases i
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h50
  have := hmin 6 f hf; omega

private lemma no_sevenCycle_nodup {V : Type*} {G : SimpleGraph V}
    {t : ℕ} (ht : 8 ≤ t) (hmin : ∀ t' (c' : Fin t' → V), IsSimpleCycle G t' c' → t ≤ t')
    {v0 v1 v2 v3 v4 v5 v6 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h60 : G.Adj v6 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6] : List V).Nodup) : False := by
  let L : List V := [v0, v1, v2, v3, v4, v5, v6]
  let f : Fin 7 → V := fun i => L[i.1]'(by simp [L])
  have hf : IsSimpleCycle G 7 f := by
    refine ⟨by omega, fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), ?_⟩
    intro i; fin_cases i
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h56
    · exact h60
  have := hmin 7 f hf; omega

private lemma no_eightCycle_nodup {V : Type*} {G : SimpleGraph V}
    {t : ℕ} (ht : 9 ≤ t) (hmin : ∀ t' (c' : Fin t' → V), IsSimpleCycle G t' c' → t ≤ t')
    {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6)
    (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup) : False := by
  let L : List V := [v0, v1, v2, v3, v4, v5, v6, v7]
  let f : Fin 8 → V := fun i => L[i.1]'(by simp [L])
  have hf : IsSimpleCycle G 8 f := by
    refine ⟨by omega, fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), ?_⟩
    intro i; fin_cases i
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h56
    · exact h67
    · exact h70
  have := hmin 8 f hf; omega

private lemma no_nineCycle_nodup {V : Type*} {G : SimpleGraph V}
    {t : ℕ} (ht : 10 ≤ t) (hmin : ∀ t' (c' : Fin t' → V), IsSimpleCycle G t' c' → t ≤ t')
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6)
    (h67 : G.Adj v6 v7) (h78 : G.Adj v7 v8) (h80 : G.Adj v8 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7, v8] : List V).Nodup) : False := by
  let L : List V := [v0, v1, v2, v3, v4, v5, v6, v7, v8]
  let f : Fin 9 → V := fun i => L[i.1]'(by simp [L])
  have hf : IsSimpleCycle G 9 f := by
    refine ⟨by omega, fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), ?_⟩
    intro i; fin_cases i
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h56
    · exact h67
    · exact h78
    · exact h80
  have := hmin 9 f hf; omega

/-- Second center degree formula for a two-star edge set. -/
private lemma induceAddEdges_deg_twostar_c2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q S₁ S₂ : Finset V) (c₁ c₂ : V)
    (hc2Q : c₂ ∉ Q) (hc12 : c₁ ≠ c₂) (hc2S1 : c₂ ∉ S₁) (hc2S2 : c₂ ∉ S₂)
    (hS2 : ∀ y ∈ S₂, y ∉ Q ∧ ¬G.Adj c₂ y) :
    (induceAddEdges G Q (S₁.image (fun y => s(c₁, y)) ∪ S₂.image (fun y => s(c₂, y)))).degree ⟨c₂, hc2Q⟩ =
      (G.neighborFinset c₂ \ Q).card + S₂.card := by
  rw [induceAddEdges_degree]
  have hfilt : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ c₂ ∧
      s(c₂, u) ∈ S₁.image (fun y => s(c₁, y)) ∪ S₂.image (fun y => s(c₂, y))) = S₂ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image, Sym2.eq_iff]
    constructor
    · rintro ⟨_, huc, (⟨y, hy, ⟨h, _⟩ | ⟨_, h⟩⟩ | ⟨y, hy, rfl | ⟨h, _⟩⟩)⟩
      · exact (hc12 h).elim
      · exact (hc2S1 (h ▸ hy)).elim
      · exact hy
      · exact (huc h.symm).elim
    · intro hu
      refine ⟨(hS2 u hu).1, fun h => hc2S2 (h ▸ hu), Or.inr ⟨u, hu, Or.inl rfl⟩⟩
  rw [hfilt, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hy1
  exact (hS2 y hy2).2 hy1.1

/-- Degree formulas for adding a complete bipartite edge set `(A ×ˢ B).image (fun p => s(p.1, p.2))`. -/
private lemma induceAddEdges_deg_bipartite_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q A B : Finset V) (a : V)
    (haQ : a ∉ Q) (haA : a ∈ A) (hdisj : Disjoint A B)
    (hBQ : ∀ b ∈ B, b ∉ Q) (hnadj : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) :
    (induceAddEdges G Q ((A ×ˢ B).image (fun p => s(p.1, p.2)))).degree ⟨a, haQ⟩ =
      (G.neighborFinset a \ Q).card + B.card := by
  rw [induceAddEdges_degree]
  have hfilt : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ a ∧
      s(a, u) ∈ (A ×ˢ B).image (fun p => s(p.1, p.2))) = B := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Sym2.eq_iff]
    constructor
    · rintro ⟨_, _, p, ⟨hpA, hpB⟩, ⟨_, rfl⟩ | ⟨_, h⟩⟩
      · exact hpB
      · exact (Finset.disjoint_left.mp hdisj haA (h ▸ hpB)).elim
    · intro huB
      refine ⟨hBQ u huB, fun h => Finset.disjoint_left.mp hdisj haA (h ▸ huB),
        (a, u), ⟨haA, huB⟩, Or.inl ⟨rfl, rfl⟩⟩
  rw [hfilt, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hb1
  exact hnadj a haA b hb2 hb1.1

private lemma induceAddEdges_deg_bipartite_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q A B : Finset V) (b : V)
    (hbQ : b ∉ Q) (hbB : b ∈ B) (hdisj : Disjoint A B)
    (hAQ : ∀ a ∈ A, a ∉ Q) (hnadj : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) :
    (induceAddEdges G Q ((A ×ˢ B).image (fun p => s(p.1, p.2)))).degree ⟨b, hbQ⟩ =
      (G.neighborFinset b \ Q).card + A.card := by
  rw [induceAddEdges_degree]
  have hfilt : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ b ∧
      s(b, u) ∈ (A ×ˢ B).image (fun p => s(p.1, p.2))) = A := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Sym2.eq_iff]
    constructor
    · rintro ⟨_, _, p, ⟨hpA, hpB⟩, ⟨h, _⟩ | ⟨rfl, _⟩⟩
      · exact (Finset.disjoint_left.mp hdisj (h ▸ hpA) hbB).elim
      · exact hpA
    · intro huA
      refine ⟨hAQ u huA, fun h => Finset.disjoint_left.mp hdisj huA (h ▸ hbB),
        (u, b), ⟨huA, hbB⟩, Or.inr ⟨rfl, rfl⟩⟩
  rw [hfilt, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at ha1
  exact hnadj a ha2 b hbB ha1.1.symm

private lemma induceAddEdges_deg_bipartite_other {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q A B : Finset V) (v : V)
    (hvQ : v ∉ Q) (hvA : v ∉ A) (hvB : v ∉ B) :
    (induceAddEdges G Q ((A ×ˢ B).image (fun p => s(p.1, p.2)))).degree ⟨v, hvQ⟩ =
      (G.neighborFinset v \ Q).card := by
  rw [induceAddEdges_degree]
  have hfilt : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ v ∧
      s(v, u) ∈ (A ×ˢ B).image (fun p => s(p.1, p.2))) = ∅ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, Sym2.eq_iff, Finset.notMem_empty, iff_false]
    rintro ⟨_, _, p, ⟨hpA, hpB⟩, ⟨h, _⟩ | ⟨_, h⟩⟩
    · exact hvA (h ▸ hpA)
    · exact hvB (h ▸ hpB)
  rw [hfilt, Finset.union_empty]

/-- Girth ≥ 7, Case A1: adjacent `x₁, x₂ ∈ S_≥3`, `x₃ ∈ S₂` adjacent to `x₂`, `x₄` other neighbor of `x₃`,
with `4 ≤ d(x₁) ∨ ∃ a, G.Adj x₁ a ∧ a ≠ x₂ ∧ 3 ≤ d(a)`. Closed by single 4-path reduction. -/
private lemma girth7_consec_high_single {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 7 ≤ t')
    {x₁ x₂ x₃ x₄ : Fin n}
    (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄)
    (hx24 : x₂ ≠ x₄)
    (hd1 : 3 ≤ G.degree x₁) (hd2 : 3 ≤ G.degree x₂) (hd3 : G.degree x₃ = 2)
    (hx1_hi : 4 ≤ G.degree x₁ ∨ ∃ a, G.Adj x₁ a ∧ a ≠ x₂ ∧ 3 ≤ G.degree a) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b d : Fin n}, G.Adj a b → G.Adj b d → G.Adj d a → False :=
    fun hab hbd hda => no_triangle_of_girth_ge4 (by omega) hshort hab hbd hda
  have h4c : ∀ {a b d e : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b ≠ e → False :=
    fun hab hbd hde hea had hbe => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbd hde hea had hbe
  have h5c : ∀ {a b d e f : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f a →
      ([a, b, d, e, f] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfa hnd => no_fiveCycle_nodup (by omega) hshort hab hbd hde hef hfa hnd
  have h6c : ∀ {a b d e f g : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f g → G.Adj g a →
      ([a, b, d, e, f, g] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfg hga hnd => no_sixCycle_nodup (by omega) hshort hab hbd hde hef hfg hga hnd
  have hd4 : 3 ≤ G.degree x₄ := by have := hLW.1 x₄; have := hind x₃ x₄ h34 hd3; omega
  have hx13 : x₁ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hx14 : x₁ ≠ x₄ := fun h => htri h12 h23 (h ▸ h34)
  have hN3 : ∀ z, G.Adj x₃ z ↔ z = x₂ ∨ z = x₄ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd3 h23.symm
    have : t = x₄ := by rcases (hiff x₄).mp h34 with h | h; exact (hx24 h.symm).elim; exact h.symm
    subst this; exact hiff
  have hx2_spec : G.degree x₂ = 3 ∧ ∀ z, G.Adj x₂ z → z ≠ x₁ → G.degree z = 2 := by
    rcases claim1_no_common_S2 hLW hmin hind h12 hd1 hd2 (fun z h1z h2z _ => htri h12 h2z h1z.symm) with
      ⟨hd1_3, hall1⟩ | h2
    · exfalso; rcases hx1_hi with h4 | ⟨a, h1a, ha2, hda⟩
      · omega
      · have := hall1 a h1a ha2; omega
    · exact h2
  obtain ⟨hd2_eq3, hx2_S2⟩ := hx2_spec
  obtain ⟨u₂, hu2_1, hu2_3, h2u2, hN2⟩ := exists_third_neighbor_of_deg3 hd2_eq3 h12.symm h23 hx13
  have hdu2 : G.degree u₂ = 2 := hx2_S2 u₂ h2u2 hu2_1
  obtain ⟨w₂, hw2_2, hu2w, hNu2⟩ := exists_other_neighbor_of_deg2 hdu2 h2u2.symm
  have hdw2 : 3 ≤ G.degree w₂ := by have := hLW.1 w₂; have := hind u₂ w₂ hu2w hdu2; omega
  have hu2_2 : u₂ ≠ x₂ := h2u2.ne.symm
  have hu2_4 : u₂ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hw2_u2 : w₂ ≠ u₂ := hu2w.ne.symm
  have hw2_3 : w₂ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hw2_1 : w₂ ≠ x₁ := fun h => htri h12 h2u2 (h ▸ hu2w)
  have hw2_4 : w₂ ≠ x₄ := fun h => h4c h23 h34 (h ▸ hu2w.symm) h2u2.symm hx24 hu2_3.symm
  have hnw2_1 : ¬G.Adj w₂ x₁ := fun h => h4c h12 h2u2 hu2w h hu2_1.symm hw2_2.symm
  have hnw2_4 : ¬G.Adj w₂ x₄ := fun h =>
    h5c h23 h34 h.symm hu2w.symm h2u2.symm
      (by simp [h23.ne, hx24, hw2_2.symm, hu2_2.symm, h34.ne, hw2_3.symm, hu2_3.symm, hw2_4.symm, hu2_4.symm, hw2_u2])
  have hcomm : ∀ y, G.Adj w₂ y → y ≠ u₂ → ¬G.Adj x₄ y := by
    intro y hwy hyu h4y
    have hyw : y ≠ w₂ := hwy.ne.symm
    have hy4 : y ≠ x₄ := h4y.ne.symm
    have hy2 : y ≠ x₂ := fun h => htri h2u2 hu2w (h ▸ hwy)
    have hy3 : y ≠ x₃ := fun h => by subst h; rcases (hN3 w₂).mp hwy.symm with h | h; exact hw2_2 h; exact hw2_4 h
    exact h6c h23 h34 h4y hwy.symm hu2w.symm h2u2.symm
      (by simp [h23.ne, hx24, hy2.symm, hw2_2.symm, hu2_2.symm, h34.ne, hy3.symm, hw2_3.symm, hu2_3.symm,
        hy4.symm, hw2_4.symm, hu2_4.symm, hyw, hyu, hw2_u2])
  let Q : Finset (Fin n) := {w₂, u₂, x₂, x₃}
  let S : Finset (Fin n) := (G.neighborFinset w₂).erase u₂
  let E : Finset (Sym2 (Fin n)) := S.image (fun y => s(x₄, y))
  have hQ4 : Q.card = 4 := by
    dsimp only [Q]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h23.ne]
    · simp [hu2_2, hu2_3]
    · simp [hw2_u2, hw2_2, hw2_3]
  have hx1Q : x₁ ∉ Q := by simp [Q, hw2_1.symm, hu2_1.symm, h12.ne, hx13]
  have hx4Q : x₄ ∉ Q := by simp [Q, hw2_4.symm, hu2_4.symm, hx24.symm, h34.ne.symm]
  have hx4S : x₄ ∉ S := by
    simp only [S, Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_and]
    intro _ h; exact hnw2_4 h
  have hx1S : x₁ ∉ S := by
    simp only [S, Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_and]
    intro _ h; exact hnw2_1 h
  have hS_prop : ∀ y ∈ S, y ∉ Q ∧ ¬G.Adj x₄ y := by
    intro y hy
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
    refine ⟨?_, hcomm y hy.2 hy.1⟩
    simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hy.2.ne.symm, hy.1, fun h => htri h2u2 hu2w (h ▸ hy.2), fun h => ?_⟩
    subst h; rcases (hN3 w₂).mp hy.2.symm with h | h; exact hw2_2 h; exact hw2_4 h
  have hN_Q : ∀ v, v ∉ Q → ∀ q ∈ Q, G.Adj v q →
      (v ∈ S ∧ q = w₂) ∨ (v = x₁ ∧ q = x₂) ∨ (v = x₄ ∧ q = x₃) := by
    intro v hvQ q hq hvq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq | hq | hq | hq <;> rw [hq] at hvq ⊢
    · left; refine ⟨Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
        (SimpleGraph.mem_neighborFinset G w₂ v).mpr hvq.symm⟩, rfl⟩
    · exfalso; rcases (hNu2 v).mp hvq.symm with rfl | rfl <;> exact hvQ (by simp [Q])
    · right; left
      rcases (hN2 v).mp hvq.symm with rfl | rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact (hvQ (by simp [Q])).elim
      · exact (hvQ (by simp [Q])).elim
    · right; right
      rcases (hN3 v).mp hvq.symm with rfl | rfl
      · exact (hvQ (by simp [Q])).elim
      · exact ⟨rfl, rfl⟩
  let G' := induceAddEdges G Q E
  have hdeg_x4' : 4 ≤ G'.degree ⟨x₄, hx4Q⟩ := by
    rw [induceAddEdges_deg_star_center G Q S x₄ hx4Q hx4S hS_prop]
    have hsd : G.neighborFinset x₄ \ Q = (G.neighborFinset x₄).erase x₃ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
      · rintro ⟨hz3, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q x₄ hx4Q z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · exact hx4S h
        · exact hx14 h.symm
        · exact hz3 rfl
    have hSc : S.card = G.degree w₂ - 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G w₂ u₂).mpr hu2w.symm),
        SimpleGraph.card_neighborFinset_eq_degree]
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x₄ x₃).mpr h34.symm),
      SimpleGraph.card_neighborFinset_eq_degree, hSc]; omega
  have hdeg_x1' : G'.degree ⟨x₁, hx1Q⟩ = G.degree x₁ - 1 := by
    rw [induceAddEdges_deg_star_other G Q S x₄ x₁ hx1Q hx14 hx1S]
    have hsd : G.neighborFinset x₁ \ Q = (G.neighborFinset x₁).erase x₂ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
      · rintro ⟨hz2, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q x₁ hx1Q z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact hx1S h
        · exact hz2 rfl
        · exact hx14 h
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x₁ x₂).mpr h12),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hdeg_other : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x₁ → v.1 ≠ x₄ → G'.degree v = G.degree v.1 := by
    intro v hv1 hv4
    by_cases hvS : v.1 ∈ S
    · rw [show v = ⟨v.1, v.2⟩ from rfl, induceAddEdges_deg_star_leaf G Q S x₄ v.1 hx4Q hx4S v.2 hvS (hS_prop v.1 hvS).2]
      have hvw : G.Adj v.1 w₂ := ((SimpleGraph.mem_neighborFinset G w₂ v.1).mp (Finset.mem_erase.mp hvS).2).symm
      have hsd : G.neighborFinset v.1 \ Q = (G.neighborFinset v.1).erase w₂ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
        · rintro ⟨hzw, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q v.1 v.2 z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact hzw rfl
          · exact hv1 h
          · exact hv4 h
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G v.1 w₂).mpr hvw),
        SimpleGraph.card_neighborFinset_eq_degree]
      have := hLW.1 v.1; dsimp only; omega
    · rw [show v = ⟨v.1, v.2⟩ from rfl, induceAddEdges_deg_star_other G Q S x₄ v.1 v.2 hv4 hvS]
      have hsd : G.neighborFinset v.1 \ Q = G.neighborFinset v.1 := by
        ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
        intro hz hzQ
        rcases hN_Q v.1 v.2 z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hvS h
        · exact hv1 h
        · exact hv4 h
      rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
  have hLW' : IsLamWei G' := by
    apply isLamWei_of_one_special_deg2 ⟨x₁, hx1Q⟩
    · intro v
      by_cases h1 : v.1 = x₁
      · have : v = ⟨x₁, hx1Q⟩ := Subtype.ext h1; rw [this, hdeg_x1']; omega
      by_cases h4 : v.1 = x₄
      · have : v = ⟨x₄, hx4Q⟩ := Subtype.ext h4; rw [this]; omega
      rw [hdeg_other v h1 h4]; exact hLW.1 v.1
    · intro hd1'_2 u w hu hw hdu hdw
      have hd1_3 : G.degree x₁ = 3 := by rw [hdeg_x1'] at hd1'_2; omega
      rcases hx1_hi with h4 | ⟨a, h1a, ha2, hda⟩
      · omega
      · have haQ : a ∉ Q := by
          simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hnw2_1 (h ▸ h1a.symm), ne_of_deg_ne G (by omega), ha2, ne_of_deg_ne G (by omega)⟩
        have ha1 : a ≠ x₁ := h1a.ne.symm
        have hda' : 3 ≤ G'.degree ⟨a, haQ⟩ := by
          by_cases ha4 : a = x₄
          · have : (⟨a, haQ⟩ : {x // x ∉ Q}) = ⟨x₄, hx4Q⟩ := Subtype.ext ha4; rw [this]; omega
          · rw [hdeg_other ⟨a, haQ⟩ ha1 ha4]; exact hda
        have h1a' : G'.Adj ⟨x₁, hx1Q⟩ ⟨a, haQ⟩ := Or.inl h1a
        obtain ⟨b, _, _, hNb⟩ := exists_other_neighbor_of_deg2 hd1'_2 h1a'
        have hub : u = b := by rcases (hNb u).mp hu with rfl | rfl; omega; rfl
        have hwb : w = b := by rcases (hNb w).mp hw with rfl | rfl; omega; rfl
        exact hub.trans hwb.symm
    · intro u v hu1 hv1 huv hdu hdv
      have hu_1 : u.1 ≠ x₁ := fun h => hu1 (Subtype.ext h)
      have hv_1 : v.1 ≠ x₁ := fun h => hv1 (Subtype.ext h)
      have hu_4 : u.1 ≠ x₄ := fun h => by have : u = ⟨x₄, hx4Q⟩ := Subtype.ext h; rw [this] at hdu; omega
      have hv_4 : v.1 ≠ x₄ := fun h => by have : v = ⟨x₄, hx4Q⟩ := Subtype.ext h; rw [this] at hdv; omega
      rw [hdeg_other u hu_1 hu_4] at hdu
      rw [hdeg_other v hv_1 hv_4] at hdv
      rcases huv with hG | ⟨_, hE⟩
      · exact hind u.1 v.1 hG hdu hdv
      · rw [Finset.mem_image] at hE; obtain ⟨_, _, heq⟩ := hE
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hu_4 h.symm
        · exact hv_4 h.symm
  exact close_by_fourPath ih hu2w.symm h2u2.symm h23 hQ4 E (fun a b _ hE => by
    rw [Finset.mem_image] at hE; obtain ⟨y, hyS, heq⟩ := hE
    have hwy : G.Adj w₂ y := (SimpleGraph.mem_neighborFinset G w₂ y).mp (Finset.mem_erase.mp hyS).2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inr ⟨ha ▸ h34, hb ▸ hwy⟩
    · exact Or.inl ⟨hb ▸ hwy, ha ▸ h34⟩) hLW'

/-- Girth ≥ 7, Case A2: path `x_last - x₀ - x₁ - x₂ - x₃ - x₄` of 6 distinct vertices with
`x₀, x₃ ∈ S₂`, `d(x₁) = d(x₂) = 3`, outside `S₂`-neighbors `u₁, u₂`. Closed by double 4-path reduction. -/
private lemma girth7_consec_high_pair {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hind : IsIndepS2 G)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 7 ≤ t')
    {x_last x₀ x₁ x₂ x₃ x₄ : Fin n}
    (hl0 : G.Adj x_last x₀) (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂)
    (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄)
    (hnd6 : ([x_last, x₀, x₁, x₂, x₃, x₄] : List (Fin n)).Nodup)
    (hd0 : G.degree x₀ = 2) (hd3 : G.degree x₃ = 2)
    (hd1 : G.degree x₁ = 3) (hd2 : G.degree x₂ = 3)
    (h1S2 : ∀ u, G.Adj x₁ u → u ≠ x₂ → G.degree u = 2)
    (h2S2 : ∀ u, G.Adj x₂ u → u ≠ x₁ → G.degree u = 2) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b d : Fin n}, G.Adj a b → G.Adj b d → G.Adj d a → False :=
    fun hab hbd hda => no_triangle_of_girth_ge4 (by omega) hshort hab hbd hda
  have h4c : ∀ {a b d e : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b ≠ e → False :=
    fun hab hbd hde hea had hbe => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbd hde hea had hbe
  have h5c : ∀ {a b d e f : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f a →
      ([a, b, d, e, f] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfa hnd => no_fiveCycle_nodup (by omega) hshort hab hbd hde hef hfa hnd
  have h6c : ∀ {a b d e f g : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f g → G.Adj g a →
      ([a, b, d, e, f, g] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfg hga hnd => no_sixCycle_nodup (by omega) hshort hab hbd hde hef hfg hga hnd
  have hxl1 : x_last ≠ x₁ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.1
  have hxl2 : x_last ≠ x₂ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.2.1
  have hxl3 : x_last ≠ x₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.2.2.1
  have hxl4 : x_last ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.2.2.2.1
  have hx02 : x₀ ≠ x₂ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.1
  have hx03 : x₀ ≠ x₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.2.1
  have hx04 : x₀ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.2.2.1
  have hx13 : x₁ ≠ x₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.1.2.1
  have hx14 : x₁ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.1.2.2.1
  have hx24 : x₂ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.2.1.2.1
  have hdl : 3 ≤ G.degree x_last := by have := hLW.1 x_last; have := hind x₀ x_last hl0.symm hd0; omega
  have hd4 : 3 ≤ G.degree x₄ := by have := hLW.1 x₄; have := hind x₃ x₄ h34 hd3; omega
  have hN0 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x_last := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
    have : t = x_last := by rcases (hiff x_last).mp hl0.symm with h | h; exact (hxl1 h).elim; exact h.symm
    subst this; exact hiff
  have hN3 : ∀ z, G.Adj x₃ z ↔ z = x₂ ∨ z = x₄ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd3 h23.symm
    have : t = x₄ := by rcases (hiff x₄).mp h34 with h | h; exact (hx24 h.symm).elim; exact h.symm
    subst this; exact hiff
  obtain ⟨u₁, hu1_0, hu1_2, h1u1, hN1⟩ := exists_third_neighbor_of_deg3 hd1 h01.symm h12 hx02
  obtain ⟨u₂, hu2_1, hu2_3, h2u2, hN2⟩ := exists_third_neighbor_of_deg3 hd2 h12.symm h23 hx13
  have hdu1 : G.degree u₁ = 2 := h1S2 u₁ h1u1 hu1_2
  have hdu2 : G.degree u₂ = 2 := h2S2 u₂ h2u2 hu2_1
  obtain ⟨w₁, hw1_1, hu1w1, hNu1⟩ := exists_other_neighbor_of_deg2 hdu1 h1u1.symm
  obtain ⟨w₂, hw2_2, hu2w2, hNu2⟩ := exists_other_neighbor_of_deg2 hdu2 h2u2.symm
  have hdw1 : 3 ≤ G.degree w₁ := by have := hLW.1 w₁; have := hind u₁ w₁ hu1w1 hdu1; omega
  have hdw2 : 3 ≤ G.degree w₂ := by have := hLW.1 w₂; have := hind u₂ w₂ hu2w2 hdu2; omega
  have hu1_1 : u₁ ≠ x₁ := h1u1.ne.symm
  have hu1_l : u₁ ≠ x_last := ne_of_deg_ne G (by omega)
  have hu1_4 : u₁ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hu1_3 : u₁ ≠ x₃ := fun h => by subst h; rcases (hN3 x₁).mp h1u1.symm with h | h; exact h12.ne h; exact hx14 h
  have hu2_2 : u₂ ≠ x₂ := h2u2.ne.symm
  have hu2_l : u₂ ≠ x_last := ne_of_deg_ne G (by omega)
  have hu2_4 : u₂ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hu2_0 : u₂ ≠ x₀ := fun h => by subst h; rcases (hN0 x₂).mp h2u2.symm with h | h; exact h12.ne.symm h; exact hxl2.symm h
  have hu12 : u₁ ≠ u₂ := fun h => htri h12 h2u2 (h ▸ h1u1.symm)
  have hw1_0 : w₁ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw1_3 : w₁ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hw1_u1 : w₁ ≠ u₁ := hu1w1.ne.symm
  have hw1_u2 : w₁ ≠ u₂ := ne_of_deg_ne G (by omega)
  have hw1_2 : w₁ ≠ x₂ := fun h => htri h12 (h ▸ hu1w1.symm) h1u1.symm
  have hw1_l : w₁ ≠ x_last := fun h => h4c hl0 h01 h1u1 (h ▸ hu1w1) hxl1 hu1_0.symm
  have hw1_4 : w₁ ≠ x₄ := fun h =>
    h5c h12 h23 h34 (h ▸ hu1w1.symm) h1u1.symm
      (by simp [h12.ne, hx13, hx14, hu1_1.symm, h23.ne, hx24, hu1_2.symm, h34.ne, hu1_3.symm, hu1_4.symm])
  have hw2_0 : w₂ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw2_3 : w₂ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hw2_u1 : w₂ ≠ u₁ := ne_of_deg_ne G (by omega)
  have hw2_u2 : w₂ ≠ u₂ := hu2w2.ne.symm
  have hw2_1 : w₂ ≠ x₁ := fun h => htri h12 h2u2 (h ▸ hu2w2)
  have hw2_4 : w₂ ≠ x₄ := fun h => h4c h23 h34 (h ▸ hu2w2.symm) h2u2.symm hx24 hu2_3.symm
  have hw2_l : w₂ ≠ x_last := fun h =>
    h5c hl0 h01 h12 h2u2 (h ▸ hu2w2)
      (by simp [hl0.ne, hxl1, hxl2, hu2_l.symm, h01.ne, hx02, hu2_0.symm, h12.ne, hu2_1.symm, hu2_2.symm])
  have hw12 : w₁ ≠ w₂ := fun h =>
    h5c h12 h2u2 (h ▸ hu2w2) hu1w1.symm h1u1.symm
      (by simp [h12.ne, hu2_1.symm, hw1_1.symm, hu1_1.symm, hu2_2.symm, hw1_2.symm, hu1_2.symm, hw1_u2.symm, hu12.symm, hw1_u1])
  have hnw12 : ¬G.Adj w₁ w₂ := fun h =>
    h6c h12 h2u2 hu2w2 h.symm hu1w1.symm h1u1.symm
      (by simp [h12.ne, hu2_1.symm, hw2_1.symm, hw1_1.symm, hu1_1.symm, hu2_2.symm, hw2_2.symm, hw1_2.symm, hu1_2.symm,
        hw2_u2.symm, hw1_u2.symm, hu12.symm, hw12.symm, hw2_u1, hw1_u1])
  have hnw1_l : ¬G.Adj w₁ x_last := fun h =>
    h5c hl0 h01 h1u1 hu1w1 h
      (by simp [hl0.ne, hxl1, hu1_l.symm, hw1_l.symm, h01.ne, hu1_0.symm, hw1_0.symm, hu1_1.symm, hw1_1.symm, hw1_u1.symm])
  have hnw1_4 : ¬G.Adj w₁ x₄ := fun h =>
    h6c h12 h23 h34 h.symm hu1w1.symm h1u1.symm
      (by simp [h12.ne, hx13, hx14, hw1_1.symm, hu1_1.symm, h23.ne, hx24, hw1_2.symm, hu1_2.symm,
        h34.ne, hw1_3.symm, hu1_3.symm, hw1_4.symm, hu1_4.symm, hw1_u1])
  have hnw2_4 : ¬G.Adj w₂ x₄ := fun h =>
    h5c h23 h34 h.symm hu2w2.symm h2u2.symm
      (by simp [h23.ne, hx24, hw2_2.symm, hu2_2.symm, h34.ne, hw2_3.symm, hu2_3.symm, hw2_4.symm, hu2_4.symm, hw2_u2])
  have hnw2_l : ¬G.Adj w₂ x_last := fun h =>
    h6c hl0 h01 h12 h2u2 hu2w2 h
      (by simp [hl0.ne, hxl1, hxl2, hu2_l.symm, hw2_l.symm, h01.ne, hx02, hu2_0.symm, hw2_0.symm,
        h12.ne, hu2_1.symm, hw2_1.symm, hu2_2.symm, hw2_2.symm, hw2_u2.symm])
  let Q : Finset (Fin n) := {w₁, u₁, x₁, x₀, w₂, u₂, x₂, x₃}
  let S₁ : Finset (Fin n) := (G.neighborFinset w₁).erase u₁
  let S₂ : Finset (Fin n) := (G.neighborFinset w₂).erase u₂
  let E : Finset (Sym2 (Fin n)) := S₁.image (fun y => s(x_last, y)) ∪ S₂.image (fun y => s(x₄, y))
  have hQ8 : Q.card = 8 := by
    dsimp only [Q]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair h23.ne]
    · simp [hu2_2, hu2_3]
    · simp [hw2_u2, hw2_2, hw2_3]
    · simp [hw2_0.symm, hu2_0.symm, hx02, hx03]
    · simp [h01.ne.symm, hw2_1.symm, hu2_1.symm, h12.ne, hx13]
    · simp [hu1_1, hu1_0, hw2_u1.symm, hu12, hu1_2, hu1_3]
    · simp [hw1_u1, hw1_1, hw1_0, hw12, hw1_u2, hw1_2, hw1_3]
  have hxlQ : x_last ∉ Q := by simp [Q, hw1_l.symm, hu1_l.symm, hxl1, hl0.ne, hw2_l.symm, hu2_l.symm, hxl2, hxl3]
  have hx4Q : x₄ ∉ Q := by simp [Q, hw1_4.symm, hu1_4.symm, hx14.symm, hx04.symm, hw2_4.symm, hu2_4.symm, hx24.symm, h34.ne.symm]
  have hxlS1 : x_last ∉ S₁ := by simp only [S₁, Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_and]; intro _ h; exact hnw1_l h
  have hxlS2 : x_last ∉ S₂ := by simp only [S₂, Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_and]; intro _ h; exact hnw2_l h
  have hx4S1 : x₄ ∉ S₁ := by simp only [S₁, Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_and]; intro _ h; exact hnw1_4 h
  have hx4S2 : x₄ ∉ S₂ := by simp only [S₂, Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_and]; intro _ h; exact hnw2_4 h
  have hS1_prop : ∀ y ∈ S₁, y ∉ Q ∧ ¬G.Adj x_last y := by
    intro y hy
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
    have hyQ : y ∉ Q := by
      simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hy.2.ne.symm, hy.1, fun h => htri h1u1 hu1w1 (h ▸ hy.2),
        fun h => by subst h; rcases (hN0 w₁).mp hy.2.symm with h | h; exact hw1_1 h; exact hw1_l h,
        fun h => hnw12 (h ▸ hy.2),
        fun h => by subst h; rcases (hNu2 w₁).mp hy.2.symm with h | h; exact hw1_2 h; exact hw12 h,
        fun h => h4c h12 (h ▸ hy.2.symm) hu1w1.symm h1u1.symm hw1_1.symm hu1_2.symm,
        fun h => by subst h; rcases (hN3 w₁).mp hy.2.symm with h | h; exact hw1_2 h; exact hw1_4 h⟩
    refine ⟨hyQ, fun hly => ?_⟩
    have hyl : y ≠ x_last := hly.ne.symm
    have hy0 : y ≠ x₀ := fun h => hyQ (by rw [h]; simp [Q])
    have hy1 : y ≠ x₁ := fun h => hyQ (by rw [h]; simp [Q])
    exact h6c hl0 h01 h1u1 hu1w1 hy.2 hly.symm
      (by simp [hl0.ne, hxl1, hu1_l.symm, hw1_l.symm, hyl.symm, h01.ne, hu1_0.symm, hw1_0.symm, hy0.symm,
        hu1_1.symm, hw1_1.symm, hy1.symm, hw1_u1.symm, hy.1.symm, hy.2.ne])
  have hS2_prop : ∀ y ∈ S₂, y ∉ Q ∧ ¬G.Adj x₄ y := by
    intro y hy
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
    have hyQ : y ∉ Q := by
      simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hnw12 (h ▸ hy.2.symm),
        fun h => by subst h; rcases (hNu1 w₂).mp hy.2.symm with h | h; exact hw2_1 h; exact hw12.symm h,
        fun h => h4c h12 h2u2 hu2w2 (h ▸ hy.2) hu2_1.symm hw2_2.symm,
        fun h => by subst h; rcases (hN0 w₂).mp hy.2.symm with h | h; exact hw2_1 h; exact hw2_l h,
        hy.2.ne.symm, hy.1, fun h => htri h2u2 hu2w2 (h ▸ hy.2),
        fun h => by subst h; rcases (hN3 w₂).mp hy.2.symm with h | h; exact hw2_2 h; exact hw2_4 h⟩
    refine ⟨hyQ, fun h4y => ?_⟩
    have hy4 : y ≠ x₄ := h4y.ne.symm
    have hy3 : y ≠ x₃ := fun h => hyQ (by rw [h]; simp [Q])
    have hy2 : y ≠ x₂ := fun h => hyQ (by rw [h]; simp [Q])
    exact h6c h23 h34 h4y hy.2.symm hu2w2.symm h2u2.symm
      (by simp [h23.ne, hx24, hy2.symm, hw2_2.symm, hu2_2.symm, h34.ne, hy3.symm, hw2_3.symm, hu2_3.symm,
        hy4.symm, hw2_4.symm, hu2_4.symm, hy.2.ne.symm, hy.1, hw2_u2])
  have hN_Q : ∀ v, v ∉ Q → ∀ q ∈ Q, G.Adj v q →
      (v ∈ S₁ ∧ q = w₁) ∨ (v ∈ S₂ ∧ q = w₂) ∨ (v = x_last ∧ q = x₀) ∨ (v = x₄ ∧ q = x₃) := by
    intro v hvQ q hq hvq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq <;> rw [hq] at hvq ⊢
    · exact Or.inl ⟨Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
        (SimpleGraph.mem_neighborFinset G w₁ v).mpr hvq.symm⟩, rfl⟩
    · exfalso; rcases (hNu1 v).mp hvq.symm with rfl | rfl <;> exact hvQ (by simp [Q])
    · exfalso; rcases (hN1 v).mp hvq.symm with rfl | rfl | rfl <;> exact hvQ (by simp [Q])
    · rcases (hN0 v).mp hvq.symm with rfl | rfl
      · exact (hvQ (by simp [Q])).elim
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
        (SimpleGraph.mem_neighborFinset G w₂ v).mpr hvq.symm⟩, rfl⟩)
    · exfalso; rcases (hNu2 v).mp hvq.symm with rfl | rfl <;> exact hvQ (by simp [Q])
    · exfalso; rcases (hN2 v).mp hvq.symm with rfl | rfl | rfl <;> exact hvQ (by simp [Q])
    · rcases (hN3 v).mp hvq.symm with rfl | rfl
      · exact (hvQ (by simp [Q])).elim
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let G' := induceAddEdges G Q E
  have hdeg_xl' : 4 ≤ G'.degree ⟨x_last, hxlQ⟩ := by
    rw [induceAddEdges_deg_twostar_c1 G Q S₁ S₂ x_last x₄ hxlQ hxl4 hxlS1 hxlS2 hS1_prop]
    have hsd : G.neighborFinset x_last \ Q = (G.neighborFinset x_last).erase x₀ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
      · rintro ⟨hz0, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q x_last hxlQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact hxlS1 h
        · exact hxlS2 h
        · exact hz0 rfl
        · exact hxl4 h
    have hS1c : S₁.card = G.degree w₁ - 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G w₁ u₁).mpr hu1w1.symm),
        SimpleGraph.card_neighborFinset_eq_degree]
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x_last x₀).mpr hl0),
      SimpleGraph.card_neighborFinset_eq_degree, hS1c]; omega
  have hdeg_x4' : 4 ≤ G'.degree ⟨x₄, hx4Q⟩ := by
    rw [induceAddEdges_deg_twostar_c2 G Q S₁ S₂ x_last x₄ hx4Q hxl4 hx4S1 hx4S2 hS2_prop]
    have hsd : G.neighborFinset x₄ \ Q = (G.neighborFinset x₄).erase x₃ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
      · rintro ⟨hz3, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q x₄ hx4Q z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · exact hx4S1 h
        · exact hx4S2 h
        · exact hxl4 h.symm
        · exact hz3 rfl
    have hS2c : S₂.card = G.degree w₂ - 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G w₂ u₂).mpr hu2w2.symm),
        SimpleGraph.card_neighborFinset_eq_degree]
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x₄ x₃).mpr h34.symm),
      SimpleGraph.card_neighborFinset_eq_degree, hS2c]; omega
  have hdeg_other : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x_last → v.1 ≠ x₄ → G'.degree v = G.degree v.1 := by
    intro v hvl hv4
    rw [show v = ⟨v.1, v.2⟩ from rfl,
      induceAddEdges_deg_twostar_other G Q S₁ S₂ x_last x₄ v.1 hxlQ hx4Q hxl4 v.2 hvl hv4
        (fun h => (hS1_prop v.1 h).2) (fun h => (hS2_prop v.1 h).2)]
    have hinter : G.neighborFinset v.1 ∩ Q =
        (if v.1 ∈ S₁ then {w₁} else ∅) ∪ (if v.1 ∈ S₂ then {w₂} else ∅) := by
      ext z
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union]
      constructor
      · rintro ⟨hz, hzQ⟩
        rcases hN_Q v.1 v.2 z hzQ hz with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
        · exact (hvl h).elim
        · exact (hv4 h).elim
      · rintro (h | h)
        · split_ifs at h with h1
          · rw [Finset.mem_singleton] at h; rw [h]
            exact ⟨((SimpleGraph.mem_neighborFinset G w₁ v.1).mp (Finset.mem_erase.mp h1).2).symm, by simp [Q]⟩
          · exact (Finset.notMem_empty _ h).elim
        · split_ifs at h with h2
          · rw [Finset.mem_singleton] at h; rw [h]
            exact ⟨((SimpleGraph.mem_neighborFinset G w₂ v.1).mp (Finset.mem_erase.mp h2).2).symm, by simp [Q]⟩
          · exact (Finset.notMem_empty _ h).elim
    have hcard_inter : (G.neighborFinset v.1 ∩ Q).card =
        (if v.1 ∈ S₁ then 1 else 0) + (if v.1 ∈ S₂ then 1 else 0) := by
      rw [hinter, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs <;> simp [hw12]
    have hle_inter : (G.neighborFinset v.1 ∩ Q).card ≤ (G.neighborFinset v.1).card :=
      Finset.card_le_card Finset.inter_subset_left
    rw [Finset.card_sdiff, Finset.inter_comm Q (G.neighborFinset v.1), hcard_inter,
      SimpleGraph.card_neighborFinset_eq_degree]
    rw [hcard_inter, SimpleGraph.card_neighborFinset_eq_degree] at hle_inter
    dsimp only; omega
  have hLW' : IsLamWei G' := by
    apply isLamWei_induceAddEdges_of_noS2Edge hind Q E
    · intro v
      change 2 ≤ G'.degree v
      by_cases hl : v.1 = x_last; · have : v = ⟨x_last, hxlQ⟩ := Subtype.ext hl; rw [this]; omega
      by_cases h4 : v.1 = x₄; · have : v = ⟨x₄, hx4Q⟩ := Subtype.ext h4; rw [this]; omega
      rw [hdeg_other v hl h4]; exact hLW.1 v.1
    · intro v hv
      change G'.degree v = 2 at hv
      by_cases hl : v.1 = x_last; · have : v = ⟨x_last, hxlQ⟩ := Subtype.ext hl; rw [this] at hv; omega
      by_cases h4 : v.1 = x₄; · have : v = ⟨x₄, hx4Q⟩ := Subtype.ext h4; rw [this] at hv; omega
      rwa [hdeg_other v hl h4] at hv
    · intro u v hE hdu hdv
      have hul : u.1 ≠ x_last := fun h => by rw [h] at hdu; omega
      have hu4 : u.1 ≠ x₄ := fun h => by rw [h] at hdu; omega
      have hvl : v.1 ≠ x_last := fun h => by rw [h] at hdv; omega
      have hv4 : v.1 ≠ x₄ := fun h => by rw [h] at hdv; omega
      rw [Finset.mem_union] at hE
      rcases hE with hE | hE <;> (rw [Finset.mem_image] at hE; obtain ⟨_, _, heq⟩ := hE; rw [Sym2.eq_iff] at heq)
      · rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hul h.symm
        · exact hvl h.symm
      · rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hu4 h.symm
        · exact hv4 h.symm
  exact close_by_double_fourPath ih hu1w1.symm h1u1.symm h01.symm hu2w2.symm h2u2.symm h23 hQ8 E
    (fun u v _ hE => by
      rw [Finset.mem_union] at hE
      rcases hE with hE | hE
      · rw [Finset.mem_image] at hE; obtain ⟨y, hyS, heq⟩ := hE
        have hwy : G.Adj w₁ y := (SimpleGraph.mem_neighborFinset G w₁ y).mp (Finset.mem_erase.mp hyS).2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr (Or.inl ⟨ha ▸ hl0.symm, hb ▸ hwy⟩)
        · exact Or.inl ⟨hb ▸ hwy, ha ▸ hl0.symm⟩
      · rw [Finset.mem_image] at hE; obtain ⟨y, hyS, heq⟩ := hE
        have hwy : G.Adj w₂ y := (SimpleGraph.mem_neighborFinset G w₂ y).mp (Finset.mem_erase.mp hyS).2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr (Or.inr (Or.inr ⟨ha ▸ h34, hb ▸ hwy⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hb ▸ hwy, ha ▸ h34⟩))) hLW'

/-- Girth ≥ 8, alternating Case B1: `x₀, x₂, x₄ ∈ S₂`, `x_last, x₁, x₃, x₅ ∈ S_≥3`, `d(x₁) = 3` with
outside `S₂`-neighbor `u₁` (`w₁ ∈ N(u₁)\{x₁}`), and `4 ≤ d(x₅) ∨ ∃ a ∈ N(x₅)\{x₄}, 3 ≤ d(a)`.
Closed by single 4-path in `claim3Graph G x₂ x₄ x₁ x₅`. -/
private lemma girth7_alt_single {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hind : IsIndepS2 G)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 8 ≤ t')
    {x_last x₀ x₁ x₂ x₃ x₄ x₅ : Fin n}
    (hl0 : G.Adj x_last x₀) (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂)
    (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄) (h45 : G.Adj x₄ x₅)
    (hnd7 : ([x_last, x₀, x₁, x₂, x₃, x₄, x₅] : List (Fin n)).Nodup)
    (hd0 : G.degree x₀ = 2) (hd2 : G.degree x₂ = 2) (hd4 : G.degree x₄ = 2)
    (hd1 : G.degree x₁ = 3)
    (h1S2 : ∀ u, G.Adj x₁ u → u ≠ x₂ → G.degree u = 2)
    (hx5_hi : 4 ≤ G.degree x₅ ∨ ∃ a, G.Adj x₅ a ∧ a ≠ x₄ ∧ 3 ≤ G.degree a) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b d : Fin n}, G.Adj a b → G.Adj b d → G.Adj d a → False :=
    fun hab hbd hda => no_triangle_of_girth_ge4 (by omega) hshort hab hbd hda
  have h4c : ∀ {a b d e : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b ≠ e → False :=
    fun hab hbd hde hea had hbe => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbd hde hea had hbe
  have h5c : ∀ {a b d e f : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f a →
      ([a, b, d, e, f] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfa hnd => no_fiveCycle_nodup (by omega) hshort hab hbd hde hef hfa hnd
  have h6c : ∀ {a b d e f g : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f g → G.Adj g a →
      ([a, b, d, e, f, g] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfg hga hnd => no_sixCycle_nodup (by omega) hshort hab hbd hde hef hfg hga hnd
  have h7c : ∀ {a b d e f g h : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f g → G.Adj g h → G.Adj h a →
      ([a, b, d, e, f, g, h] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfg hgh hha hnd => no_sevenCycle_nodup (by omega) hshort hab hbd hde hef hfg hgh hha hnd
  have hne : ∀ i j : Fin 7, i ≠ j →
      ([x_last, x₀, x₁, x₂, x₃, x₄, x₅] : List (Fin n))[i.1] ≠
      ([x_last, x₀, x₁, x₂, x₃, x₄, x₅] : List (Fin n))[j.1] := fun i j hij h =>
    hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd7).mp h))
  have hxl1 : x_last ≠ x₁ := hne 0 2 (by decide)
  have hxl2 : x_last ≠ x₂ := hne 0 3 (by decide)
  have hxl3 : x_last ≠ x₃ := hne 0 4 (by decide)
  have hxl4 : x_last ≠ x₄ := hne 0 5 (by decide)
  have hxl5 : x_last ≠ x₅ := hne 0 6 (by decide)
  have hx02 : x₀ ≠ x₂ := hne 1 3 (by decide)
  have hx03 : x₀ ≠ x₃ := hne 1 4 (by decide)
  have hx04 : x₀ ≠ x₄ := hne 1 5 (by decide)
  have hx05 : x₀ ≠ x₅ := hne 1 6 (by decide)
  have hx13 : x₁ ≠ x₃ := hne 2 4 (by decide)
  have hx14 : x₁ ≠ x₄ := hne 2 5 (by decide)
  have hx15 : x₁ ≠ x₅ := hne 2 6 (by decide)
  have hx24 : x₂ ≠ x₄ := hne 3 5 (by decide)
  have hx25 : x₂ ≠ x₅ := hne 3 6 (by decide)
  have hx35 : x₃ ≠ x₅ := hne 4 6 (by decide)
  have hdl : 3 ≤ G.degree x_last := by have := hLW.1 x_last; have := hind x₀ x_last hl0.symm hd0; omega
  have hd3 : 3 ≤ G.degree x₃ := by have := hLW.1 x₃; have := hind x₂ x₃ h23 hd2; omega
  have hd5 : 3 ≤ G.degree x₅ := by have := hLW.1 x₅; have := hind x₄ x₅ h45 hd4; omega
  have hN0 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x_last := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
    have : t = x_last := by rcases (hiff x_last).mp hl0.symm with h | h; exact (hxl1 h).elim; exact h.symm
    subst this; exact hiff
  have hN2 : ∀ z, G.Adj x₂ z ↔ z = x₃ ∨ z = x₁ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd2 h23
    have : t = x₁ := by rcases (hiff x₁).mp h12.symm with h | h; exact (hx13 h).elim; exact h.symm
    subst this; exact hiff
  have hN4 : ∀ z, G.Adj x₄ z ↔ z = x₃ ∨ z = x₅ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd4 h34.symm
    have : t = x₅ := by rcases (hiff x₅).mp h45 with h | h; exact (hx35 h.symm).elim; exact h.symm
    subst this; exact hiff
  obtain ⟨u₁, hu1_0, hu1_2, h1u1, hN1⟩ := exists_third_neighbor_of_deg3 hd1 h01.symm h12 hx02
  have hdu1 : G.degree u₁ = 2 := h1S2 u₁ h1u1 hu1_2
  obtain ⟨w₁, hw1_1, hu1w1, hNu1⟩ := exists_other_neighbor_of_deg2 hdu1 h1u1.symm
  have hdw1 : 3 ≤ G.degree w₁ := by have := hLW.1 w₁; have := hind u₁ w₁ hu1w1 hdu1; omega
  have hu1_1 : u₁ ≠ x₁ := h1u1.ne.symm
  have hu1_l : u₁ ≠ x_last := ne_of_deg_ne G (by omega)
  have hu1_3 : u₁ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hu1_5 : u₁ ≠ x₅ := ne_of_deg_ne G (by omega)
  have hu1_4 : u₁ ≠ x₄ := fun h => by subst h; rcases (hN4 x₁).mp h1u1.symm with h | h; exact hx13 h; exact hx15 h
  have hw1_u1 : w₁ ≠ u₁ := hu1w1.ne.symm
  have hw1_0 : w₁ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw1_2 : w₁ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hw1_4 : w₁ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hw1_l : w₁ ≠ x_last := fun h => h4c hl0 h01 h1u1 (h ▸ hu1w1) hxl1 hu1_0.symm
  have hw1_3 : w₁ ≠ x₃ := fun h => h4c h12 h23 (h ▸ hu1w1.symm) h1u1.symm hx13 hu1_2.symm
  have hw1_5 : w₁ ≠ x₅ := fun h =>
    h6c h12 h23 h34 h45 (h ▸ hu1w1.symm) h1u1.symm
      (by simp [h12.ne, hx13, hx14, hx15, hu1_1.symm, h23.ne, hx24, hx25, hu1_2.symm,
        h34.ne, hx35, hu1_3.symm, h45.ne, hu1_4.symm, hu1_5.symm])
  have hnw1_l : ¬G.Adj w₁ x_last := fun h =>
    h5c hl0 h01 h1u1 hu1w1 h
      (by simp [hl0.ne, hxl1, hu1_l.symm, hw1_l.symm, h01.ne, hu1_0.symm, hw1_0.symm, hu1_1.symm, hw1_1.symm, hw1_u1.symm])
  have hnw1_5 : ¬G.Adj w₁ x₅ := fun h =>
    h7c h12 h23 h34 h45 h.symm hu1w1.symm h1u1.symm
      (by simp [h12.ne, hx13, hx14, hx15, hw1_1.symm, hu1_1.symm, h23.ne, hx24, hx25, hw1_2.symm, hu1_2.symm,
        h34.ne, hx35, hw1_3.symm, hu1_3.symm, h45.ne, hw1_4.symm, hu1_4.symm, hw1_5.symm, hu1_5.symm, hw1_u1])
  have hnx15 : ¬G.Adj x₁ x₅ := fun h =>
    h5c h12 h23 h34 h45 h.symm (by simp [h12.ne, hx13, hx14, hx15, h23.ne, hx24, hx25, h34.ne, hx35, h45.ne])
  let G₀ := claim3Graph G x₂ x₄ x₁ x₅
  obtain ⟨hle0, hN2_G0, hN4_G0, hd2_G0, hd4_G0, hnf1_G0, hd1_G0, hnf5_G0, hd5_G0, hother_G0⟩ :=
    claim3Graph_spec hLW hind hx24 hx15 hd2 hd4 hN2 hN4
  have hG0_w1u1 : G₀.Adj w₁ u₁ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).1, SimpleGraph.mem_neighborFinset]
    exact hu1w1.symm
  have hG0_u1x1 : G₀.Adj u₁ x₁ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 u₁ hu1_2 hu1_4 hu1_1 hu1_5).1, SimpleGraph.mem_neighborFinset]
    exact h1u1.symm
  have hG0_10 : G₀.Adj x₁ x₀ := by
    rw [← SimpleGraph.mem_neighborFinset, hnf1_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hx02, h01.symm⟩
  have hG0_0l : G₀.Adj x₀ x_last := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₀ hx02 hx04 h01.ne hx05).1, SimpleGraph.mem_neighborFinset]
    exact hl0.symm
  let Q : Finset (Fin n) := {w₁, u₁, x₁, x₀}
  let S : Finset (Fin n) := (G₀.neighborFinset w₁).erase u₁
  let E : Finset (Sym2 (Fin n)) := S.image (fun y => s(x_last, y))
  have hQ4 : Q.card = 4 := by
    dsimp only [Q]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h01.ne.symm]
    · simp [hu1_1, hu1_0]
    · simp [hw1_u1, hw1_1, hw1_0]
  have hxlQ : x_last ∉ Q := by simp [Q, hw1_l.symm, hu1_l.symm, hxl1, hl0.ne]
  have hx2Q : x₂ ∉ Q := by simp [Q, hw1_2.symm, hu1_2.symm, h12.ne.symm, hx02.symm]
  have hx4Q : x₄ ∉ Q := by simp [Q, hw1_4.symm, hu1_4.symm, hx14.symm, hx04.symm]
  have hx5Q : x₅ ∉ Q := by simp [Q, hw1_5.symm, hu1_5.symm, hx15.symm, hx05.symm]
  have hS_iff : ∀ y, y ∈ S ↔ y ≠ u₁ ∧ G.Adj w₁ y := by
    intro y; dsimp only [S, G₀]
    rw [Finset.mem_erase, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).1, SimpleGraph.mem_neighborFinset]
  have hxlS : x_last ∉ S := by rw [hS_iff]; rintro ⟨_, h⟩; exact hnw1_l h
  have hx2S : x₂ ∉ S := by rw [hS_iff]; rintro ⟨_, h⟩; rcases (hN2 w₁).mp h.symm with h | h; exact hw1_3 h; exact hw1_1 h
  have hx4S : x₄ ∉ S := by rw [hS_iff]; rintro ⟨_, h⟩; rcases (hN4 w₁).mp h.symm with h | h; exact hw1_3 h; exact hw1_5 h
  have hS_prop : ∀ y ∈ S, y ∉ Q ∧ ¬G₀.Adj x_last y := by
    intro y hy
    rw [hS_iff] at hy
    have hyQ : y ∉ Q := by
      simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hy.2.ne.symm, hy.1, fun h => htri h1u1 hu1w1 (h ▸ hy.2),
        fun h => by subst h; rcases (hN0 w₁).mp hy.2.symm with h | h; exact hw1_1 h; exact hw1_l h⟩
    refine ⟨hyQ, fun hly => ?_⟩
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x_last hxl2 hxl4 hxl1 hxl5).1, SimpleGraph.mem_neighborFinset] at hly
    have hyl : y ≠ x_last := hly.ne.symm
    have hy0 : y ≠ x₀ := fun h => hyQ (by rw [h]; simp [Q])
    have hy1 : y ≠ x₁ := fun h => hyQ (by rw [h]; simp [Q])
    exact h6c hl0 h01 h1u1 hu1w1 hy.2 hly.symm
      (by simp [hl0.ne, hxl1, hu1_l.symm, hw1_l.symm, hyl.symm, h01.ne, hu1_0.symm, hw1_0.symm, hy0.symm,
        hu1_1.symm, hw1_1.symm, hy1.symm, hw1_u1.symm, hy.1.symm, hy.2.ne])
  have hN_Q_G0 : ∀ v, v ∉ Q → ∀ q ∈ Q, G₀.Adj v q →
      (v ∈ S ∧ q = w₁) ∨ (v = x_last ∧ q = x₀) := by
    intro v hvQ q hq hvq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq | hq | hq | hq <;> rw [hq] at hvq ⊢
    · exact Or.inl ⟨Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
        (SimpleGraph.mem_neighborFinset G₀ w₁ v).mpr hvq.symm⟩, rfl⟩
    · exfalso
      have hvu : G.Adj u₁ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ u₁ v).mpr hvq.symm
        rw [(hother_G0 u₁ hu1_2 hu1_4 hu1_1 hu1_5).1, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hNu1 v).mp hvu with rfl | rfl <;> exact hvQ (by simp [Q])
    · exfalso
      have hv1 : v ≠ x₂ ∧ G.Adj x₁ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₁ v).mpr hvq.symm
        rw [hnf1_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN1 v).mp hv1.2 with rfl | rfl | rfl
      · exact hvQ (by simp [Q])
      · exact hv1.1 rfl
      · exact hvQ (by simp [Q])
    · have hv0 : G.Adj x₀ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₀ v).mpr hvq.symm
        rw [(hother_G0 x₀ hx02 hx04 h01.ne hx05).1, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN0 v).mp hv0 with rfl | rfl
      · exact (hvQ (by simp [Q])).elim
      · exact Or.inr ⟨rfl, rfl⟩
  let G' := induceAddEdges G₀ Q E
  have hdeg_xl' : 4 ≤ G'.degree ⟨x_last, hxlQ⟩ := by
    rw [induceAddEdges_deg_star_center G₀ Q S x_last hxlQ hxlS hS_prop]
    have hsd : G₀.neighborFinset x_last \ Q = (G₀.neighborFinset x_last).erase x₀ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
      · rintro ⟨hz0, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q_G0 x_last hxlQ z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩
        · exact hxlS h
        · exact hz0 rfl
    have hSc : S.card = G.degree w₁ - 1 := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ w₁ u₁).mpr hG0_w1u1),
        SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).2]
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ x_last x₀).mpr hG0_0l.symm),
      SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 x_last hxl2 hxl4 hxl1 hxl5).2, hSc]; omega
  have hdeg_other' : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x_last → G'.degree v = G₀.degree v.1 := by
    intro v hvl
    by_cases hvS : v.1 ∈ S
    · rw [show v = ⟨v.1, v.2⟩ from rfl, induceAddEdges_deg_star_leaf G₀ Q S x_last v.1 hxlQ hxlS v.2 hvS (hS_prop v.1 hvS).2]
      have hvw : G₀.Adj v.1 w₁ := ((SimpleGraph.mem_neighborFinset G₀ w₁ v.1).mp (Finset.mem_erase.mp hvS).2).symm
      have hsd : G₀.neighborFinset v.1 \ Q = (G₀.neighborFinset v.1).erase w₁ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
        · rintro ⟨hzw, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q_G0 v.1 v.2 z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩
          · exact hzw rfl
          · exact hvl h
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ v.1 w₁).mpr hvw),
        SimpleGraph.card_neighborFinset_eq_degree]
      have h1 := Finset.one_le_card.mpr ⟨w₁, (SimpleGraph.mem_neighborFinset G₀ v.1 w₁).mpr hvw⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1; dsimp only; omega
    · rw [show v = ⟨v.1, v.2⟩ from rfl, induceAddEdges_deg_star_other G₀ Q S x_last v.1 v.2 hvl hvS]
      have hsd : G₀.neighborFinset v.1 \ Q = G₀.neighborFinset v.1 := by
        ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
        intro hz hzQ
        rcases hN_Q_G0 v.1 v.2 z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩
        · exact hvS h
        · exact hvl h
      rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
  have hdeg_G : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x₂ → v.1 ≠ x₄ → v.1 ≠ x₅ → v.1 ≠ x_last →
      G'.degree v = G.degree v.1 := by
    intro v hv2 hv4 hv5 hvl
    rw [hdeg_other' v hvl]
    exact (hother_G0 v.1 hv2 hv4 (fun h => v.2 (by rw [h]; simp [Q])) hv5).2
  have hdeg_x5' : G'.degree ⟨x₅, hx5Q⟩ = G.degree x₅ - 1 := by
    rw [hdeg_other' ⟨x₅, hx5Q⟩ hxl5.symm, hd5_G0]
  have hLW' : IsLamWei G' := by
    apply isLamWei_of_two_P2_deg2 ⟨x₂, hx2Q⟩ ⟨x₄, hx4Q⟩ ⟨x₅, hx5Q⟩
    · intro v
      by_cases h2 : v.1 = x₂; · rw [hdeg_other' v (h2 ▸ hxl2.symm), h2, hd2_G0]
      by_cases h4 : v.1 = x₄; · rw [hdeg_other' v (h4 ▸ hxl4.symm), h4, hd4_G0]
      by_cases h5 : v.1 = x₅; · have : v = ⟨x₅, hx5Q⟩ := Subtype.ext h5; rw [this, hdeg_x5']; omega
      by_cases hl : v.1 = x_last; · have : v = ⟨x_last, hxlQ⟩ := Subtype.ext hl; rw [this]; omega
      rw [hdeg_G v h2 h4 h5 hl]; exact hLW.1 v.1
    · intro z hz hdz
      rcases hz with hG0 | ⟨_, hE⟩
      · rcases (hN2_G0 z.1).mp hG0 with h | h
        · rw [hdeg_G z (h ▸ h23.ne.symm) (h ▸ h34.ne) (h ▸ hx35) (h ▸ hxl3.symm), h] at hdz; omega
        · exact Subtype.ext h
      · rw [Finset.mem_image] at hE; obtain ⟨y, hyS, heq⟩ := hE; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩
        · exact (hxl2 h).elim
        · exact (hx2S (by dsimp only at h; rw [← h]; exact hyS)).elim
    · intro z hz hdz
      rcases hz with hG0 | ⟨_, hE⟩
      · rcases (hN4_G0 z.1).mp hG0 with h | h
        · rw [hdeg_G z (h ▸ h23.ne.symm) (h ▸ h34.ne) (h ▸ hx35) (h ▸ hxl3.symm), h] at hdz; omega
        · exact Subtype.ext h
      · rw [Finset.mem_image] at hE; obtain ⟨y, hyS, heq⟩ := hE; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩
        · exact (hxl4 h).elim
        · exact (hx4S (by dsimp only at h; rw [← h]; exact hyS)).elim
    · intro hd5'_2 u w hu hw hdu hdw
      have hd5_3 : G.degree x₅ = 3 := by rw [hdeg_x5'] at hd5'_2; omega
      rcases hx5_hi with h4 | ⟨a, h5a, ha4, hda⟩
      · omega
      · have haQ : a ∉ Q := by
          simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hnw1_5 (h ▸ h5a.symm), ne_of_deg_ne G (by omega),
            fun h => hnx15 (h ▸ h5a.symm), ne_of_deg_ne G (by omega)⟩
        have hda' : 3 ≤ G'.degree ⟨a, haQ⟩ := by
          by_cases hal : a = x_last
          · have : (⟨a, haQ⟩ : {x // x ∉ Q}) = ⟨x_last, hxlQ⟩ := Subtype.ext hal; rw [this]; omega
          · rw [hdeg_G ⟨a, haQ⟩ (show a ≠ x₂ from ne_of_deg_ne G (by omega)) ha4 h5a.ne.symm hal]; exact hda
        have h5a' : G'.Adj ⟨x₅, hx5Q⟩ ⟨a, haQ⟩ := by
          left; rw [← SimpleGraph.mem_neighborFinset, hnf5_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨ha4, h5a⟩
        obtain ⟨b, _, _, hNb⟩ := exists_other_neighbor_of_deg2 hd5'_2 h5a'
        have hub : u = b := by rcases (hNb u).mp hu with rfl | rfl; omega; rfl
        have hwb : w = b := by rcases (hNb w).mp hw with rfl | rfl; omega; rfl
        exact hub.trans hwb.symm
    · intro u v hu2 hu4 hu5 hv2 hv4 hv5 huv hdu hdv
      have hu_2 : u.1 ≠ x₂ := fun h => hu2 (Subtype.ext h)
      have hu_4 : u.1 ≠ x₄ := fun h => hu4 (Subtype.ext h)
      have hu_5 : u.1 ≠ x₅ := fun h => hu5 (Subtype.ext h)
      have hv_2 : v.1 ≠ x₂ := fun h => hv2 (Subtype.ext h)
      have hv_4 : v.1 ≠ x₄ := fun h => hv4 (Subtype.ext h)
      have hv_5 : v.1 ≠ x₅ := fun h => hv5 (Subtype.ext h)
      have hu_l : u.1 ≠ x_last := fun h => by have : u = ⟨x_last, hxlQ⟩ := Subtype.ext h; rw [this] at hdu; omega
      have hv_l : v.1 ≠ x_last := fun h => by have : v = ⟨x_last, hxlQ⟩ := Subtype.ext h; rw [this] at hdv; omega
      rw [hdeg_G u hu_2 hu_4 hu_5 hu_l] at hdu
      rw [hdeg_G v hv_2 hv_4 hv_5 hv_l] at hdv
      rcases huv with hG0 | ⟨_, hE⟩
      · have hnf := (hother_G0 u.1 hu_2 hu_4 (fun h => u.2 (by rw [h]; simp [Q])) hu_5).1
        have hG : G.Adj u.1 v.1 := (SimpleGraph.mem_neighborFinset G u.1 v.1).mp
          (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ u.1 v.1).mpr hG0)
        exact hind u.1 v.1 hG hdu hdv
      · rw [Finset.mem_image] at hE; obtain ⟨_, _, heq⟩ := hE; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hu_l h.symm
        · exact hv_l h.symm
  have hleG0 : 2 * totalDominationNumber G₀ ≤ n :=
    close_by_fourPath ih hG0_w1u1 hG0_u1x1 hG0_10 hQ4 E (fun a b _ hE => by
      rw [Finset.mem_image] at hE; obtain ⟨y, hyS, heq⟩ := hE
      have hwy : G₀.Adj w₁ y := (SimpleGraph.mem_neighborFinset G₀ w₁ y).mp (Finset.mem_erase.mp hyS).2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr ⟨ha ▸ hG0_0l, hb ▸ hwy⟩
      · exact Or.inl ⟨hb ▸ hwy, ha ▸ hG0_0l⟩) hLW'
  exact le_trans (Nat.mul_le_mul_left 2 hle0) hleG0

/-- Girth 8, alternating Case B2(a): `t = 8`, `w₁ = w₅`. Closed by 8-vertex `domBlock` in
`claim3Graph G x₂ x₄ x₁ x₅` with bipartite edge set `A ×ˢ B`. -/
private lemma girth7_alt_sameW {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hind : IsIndepS2 G)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 8 ≤ t')
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ u₁ u₅ w₁ : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄)
    (h45 : G.Adj x₄ x₅) (h56 : G.Adj x₅ x₆) (h67 : G.Adj x₆ x₇) (h70 : G.Adj x₇ x₀)
    (hnd8 : ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] : List (Fin n)).Nodup)
    (hd0 : G.degree x₀ = 2) (hd2 : G.degree x₂ = 2) (hd4 : G.degree x₄ = 2) (hd6 : G.degree x₆ = 2)
    (hu1_0 : u₁ ≠ x₀) (hu1_2 : u₁ ≠ x₂) (h1u1 : G.Adj x₁ u₁)
    (hu5_4 : u₅ ≠ x₄) (hu5_6 : u₅ ≠ x₆) (h5u5 : G.Adj x₅ u₅)
    (hN1 : ∀ z, G.Adj x₁ z ↔ z = x₀ ∨ z = x₂ ∨ z = u₁)
    (hN5 : ∀ z, G.Adj x₅ z ↔ z = x₄ ∨ z = x₆ ∨ z = u₅)
    (hdu1 : G.degree u₁ = 2) (hdu5 : G.degree u₅ = 2)
    (hw1_1 : w₁ ≠ x₁) (hw1_5 : w₁ ≠ x₅)
    (hu1w1 : G.Adj u₁ w₁) (hu5w1 : G.Adj u₅ w₁)
    (hNu1 : ∀ z, G.Adj u₁ z ↔ z = x₁ ∨ z = w₁)
    (hNu5 : ∀ z, G.Adj u₅ z ↔ z = x₅ ∨ z = w₁) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b d : Fin n}, G.Adj a b → G.Adj b d → G.Adj d a → False :=
    fun hab hbd hda => no_triangle_of_girth_ge4 (by omega) hshort hab hbd hda
  have h4c : ∀ {a b d e : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b ≠ e → False :=
    fun hab hbd hde hea had hbe => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbd hde hea had hbe
  have h5c : ∀ {a b d e f : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f a →
      ([a, b, d, e, f] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfa hnd => no_fiveCycle_nodup (by omega) hshort hab hbd hde hef hfa hnd
  have h6c : ∀ {a b d e f g : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f g → G.Adj g a →
      ([a, b, d, e, f, g] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfg hga hnd => no_sixCycle_nodup (by omega) hshort hab hbd hde hef hfg hga hnd
  have h7c : ∀ {a b d e f g h : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f g → G.Adj g h → G.Adj h a →
      ([a, b, d, e, f, g, h] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfg hgh hha hnd => no_sevenCycle_nodup (by omega) hshort hab hbd hde hef hfg hgh hha hnd
  have hne : ∀ i j : Fin 8, i ≠ j →
      ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] : List (Fin n))[i.1] ≠
      ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] : List (Fin n))[j.1] := fun i j hij h =>
    hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd8).mp h))
  have hx02 : x₀ ≠ x₂ := hne 0 2 (by decide)
  have hx04 : x₀ ≠ x₄ := hne 0 4 (by decide)
  have hx05 : x₀ ≠ x₅ := hne 0 5 (by decide)
  have hx06 : x₀ ≠ x₆ := hne 0 6 (by decide)
  have hx13 : x₁ ≠ x₃ := hne 1 3 (by decide)
  have hx14 : x₁ ≠ x₄ := hne 1 4 (by decide)
  have hx15 : x₁ ≠ x₅ := hne 1 5 (by decide)
  have hx16 : x₁ ≠ x₆ := hne 1 6 (by decide)
  have hx17 : x₁ ≠ x₇ := hne 1 7 (by decide)
  have hx24 : x₂ ≠ x₄ := hne 2 4 (by decide)
  have hx25 : x₂ ≠ x₅ := hne 2 5 (by decide)
  have hx26 : x₂ ≠ x₆ := hne 2 6 (by decide)
  have hx27 : x₂ ≠ x₇ := hne 2 7 (by decide)
  have hx35 : x₃ ≠ x₅ := hne 3 5 (by decide)
  have hx36 : x₃ ≠ x₆ := hne 3 6 (by decide)
  have hx37 : x₃ ≠ x₇ := hne 3 7 (by decide)
  have hx46 : x₄ ≠ x₆ := hne 4 6 (by decide)
  have hx47 : x₄ ≠ x₇ := hne 4 7 (by decide)
  have hx57 : x₅ ≠ x₇ := hne 5 7 (by decide)
  have hd1 : 3 ≤ G.degree x₁ := by have := hLW.1 x₁; have := hind x₀ x₁ h01 hd0; omega
  have hd3 : 3 ≤ G.degree x₃ := by have := hLW.1 x₃; have := hind x₂ x₃ h23 hd2; omega
  have hd5 : 3 ≤ G.degree x₅ := by have := hLW.1 x₅; have := hind x₄ x₅ h45 hd4; omega
  have hd7 : 3 ≤ G.degree x₇ := by have := hLW.1 x₇; have := hind x₆ x₇ h67 hd6; omega
  have hdw1 : 3 ≤ G.degree w₁ := by have := hLW.1 w₁; have := hind u₁ w₁ hu1w1 hdu1; omega
  have hN0 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x₇ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
    have : t = x₇ := by rcases (hiff x₇).mp h70.symm with h | h; exact (hx17 h.symm).elim; exact h.symm
    subst this; exact hiff
  have hN2 : ∀ z, G.Adj x₂ z ↔ z = x₃ ∨ z = x₁ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd2 h23
    have : t = x₁ := by rcases (hiff x₁).mp h12.symm with h | h; exact (hx13 h).elim; exact h.symm
    subst this; exact hiff
  have hN4 : ∀ z, G.Adj x₄ z ↔ z = x₃ ∨ z = x₅ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd4 h34.symm
    have : t = x₅ := by rcases (hiff x₅).mp h45 with h | h; exact (hx35 h.symm).elim; exact h.symm
    subst this; exact hiff
  have hN6 : ∀ z, G.Adj x₆ z ↔ z = x₅ ∨ z = x₇ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd6 h56.symm
    have : t = x₇ := by rcases (hiff x₇).mp h67 with h | h; exact (hx57 h.symm).elim; exact h.symm
    subst this; exact hiff
  have hu1_1 : u₁ ≠ x₁ := h1u1.ne.symm
  have hu1_3 : u₁ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hu1_5 : u₁ ≠ x₅ := ne_of_deg_ne G (by omega)
  have hu1_7 : u₁ ≠ x₇ := ne_of_deg_ne G (by omega)
  have hu1_4 : u₁ ≠ x₄ := fun h => by subst h; rcases (hN4 x₁).mp h1u1.symm with h | h; exact hx13 h; exact hx15 h
  have hu1_6 : u₁ ≠ x₆ := fun h => by subst h; rcases (hN6 x₁).mp h1u1.symm with h | h; exact hx15 h; exact hx17 h
  have hu5_5 : u₅ ≠ x₅ := h5u5.ne.symm
  have hu5_1 : u₅ ≠ x₁ := ne_of_deg_ne G (by omega)
  have hu5_3 : u₅ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hu5_7 : u₅ ≠ x₇ := ne_of_deg_ne G (by omega)
  have hu5_0 : u₅ ≠ x₀ := fun h => by subst h; rcases (hN0 x₅).mp h5u5.symm with h | h; exact hx15.symm h; exact hx57 h
  have hu5_2 : u₅ ≠ x₂ := fun h => by subst h; rcases (hN2 x₅).mp h5u5.symm with h | h; exact hx35.symm h; exact hx15.symm h
  have hu15 : u₁ ≠ u₅ := fun h =>
    h6c h12 h23 h34 h45 h5u5 (h ▸ h1u1.symm)
      (by simp [h12.ne, hx13, hx14, hx15, hu5_1.symm, h23.ne, hx24, hx25, hu5_2.symm,
        h34.ne, hx35, hu5_3.symm, h45.ne, hu5_4.symm, hu5_5.symm])
  have hw1_0 : w₁ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw1_2 : w₁ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hw1_4 : w₁ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hw1_6 : w₁ ≠ x₆ := ne_of_deg_ne G (by omega)
  have hw1_u1 : w₁ ≠ u₁ := hu1w1.ne.symm
  have hw1_u5 : w₁ ≠ u₅ := hu5w1.ne.symm
  have hw1_3 : w₁ ≠ x₃ := fun h => h4c h12 h23 (h ▸ hu1w1.symm) h1u1.symm hx13 hu1_2.symm
  have hw1_7 : w₁ ≠ x₇ := fun h => h4c h70 h01 h1u1 (h ▸ hu1w1) hx17.symm hu1_0.symm
  have hnw1_7 : ¬G.Adj w₁ x₇ := fun h =>
    h5c h70 h01 h1u1 hu1w1 h
      (by simp [h70.ne, hx17.symm, hu1_7.symm, hw1_7.symm, h01.ne, hu1_0.symm, hw1_0.symm, hu1_1.symm, hw1_1.symm, hw1_u1.symm])
  let G₀ := claim3Graph G x₂ x₄ x₁ x₅
  obtain ⟨hle0, hN2_G0, hN4_G0, hd2_G0, hd4_G0, hnf1_G0, hd1_G0, hnf5_G0, hd5_G0, hother_G0⟩ :=
    claim3Graph_spec hLW hind hx24 hx15 hd2 hd4 hN2 hN4
  have hG0_w1u1 : G₀.Adj w₁ u₁ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).1, SimpleGraph.mem_neighborFinset]; exact hu1w1.symm
  have hG0_w1u5 : G₀.Adj w₁ u₅ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).1, SimpleGraph.mem_neighborFinset]; exact hu5w1.symm
  have hG0_u1x1 : G₀.Adj u₁ x₁ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 u₁ hu1_2 hu1_4 hu1_1 hu1_5).1, SimpleGraph.mem_neighborFinset]; exact h1u1.symm
  have hG0_70 : G₀.Adj x₇ x₀ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₇ hx27.symm hx47.symm hx17.symm hx57.symm).1, SimpleGraph.mem_neighborFinset]; exact h70
  have hG0_76 : G₀.Adj x₇ x₆ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₇ hx27.symm hx47.symm hx17.symm hx57.symm).1, SimpleGraph.mem_neighborFinset]; exact h67.symm
  have hG0_65 : G₀.Adj x₆ x₅ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₆ hx26.symm hx46.symm hx16.symm h56.ne.symm).1, SimpleGraph.mem_neighborFinset]; exact h56.symm
  let Q : Finset (Fin n) := {w₁, u₁, x₁, x₀, x₇, x₆, x₅, u₅}
  let D₀ : Finset (Fin n) := {w₁, u₁, x₇, x₆}
  let A : Finset (Fin n) := ((G₀.neighborFinset x₇).erase x₀).erase x₆
  let B : Finset (Fin n) := ((G₀.neighborFinset w₁).erase u₁).erase u₅
  let E : Finset (Sym2 (Fin n)) := (A ×ˢ B).image (fun p => s(p.1, p.2))
  have hQ8 : Q.card = 8 := by
    dsimp only [Q]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair hu5_5.symm]
    · simp [h56.ne.symm, hu5_6.symm]
    · simp [h67.ne.symm, hx57.symm, hu5_7.symm]
    · simp [h70.ne.symm, hx06, hx05, hu5_0.symm]
    · simp [h01.ne.symm, hx17, hx16, hx15, hu5_1.symm]
    · simp [hu1_1, hu1_0, hu1_7, hu1_6, hu1_5, hu15]
    · simp [hw1_u1, hw1_1, hw1_0, hw1_7, hw1_6, hw1_5, hw1_u5]
  have hA_iff : ∀ a, a ∈ A ↔ a ≠ x₆ ∧ a ≠ x₀ ∧ G.Adj x₇ a := by
    intro a; dsimp only [A, G₀]
    rw [Finset.mem_erase, Finset.mem_erase, (hother_G0 x₇ hx27.symm hx47.symm hx17.symm hx57.symm).1, SimpleGraph.mem_neighborFinset]
  have hB_iff : ∀ b, b ∈ B ↔ b ≠ u₅ ∧ b ≠ u₁ ∧ G.Adj w₁ b := by
    intro b; dsimp only [B, G₀]
    rw [Finset.mem_erase, Finset.mem_erase, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).1, SimpleGraph.mem_neighborFinset]
  have hAQ : ∀ a ∈ A, a ∉ Q := by
    intro a ha; rw [hA_iff] at ha
    simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hnw1_7 (h ▸ ha.2.2.symm),
      fun h => by subst h; rcases (hNu1 x₇).mp ha.2.2.symm with h | h; exact hx17 h.symm; exact hw1_7 h.symm,
      fun h => htri h70 h01 (h ▸ ha.2.2.symm), ha.2.1, ha.2.2.ne.symm, ha.1,
      fun h => htri h56 h67 (h ▸ ha.2.2),
      fun h => by subst h; rcases (hNu5 x₇).mp ha.2.2.symm with h | h; exact hx57 h.symm; exact hw1_7 h.symm⟩
  have hBQ : ∀ b ∈ B, b ∉ Q := by
    intro b hb; rw [hB_iff] at hb
    simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hb.2.2.ne.symm, hb.2.1,
      fun h => htri h1u1 hu1w1 (h ▸ hb.2.2),
      fun h => by subst h; rcases (hN0 w₁).mp hb.2.2.symm with h | h; exact hw1_1 h; exact hw1_7 h,
      fun h => hnw1_7 (h ▸ hb.2.2),
      fun h => by subst h; rcases (hN6 w₁).mp hb.2.2.symm with h | h; exact hw1_5 h; exact hw1_7 h,
      fun h => htri h5u5 hu5w1 (h ▸ hb.2.2), hb.1⟩
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    have hzQ := hAQ z hzA
    rw [hA_iff] at hzA; rw [hB_iff] at hzB
    have hz1 : z ≠ x₁ := fun h => hzQ (by rw [h]; simp [Q])
    have hz7 : z ≠ x₇ := hzA.2.2.ne.symm
    have hzw : z ≠ w₁ := hzB.2.2.ne.symm
    exact h6c h70 h01 h1u1 hu1w1 hzB.2.2 hzA.2.2.symm
      (by simp [h70.ne, hx17.symm, hu1_7.symm, hw1_7.symm, hz7.symm, h01.ne, hu1_0.symm, hw1_0.symm, hzA.2.1.symm,
        hu1_1.symm, hw1_1.symm, hz1.symm, hw1_u1.symm, hzB.2.1.symm, hzw.symm])
  have hnadjAB : ∀ a ∈ A, ∀ b ∈ B, ¬G₀.Adj a b := by
    intro a ha b hb hab
    have haQ := hAQ a ha; have hbQ := hBQ b hb
    have ha2 : a ≠ x₂ := fun h => by rw [hA_iff] at ha; subst h; rcases (hN2 x₇).mp ha.2.2.symm with h | h; exact hx37 h.symm; exact hx17 h.symm
    have ha4 : a ≠ x₄ := fun h => by rw [hA_iff] at ha; subst h; rcases (hN4 x₇).mp ha.2.2.symm with h | h; exact hx37 h.symm; exact hx57 h.symm
    have ha1 : a ≠ x₁ := fun h => haQ (by rw [h]; simp [Q])
    have ha5 : a ≠ x₅ := fun h => haQ (by rw [h]; simp [Q])
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 a ha2 ha4 ha1 ha5).1, SimpleGraph.mem_neighborFinset] at hab
    rw [hA_iff] at ha; rw [hB_iff] at hb
    have ha7 : a ≠ x₇ := ha.2.2.ne.symm
    have haw : a ≠ w₁ := fun h => haQ (by rw [h]; simp [Q])
    have hau1 : a ≠ u₁ := fun h => haQ (by rw [h]; simp [Q])
    have hb0 : b ≠ x₀ := fun h => hbQ (by rw [h]; simp [Q])
    have hb1 : b ≠ x₁ := fun h => hbQ (by rw [h]; simp [Q])
    have hb7 : b ≠ x₇ := fun h => hbQ (by rw [h]; simp [Q])
    have hbw : b ≠ w₁ := hb.2.2.ne.symm
    exact h7c h70 h01 h1u1 hu1w1 hb.2.2 hab.symm ha.2.2.symm
      (by simp [h70.ne, hx17.symm, hu1_7.symm, hw1_7.symm, hb7.symm, ha7.symm, h01.ne, hu1_0.symm, hw1_0.symm, hb0.symm, ha.2.1.symm,
        hu1_1.symm, hw1_1.symm, hb1.symm, ha1.symm, hw1_u1.symm, hb.2.1.symm, hau1.symm, hbw.symm, haw.symm, hab.ne.symm])
  have hx2Q : x₂ ∉ Q := by simp [Q, hw1_2.symm, hu1_2.symm, h12.ne.symm, hx02.symm, hx27, hx26, hx25, hu5_2.symm]
  have hx4Q : x₄ ∉ Q := by simp [Q, hw1_4.symm, hu1_4.symm, hx14.symm, hx04.symm, hx47, hx46, h45.ne, hu5_4.symm]
  have hx2A : x₂ ∉ A := by rw [hA_iff]; rintro ⟨_, _, h⟩; rcases (hN2 x₇).mp h.symm with h | h; exact hx37 h.symm; exact hx17 h.symm
  have hx2B : x₂ ∉ B := by rw [hB_iff]; rintro ⟨_, _, h⟩; rcases (hN2 w₁).mp h.symm with h | h; exact hw1_3 h; exact hw1_1 h
  have hx4A : x₄ ∉ A := by rw [hA_iff]; rintro ⟨_, _, h⟩; rcases (hN4 x₇).mp h.symm with h | h; exact hx37 h.symm; exact hx57 h.symm
  have hx4B : x₄ ∉ B := by rw [hB_iff]; rintro ⟨_, _, h⟩; rcases (hN4 w₁).mp h.symm with h | h; exact hw1_3 h; exact hw1_5 h
  have hA_card : 1 ≤ A.card := by
    have : A.card = G.degree x₇ - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx06.symm, (SimpleGraph.mem_neighborFinset G₀ x₇ x₆).mpr hG0_76⟩),
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ x₇ x₀).mpr hG0_70),
        SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 x₇ hx27.symm hx47.symm hx17.symm hx57.symm).2]
      omega
    omega
  have hB_card : 1 ≤ B.card := by
    have : B.card = G.degree w₁ - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu15.symm, (SimpleGraph.mem_neighborFinset G₀ w₁ u₅).mpr hG0_w1u5⟩),
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ w₁ u₁).mpr hG0_w1u1),
        SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).2]
      omega
    omega
  have hN_Q_G0 : ∀ v, v ∉ Q → ∀ q ∈ Q, G₀.Adj v q →
      (v ∈ B ∧ q = w₁) ∨ (v ∈ A ∧ q = x₇) := by
    intro v hvQ q hq hvq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq <;> rw [hq] at hvq ⊢
    · exact Or.inl ⟨Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
        Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
        (SimpleGraph.mem_neighborFinset G₀ w₁ v).mpr hvq.symm⟩⟩, rfl⟩
    · exfalso
      have hvu : G.Adj u₁ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ u₁ v).mpr hvq.symm
        rw [(hother_G0 u₁ hu1_2 hu1_4 hu1_1 hu1_5).1, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hNu1 v).mp hvu with rfl | rfl <;> exact hvQ (by simp [Q])
    · exfalso
      have hv1 : v ≠ x₂ ∧ G.Adj x₁ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₁ v).mpr hvq.symm
        rw [hnf1_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN1 v).mp hv1.2 with rfl | rfl | rfl
      · exact hvQ (by simp [Q])
      · exact hv1.1 rfl
      · exact hvQ (by simp [Q])
    · exfalso
      have hv0 : G.Adj x₀ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₀ v).mpr hvq.symm
        rw [(hother_G0 x₀ hx02 hx04 h01.ne hx05).1, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN0 v).mp hv0 with rfl | rfl <;> exact hvQ (by simp [Q])
    · exact Or.inr ⟨Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
        Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
        (SimpleGraph.mem_neighborFinset G₀ x₇ v).mpr hvq.symm⟩⟩, rfl⟩
    · exfalso
      have hv6 : G.Adj x₆ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₆ v).mpr hvq.symm
        rw [(hother_G0 x₆ hx26.symm hx46.symm hx16.symm h56.ne.symm).1, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN6 v).mp hv6 with rfl | rfl <;> exact hvQ (by simp [Q])
    · exfalso
      have hv5 : v ≠ x₄ ∧ G.Adj x₅ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₅ v).mpr hvq.symm
        rw [hnf5_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN5 v).mp hv5.2 with rfl | rfl | rfl
      · exact hv5.1 rfl
      · exact hvQ (by simp [Q])
      · exact hvQ (by simp [Q])
    · exfalso
      have hvu : G.Adj u₅ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ u₅ v).mpr hvq.symm
        rw [(hother_G0 u₅ hu5_2 hu5_4 hu5_1 hu5_5).1, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hNu5 v).mp hvu with rfl | rfl <;> exact hvQ (by simp [Q])
  let G' := induceAddEdges G₀ Q E
  have hdeg_A : ∀ (a : Fin n) (haQ : a ∉ Q), a ∈ A → G'.degree ⟨a, haQ⟩ = G.degree a - 1 + B.card := by
    intro a haQ haA
    rw [induceAddEdges_deg_bipartite_left G₀ Q A B a haQ haA hdisjAB hBQ hnadjAB]
    have ha7 : G₀.Adj a x₇ := ((SimpleGraph.mem_neighborFinset G₀ x₇ a).mp (Finset.mem_erase.mp (Finset.mem_erase.mp haA).2).2).symm
    have haB : a ∉ B := Finset.disjoint_left.mp hdisjAB haA
    have hsd : G₀.neighborFinset a \ Q = (G₀.neighborFinset a).erase x₇ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
      · rintro ⟨hz7, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q_G0 a haQ z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩
        · exact haB h
        · exact hz7 rfl
    have hdeg_eq : G₀.degree a = G.degree a :=
      (hother_G0 a (fun h => hx2A (h ▸ haA)) (fun h => hx4A (h ▸ haA))
        (fun h => haQ (by rw [h]; simp [Q])) (fun h => haQ (by rw [h]; simp [Q]))).2
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ a x₇).mpr ha7),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg_eq]
  have hdeg_B : ∀ (b : Fin n) (hbQ : b ∉ Q), b ∈ B → G'.degree ⟨b, hbQ⟩ = G.degree b - 1 + A.card := by
    intro b hbQ hbB
    rw [induceAddEdges_deg_bipartite_right G₀ Q A B b hbQ hbB hdisjAB hAQ hnadjAB]
    have hbw : G₀.Adj b w₁ := ((SimpleGraph.mem_neighborFinset G₀ w₁ b).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hbB).2).2).symm
    have hbA : b ∉ A := Finset.disjoint_right.mp hdisjAB hbB
    have hsd : G₀.neighborFinset b \ Q = (G₀.neighborFinset b).erase w₁ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
      · rintro ⟨hzw, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q_G0 b hbQ z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩
        · exact hzw rfl
        · exact hbA h
    have hdeg_eq : G₀.degree b = G.degree b :=
      (hother_G0 b (fun h => hx2B (h ▸ hbB)) (fun h => hx4B (h ▸ hbB))
        (fun h => hbQ (by rw [h]; simp [Q])) (fun h => hbQ (by rw [h]; simp [Q]))).2
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ b w₁).mpr hbw),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg_eq]
  have hdeg_other : ∀ (v : Fin n) (hvQ : v ∉ Q), v ∉ A → v ∉ B → G'.degree ⟨v, hvQ⟩ = G₀.degree v := by
    intro v hvQ hvA hvB
    rw [induceAddEdges_deg_bipartite_other G₀ Q A B v hvQ hvA hvB]
    have hsd : G₀.neighborFinset v \ Q = G₀.neighborFinset v := by
      ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
      intro hz hzQ
      rcases hN_Q_G0 v hvQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩
      · exact hvB h
      · exact hvA h
    rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
  have hdeg_ge_G : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x₂ → v.1 ≠ x₄ → G.degree v.1 ≤ G'.degree v := by
    intro v hv2 hv4
    have := hLW.1 v.1
    by_cases hvA : v.1 ∈ A
    · rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_A v.1 v.2 hvA]; dsimp only; omega
    by_cases hvB : v.1 ∈ B
    · rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_B v.1 v.2 hvB]; dsimp only; omega
    rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_other v.1 v.2 hvA hvB,
      (hother_G0 v.1 hv2 hv4 (fun h => v.2 (by rw [h]; simp [Q])) (fun h => v.2 (by rw [h]; simp [Q]))).2]
  have hLW' : IsLamWei G' := by
    refine ⟨?_, ?_⟩
    · intro v
      by_cases h2 : v.1 = x₂
      · rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_other v.1 v.2 (h2 ▸ hx2A) (h2 ▸ hx2B), h2, hd2_G0]
      by_cases h4 : v.1 = x₄
      · rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_other v.1 v.2 (h4 ▸ hx4A) (h4 ▸ hx4B), h4, hd4_G0]
      have := hLW.1 v.1; have := hdeg_ge_G v h2 h4; omega
    · intro v hv u w hvu hvw hdu hdw
      -- Case 1: v is x₂ or x₄
      by_cases h2 : v.1 = x₂
      · have huniq : ∀ z : {x : Fin n // x ∉ Q}, G'.Adj v z → G'.degree z = 2 → z = ⟨x₄, hx4Q⟩ := by
          intro z hvz hdz
          rcases hvz with hG0 | ⟨_, hE⟩
          · rw [h2] at hG0
            rcases (hN2_G0 z.1).mp hG0 with hz | hz
            · have := hdeg_ge_G z (hz ▸ h23.ne.symm) (hz ▸ h34.ne); rw [hz] at this; omega
            · exact Subtype.ext hz
          · rw [Finset.mem_image] at hE; obtain ⟨p, hp, heq⟩ := hE
            rw [Finset.mem_product] at hp; rw [Sym2.eq_iff, h2] at heq
            rcases heq with ⟨h, _⟩ | ⟨_, h⟩
            · exact (hx2A (h ▸ hp.1)).elim
            · exact (hx2B (h ▸ hp.2)).elim
        exact (huniq u hvu hdu).trans (huniq w hvw hdw).symm
      by_cases h4 : v.1 = x₄
      · have huniq : ∀ z : {x : Fin n // x ∉ Q}, G'.Adj v z → G'.degree z = 2 → z = ⟨x₂, hx2Q⟩ := by
          intro z hvz hdz
          rcases hvz with hG0 | ⟨_, hE⟩
          · rw [h4] at hG0
            rcases (hN4_G0 z.1).mp hG0 with hz | hz
            · have := hdeg_ge_G z (hz ▸ h23.ne.symm) (hz ▸ h34.ne); rw [hz] at this; omega
            · exact Subtype.ext hz
          · rw [Finset.mem_image] at hE; obtain ⟨p, hp, heq⟩ := hE
            rw [Finset.mem_product] at hp; rw [Sym2.eq_iff, h4] at heq
            rcases heq with ⟨h, _⟩ | ⟨_, h⟩
            · exact (hx4A (h ▸ hp.1)).elim
            · exact (hx4B (h ▸ hp.2)).elim
        exact (huniq u hvu hdu).trans (huniq w hvw hdw).symm
      -- Case 2: v ∈ A
      by_cases hvA : v.1 ∈ A
      · have hdvG : G.degree v.1 = 2 := by
          have := hLW.1 v.1; rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_A v.1 v.2 hvA] at hv; omega
        have hB1 : B.card = 1 := by
          have := hLW.1 v.1; rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_A v.1 v.2 hvA] at hv; omega
        obtain ⟨b₀, hb0⟩ := Finset.card_eq_one.mp hB1
        have huniq : ∀ z : {x : Fin n // x ∉ Q}, G'.Adj v z → G'.degree z = 2 → z.1 = b₀ := by
          intro z hvz hdz
          rcases hvz with hG0 | ⟨_, hE⟩
          · exfalso
            have hnf := (hother_G0 v.1 h2 h4 (fun h => v.2 (by rw [h]; simp [Q])) (fun h => v.2 (by rw [h]; simp [Q]))).1
            have hG : G.Adj v.1 z.1 := (SimpleGraph.mem_neighborFinset G v.1 z.1).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ v.1 z.1).mpr hG0)
            have hz2 : z.1 ≠ x₂ := fun hz => by rw [hz] at hG0; rcases (hN2_G0 v.1).mp hG0.symm with h | h; rw [h] at hdvG; omega; exact h4 h
            have hz4 : z.1 ≠ x₄ := fun hz => by rw [hz] at hG0; rcases (hN4_G0 v.1).mp hG0.symm with h | h; rw [h] at hdvG; omega; exact h2 h
            have := hdeg_ge_G z hz2 hz4; have := hind v.1 z.1 hG hdvG; have := hLW.1 z.1; omega
          · rw [Finset.mem_image] at hE; obtain ⟨p, hp, heq⟩ := hE
            rw [Finset.mem_product] at hp; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, hz⟩ | ⟨_, hvB⟩
            · rw [← hz]; exact Finset.mem_singleton.mp (hb0 ▸ hp.2)
            · exact (Finset.disjoint_left.mp hdisjAB hvA (hvB ▸ hp.2)).elim
        exact Subtype.ext ((huniq u hvu hdu).trans (huniq w hvw hdw).symm)
      -- Case 3: v ∈ B
      by_cases hvB : v.1 ∈ B
      · have hdvG : G.degree v.1 = 2 := by
          have := hLW.1 v.1; rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_B v.1 v.2 hvB] at hv; omega
        have hA1 : A.card = 1 := by
          have := hLW.1 v.1; rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_B v.1 v.2 hvB] at hv; omega
        obtain ⟨a₀, ha0⟩ := Finset.card_eq_one.mp hA1
        have huniq : ∀ z : {x : Fin n // x ∉ Q}, G'.Adj v z → G'.degree z = 2 → z.1 = a₀ := by
          intro z hvz hdz
          rcases hvz with hG0 | ⟨_, hE⟩
          · exfalso
            have hnf := (hother_G0 v.1 h2 h4 (fun h => v.2 (by rw [h]; simp [Q])) (fun h => v.2 (by rw [h]; simp [Q]))).1
            have hG : G.Adj v.1 z.1 := (SimpleGraph.mem_neighborFinset G v.1 z.1).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ v.1 z.1).mpr hG0)
            have hz2 : z.1 ≠ x₂ := fun hz => by rw [hz] at hG0; rcases (hN2_G0 v.1).mp hG0.symm with h | h; rw [h] at hdvG; omega; exact h4 h
            have hz4 : z.1 ≠ x₄ := fun hz => by rw [hz] at hG0; rcases (hN4_G0 v.1).mp hG0.symm with h | h; rw [h] at hdvG; omega; exact h2 h
            have := hdeg_ge_G z hz2 hz4; have := hind v.1 z.1 hG hdvG; have := hLW.1 z.1; omega
          · rw [Finset.mem_image] at hE; obtain ⟨p, hp, heq⟩ := hE
            rw [Finset.mem_product] at hp; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hvA', _⟩ | ⟨hz, _⟩
            · exact (Finset.disjoint_left.mp hdisjAB (hvA' ▸ hp.1) hvB).elim
            · rw [← hz]; exact Finset.mem_singleton.mp (ha0 ▸ hp.1)
        exact Subtype.ext ((huniq u hvu hdu).trans (huniq w hvw hdw).symm)
      -- Case 4: v ∉ A ∪ B ∪ {x₂, x₄} -> impossible to have ANY degree-2 neighbor u
      · exfalso
        have hdvG : G.degree v.1 = 2 := by
          rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_other v.1 v.2 hvA hvB,
            (hother_G0 v.1 h2 h4 (fun h => v.2 (by rw [h]; simp [Q])) (fun h => v.2 (by rw [h]; simp [Q]))).2] at hv
          exact hv
        rcases hvu with hG0 | ⟨_, hE⟩
        · have hnf := (hother_G0 v.1 h2 h4 (fun h => v.2 (by rw [h]; simp [Q])) (fun h => v.2 (by rw [h]; simp [Q]))).1
          have hG : G.Adj v.1 u.1 := (SimpleGraph.mem_neighborFinset G v.1 u.1).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ v.1 u.1).mpr hG0)
          have hu2 : u.1 ≠ x₂ := fun hu => by rw [hu] at hG0; rcases (hN2_G0 v.1).mp hG0.symm with h | h; rw [h] at hdvG; omega; exact h4 h
          have hu4 : u.1 ≠ x₄ := fun hu => by rw [hu] at hG0; rcases (hN4_G0 v.1).mp hG0.symm with h | h; rw [h] at hdvG; omega; exact h2 h
          have := hdeg_ge_G u hu2 hu4; have := hind v.1 u.1 hG hdvG; have := hLW.1 u.1; omega
        · rw [Finset.mem_image] at hE; obtain ⟨p, hp, heq⟩ := hE
          rw [Finset.mem_product] at hp; rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨_, h⟩
          · exact hvA (h ▸ hp.1)
          · exact hvB (h ▸ hp.2)
  have hD0_card : D₀.card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)
  have hleG0 : 2 * totalDominationNumber G₀ ≤ n :=
    close_by_domBlock ih (G := G₀) (Q := Q) (D₀ := D₀) (k := 4) E ⟨w₁, by simp [Q]⟩ (by omega) hD0_card
      (fun q hq => by
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨u₁, by simp [D₀], hG0_w1u1.symm⟩
        · exact ⟨w₁, by simp [D₀], hG0_w1u1⟩
        · exact ⟨u₁, by simp [D₀], hG0_u1x1⟩
        · exact ⟨x₇, by simp [D₀], hG0_70⟩
        · exact ⟨x₆, by simp [D₀], hG0_76.symm⟩
        · exact ⟨x₇, by simp [D₀], hG0_76⟩
        · exact ⟨x₆, by simp [D₀], hG0_65⟩
        · exact ⟨w₁, by simp [D₀], hG0_w1u5⟩)
      (fun a b _ hE => by
        rw [Finset.mem_image] at hE; obtain ⟨p, hp, heq⟩ := hE
        rw [Finset.mem_product] at hp; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hb⟩ | ⟨hb, _⟩
        · refine ⟨w₁, by simp [D₀], ?_⟩
          rw [← hb]; exact (SimpleGraph.mem_neighborFinset G₀ w₁ p.2).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp.2).2).2
        · refine ⟨x₇, by simp [D₀], ?_⟩
          rw [← hb]; exact (SimpleGraph.mem_neighborFinset G₀ x₇ p.1).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp.1).2).2)
      hLW'
  exact le_trans (Nat.mul_le_mul_left 2 hle0) hleG0

private lemma nat_le_sub1_add_sub1 {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    a ≤ a - 1 + (b - 1) := by omega

private lemma nat_three_le_sub1_add_sub1 {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    3 ≤ a - 1 + (b - 1) := by omega

set_option maxHeartbeats 800000 in
/-- Girth 8, alternating Case B2(b): `t = 8`, `w₁ ≠ w₅`, and `∃ y ∈ N(w₁) ∩ N(w₅) ∩ S₂`.
Forms `G₀ = claim3Graph G u₁ y x₁ w₅`, then applies a single 4-path reduction `x₀-x₁-x₂-x₃`
(when `w₅` stays safe) or a double 4-path reduction `x₀-x₁-x₂-x₃` and `z₅'-z₅-w₅-u₅`. -/
private lemma girth7_alt_t8_y2 {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hind : IsIndepS2 G)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 8 ≤ t')
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ u₁ u₅ w₁ w₅ y : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄)
    (h45 : G.Adj x₄ x₅) (h56 : G.Adj x₅ x₆) (h67 : G.Adj x₆ x₇) (h70 : G.Adj x₇ x₀)
    (hnd8 : ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] : List (Fin n)).Nodup)
    (hd0 : G.degree x₀ = 2) (hd2 : G.degree x₂ = 2) (hd4 : G.degree x₄ = 2) (hd6 : G.degree x₆ = 2)
    (hu1_0 : u₁ ≠ x₀) (hu1_2 : u₁ ≠ x₂) (h1u1 : G.Adj x₁ u₁)
    (hu5_4 : u₅ ≠ x₄) (hu5_6 : u₅ ≠ x₆) (h5u5 : G.Adj x₅ u₅)
    (hN1 : ∀ z, G.Adj x₁ z ↔ z = x₀ ∨ z = x₂ ∨ z = u₁)
    (hN5 : ∀ z, G.Adj x₅ z ↔ z = x₄ ∨ z = x₆ ∨ z = u₅)
    (hdu1 : G.degree u₁ = 2) (hdu5 : G.degree u₅ = 2)
    (hw1_1 : w₁ ≠ x₁) (hw5_5 : w₅ ≠ x₅)
    (hu1w1 : G.Adj u₁ w₁) (hu5w5 : G.Adj u₅ w₅)
    (hNu1 : ∀ z, G.Adj u₁ z ↔ z = x₁ ∨ z = w₁)
    (hNu5 : ∀ z, G.Adj u₅ z ↔ z = x₅ ∨ z = w₅)
    (hw15 : w₁ ≠ w₅) (hw1y : G.Adj w₁ y) (hw5y : G.Adj w₅ y) (hdy : G.degree y = 2) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b d : Fin n}, G.Adj a b → G.Adj b d → G.Adj d a → False :=
    fun hab hbd hda => no_triangle_of_girth_ge4 (by omega) hshort hab hbd hda
  have h4c : ∀ {a b d e : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b ≠ e → False :=
    fun hab hbd hde hea had hbe => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbd hde hea had hbe
  have h5c : ∀ {a b d e f : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f a →
      ([a, b, d, e, f] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfa hnd => no_fiveCycle_nodup (by omega) hshort hab hbd hde hef hfa hnd
  have h6c : ∀ {a b d e f g : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f g → G.Adj g a →
      ([a, b, d, e, f, g] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfg hga hnd => no_sixCycle_nodup (by omega) hshort hab hbd hde hef hfg hga hnd
  have h7c : ∀ {a b d e f g h : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f g → G.Adj g h → G.Adj h a →
      ([a, b, d, e, f, g, h] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfg hgh hha hnd => no_sevenCycle_nodup (by omega) hshort hab hbd hde hef hfg hgh hha hnd
  have hne : ∀ i j : Fin 8, i ≠ j →
      ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] : List (Fin n))[i.1] ≠
      ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] : List (Fin n))[j.1] := fun i j hij h =>
    hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd8).mp h))
  have hx02 : x₀ ≠ x₂ := hne 0 2 (by decide)
  have hx03 : x₀ ≠ x₃ := hne 0 3 (by decide)
  have hx04 : x₀ ≠ x₄ := hne 0 4 (by decide)
  have hx05 : x₀ ≠ x₅ := hne 0 5 (by decide)
  have hx06 : x₀ ≠ x₆ := hne 0 6 (by decide)
  have hx13 : x₁ ≠ x₃ := hne 1 3 (by decide)
  have hx14 : x₁ ≠ x₄ := hne 1 4 (by decide)
  have hx15 : x₁ ≠ x₅ := hne 1 5 (by decide)
  have hx16 : x₁ ≠ x₆ := hne 1 6 (by decide)
  have hx17 : x₁ ≠ x₇ := hne 1 7 (by decide)
  have hx24 : x₂ ≠ x₄ := hne 2 4 (by decide)
  have hx25 : x₂ ≠ x₅ := hne 2 5 (by decide)
  have hx26 : x₂ ≠ x₆ := hne 2 6 (by decide)
  have hx27 : x₂ ≠ x₇ := hne 2 7 (by decide)
  have hx35 : x₃ ≠ x₅ := hne 3 5 (by decide)
  have hx36 : x₃ ≠ x₆ := hne 3 6 (by decide)
  have hx37 : x₃ ≠ x₇ := hne 3 7 (by decide)
  have hx46 : x₄ ≠ x₆ := hne 4 6 (by decide)
  have hx47 : x₄ ≠ x₇ := hne 4 7 (by decide)
  have hx57 : x₅ ≠ x₇ := hne 5 7 (by decide)
  have hd1 : G.degree x₁ = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hs : G.neighborFinset x₁ = {x₀, x₂, u₁} := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]; exact hN1 z
    rw [hs, Finset.card_insert_of_notMem, Finset.card_pair hu1_2.symm]; simp [hx02, hu1_0.symm]
  have hd5 : G.degree x₅ = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hs : G.neighborFinset x₅ = {x₄, x₆, u₅} := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]; exact hN5 z
    rw [hs, Finset.card_insert_of_notMem, Finset.card_pair hu5_6.symm]; simp [hx46, hu5_4.symm]
  have hd3 : 3 ≤ G.degree x₃ := by have := hLW.1 x₃; have := hind x₂ x₃ h23 hd2; omega
  have hd7 : 3 ≤ G.degree x₇ := by have := hLW.1 x₇; have := hind x₆ x₇ h67 hd6; omega
  have hdw1 : 3 ≤ G.degree w₁ := by have := hLW.1 w₁; have := hind u₁ w₁ hu1w1 hdu1; omega
  have hdw5 : 3 ≤ G.degree w₅ := by have := hLW.1 w₅; have := hind u₅ w₅ hu5w5 hdu5; omega
  have hN0 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x₇ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
    have : t = x₇ := by rcases (hiff x₇).mp h70.symm with h | h; exact (hx17 h.symm).elim; exact h.symm
    subst this; exact hiff
  have hN2 : ∀ z, G.Adj x₂ z ↔ z = x₃ ∨ z = x₁ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd2 h23
    have : t = x₁ := by rcases (hiff x₁).mp h12.symm with h | h; exact (hx13 h).elim; exact h.symm
    subst this; exact hiff
  have hN4 : ∀ z, G.Adj x₄ z ↔ z = x₃ ∨ z = x₅ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd4 h34.symm
    have : t = x₅ := by rcases (hiff x₅).mp h45 with h | h; exact (hx35 h.symm).elim; exact h.symm
    subst this; exact hiff
  have hN6 : ∀ z, G.Adj x₆ z ↔ z = x₅ ∨ z = x₇ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd6 h56.symm
    have : t = x₇ := by rcases (hiff x₇).mp h67 with h | h; exact (hx57 h.symm).elim; exact h.symm
    subst this; exact hiff
  have hNy : ∀ z, G.Adj y z ↔ z = w₁ ∨ z = w₅ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdy hw1y.symm
    have : t = w₅ := by rcases (hiff w₅).mp hw5y.symm with h | h; exact (hw15 h.symm).elim; exact h.symm
    subst this; exact hiff
  have hu1_1 : u₁ ≠ x₁ := h1u1.ne.symm
  have hu1_3 : u₁ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hu1_5 : u₁ ≠ x₅ := ne_of_deg_ne G (by omega)
  have hu1_7 : u₁ ≠ x₇ := ne_of_deg_ne G (by omega)
  have hu1_4 : u₁ ≠ x₄ := fun h => by subst h; rcases (hN4 x₁).mp h1u1.symm with h | h; exact hx13 h; exact hx15 h
  have hu1_6 : u₁ ≠ x₆ := fun h => by subst h; rcases (hN6 x₁).mp h1u1.symm with h | h; exact hx15 h; exact hx17 h
  have hu5_5 : u₅ ≠ x₅ := h5u5.ne.symm
  have hu5_1 : u₅ ≠ x₁ := ne_of_deg_ne G (by omega)
  have hu5_3 : u₅ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hu5_7 : u₅ ≠ x₇ := ne_of_deg_ne G (by omega)
  have hu5_0 : u₅ ≠ x₀ := fun h => by subst h; rcases (hN0 x₅).mp h5u5.symm with h | h; exact hx15.symm h; exact hx57 h
  have hu5_2 : u₅ ≠ x₂ := fun h => by subst h; rcases (hN2 x₅).mp h5u5.symm with h | h; exact hx35.symm h; exact hx15.symm h
  have hw1_0 : w₁ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw1_2 : w₁ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hw1_4 : w₁ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hw1_6 : w₁ ≠ x₆ := ne_of_deg_ne G (by omega)
  have hw1_u1 : w₁ ≠ u₁ := hu1w1.ne.symm
  have hw1_u5 : w₁ ≠ u₅ := ne_of_deg_ne G (by omega)
  have hw1_3 : w₁ ≠ x₃ := fun h => h4c h12 h23 (h ▸ hu1w1.symm) h1u1.symm hx13 hu1_2.symm
  have hw1_7 : w₁ ≠ x₇ := fun h => h4c h70 h01 h1u1 (h ▸ hu1w1) hx17.symm hu1_0.symm
  have hw1_5 : w₁ ≠ x₅ := fun h =>
    h6c h12 h23 h34 h45 (h ▸ hu1w1.symm) h1u1.symm
      (by simp [h12.ne, hx13, hx14, hx15, hu1_1.symm, h23.ne, hx24, hx25, hu1_2.symm,
        h34.ne, hx35, hu1_3.symm, h45.ne, hu1_4.symm, hu1_5.symm])
  have hw5_0 : w₅ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw5_2 : w₅ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hw5_4 : w₅ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hw5_6 : w₅ ≠ x₆ := ne_of_deg_ne G (by omega)
  have hw5_u5 : w₅ ≠ u₅ := hu5w5.ne.symm
  have hw5_u1 : w₅ ≠ u₁ := ne_of_deg_ne G (by omega)
  have hw5_3 : w₅ ≠ x₃ := fun h => h4c h34 h45 h5u5 (h ▸ hu5w5) hx35 hu5_4.symm
  have hw5_7 : w₅ ≠ x₇ := fun h => h4c h56 h67 (h ▸ hu5w5.symm) h5u5.symm hx57 hu5_6.symm
  have hw5_1 : w₅ ≠ x₁ := fun h =>
    h6c h12 h23 h34 h45 h5u5 (h ▸ hu5w5)
      (by simp [h12.ne, hx13, hx14, hx15, hu5_1.symm, h23.ne, hx24, hx25, hu5_2.symm,
        h34.ne, hx35, hu5_3.symm, h45.ne, hu5_4.symm, hu5_5.symm])
  have hy_1 : y ≠ x₁ := ne_of_deg_ne G (by omega)
  have hy_3 : y ≠ x₃ := ne_of_deg_ne G (by omega)
  have hy_5 : y ≠ x₅ := ne_of_deg_ne G (by omega)
  have hy_7 : y ≠ x₇ := ne_of_deg_ne G (by omega)
  have hy_w1 : y ≠ w₁ := hw1y.ne.symm
  have hy_w5 : y ≠ w₅ := hw5y.ne.symm
  have hy_u1 : y ≠ u₁ := fun h => by subst h; rcases (hNu1 w₅).mp hw5y.symm with h | h; exact hw5_1 h; exact hw15 h.symm
  have hy_u5 : y ≠ u₅ := fun h => by subst h; rcases (hNu5 w₁).mp hw1y.symm with h | h; exact hw1_5 h; exact hw15 h
  have hy_0 : y ≠ x₀ := fun h => by subst h; rcases (hN0 w₁).mp hw1y.symm with h | h; exact hw1_1 h; exact hw1_7 h
  have hy_2 : y ≠ x₂ := fun h => by subst h; rcases (hN2 w₁).mp hw1y.symm with h | h; exact hw1_3 h; exact hw1_1 h
  have hy_4 : y ≠ x₄ := fun h => by subst h; rcases (hN4 w₅).mp hw5y.symm with h | h; exact hw5_3 h; exact hw5_5 h
  have hy_6 : y ≠ x₆ := fun h => by subst h; rcases (hN6 w₅).mp hw5y.symm with h | h; exact hw5_5 h; exact hw5_7 h
  have hnw5_3 : ¬G.Adj w₅ x₃ := fun h =>
    h5c h34 h45 h5u5 hu5w5 h
      (by simp [h34.ne, hx35, hu5_3.symm, hw5_3.symm, h45.ne, hu5_4.symm, hw5_4.symm, hu5_5.symm, hw5_5.symm, hw5_u5.symm])
  have hnw5_7 : ¬G.Adj w₅ x₇ := fun h =>
    h5c h56 h67 h.symm hu5w5.symm h5u5.symm
      (by simp [h56.ne, hx57, hw5_5.symm, hu5_5.symm, h67.ne, hw5_6.symm, hu5_6.symm, hw5_7.symm, hu5_7.symm, hw5_u5])
  have hnw5_1 : ¬G.Adj w₅ x₁ := fun h =>
    h7c h12 h23 h34 h45 h5u5 hu5w5 h
      (by simp [h12.ne, hx13, hx14, hx15, hu5_1.symm, hw5_1.symm, h23.ne, hx24, hx25, hu5_2.symm, hw5_2.symm,
        h34.ne, hx35, hu5_3.symm, hw5_3.symm, h45.ne, hu5_4.symm, hw5_4.symm, hu5_5.symm, hw5_5.symm, hw5_u5.symm])
  have hnx37 : ¬G.Adj x₃ x₇ := fun h =>
    h5c h70 h01 h12 h23 h
      (by simp [h70.ne, hx17.symm, hx27.symm, hx37.symm, h01.ne, hx02, hx03, h12.ne, hx13, h23.ne])
  let G₀ := claim3Graph G u₁ y x₁ w₅
  have hNu1' : ∀ z, G.Adj u₁ z ↔ z = w₁ ∨ z = x₁ := fun z => (hNu1 z).trans or_comm
  obtain ⟨hle0, hNu1_G0, hNy_G0, hdu1_G0, hdy_G0, hnf1_G0, hd1_G0, hnfw5_G0, hdw5_G0, hother_G0⟩ :=
    claim3Graph_spec hLW hind hy_u1.symm hw5_1.symm hdu1 hdy hNu1' hNy
  have hG0_01 : G₀.Adj x₀ x₁ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₀ hu1_0.symm hy_0.symm h01.ne hw5_0.symm).1, SimpleGraph.mem_neighborFinset]; exact h01
  have hG0_12 : G₀.Adj x₁ x₂ := by
    rw [← SimpleGraph.mem_neighborFinset, hnf1_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]; exact ⟨hu1_2.symm, h12⟩
  have hG0_23 : G₀.Adj x₂ x₃ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₂ hu1_2.symm hy_2.symm h12.ne.symm hw5_2.symm).1, SimpleGraph.mem_neighborFinset]; exact h23
  have hG0_07 : G₀.Adj x₀ x₇ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₀ hu1_0.symm hy_0.symm h01.ne hw5_0.symm).1, SimpleGraph.mem_neighborFinset]; exact h70.symm
  have hG0_u1y : G₀.Adj u₁ y := (hNu1_G0 y).mpr (Or.inr rfl)
  have hG0_u1w1 : G₀.Adj u₁ w₁ := (hNu1_G0 w₁).mpr (Or.inl rfl)
  have hG0_yw1 : G₀.Adj y w₁ := (hNy_G0 w₁).mpr (Or.inl rfl)
  -- Common S₁ = N_{G₀}(x₃) \ {x₂}
  let S₁ : Finset (Fin n) := (G₀.neighborFinset x₃).erase x₂
  have hS1_iff : ∀ s, s ∈ S₁ ↔ s ≠ x₂ ∧ G.Adj x₃ s := by
    intro s; dsimp only [S₁, G₀]
    rw [Finset.mem_erase, (hother_G0 x₃ hu1_3.symm hy_3.symm hx13.symm hw5_3.symm).1, SimpleGraph.mem_neighborFinset]
  have hS1_card : S₁.card = G.degree x₃ - 1 := by
    dsimp only [S₁]
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ x₃ x₂).mpr hG0_23.symm),
      SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 x₃ hu1_3.symm hy_3.symm hx13.symm hw5_3.symm).2]
  have hS1_props : ∀ s ∈ S₁, s ≠ x₀ ∧ s ≠ x₁ ∧ s ≠ x₂ ∧ s ≠ x₃ ∧ s ≠ x₇ ∧ s ≠ u₁ ∧ s ≠ y ∧ s ≠ w₅ ∧ ¬G.Adj x₇ s := by
    intro s hs; rw [hS1_iff] at hs
    have hs0 : s ≠ x₀ := fun h => h4c h01 h12 h23 (h ▸ hs.2) hx02 hx13
    have hs1 : s ≠ x₁ := fun h => htri h12 h23 (h ▸ hs.2)
    have hs3 : s ≠ x₃ := hs.2.ne.symm
    have hs7 : s ≠ x₇ := fun h => hnx37 (h ▸ hs.2)
    have hsu1 : s ≠ u₁ := fun h => by subst h; rcases (hNu1 x₃).mp hs.2.symm with h | h; exact hx13 h.symm; exact hw1_3 h.symm
    have hsy : s ≠ y := fun h => by subst h; rcases (hNy x₃).mp hs.2.symm with h | h; exact hw1_3 h.symm; exact hw5_3 h.symm
    have hsw5 : s ≠ w₅ := fun h => hnw5_3 (h ▸ hs.2.symm)
    have hn7s : ¬G.Adj x₇ s := fun h =>
      h6c h70 h01 h12 h23 hs.2 h.symm
        (by simp [h70.ne, hx17.symm, hx27.symm, hx37.symm, hs7.symm, h01.ne, hx02, hx03, hs0.symm,
          h12.ne, hx13, hs1.symm, h23.ne, hs.1.symm, hs3.symm])
    exact ⟨hs0, hs1, hs.1, hs3, hs7, hsu1, hsy, hsw5, hn7s⟩
  -- Split on whether w₅ stays safe after losing y
  by_cases hw5_hi : 4 ≤ G.degree w₅ ∨ ∃ a, G.Adj w₅ a ∧ a ≠ y ∧ a ≠ u₅ ∧ 3 ≤ G.degree a
  · -- Subcase 1: single 4-path x₀-x₁-x₂-x₃ in G₀ with star centered at x₇
    let Q : Finset (Fin n) := {x₀, x₁, x₂, x₃}
    let E : Finset (Sym2 (Fin n)) := S₁.image (fun s => s(x₇, s))
    have hQ4 : Q.card = 4 := by
      dsimp only [Q]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h23.ne]
      · simp [h12.ne, hx13]
      · simp [h01.ne, hx02, hx03]
    have hx7Q : x₇ ∉ Q := by simp [Q, h70.ne, hx17.symm, hx27.symm, hx37.symm]
    have hx7S1 : x₇ ∉ S₁ := fun h => (hS1_props x₇ h).2.2.2.2.1 rfl
    have hu1Q : u₁ ∉ Q := by simp [Q, hu1_0, hu1_1, hu1_2, hu1_3]
    have hyQ : y ∉ Q := by simp [Q, hy_0, hy_1, hy_2, hy_3]
    have hw5Q : w₅ ∉ Q := by simp [Q, hw5_0, hw5_1, hw5_2, hw5_3]
    have hS1_G0 : ∀ s ∈ S₁, s ∉ Q ∧ ¬G₀.Adj x₇ s := by
      intro s hs; obtain ⟨h0, h1, h2, h3, _, _, _, _, hn7⟩ := hS1_props s hs
      refine ⟨by simp [Q, h0, h1, h2, h3], fun hadj => hn7 ?_⟩
      rwa [← SimpleGraph.mem_neighborFinset, (hother_G0 x₇ hu1_7.symm hy_7.symm hx17.symm hw5_7.symm).1,
        SimpleGraph.mem_neighborFinset] at hadj
    have hN_Q : ∀ v, v ∉ Q → ∀ q ∈ Q, G₀.Adj v q →
        (v = x₇ ∧ q = x₀) ∨ (v ∈ S₁ ∧ q = x₃) := by
      intro v hvQ q hq hvq
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with hq | hq | hq | hq <;> rw [hq] at hvq ⊢
      · have hv0 : G.Adj x₀ v := by
          have := (SimpleGraph.mem_neighborFinset G₀ x₀ v).mpr hvq.symm
          rw [(hother_G0 x₀ hu1_0.symm hy_0.symm h01.ne hw5_0.symm).1, SimpleGraph.mem_neighborFinset] at this; exact this
        rcases (hN0 v).mp hv0 with rfl | rfl
        · exact (hvQ (by simp [Q])).elim
        · exact Or.inl ⟨rfl, rfl⟩
      · exfalso
        have hv1 : v ≠ u₁ ∧ G.Adj x₁ v := by
          have := (SimpleGraph.mem_neighborFinset G₀ x₁ v).mpr hvq.symm
          rw [hnf1_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
        rcases (hN1 v).mp hv1.2 with rfl | rfl | rfl
        · exact hvQ (by simp [Q])
        · exact hvQ (by simp [Q])
        · exact hv1.1 rfl
      · exfalso
        have hv2 : G.Adj x₂ v := by
          have := (SimpleGraph.mem_neighborFinset G₀ x₂ v).mpr hvq.symm
          rw [(hother_G0 x₂ hu1_2.symm hy_2.symm h12.ne.symm hw5_2.symm).1, SimpleGraph.mem_neighborFinset] at this; exact this
        rcases (hN2 v).mp hv2 with rfl | rfl <;> exact hvQ (by simp [Q])
      · exact Or.inr ⟨Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
          (SimpleGraph.mem_neighborFinset G₀ x₃ v).mpr hvq.symm⟩, rfl⟩
    let G' := induceAddEdges G₀ Q E
    have hdeg_7 : G'.degree ⟨x₇, hx7Q⟩ = G.degree x₇ - 1 + S₁.card := by
      rw [induceAddEdges_deg_star_center G₀ Q S₁ x₇ hx7Q hx7S1 hS1_G0]
      have hsd : G₀.neighborFinset x₇ \ Q = (G₀.neighborFinset x₇).erase x₀ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
        · rintro ⟨hz0, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q x₇ hx7Q z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩
          · exact hz0 rfl
          · exact hx7S1 h
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ x₇ x₀).mpr hG0_07.symm),
        SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 x₇ hu1_7.symm hy_7.symm hx17.symm hw5_7.symm).2]
    have hdeg_7_ge3 : 3 ≤ G'.degree ⟨x₇, hx7Q⟩ := by rw [hdeg_7, hS1_card]; omega
    have hdeg_S1 : ∀ (s : Fin n) (hsQ : s ∉ Q), s ∈ S₁ → G'.degree ⟨s, hsQ⟩ = G.degree s := by
      intro s hsQ hs
      obtain ⟨_, _, _, _, hs7, hsu1, hsy, hsw5, _⟩ := hS1_props s hs
      rw [induceAddEdges_deg_star_leaf G₀ Q S₁ x₇ s hx7Q hx7S1 hsQ hs (hS1_G0 s hs).2]
      have hs3 : G₀.Adj s x₃ := ((SimpleGraph.mem_neighborFinset G₀ x₃ s).mp (Finset.mem_erase.mp hs).2).symm
      have hsd : G₀.neighborFinset s \ Q = (G₀.neighborFinset s).erase x₃ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
        · rintro ⟨hz3, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q s hsQ z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩
          · exact hs7 h
          · exact hz3 rfl
      have hdeg_s : G₀.degree s = G.degree s :=
        (hother_G0 s hsu1 hsy (fun h => hsQ (by rw [h]; simp [Q])) hsw5).2
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ s x₃).mpr hs3),
        SimpleGraph.card_neighborFinset_eq_degree, hdeg_s]
      have := hLW.1 s; omega
    have hdeg_other : ∀ (v : Fin n) (hvQ : v ∉ Q), v ≠ x₇ → v ∉ S₁ → G'.degree ⟨v, hvQ⟩ = G₀.degree v := by
      intro v hvQ hv7 hvS
      rw [induceAddEdges_deg_star_other G₀ Q S₁ x₇ v hvQ hv7 hvS]
      have hsd : G₀.neighborFinset v \ Q = G₀.neighborFinset v := by
        ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
        intro hz hzQ
        rcases hN_Q v hvQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩
        · exact hv7 h
        · exact hvS h
      rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
    have hdeg_eq_G0 : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x₇ → G'.degree v = G₀.degree v.1 := by
      intro v hv7
      by_cases hvS : v.1 ∈ S₁
      · obtain ⟨_, _, _, _, _, hsu1, hsy, hsw5, _⟩ := hS1_props v.1 hvS
        rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_S1 v.1 v.2 hvS,
          (hother_G0 v.1 hsu1 hsy (fun h => v.2 (by rw [h]; simp [Q])) hsw5).2]
      · rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_other v.1 v.2 hv7 hvS]
    have hdeg_ge_G : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ u₁ → v.1 ≠ y → v.1 ≠ w₅ → G.degree v.1 ≤ G'.degree v := by
      intro v hvu1 hvy hvw5
      by_cases hv7 : v.1 = x₇
      · rw [show v = ⟨x₇, hx7Q⟩ from Subtype.ext hv7, hdeg_7, hS1_card]; exact nat_le_sub1_add_sub1 hd7 hd3
      · rw [hdeg_eq_G0 v hv7,
          (hother_G0 v.1 hvu1 hvy (fun h => v.2 (by rw [h]; simp [Q])) hvw5).2]
    have hu1S1 : u₁ ∉ S₁ := fun h => (hS1_props u₁ h).2.2.2.2.2.1 rfl
    have hyS1 : y ∉ S₁ := fun h => (hS1_props y h).2.2.2.2.2.2.1 rfl
    have hw5S1 : w₅ ∉ S₁ := fun h => (hS1_props w₅ h).2.2.2.2.2.2.2.1 rfl
    have hLW' : IsLamWei G' := by
      apply isLamWei_of_two_P2_deg2 (p₁ := ⟨u₁, hu1Q⟩) (p₂ := ⟨y, hyQ⟩) (q := ⟨w₅, hw5Q⟩)
      · intro v
        by_cases h1 : v.1 = u₁
        · rw [hdeg_eq_G0 v (h1 ▸ hu1_7), h1, hdu1_G0]
        by_cases h2 : v.1 = y
        · rw [hdeg_eq_G0 v (h2 ▸ hy_7), h2, hdy_G0]
        by_cases h3 : v.1 = w₅
        · rw [hdeg_eq_G0 v (h3 ▸ hw5_7), h3, hdw5_G0]; exact Nat.le_sub_of_add_le hdw5
        have := hLW.1 v.1; have := hdeg_ge_G v h1 h2 h3; omega
      · intro z hzu hdz
        rcases hzu with hG0 | ⟨_, hE⟩
        · rcases (hNu1_G0 z.1).mp hG0 with hz | hz
          · have := hdeg_ge_G z (hz ▸ hw1_u1) (hz ▸ hy_w1.symm) (hz ▸ hw15)
            rw [hz] at this; omega
          · exact Subtype.ext hz
        · rw [Finset.mem_image] at hE; obtain ⟨s, hs, heq⟩ := hE
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨_, h⟩
          · dsimp only at h; exact (hu1_7 h.symm).elim
          · dsimp only at h; exact (hu1S1 (h ▸ hs)).elim
      · intro z hzy hdz
        rcases hzy with hG0 | ⟨_, hE⟩
        · rcases (hNy_G0 z.1).mp hG0 with hz | hz
          · have := hdeg_ge_G z (hz ▸ hw1_u1) (hz ▸ hy_w1.symm) (hz ▸ hw15)
            rw [hz] at this; omega
          · exact Subtype.ext hz
        · rw [Finset.mem_image] at hE; obtain ⟨s, hs, heq⟩ := hE
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨_, h⟩
          · dsimp only at h; exact (hy_7 h.symm).elim
          · dsimp only at h; exact (hyS1 (h ▸ hs)).elim
      · intro hdw5' a b hwa hwb hda hdb
        have hdw5_3 : G.degree w₅ = 3 := by
          rw [hdeg_eq_G0 ⟨w₅, hw5Q⟩ hw5_7, hdw5_G0] at hdw5'; omega
        rcases hw5_hi with hge4 | ⟨a₀, hwa0, ha0y, ha0u5, hda0⟩
        · omega
        have hNw5 : ∀ z, G.Adj w₅ z ↔ z = y ∨ z = u₅ ∨ z = a₀ := by
          have hs : G.neighborFinset w₅ = {y, u₅, a₀} := by
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [SimpleGraph.mem_neighborFinset]
              rcases hz with rfl | rfl | rfl
              · exact hw5y
              · exact hu5w5.symm
              · exact hwa0
            · rw [SimpleGraph.card_neighborFinset_eq_degree, hdw5_3,
                Finset.card_insert_of_notMem (by simp [hy_u5, ha0y.symm]), Finset.card_pair ha0u5.symm]
          intro z; rw [← SimpleGraph.mem_neighborFinset, hs]
          simp only [Finset.mem_insert, Finset.mem_singleton]
        have huniq : ∀ z : {x : Fin n // x ∉ Q}, G'.Adj ⟨w₅, hw5Q⟩ z → G'.degree z = 2 → z.1 = u₅ := by
          intro z hwz hdz
          rcases hwz with hG0 | ⟨_, hE⟩
          · have hzG : z.1 ≠ y ∧ G.Adj w₅ z.1 := by
              have := (SimpleGraph.mem_neighborFinset G₀ w₅ z.1).mpr hG0
              rw [hnfw5_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
            rcases (hNw5 z.1).mp hzG.2 with hz | hz | hz
            · exact (hzG.1 hz).elim
            · exact hz
            · exfalso
              have ha0_u1 : a₀ ≠ u₁ := ne_of_deg_ne G (by omega)
              have ha0_w5 : a₀ ≠ w₅ := hwa0.ne.symm
              have := hdeg_ge_G z (hz ▸ ha0_u1) (hz ▸ ha0y) (hz ▸ ha0_w5)
              rw [hz] at this; omega
          · rw [Finset.mem_image] at hE; obtain ⟨s, hs, heq⟩ := hE
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h, _⟩ | ⟨_, h⟩
            · dsimp only at h; exact (hw5_7 h.symm).elim
            · dsimp only at h; exact (hw5S1 (h ▸ hs)).elim
        exact Subtype.ext ((huniq a hwa hda).trans (huniq b hwb hdb).symm)
      · intro u v hu1 hu2 hu3 hv1 hv2 hv3 huv hdu hdv
        have hu_u1 : u.1 ≠ u₁ := fun h => hu1 (Subtype.ext h)
        have hu_y : u.1 ≠ y := fun h => hu2 (Subtype.ext h)
        have hu_w5 : u.1 ≠ w₅ := fun h => hu3 (Subtype.ext h)
        have hv_u1 : v.1 ≠ u₁ := fun h => hv1 (Subtype.ext h)
        have hv_y : v.1 ≠ y := fun h => hv2 (Subtype.ext h)
        have hv_w5 : v.1 ≠ w₅ := fun h => hv3 (Subtype.ext h)
        have hu7 : u.1 ≠ x₇ := fun h => by rw [show u = ⟨x₇, hx7Q⟩ from Subtype.ext h] at hdu; omega
        have hv7 : v.1 ≠ x₇ := fun h => by rw [show v = ⟨x₇, hx7Q⟩ from Subtype.ext h] at hdv; omega
        rcases huv with hG0 | ⟨_, hE⟩
        · have hG : G.Adj u.1 v.1 := by
            have := (SimpleGraph.mem_neighborFinset G₀ u.1 v.1).mpr hG0
            rw [(hother_G0 u.1 hu_u1 hu_y (fun h => u.2 (by rw [h]; simp [Q])) hu_w5).1,
              SimpleGraph.mem_neighborFinset] at this; exact this
          have hduG : G.degree u.1 = 2 := by
            have := hLW.1 u.1; have := hdeg_ge_G u hu_u1 hu_y hu_w5; omega
          have hdvG : G.degree v.1 = 2 := by
            have := hLW.1 v.1; have := hdeg_ge_G v hv_u1 hv_y hv_w5; omega
          exact hind u.1 v.1 hG hduG hdvG
        · rw [Finset.mem_image] at hE; obtain ⟨s, _, heq⟩ := hE
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact hu7 h.symm
          · exact hv7 h.symm
    have hleG0 : 2 * totalDominationNumber G₀ ≤ n :=
      close_by_fourPath ih hG0_01 hG0_12 hG0_23 hQ4 E
        (fun a b _ hE => by
          rw [Finset.mem_image] at hE; obtain ⟨s, hs, heq⟩ := hE
          rw [Sym2.eq_iff] at heq
          have hs3 : G₀.Adj x₃ s := (SimpleGraph.mem_neighborFinset G₀ x₃ s).mp (Finset.mem_erase.mp hs).2
          rcases heq with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · exact Or.inl ⟨ha ▸ hG0_07, hb ▸ hs3⟩
          · exact Or.inr ⟨ha ▸ hs3, hb ▸ hG0_07⟩) hLW'
    exact le_trans (Nat.mul_le_mul_left 2 hle0) hleG0
  · -- Subcase 2: d(w₅) = 3 and 3rd neighbor z₅ ∈ S₂; double 4-path x₀-x₁-x₂-x₃ and z₅'-z₅-w₅-u₅
    push Not at hw5_hi
    have hdw5_3 : G.degree w₅ = 3 := by omega
    obtain ⟨z₅, hz5y, hz5u5, hw5z5, hNw5⟩ := exists_third_neighbor_of_deg3 hdw5_3 hw5y hu5w5.symm hy_u5
    have hdz5 : G.degree z₅ = 2 := by
      have := hw5_hi.2 z₅ hw5z5 hz5y hz5u5; have := hLW.1 z₅; omega
    obtain ⟨z₅', hz5'_w5, hz5z5', hNz5⟩ := exists_other_neighbor_of_deg2 hdz5 hw5z5.symm
    have hdz5' : 3 ≤ G.degree z₅' := by have := hLW.1 z₅'; have := hind z₅ z₅' hz5z5' hdz5; omega
    have hz5_w5 : z₅ ≠ w₅ := hw5z5.ne.symm
    have hz5_1 : z₅ ≠ x₁ := ne_of_deg_ne G (by omega)
    have hz5_3 : z₅ ≠ x₃ := ne_of_deg_ne G (by omega)
    have hz5_5 : z₅ ≠ x₅ := ne_of_deg_ne G (by omega)
    have hz5_7 : z₅ ≠ x₇ := ne_of_deg_ne G (by omega)
    have hz5_w1 : z₅ ≠ w₁ := ne_of_deg_ne G (by omega)
    have hz5_0 : z₅ ≠ x₀ := fun h => by subst h; rcases (hN0 w₅).mp hw5z5.symm with h | h; exact hw5_1 h; exact hw5_7 h
    have hz5_2 : z₅ ≠ x₂ := fun h => by subst h; rcases (hN2 w₅).mp hw5z5.symm with h | h; exact hw5_3 h; exact hw5_1 h
    have hz5_4 : z₅ ≠ x₄ := fun h => by subst h; rcases (hN4 w₅).mp hw5z5.symm with h | h; exact hw5_3 h; exact hw5_5 h
    have hz5_6 : z₅ ≠ x₆ := fun h => by subst h; rcases (hN6 w₅).mp hw5z5.symm with h | h; exact hw5_5 h; exact hw5_7 h
    have hz5_u1 : z₅ ≠ u₁ := fun h => by subst h; rcases (hNu1 w₅).mp hw5z5.symm with h | h; exact hw5_1 h; exact hw15 h.symm
    have hz5'_z5 : z₅' ≠ z₅ := hz5z5'.ne.symm
    have hz5'_0 : z₅' ≠ x₀ := ne_of_deg_ne G (by omega)
    have hz5'_2 : z₅' ≠ x₂ := ne_of_deg_ne G (by omega)
    have hz5'_4 : z₅' ≠ x₄ := ne_of_deg_ne G (by omega)
    have hz5'_6 : z₅' ≠ x₆ := ne_of_deg_ne G (by omega)
    have hz5'_u1 : z₅' ≠ u₁ := ne_of_deg_ne G (by omega)
    have hz5'_u5 : z₅' ≠ u₅ := ne_of_deg_ne G (by omega)
    have hz5'_y : z₅' ≠ y := ne_of_deg_ne G (by omega)
    have hz5'_w1 : z₅' ≠ w₁ := fun h => h4c hw1y hw5y.symm hw5z5 (h ▸ hz5z5') hw15 hz5y.symm
    have hz5'_5 : z₅' ≠ x₅ := fun h => h4c h5u5 hu5w5 hw5z5 (h ▸ hz5z5') hw5_5.symm hz5u5.symm
    have hz5'_1 : z₅' ≠ x₁ := fun h => by
      subst h; rcases (hN1 z₅).mp hz5z5'.symm with h | h | h
      · exact hz5_0 h
      · exact hz5_2 h
      · exact hz5_u1 h
    have hz5'_3 : z₅' ≠ x₃ := fun h =>
      h6c h34 h45 h5u5 hu5w5 hw5z5 (h ▸ hz5z5')
        (by simp [h34.ne, hx35, hu5_3.symm, hw5_3.symm, hz5_3.symm, h45.ne, hu5_4.symm, hw5_4.symm, hz5_4.symm,
          hu5_5.symm, hw5_5.symm, hz5_5.symm, hw5_u5.symm, hz5u5.symm, hz5_w5.symm])
    have hz5'_7 : z₅' ≠ x₇ := fun h =>
      h6c h56 h67 (h ▸ hz5z5'.symm) hw5z5.symm hu5w5.symm h5u5.symm
        (by simp [h56.ne, hx57, hz5_5.symm, hw5_5.symm, hu5_5.symm, h67.ne, hz5_6.symm, hw5_6.symm, hu5_6.symm,
          hz5_7.symm, hw5_7.symm, hu5_7.symm, hz5_w5, hz5u5, hw5_u5])
    have hnz5'_3 : ¬G.Adj z₅' x₃ := fun h =>
      h7c h34 h45 h5u5 hu5w5 hw5z5 hz5z5' h
        (by simp [h34.ne, hx35, hu5_3.symm, hw5_3.symm, hz5_3.symm, hz5'_3.symm, h45.ne, hu5_4.symm, hw5_4.symm,
          hz5_4.symm, hz5'_4.symm, hu5_5.symm, hw5_5.symm, hz5_5.symm, hz5'_5.symm, hw5_u5.symm, hz5u5.symm,
          hz5'_u5.symm, hz5_w5.symm, hz5'_w5.symm, hz5'_z5.symm])
    have hnz5'_5 : ¬G.Adj z₅' x₅ := fun h =>
      h5c h5u5 hu5w5 hw5z5 hz5z5' h
        (by simp [hu5_5.symm, hw5_5.symm, hz5_5.symm, hz5'_5.symm, hw5_u5.symm, hz5u5.symm, hz5'_u5.symm,
          hz5_w5.symm, hz5'_w5.symm, hz5'_z5.symm])
    have hnz5'_7 : ¬G.Adj z₅' x₇ := fun h =>
      h7c h56 h67 h.symm hz5z5'.symm hw5z5.symm hu5w5.symm h5u5.symm
        (by simp [h56.ne, hx57, hz5'_5.symm, hz5_5.symm, hw5_5.symm, hu5_5.symm, h67.ne, hz5'_6.symm, hz5_6.symm,
          hw5_6.symm, hu5_6.symm, hz5'_7.symm, hz5_7.symm, hw5_7.symm, hu5_7.symm, hz5'_z5, hz5'_w5, hz5'_u5,
          hz5_w5, hz5u5, hw5_u5])
    have hG0_z5'z5 : G₀.Adj z₅' z₅ := by
      rw [← SimpleGraph.mem_neighborFinset, (hother_G0 z₅' hz5'_u1 hz5'_y hz5'_1 hz5'_w5).1, SimpleGraph.mem_neighborFinset]; exact hz5z5'.symm
    have hG0_z5w5 : G₀.Adj z₅ w₅ := by
      rw [← SimpleGraph.mem_neighborFinset, (hother_G0 z₅ hz5_u1 hz5y hz5_1 hz5_w5).1, SimpleGraph.mem_neighborFinset]; exact hw5z5.symm
    have hG0_w5u5 : G₀.Adj w₅ u₅ := by
      rw [← SimpleGraph.mem_neighborFinset, hnfw5_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]; exact ⟨hy_u5.symm, hu5w5.symm⟩
    have hu5_u1 : u₅ ≠ u₁ := fun h => by
      subst h; rcases (hNu5 x₁).mp h1u1.symm with h | h; exact hx15 h; exact hw5_1 h.symm
    have hG0_u55 : G₀.Adj u₅ x₅ := by
      rw [← SimpleGraph.mem_neighborFinset, (hother_G0 u₅ hu5_u1 hy_u5.symm hu5_1 hw5_u5.symm).1, SimpleGraph.mem_neighborFinset]
      exact h5u5.symm
    have hG0_5u5 : G₀.Adj x₅ u₅ := hG0_u55.symm
    let Q : Finset (Fin n) := {x₀, x₁, x₂, x₃, z₅', z₅, w₅, u₅}
    let S₂ : Finset (Fin n) := (G₀.neighborFinset z₅').erase z₅
    let E : Finset (Sym2 (Fin n)) := S₁.image (fun s => s(x₇, s)) ∪ S₂.image (fun s => s(x₅, s))
    have hQ8 : Q.card = 8 := by
      dsimp only [Q]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair hw5_u5]
      · simp [hz5_w5, hz5u5]
      · simp [hz5'_z5, hz5'_w5, hz5'_u5]
      · simp [hz5'_3.symm, hz5_3.symm, hw5_3.symm, hu5_3.symm]
      · simp [h23.ne, hz5'_2.symm, hz5_2.symm, hw5_2.symm, hu5_2.symm]
      · simp [h12.ne, hx13, hz5'_1.symm, hz5_1.symm, hw5_1.symm, hu5_1.symm]
      · simp [h01.ne, hx02, hx03, hz5'_0.symm, hz5_0.symm, hw5_0.symm, hu5_0.symm]
    have hS2_iff : ∀ s, s ∈ S₂ ↔ s ≠ z₅ ∧ G.Adj z₅' s := by
      intro s; dsimp only [S₂, G₀]
      rw [Finset.mem_erase, (hother_G0 z₅' hz5'_u1 hz5'_y hz5'_1 hz5'_w5).1, SimpleGraph.mem_neighborFinset]
    have hS2_card : S₂.card = G.degree z₅' - 1 := by
      dsimp only [S₂]
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ z₅' z₅).mpr hG0_z5'z5),
        SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 z₅' hz5'_u1 hz5'_y hz5'_1 hz5'_w5).2]
    have hS1_Q : ∀ s ∈ S₁, s ∉ Q ∧ ¬G₀.Adj x₇ s := by
      intro s hs
      obtain ⟨h0, h1, h2, h3, _, _, _, hw5, hn7⟩ := hS1_props s hs
      rw [hS1_iff] at hs
      have hsz5' : s ≠ z₅' := fun h => hnz5'_3 (h ▸ hs.2.symm)
      have hsz5 : s ≠ z₅ := fun h => by subst h; rcases (hNz5 x₃).mp hs.2.symm with h | h; exact hw5_3 h.symm; exact hz5'_3 h.symm
      have hsu5 : s ≠ u₅ := fun h => by subst h; rcases (hNu5 x₃).mp hs.2.symm with h | h; exact hx35 h; exact hw5_3 h.symm
      refine ⟨by simp [Q, h0, h1, h2, h3, hsz5', hsz5, hw5, hsu5], fun hadj => hn7 ?_⟩
      rwa [← SimpleGraph.mem_neighborFinset, (hother_G0 x₇ hu1_7.symm hy_7.symm hx17.symm hw5_7.symm).1,
        SimpleGraph.mem_neighborFinset] at hadj
    have hS2_Q : ∀ s ∈ S₂, s ∉ Q ∧ ¬G₀.Adj x₅ s := by
      intro s hs; rw [hS2_iff] at hs
      have h0 : s ≠ x₀ := fun h => by subst h; rcases (hN0 z₅').mp hs.2.symm with h | h; exact hz5'_1 h; exact hz5'_7 h
      have h1 : s ≠ x₁ := fun h => by
        subst h; rcases (hN1 z₅').mp hs.2.symm with h | h | h
        · exact hz5'_0 h
        · exact hz5'_2 h
        · exact hz5'_u1 h
      have h2 : s ≠ x₂ := fun h => by subst h; rcases (hN2 z₅').mp hs.2.symm with h | h; exact hz5'_3 h; exact hz5'_1 h
      have h3 : s ≠ x₃ := fun h => hnz5'_3 (h ▸ hs.2)
      have h5 : s ≠ x₅ := fun h => hnz5'_5 (h ▸ hs.2)
      have h4 : s ≠ x₄ := fun h => by subst h; rcases (hN4 z₅').mp hs.2.symm with h | h; exact hz5'_3 h; exact hz5'_5 h
      have h6 : s ≠ x₆ := fun h => by subst h; rcases (hN6 z₅').mp hs.2.symm with h | h; exact hz5'_5 h; exact hz5'_7 h
      have hw5 : s ≠ w₅ := fun h => htri hz5z5' (h ▸ hs.2) hw5z5
      have hu5 : s ≠ u₅ := fun h => by subst h; rcases (hNu5 z₅').mp hs.2.symm with h | h; exact hz5'_5 h; exact hz5'_w5 h
      refine ⟨by simp [Q, h0, h1, h2, h3, hs.2.ne.symm, hs.1, hw5, hu5], fun hadj => ?_⟩
      rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₅ hu1_5.symm hy_5.symm hx15.symm hw5_5.symm).1,
        SimpleGraph.mem_neighborFinset] at hadj
      rcases (hN5 s).mp hadj with rfl | rfl | rfl
      · exact h4 rfl
      · exact h6 rfl
      · exact hu5 rfl
    have hx7Q : x₇ ∉ Q := by simp [Q, h70.ne, hx17.symm, hx27.symm, hx37.symm, hz5'_7.symm, hz5_7.symm, hw5_7.symm, hu5_7.symm]
    have hx5Q : x₅ ∉ Q := by simp [Q, hx05.symm, hx15.symm, hx25.symm, hx35.symm, hz5'_5.symm, hz5_5.symm, hw5_5.symm, hu5_5.symm]
    have hx7S1 : x₇ ∉ S₁ := fun h => (hS1_props x₇ h).2.2.2.2.1 rfl
    have hx7S2 : x₇ ∉ S₂ := fun h => hnz5'_7 ((hS2_iff x₇).mp h).2
    have hx5S1 : x₅ ∉ S₁ := fun h => htri h34 h45 ((hS1_iff x₅).mp h).2.symm
    have hx5S2 : x₅ ∉ S₂ := fun h => hnz5'_5 ((hS2_iff x₅).mp h).2
    have hu1Q : u₁ ∉ Q := by simp [Q, hu1_0, hu1_1, hu1_2, hu1_3, hz5'_u1.symm, hz5_u1.symm, hw5_u1.symm, hu5_u1.symm]
    have hyQ : y ∉ Q := by simp [Q, hy_0, hy_1, hy_2, hy_3, hz5'_y.symm, hz5y.symm, hy_w5, hy_u5]
    have hu1S1 : u₁ ∉ S₁ := fun h => (hS1_props u₁ h).2.2.2.2.2.1 rfl
    have hu1S2 : u₁ ∉ S₂ := fun h => by
      have := ((hS2_iff u₁).mp h).2
      rcases (hNu1 z₅').mp this.symm with h1 | h1; exact hz5'_1 h1; exact hz5'_w1 h1
    have hyS1 : y ∉ S₁ := fun h => (hS1_props y h).2.2.2.2.2.2.1 rfl
    have hyS2 : y ∉ S₂ := fun h => by
      have := ((hS2_iff y).mp h).2
      rcases (hNy z₅').mp this.symm with h1 | h1; exact hz5'_w1 h1; exact hz5'_w5 h1
    have hN_Q : ∀ v, v ∉ Q → ∀ q ∈ Q, G₀.Adj v q →
        (v = x₇ ∧ q = x₀) ∨ (v ∈ S₁ ∧ q = x₃) ∨ (v ∈ S₂ ∧ q = z₅') ∨ (v = x₅ ∧ q = u₅) := by
      intro v hvQ q hq hvq
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with hq | hq | hq | hq | hq | hq | hq | hq <;> rw [hq] at hvq ⊢
      · have hv0 : G.Adj x₀ v := by
          have := (SimpleGraph.mem_neighborFinset G₀ x₀ v).mpr hvq.symm
          rw [(hother_G0 x₀ hu1_0.symm hy_0.symm h01.ne hw5_0.symm).1, SimpleGraph.mem_neighborFinset] at this; exact this
        rcases (hN0 v).mp hv0 with rfl | rfl
        · exact (hvQ (by simp [Q])).elim
        · exact Or.inl ⟨rfl, rfl⟩
      · exfalso
        have hv1 : v ≠ u₁ ∧ G.Adj x₁ v := by
          have := (SimpleGraph.mem_neighborFinset G₀ x₁ v).mpr hvq.symm
          rw [hnf1_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
        rcases (hN1 v).mp hv1.2 with rfl | rfl | rfl
        · exact hvQ (by simp [Q])
        · exact hvQ (by simp [Q])
        · exact hv1.1 rfl
      · exfalso
        have hv2 : G.Adj x₂ v := by
          have := (SimpleGraph.mem_neighborFinset G₀ x₂ v).mpr hvq.symm
          rw [(hother_G0 x₂ hu1_2.symm hy_2.symm h12.ne.symm hw5_2.symm).1, SimpleGraph.mem_neighborFinset] at this; exact this
        rcases (hN2 v).mp hv2 with rfl | rfl <;> exact hvQ (by simp [Q])
      · exact Or.inr (Or.inl ⟨Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
          (SimpleGraph.mem_neighborFinset G₀ x₃ v).mpr hvq.symm⟩, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
          (SimpleGraph.mem_neighborFinset G₀ z₅' v).mpr hvq.symm⟩, rfl⟩))
      · exfalso
        have hvz : G.Adj z₅ v := by
          have := (SimpleGraph.mem_neighborFinset G₀ z₅ v).mpr hvq.symm
          rw [(hother_G0 z₅ hz5_u1 hz5y hz5_1 hz5_w5).1, SimpleGraph.mem_neighborFinset] at this; exact this
        rcases (hNz5 v).mp hvz with rfl | rfl <;> exact hvQ (by simp [Q])
      · exfalso
        have hvw : v ≠ y ∧ G.Adj w₅ v := by
          have := (SimpleGraph.mem_neighborFinset G₀ w₅ v).mpr hvq.symm
          rw [hnfw5_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
        rcases (hNw5 v).mp hvw.2 with rfl | rfl | rfl
        · exact hvw.1 rfl
        · exact hvQ (by simp [Q])
        · exact hvQ (by simp [Q])
      · have hvu : G.Adj u₅ v := by
          have := (SimpleGraph.mem_neighborFinset G₀ u₅ v).mpr hvq.symm
          rw [(hother_G0 u₅ hu5_u1 hy_u5.symm hu5_1 hw5_u5.symm).1, SimpleGraph.mem_neighborFinset] at this; exact this
        rcases (hNu5 v).mp hvu with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact (hvQ (by simp [Q])).elim
    let G' := induceAddEdges G₀ Q E
    have hdeg_7 : G'.degree ⟨x₇, hx7Q⟩ = G.degree x₇ - 1 + S₁.card := by
      rw [induceAddEdges_deg_twostar_c1 G₀ Q S₁ S₂ x₇ x₅ hx7Q hx57.symm hx7S1 hx7S2 hS1_Q]
      have hsd : G₀.neighborFinset x₇ \ Q = (G₀.neighborFinset x₇).erase x₀ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
        · rintro ⟨hz0, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q x₇ hx7Q z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact hz0 rfl
          · exact hx7S1 h
          · exact hx7S2 h
          · exact hx57.symm h
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ x₇ x₀).mpr hG0_07.symm),
        SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 x₇ hu1_7.symm hy_7.symm hx17.symm hw5_7.symm).2]
    have hdeg_5 : G'.degree ⟨x₅, hx5Q⟩ = G.degree x₅ - 1 + S₂.card := by
      rw [induceAddEdges_deg_twostar_c2 G₀ Q S₁ S₂ x₇ x₅ hx5Q hx57.symm hx5S1 hx5S2 hS2_Q]
      have hsd : G₀.neighborFinset x₅ \ Q = (G₀.neighborFinset x₅).erase u₅ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
        · rintro ⟨hzu5, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q x₅ hx5Q z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
          · exact hx57 h
          · exact hx5S1 h
          · exact hx5S2 h
          · exact hzu5 rfl
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ x₅ u₅).mpr hG0_5u5),
        SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 x₅ hu1_5.symm hy_5.symm hx15.symm hw5_5.symm).2]
    have hdeg_7_ge3 : 3 ≤ G'.degree ⟨x₇, hx7Q⟩ := by rw [hdeg_7, hS1_card]; exact nat_three_le_sub1_add_sub1 hd7 hd3
    have hdeg_5_ge3 : 3 ≤ G'.degree ⟨x₅, hx5Q⟩ := by rw [hdeg_5, hS2_card]; exact nat_three_le_sub1_add_sub1 hd5.ge hdz5'
    have hdeg_other : ∀ (v : Fin n) (hvQ : v ∉ Q), v ≠ x₇ → v ≠ x₅ → G'.degree ⟨v, hvQ⟩ = G₀.degree v := by
      intro v hvQ hv7 hv5
      rw [induceAddEdges_deg_twostar_other G₀ Q S₁ S₂ x₇ x₅ v hx7Q hx5Q hx57.symm hvQ hv7 hv5
        (fun h => (hS1_Q v h).2) (fun h => (hS2_Q v h).2)]
      by_cases h1 : v ∈ S₁ <;> by_cases h2 : v ∈ S₂
      · simp only [h1, h2, ↓reduceIte]
        have hv3 : G₀.Adj v x₃ := ((SimpleGraph.mem_neighborFinset G₀ x₃ v).mp (Finset.mem_erase.mp h1).2).symm
        have hvz : G₀.Adj v z₅' := ((SimpleGraph.mem_neighborFinset G₀ z₅' v).mp (Finset.mem_erase.mp h2).2).symm
        have hsd : G₀.neighborFinset v \ Q = ((G₀.neighborFinset v).erase x₃).erase z₅' := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), fun h => hzQ (by rw [h]; simp [Q]), hz⟩
          · rintro ⟨hzz, hz3, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
            rcases hN_Q v hvQ z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
            · exact hv7 h
            · exact hz3 rfl
            · exact hzz rfl
            · exact hv5 h
        rw [hsd, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz5'_3, (SimpleGraph.mem_neighborFinset G₀ v z₅').mpr hvz⟩),
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ v x₃).mpr hv3),
          SimpleGraph.card_neighborFinset_eq_degree]
        have h2le : 2 ≤ G₀.degree v := by
          have : ({x₃, z₅'} : Finset (Fin n)) ⊆ G₀.neighborFinset v := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl; exact hv3; exact hvz
          have := Finset.card_le_card this
          rw [Finset.card_pair hz5'_3.symm, SimpleGraph.card_neighborFinset_eq_degree] at this; exact this
        omega
      · simp only [h1, h2, ↓reduceIte, Nat.add_zero]
        have hv3 : G₀.Adj v x₃ := ((SimpleGraph.mem_neighborFinset G₀ x₃ v).mp (Finset.mem_erase.mp h1).2).symm
        have hsd : G₀.neighborFinset v \ Q = (G₀.neighborFinset v).erase x₃ := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
          · rintro ⟨hz3, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
            rcases hN_Q v hvQ z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact hv7 h
            · exact hz3 rfl
            · exact h2 h
            · exact hv5 h
        rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ v x₃).mpr hv3),
          SimpleGraph.card_neighborFinset_eq_degree]
        have : 1 ≤ G₀.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨x₃, (SimpleGraph.mem_neighborFinset G₀ v x₃).mpr hv3⟩
        omega
      · simp only [h1, h2, ↓reduceIte, Nat.add_zero]
        have hvz : G₀.Adj v z₅' := ((SimpleGraph.mem_neighborFinset G₀ z₅' v).mp (Finset.mem_erase.mp h2).2).symm
        have hsd : G₀.neighborFinset v \ Q = (G₀.neighborFinset v).erase z₅' := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
          · rintro ⟨hzz, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
            rcases hN_Q v hvQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
            · exact hv7 h
            · exact h1 h
            · exact hzz rfl
            · exact hv5 h
        rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ v z₅').mpr hvz),
          SimpleGraph.card_neighborFinset_eq_degree]
        have : 1 ≤ G₀.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨z₅', (SimpleGraph.mem_neighborFinset G₀ v z₅').mpr hvz⟩
        omega
      · simp only [h1, h2, ↓reduceIte, Nat.add_zero]
        have hsd : G₀.neighborFinset v \ Q = G₀.neighborFinset v := by
          ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
          intro hz hzQ
          rcases hN_Q v hvQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact hv7 h
          · exact h1 h
          · exact h2 h
          · exact hv5 h
        rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
    have hdeg_ge_G : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ u₁ → v.1 ≠ y → G.degree v.1 ≤ G'.degree v := by
      intro v hvu1 hvy
      by_cases hv7 : v.1 = x₇
      · rw [show v = ⟨x₇, hx7Q⟩ from Subtype.ext hv7, hdeg_7, hS1_card]; exact nat_le_sub1_add_sub1 hd7 hd3
      by_cases hv5 : v.1 = x₅
      · rw [show v = ⟨x₅, hx5Q⟩ from Subtype.ext hv5, hdeg_5, hS2_card]; exact nat_le_sub1_add_sub1 hd5.ge hdz5'
      rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_other v.1 v.2 hv7 hv5,
        (hother_G0 v.1 hvu1 hvy (fun h => v.2 (by rw [h]; simp [Q])) (fun h => v.2 (by rw [h]; simp [Q]))).2]
    have hLW' : IsLamWei G' := by
      apply isLamWei_of_two_P2_deg2 (p₁ := ⟨u₁, hu1Q⟩) (p₂ := ⟨y, hyQ⟩) (q := ⟨u₁, hu1Q⟩)
      · intro v
        by_cases h1 : v.1 = u₁
        · rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_other v.1 v.2 (h1 ▸ hu1_7) (h1 ▸ hu1_5), h1, hdu1_G0]
        by_cases h2 : v.1 = y
        · rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_other v.1 v.2 (h2 ▸ hy_7) (h2 ▸ hy_5), h2, hdy_G0]
        have := hLW.1 v.1; have := hdeg_ge_G v h1 h2; omega
      · intro z hzu hdz
        rcases hzu with hG0 | ⟨_, hE⟩
        · rcases (hNu1_G0 z.1).mp hG0 with hz | hz
          · have := hdeg_ge_G z (hz ▸ hw1_u1) (hz ▸ hy_w1.symm); rw [hz] at this; omega
          · exact Subtype.ext hz
        · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hE
          rcases hE with ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩ <;> rw [Sym2.eq_iff] at heq
          · rcases heq with ⟨h, _⟩ | ⟨_, h⟩
            · dsimp only at h; exact (hu1_7 h.symm).elim
            · dsimp only at h; exact (hu1S1 (h ▸ hs)).elim
          · rcases heq with ⟨h, _⟩ | ⟨_, h⟩
            · dsimp only at h; exact (hu1_5 h.symm).elim
            · dsimp only at h; exact (hu1S2 (h ▸ hs)).elim
      · intro z hzy hdz
        rcases hzy with hG0 | ⟨_, hE⟩
        · rcases (hNy_G0 z.1).mp hG0 with hz | hz
          · have := hdeg_ge_G z (hz ▸ hw1_u1) (hz ▸ hy_w1.symm); rw [hz] at this; omega
          · exact Subtype.ext hz
        · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hE
          rcases hE with ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩ <;> rw [Sym2.eq_iff] at heq
          · rcases heq with ⟨h, _⟩ | ⟨_, h⟩
            · dsimp only at h; exact (hy_7 h.symm).elim
            · dsimp only at h; exact (hyS1 (h ▸ hs)).elim
          · rcases heq with ⟨h, _⟩ | ⟨_, h⟩
            · dsimp only at h; exact (hy_5 h.symm).elim
            · dsimp only at h; exact (hyS2 (h ▸ hs)).elim
      · intro _ a b hua hub hda hdb
        have huniq : ∀ z : {x : Fin n // x ∉ Q}, G'.Adj ⟨u₁, hu1Q⟩ z → G'.degree z = 2 → z = ⟨y, hyQ⟩ := by
          intro z hzu hdz
          rcases hzu with hG0 | ⟨_, hE⟩
          · rcases (hNu1_G0 z.1).mp hG0 with hz | hz
            · have := hdeg_ge_G z (hz ▸ hw1_u1) (hz ▸ hy_w1.symm); rw [hz] at this; omega
            · exact Subtype.ext hz
          · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hE
            rcases hE with ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩ <;> rw [Sym2.eq_iff] at heq
            · rcases heq with ⟨h, _⟩ | ⟨_, h⟩
              · dsimp only at h; exact (hu1_7 h.symm).elim
              · dsimp only at h; exact (hu1S1 (h ▸ hs)).elim
            · rcases heq with ⟨h, _⟩ | ⟨_, h⟩
              · dsimp only at h; exact (hu1_5 h.symm).elim
              · dsimp only at h; exact (hu1S2 (h ▸ hs)).elim
        exact (huniq a hua hda).trans (huniq b hub hdb).symm
      · intro u v hu1 hu2 _ hv1 hv2 _ huv hdu hdv
        have hu_u1 : u.1 ≠ u₁ := fun h => hu1 (Subtype.ext h)
        have hu_y : u.1 ≠ y := fun h => hu2 (Subtype.ext h)
        have hv_u1 : v.1 ≠ u₁ := fun h => hv1 (Subtype.ext h)
        have hv_y : v.1 ≠ y := fun h => hv2 (Subtype.ext h)
        have hu7 : u.1 ≠ x₇ := fun h => by rw [show u = ⟨x₇, hx7Q⟩ from Subtype.ext h] at hdu; omega
        have hu5 : u.1 ≠ x₅ := fun h => by rw [show u = ⟨x₅, hx5Q⟩ from Subtype.ext h] at hdu; omega
        have hv7 : v.1 ≠ x₇ := fun h => by rw [show v = ⟨x₇, hx7Q⟩ from Subtype.ext h] at hdv; omega
        have hv5 : v.1 ≠ x₅ := fun h => by rw [show v = ⟨x₅, hx5Q⟩ from Subtype.ext h] at hdv; omega
        rcases huv with hG0 | ⟨_, hE⟩
        · have hG : G.Adj u.1 v.1 := by
            have := (SimpleGraph.mem_neighborFinset G₀ u.1 v.1).mpr hG0
            rw [(hother_G0 u.1 hu_u1 hu_y (fun h => u.2 (by rw [h]; simp [Q])) (fun h => u.2 (by rw [h]; simp [Q]))).1,
              SimpleGraph.mem_neighborFinset] at this; exact this
          have hduG : G.degree u.1 = 2 := by have := hLW.1 u.1; have := hdeg_ge_G u hu_u1 hu_y; omega
          have hdvG : G.degree v.1 = 2 := by have := hLW.1 v.1; have := hdeg_ge_G v hv_u1 hv_y; omega
          exact hind u.1 v.1 hG hduG hdvG
        · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hE
          rcases hE with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;> rw [Sym2.eq_iff] at heq
          · rcases heq with ⟨h, _⟩ | ⟨h, _⟩; exact hu7 h.symm; exact hv7 h.symm
          · rcases heq with ⟨h, _⟩ | ⟨h, _⟩; exact hu5 h.symm; exact hv5 h.symm
    have hleG0 : 2 * totalDominationNumber G₀ ≤ n :=
      close_by_double_fourPath ih hG0_01 hG0_12 hG0_23 hG0_z5'z5 hG0_z5w5 hG0_w5u5 hQ8 E
        (fun a b _ hE => by
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hE
          rcases hE with ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩ <;> rw [Sym2.eq_iff] at heq
          · have hs3 : G₀.Adj x₃ s := (SimpleGraph.mem_neighborFinset G₀ x₃ s).mp (Finset.mem_erase.mp hs).2
            rcases heq with ⟨ha, hb⟩ | ⟨hb, ha⟩
            · exact Or.inl ⟨ha ▸ hG0_07, hb ▸ hs3⟩
            · exact Or.inr (Or.inl ⟨ha ▸ hs3, hb ▸ hG0_07⟩)
          · have hsz : G₀.Adj z₅' s := (SimpleGraph.mem_neighborFinset G₀ z₅' s).mp (Finset.mem_erase.mp hs).2
            rcases heq with ⟨ha, hb⟩ | ⟨hb, ha⟩
            · exact Or.inr (Or.inr (Or.inr ⟨ha ▸ hG0_u55, hb ▸ hsz⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨ha ▸ hsz, hb ▸ hG0_u55⟩))) hLW'
    exact le_trans (Nat.mul_le_mul_left 2 hle0) hleG0

/-- Girth 8, alternating Case B2(c): `t = 8`, `w₁ ≠ w₅`, and every common neighbor of
`w₁, w₅` has degree ≥ 3. Closed by double 4-path `(w₁-u₁-x₁-x₀, w₅-u₅-x₅-x₆)` in
`claim3Graph G x₂ x₄ x₁ x₅` with single star centered at `x₇`. -/
private lemma girth7_alt_diffW_t8 {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hind : IsIndepS2 G)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 8 ≤ t')
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ u₁ u₅ w₁ w₅ : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄)
    (h45 : G.Adj x₄ x₅) (h56 : G.Adj x₅ x₆) (h67 : G.Adj x₆ x₇) (h70 : G.Adj x₇ x₀)
    (hnd8 : ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] : List (Fin n)).Nodup)
    (hd0 : G.degree x₀ = 2) (hd2 : G.degree x₂ = 2) (hd4 : G.degree x₄ = 2) (hd6 : G.degree x₆ = 2)
    (hu1_0 : u₁ ≠ x₀) (hu1_2 : u₁ ≠ x₂) (h1u1 : G.Adj x₁ u₁)
    (hu5_4 : u₅ ≠ x₄) (hu5_6 : u₅ ≠ x₆) (h5u5 : G.Adj x₅ u₅)
    (hN1 : ∀ z, G.Adj x₁ z ↔ z = x₀ ∨ z = x₂ ∨ z = u₁)
    (hN5 : ∀ z, G.Adj x₅ z ↔ z = x₄ ∨ z = x₆ ∨ z = u₅)
    (hdu1 : G.degree u₁ = 2) (hdu5 : G.degree u₅ = 2)
    (hw1_1 : w₁ ≠ x₁) (hw5_5 : w₅ ≠ x₅)
    (hu1w1 : G.Adj u₁ w₁) (hu5w5 : G.Adj u₅ w₅)
    (hNu1 : ∀ z, G.Adj u₁ z ↔ z = x₁ ∨ z = w₁)
    (hNu5 : ∀ z, G.Adj u₅ z ↔ z = x₅ ∨ z = w₅)
    (hw15 : w₁ ≠ w₅)
    (hno_y2 : ∀ y, G.Adj w₁ y → G.Adj w₅ y → 3 ≤ G.degree y) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b d : Fin n}, G.Adj a b → G.Adj b d → G.Adj d a → False :=
    fun hab hbd hda => no_triangle_of_girth_ge4 (by omega) hshort hab hbd hda
  have h4c : ∀ {a b d e : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b ≠ e → False :=
    fun hab hbd hde hea had hbe => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbd hde hea had hbe
  have h5c : ∀ {a b d e f : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f a →
      ([a, b, d, e, f] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfa hnd => no_fiveCycle_nodup (by omega) hshort hab hbd hde hef hfa hnd
  have h6c : ∀ {a b d e f g : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f g → G.Adj g a →
      ([a, b, d, e, f, g] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfg hga hnd => no_sixCycle_nodup (by omega) hshort hab hbd hde hef hfg hga hnd
  have h7c : ∀ {a b d e f g h : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f g → G.Adj g h → G.Adj h a →
      ([a, b, d, e, f, g, h] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfg hgh hha hnd => no_sevenCycle_nodup (by omega) hshort hab hbd hde hef hfg hgh hha hnd
  have hne : ∀ i j : Fin 8, i ≠ j →
      ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] : List (Fin n))[i.1] ≠
      ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] : List (Fin n))[j.1] := fun i j hij h =>
    hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd8).mp h))
  have hx02 : x₀ ≠ x₂ := hne 0 2 (by decide)
  have hx04 : x₀ ≠ x₄ := hne 0 4 (by decide)
  have hx05 : x₀ ≠ x₅ := hne 0 5 (by decide)
  have hx06 : x₀ ≠ x₆ := hne 0 6 (by decide)
  have hx13 : x₁ ≠ x₃ := hne 1 3 (by decide)
  have hx14 : x₁ ≠ x₄ := hne 1 4 (by decide)
  have hx15 : x₁ ≠ x₅ := hne 1 5 (by decide)
  have hx16 : x₁ ≠ x₆ := hne 1 6 (by decide)
  have hx17 : x₁ ≠ x₇ := hne 1 7 (by decide)
  have hx24 : x₂ ≠ x₄ := hne 2 4 (by decide)
  have hx25 : x₂ ≠ x₅ := hne 2 5 (by decide)
  have hx26 : x₂ ≠ x₆ := hne 2 6 (by decide)
  have hx27 : x₂ ≠ x₇ := hne 2 7 (by decide)
  have hx35 : x₃ ≠ x₅ := hne 3 5 (by decide)
  have hx36 : x₃ ≠ x₆ := hne 3 6 (by decide)
  have hx37 : x₃ ≠ x₇ := hne 3 7 (by decide)
  have hx46 : x₄ ≠ x₆ := hne 4 6 (by decide)
  have hx47 : x₄ ≠ x₇ := hne 4 7 (by decide)
  have hx57 : x₅ ≠ x₇ := hne 5 7 (by decide)
  have hd1 : 3 ≤ G.degree x₁ := by have := hLW.1 x₁; have := hind x₀ x₁ h01 hd0; omega
  have hd3 : 3 ≤ G.degree x₃ := by have := hLW.1 x₃; have := hind x₂ x₃ h23 hd2; omega
  have hd5 : 3 ≤ G.degree x₅ := by have := hLW.1 x₅; have := hind x₄ x₅ h45 hd4; omega
  have hd7 : 3 ≤ G.degree x₇ := by have := hLW.1 x₇; have := hind x₆ x₇ h67 hd6; omega
  have hdw1 : 3 ≤ G.degree w₁ := by have := hLW.1 w₁; have := hind u₁ w₁ hu1w1 hdu1; omega
  have hdw5 : 3 ≤ G.degree w₅ := by have := hLW.1 w₅; have := hind u₅ w₅ hu5w5 hdu5; omega
  have hN0 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x₇ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
    have : t = x₇ := by rcases (hiff x₇).mp h70.symm with h | h; exact (hx17 h.symm).elim; exact h.symm
    subst this; exact hiff
  have hN2 : ∀ z, G.Adj x₂ z ↔ z = x₃ ∨ z = x₁ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd2 h23
    have : t = x₁ := by rcases (hiff x₁).mp h12.symm with h | h; exact (hx13 h).elim; exact h.symm
    subst this; exact hiff
  have hN4 : ∀ z, G.Adj x₄ z ↔ z = x₃ ∨ z = x₅ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd4 h34.symm
    have : t = x₅ := by rcases (hiff x₅).mp h45 with h | h; exact (hx35 h.symm).elim; exact h.symm
    subst this; exact hiff
  have hN6 : ∀ z, G.Adj x₆ z ↔ z = x₅ ∨ z = x₇ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd6 h56.symm
    have : t = x₇ := by rcases (hiff x₇).mp h67 with h | h; exact (hx57 h.symm).elim; exact h.symm
    subst this; exact hiff
  have hu1_1 : u₁ ≠ x₁ := h1u1.ne.symm
  have hu1_3 : u₁ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hu1_5 : u₁ ≠ x₅ := ne_of_deg_ne G (by omega)
  have hu1_7 : u₁ ≠ x₇ := ne_of_deg_ne G (by omega)
  have hu1_4 : u₁ ≠ x₄ := fun h => by subst h; rcases (hN4 x₁).mp h1u1.symm with h | h; exact hx13 h; exact hx15 h
  have hu1_6 : u₁ ≠ x₆ := fun h => by subst h; rcases (hN6 x₁).mp h1u1.symm with h | h; exact hx15 h; exact hx17 h
  have hu5_5 : u₅ ≠ x₅ := h5u5.ne.symm
  have hu5_1 : u₅ ≠ x₁ := ne_of_deg_ne G (by omega)
  have hu5_3 : u₅ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hu5_7 : u₅ ≠ x₇ := ne_of_deg_ne G (by omega)
  have hu5_0 : u₅ ≠ x₀ := fun h => by subst h; rcases (hN0 x₅).mp h5u5.symm with h | h; exact hx15.symm h; exact hx57 h
  have hu5_2 : u₅ ≠ x₂ := fun h => by subst h; rcases (hN2 x₅).mp h5u5.symm with h | h; exact hx35.symm h; exact hx15.symm h
  have hu15 : u₁ ≠ u₅ := fun h =>
    h6c h12 h23 h34 h45 h5u5 (h ▸ h1u1.symm)
      (by simp [h12.ne, hx13, hx14, hx15, hu5_1.symm, h23.ne, hx24, hx25, hu5_2.symm,
        h34.ne, hx35, hu5_3.symm, h45.ne, hu5_4.symm, hu5_5.symm])
  have hw1_0 : w₁ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw1_2 : w₁ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hw1_4 : w₁ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hw1_6 : w₁ ≠ x₆ := ne_of_deg_ne G (by omega)
  have hw1_u1 : w₁ ≠ u₁ := hu1w1.ne.symm
  have hw1_u5 : w₁ ≠ u₅ := ne_of_deg_ne G (by omega)
  have hw1_3 : w₁ ≠ x₃ := fun h => h4c h12 h23 (h ▸ hu1w1.symm) h1u1.symm hx13 hu1_2.symm
  have hw1_7 : w₁ ≠ x₇ := fun h => h4c h70 h01 h1u1 (h ▸ hu1w1) hx17.symm hu1_0.symm
  have hw1_5 : w₁ ≠ x₅ := fun h =>
    h6c h12 h23 h34 h45 (h ▸ hu1w1.symm) h1u1.symm
      (by simp [h12.ne, hx13, hx14, hx15, hu1_1.symm, h23.ne, hx24, hx25, hu1_2.symm,
        h34.ne, hx35, hu1_3.symm, h45.ne, hu1_4.symm, hu1_5.symm])
  have hw5_0 : w₅ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw5_2 : w₅ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hw5_4 : w₅ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hw5_6 : w₅ ≠ x₆ := ne_of_deg_ne G (by omega)
  have hw5_u5 : w₅ ≠ u₅ := hu5w5.ne.symm
  have hw5_u1 : w₅ ≠ u₁ := ne_of_deg_ne G (by omega)
  have hw5_3 : w₅ ≠ x₃ := fun h => h4c h34 h45 h5u5 (h ▸ hu5w5) hx35 hu5_4.symm
  have hw5_7 : w₅ ≠ x₇ := fun h => h4c h56 h67 (h ▸ hu5w5.symm) h5u5.symm hx57 hu5_6.symm
  have hw5_1 : w₅ ≠ x₁ := fun h =>
    h6c h12 h23 h34 h45 h5u5 (h ▸ hu5w5)
      (by simp [h12.ne, hx13, hx14, hx15, hu5_1.symm, h23.ne, hx24, hx25, hu5_2.symm,
        h34.ne, hx35, hu5_3.symm, h45.ne, hu5_4.symm, hu5_5.symm])
  have hnw1_7 : ¬G.Adj w₁ x₇ := fun h =>
    h5c h70 h01 h1u1 hu1w1 h
      (by simp [h70.ne, hx17.symm, hu1_7.symm, hw1_7.symm, h01.ne, hu1_0.symm, hw1_0.symm, hu1_1.symm, hw1_1.symm, hw1_u1.symm])
  have hnw5_7 : ¬G.Adj w₅ x₇ := fun h =>
    h5c h56 h67 h.symm hu5w5.symm h5u5.symm
      (by simp [h56.ne, hx57, hw5_5.symm, hu5_5.symm, h67.ne, hw5_6.symm, hu5_6.symm, hw5_7.symm, hu5_7.symm, hw5_u5])
  have hnw1_5 : ¬G.Adj w₁ x₅ := fun h =>
    h7c h12 h23 h34 h45 h.symm hu1w1.symm h1u1.symm
      (by simp [h12.ne, hx13, hx14, hx15, hw1_1.symm, hu1_1.symm, h23.ne, hx24, hx25, hw1_2.symm, hu1_2.symm,
        h34.ne, hx35, hw1_3.symm, hu1_3.symm, h45.ne, hw1_4.symm, hu1_4.symm, hw1_5.symm, hu1_5.symm, hw1_u1])
  have hnw5_1 : ¬G.Adj w₅ x₁ := fun h =>
    h7c h12 h23 h34 h45 h5u5 hu5w5 h
      (by simp [h12.ne, hx13, hx14, hx15, hu5_1.symm, hw5_1.symm, h23.ne, hx24, hx25, hu5_2.symm, hw5_2.symm,
        h34.ne, hx35, hu5_3.symm, hw5_3.symm, h45.ne, hu5_4.symm, hw5_4.symm, hu5_5.symm, hw5_5.symm, hw5_u5.symm])
  let G₀ := claim3Graph G x₂ x₄ x₁ x₅
  obtain ⟨hle0, hN2_G0, hN4_G0, hd2_G0, hd4_G0, hnf1_G0, hd1_G0, hnf5_G0, hd5_G0, hother_G0⟩ :=
    claim3Graph_spec hLW hind hx24 hx15 hd2 hd4 hN2 hN4
  have hG0_w1u1 : G₀.Adj w₁ u₁ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).1, SimpleGraph.mem_neighborFinset]; exact hu1w1.symm
  have hG0_u1x1 : G₀.Adj u₁ x₁ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 u₁ hu1_2 hu1_4 hu1_1 hu1_5).1, SimpleGraph.mem_neighborFinset]; exact h1u1.symm
  have hG0_x10 : G₀.Adj x₁ x₀ := by
    rw [← SimpleGraph.mem_neighborFinset, hnf1_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]; exact ⟨hx02, h01.symm⟩
  have hG0_w5u5 : G₀.Adj w₅ u₅ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 w₅ hw5_2 hw5_4 hw5_1 hw5_5).1, SimpleGraph.mem_neighborFinset]; exact hu5w5.symm
  have hG0_u5x5 : G₀.Adj u₅ x₅ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 u₅ hu5_2 hu5_4 hu5_1 hu5_5).1, SimpleGraph.mem_neighborFinset]; exact h5u5.symm
  have hG0_x56 : G₀.Adj x₅ x₆ := by
    rw [← SimpleGraph.mem_neighborFinset, hnf5_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]; exact ⟨hx46.symm, h56⟩
  have hG0_07 : G₀.Adj x₀ x₇ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₀ hx02 hx04 h01.ne hx05).1, SimpleGraph.mem_neighborFinset]; exact h70.symm
  have hG0_67 : G₀.Adj x₆ x₇ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₆ hx26.symm hx46.symm hx16.symm h56.ne.symm).1, SimpleGraph.mem_neighborFinset]; exact h67
  let Q : Finset (Fin n) := {w₁, u₁, x₁, x₀, w₅, u₅, x₅, x₆}
  let S₁ : Finset (Fin n) := ((G₀.neighborFinset w₁).erase u₁).erase w₅
  let S₂ : Finset (Fin n) := ((G₀.neighborFinset w₅).erase u₅).erase w₁
  let S : Finset (Fin n) := S₁ ∪ S₂
  let E : Finset (Sym2 (Fin n)) := S.image (fun z => s(x₇, z))
  have hQ8 : Q.card = 8 := by
    dsimp only [Q]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair h56.ne]
    · simp [hu5_5, hu5_6]
    · simp [hw5_u5, hw5_5, hw5_6]
    · simp [hw5_0.symm, hu5_0.symm, hx05, hx06]
    · simp [h01.ne.symm, hw5_1.symm, hu5_1.symm, hx15, hx16]
    · simp [hu1_1, hu1_0, hw5_u1.symm, hu15, hu1_5, hu1_6]
    · simp [hw1_u1, hw1_1, hw1_0, hw15, hw1_u5, hw1_5, hw1_6]
  have hS1_iff : ∀ z, z ∈ S₁ ↔ z ≠ w₅ ∧ z ≠ u₁ ∧ G.Adj w₁ z := by
    intro z; dsimp only [S₁, G₀]
    rw [Finset.mem_erase, Finset.mem_erase, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).1, SimpleGraph.mem_neighborFinset]
  have hS2_iff : ∀ z, z ∈ S₂ ↔ z ≠ w₁ ∧ z ≠ u₅ ∧ G.Adj w₅ z := by
    intro z; dsimp only [S₂, G₀]
    rw [Finset.mem_erase, Finset.mem_erase, (hother_G0 w₅ hw5_2 hw5_4 hw5_1 hw5_5).1, SimpleGraph.mem_neighborFinset]
  have hx7Q : x₇ ∉ Q := by simp [Q, hw1_7.symm, hu1_7.symm, hx17.symm, h70.ne, hw5_7.symm, hu5_7.symm, hx57.symm, h67.ne.symm]
  have hx2Q : x₂ ∉ Q := by simp [Q, hw1_2.symm, hu1_2.symm, h12.ne.symm, hx02.symm, hw5_2.symm, hu5_2.symm, hx25, hx26]
  have hx4Q : x₄ ∉ Q := by simp [Q, hw1_4.symm, hu1_4.symm, hx14.symm, hx04.symm, hw5_4.symm, hu5_4.symm, h45.ne, hx46]
  have hS1_G0 : ∀ z ∈ S₁, z ∉ Q ∧ z ≠ x₂ ∧ z ≠ x₄ ∧ z ≠ x₇ ∧ ¬G₀.Adj x₇ z := by
    intro z hz; rw [hS1_iff] at hz
    have hz1 : z ≠ x₁ := fun h => htri h1u1 hu1w1 (h ▸ hz.2.2)
    have hz0 : z ≠ x₀ := fun h => by subst h; rcases (hN0 w₁).mp hz.2.2.symm with h | h; exact hw1_1 h; exact hw1_7 h
    have hzu5 : z ≠ u₅ := fun h => by subst h; rcases (hNu5 w₁).mp hz.2.2.symm with h | h; exact hw1_5 h; exact hw15 h
    have hz5 : z ≠ x₅ := fun h => hnw1_5 (h ▸ hz.2.2)
    have hz6 : z ≠ x₆ := fun h => by subst h; rcases (hN6 w₁).mp hz.2.2.symm with h | h; exact hw1_5 h; exact hw1_7 h
    have hz2 : z ≠ x₂ := fun h => by subst h; rcases (hN2 w₁).mp hz.2.2.symm with h | h; exact hw1_3 h; exact hw1_1 h
    have hz4 : z ≠ x₄ := fun h => by subst h; rcases (hN4 w₁).mp hz.2.2.symm with h | h; exact hw1_3 h; exact hw1_5 h
    have hz7 : z ≠ x₇ := fun h => hnw1_7 (h ▸ hz.2.2)
    refine ⟨by simp [Q, hz.2.2.ne.symm, hz.2.1, hz1, hz0, hz.1, hzu5, hz5, hz6], hz2, hz4, hz7, fun hadj => ?_⟩
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₇ hx27.symm hx47.symm hx17.symm hx57.symm).1,
      SimpleGraph.mem_neighborFinset] at hadj
    exact h6c h70 h01 h1u1 hu1w1 hz.2.2 hadj.symm
      (by simp [h70.ne, hx17.symm, hu1_7.symm, hw1_7.symm, hz7.symm, h01.ne, hu1_0.symm, hw1_0.symm, hz0.symm,
        hu1_1.symm, hw1_1.symm, hz1.symm, hw1_u1.symm, hz.2.1.symm, hz.2.2.ne])
  have hS2_G0 : ∀ z ∈ S₂, z ∉ Q ∧ z ≠ x₂ ∧ z ≠ x₄ ∧ z ≠ x₇ ∧ ¬G₀.Adj x₇ z := by
    intro z hz; rw [hS2_iff] at hz
    have hzu1 : z ≠ u₁ := fun h => by subst h; rcases (hNu1 w₅).mp hz.2.2.symm with h | h; exact hw5_1 h; exact hw15 h.symm
    have hz1 : z ≠ x₁ := fun h => hnw5_1 (h ▸ hz.2.2)
    have hz0 : z ≠ x₀ := fun h => by subst h; rcases (hN0 w₅).mp hz.2.2.symm with h | h; exact hw5_1 h; exact hw5_7 h
    have hz5 : z ≠ x₅ := fun h => htri h5u5 hu5w5 (h ▸ hz.2.2)
    have hz6 : z ≠ x₆ := fun h => by subst h; rcases (hN6 w₅).mp hz.2.2.symm with h | h; exact hw5_5 h; exact hw5_7 h
    have hz2 : z ≠ x₂ := fun h => by subst h; rcases (hN2 w₅).mp hz.2.2.symm with h | h; exact hw5_3 h; exact hw5_1 h
    have hz4 : z ≠ x₄ := fun h => by subst h; rcases (hN4 w₅).mp hz.2.2.symm with h | h; exact hw5_3 h; exact hw5_5 h
    have hz7 : z ≠ x₇ := fun h => hnw5_7 (h ▸ hz.2.2)
    refine ⟨by simp [Q, hz.1, hzu1, hz1, hz0, hz.2.2.ne.symm, hz.2.1, hz5, hz6], hz2, hz4, hz7, fun hadj => ?_⟩
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₇ hx27.symm hx47.symm hx17.symm hx57.symm).1,
      SimpleGraph.mem_neighborFinset] at hadj
    exact h6c h56 h67 hadj hz.2.2.symm hu5w5.symm h5u5.symm
      (by simp [h56.ne, hx57, hz5.symm, hw5_5.symm, hu5_5.symm, h67.ne, hz6.symm, hw5_6.symm, hu5_6.symm,
        hz7.symm, hw5_7.symm, hu5_7.symm, hz.2.2.ne.symm, hz.2.1, hw5_u5])
  have hS_G0 : ∀ z ∈ S, z ∉ Q ∧ ¬G₀.Adj x₇ z := by
    intro z hz; rcases Finset.mem_union.mp hz with h | h
    · exact ⟨(hS1_G0 z h).1, (hS1_G0 z h).2.2.2.2⟩
    · exact ⟨(hS2_G0 z h).1, (hS2_G0 z h).2.2.2.2⟩
  have hx7S : x₇ ∉ S := fun h => by
    rcases Finset.mem_union.mp h with h | h
    · exact (hS1_G0 x₇ h).2.2.2.1 rfl
    · exact (hS2_G0 x₇ h).2.2.2.1 rfl
  have hx2S : x₂ ∉ S := fun h => by
    rcases Finset.mem_union.mp h with h | h
    · exact (hS1_G0 x₂ h).2.1 rfl
    · exact (hS2_G0 x₂ h).2.1 rfl
  have hx4S : x₄ ∉ S := fun h => by
    rcases Finset.mem_union.mp h with h | h
    · exact (hS1_G0 x₄ h).2.2.1 rfl
    · exact (hS2_G0 x₄ h).2.2.1 rfl
  have hS_card : 2 ≤ S.card := by
    by_cases hw1w5 : G.Adj w₁ w₅
    · have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        exact htri hw1w5 ((hS2_iff z).mp hz2).2.2 ((hS1_iff z).mp hz1).2.2.symm
      have h1 : 1 ≤ S₁.card := by
        have hmem1 : u₁ ∈ G₀.neighborFinset w₁ := (SimpleGraph.mem_neighborFinset G₀ w₁ u₁).mpr hG0_w1u1
        have hmem2 : w₅ ∈ (G₀.neighborFinset w₁).erase u₁ := by
          rw [Finset.mem_erase, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).1, SimpleGraph.mem_neighborFinset]
          exact ⟨hw5_u1, hw1w5⟩
        have hc : S₁.card = G.degree w₁ - 2 := by
          dsimp only [S₁]
          rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1,
            SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).2]
          omega
        omega
      have h2 : 1 ≤ S₂.card := by
        have hmem1 : u₅ ∈ G₀.neighborFinset w₅ := (SimpleGraph.mem_neighborFinset G₀ w₅ u₅).mpr hG0_w5u5
        have hmem2 : w₁ ∈ (G₀.neighborFinset w₅).erase u₅ := by
          rw [Finset.mem_erase, (hother_G0 w₅ hw5_2 hw5_4 hw5_1 hw5_5).1, SimpleGraph.mem_neighborFinset]
          exact ⟨hw1_u5, hw1w5.symm⟩
        have hc : S₂.card = G.degree w₅ - 2 := by
          dsimp only [S₂]
          rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1,
            SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 w₅ hw5_2 hw5_4 hw5_1 hw5_5).2]
          omega
        omega
      rw [Finset.card_union_of_disjoint hdisj]; omega
    · have hnot : w₅ ∉ (G₀.neighborFinset w₁).erase u₁ := by
        rw [Finset.mem_erase, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).1, SimpleGraph.mem_neighborFinset]
        exact fun h => hw1w5 h.2
      have h1 : 2 ≤ S₁.card := by
        have hc : S₁.card = G.degree w₁ - 1 := by
          dsimp only [S₁]
          rw [Finset.erase_eq_of_notMem hnot,
            Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ w₁ u₁).mpr hG0_w1u1),
            SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).2]
        omega
      exact le_trans h1 (Finset.card_le_card Finset.subset_union_left)
  have hN_Q : ∀ v, v ∉ Q → ∀ q ∈ Q, G₀.Adj v q →
      (v ∈ S₁ ∧ q = w₁) ∨ (v = x₇ ∧ q = x₀) ∨ (v ∈ S₂ ∧ q = w₅) ∨ (v = x₇ ∧ q = x₆) := by
    intro v hvQ q hq hvq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq <;> rw [hq] at hvq ⊢
    · exact Or.inl ⟨Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
        Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
        (SimpleGraph.mem_neighborFinset G₀ w₁ v).mpr hvq.symm⟩⟩, rfl⟩
    · exfalso
      have hvu : G.Adj u₁ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ u₁ v).mpr hvq.symm
        rw [(hother_G0 u₁ hu1_2 hu1_4 hu1_1 hu1_5).1, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hNu1 v).mp hvu with rfl | rfl <;> exact hvQ (by simp [Q])
    · exfalso
      have hv1 : v ≠ x₂ ∧ G.Adj x₁ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₁ v).mpr hvq.symm
        rw [hnf1_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN1 v).mp hv1.2 with rfl | rfl | rfl
      · exact hvQ (by simp [Q])
      · exact hv1.1 rfl
      · exact hvQ (by simp [Q])
    · have hv0 : G.Adj x₀ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₀ v).mpr hvq.symm
        rw [(hother_G0 x₀ hx02 hx04 h01.ne hx05).1, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN0 v).mp hv0 with rfl | rfl
      · exact (hvQ (by simp [Q])).elim
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
        Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
        (SimpleGraph.mem_neighborFinset G₀ w₅ v).mpr hvq.symm⟩⟩, rfl⟩))
    · exfalso
      have hvu : G.Adj u₅ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ u₅ v).mpr hvq.symm
        rw [(hother_G0 u₅ hu5_2 hu5_4 hu5_1 hu5_5).1, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hNu5 v).mp hvu with rfl | rfl <;> exact hvQ (by simp [Q])
    · exfalso
      have hv5 : v ≠ x₄ ∧ G.Adj x₅ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₅ v).mpr hvq.symm
        rw [hnf5_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN5 v).mp hv5.2 with rfl | rfl | rfl
      · exact hv5.1 rfl
      · exact hvQ (by simp [Q])
      · exact hvQ (by simp [Q])
    · have hv6 : G.Adj x₆ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₆ v).mpr hvq.symm
        rw [(hother_G0 x₆ hx26.symm hx46.symm hx16.symm h56.ne.symm).1, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN6 v).mp hv6 with rfl | rfl
      · exact (hvQ (by simp [Q])).elim
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let G' := induceAddEdges G₀ Q E
  have hdeg_7 : G'.degree ⟨x₇, hx7Q⟩ = G.degree x₇ - 2 + S.card := by
    rw [induceAddEdges_deg_star_center G₀ Q S x₇ hx7Q hx7S hS_G0]
    have hsd : G₀.neighborFinset x₇ \ Q = ((G₀.neighborFinset x₇).erase x₀).erase x₆ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), fun h => hzQ (by rw [h]; simp [Q]), hz⟩
      · rintro ⟨hz6, hz0, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q x₇ hx7Q z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · exact hx7S (Finset.mem_union_left S₂ h)
        · exact hz0 rfl
        · exact hx7S (Finset.mem_union_right S₁ h)
        · exact hz6 rfl
    rw [hsd, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx06.symm, (SimpleGraph.mem_neighborFinset G₀ x₇ x₆).mpr hG0_67.symm⟩),
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ x₇ x₀).mpr hG0_07.symm),
      SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 x₇ hx27.symm hx47.symm hx17.symm hx57.symm).2]
    omega
  have hdeg_7_ge3 : 3 ≤ G'.degree ⟨x₇, hx7Q⟩ := by rw [hdeg_7]; omega
  have hdeg_S_both : ∀ (y : Fin n) (hyQ : y ∉ Q), y ∈ S₁ → y ∈ S₂ → G'.degree ⟨y, hyQ⟩ = G.degree y - 1 := by
    intro y hyQ hy1 hy2
    rw [induceAddEdges_deg_star_leaf G₀ Q S x₇ y hx7Q hx7S hyQ (Finset.mem_union_left S₂ hy1) (hS1_G0 y hy1).2.2.2.2]
    have hyw1 : G₀.Adj y w₁ := ((SimpleGraph.mem_neighborFinset G₀ w₁ y).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy1).2).2).symm
    have hyw5 : G₀.Adj y w₅ := ((SimpleGraph.mem_neighborFinset G₀ w₅ y).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy2).2).2).symm
    have hsd : G₀.neighborFinset y \ Q = ((G₀.neighborFinset y).erase w₁).erase w₅ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), fun h => hzQ (by rw [h]; simp [Q]), hz⟩
      · rintro ⟨hzw5, hzw1, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q y hyQ z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact hzw1 rfl
        · exact (hS1_G0 y hy1).2.2.2.1 h
        · exact hzw5 rfl
        · exact (hS1_G0 y hy1).2.2.2.1 h
    have hdeg_y : G₀.degree y = G.degree y :=
      (hother_G0 y (hS1_G0 y hy1).2.1 (hS1_G0 y hy1).2.2.1
        (fun h => hyQ (by rw [h]; simp [Q])) (fun h => hyQ (by rw [h]; simp [Q]))).2
    have hdy3 : 3 ≤ G.degree y := hno_y2 y ((hS1_iff y).mp hy1).2.2 ((hS2_iff y).mp hy2).2.2
    rw [hsd, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw15.symm, (SimpleGraph.mem_neighborFinset G₀ y w₅).mpr hyw5⟩),
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ y w₁).mpr hyw1),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg_y]
    omega
  have hdeg_S_only1 : ∀ (y : Fin n) (hyQ : y ∉ Q), y ∈ S₁ → y ∉ S₂ → G'.degree ⟨y, hyQ⟩ = G.degree y := by
    intro y hyQ hy1 hy2
    rw [induceAddEdges_deg_star_leaf G₀ Q S x₇ y hx7Q hx7S hyQ (Finset.mem_union_left S₂ hy1) (hS1_G0 y hy1).2.2.2.2]
    have hyw1 : G₀.Adj y w₁ := ((SimpleGraph.mem_neighborFinset G₀ w₁ y).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy1).2).2).symm
    have hsd : G₀.neighborFinset y \ Q = (G₀.neighborFinset y).erase w₁ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
      · rintro ⟨hzw1, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q y hyQ z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hzw1 rfl
        · exact (hS1_G0 y hy1).2.2.2.1 h
        · exact hy2 h
        · exact (hS1_G0 y hy1).2.2.2.1 h
    have hdeg_y : G₀.degree y = G.degree y :=
      (hother_G0 y (hS1_G0 y hy1).2.1 (hS1_G0 y hy1).2.2.1
        (fun h => hyQ (by rw [h]; simp [Q])) (fun h => hyQ (by rw [h]; simp [Q]))).2
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ y w₁).mpr hyw1),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg_y]
    have := hLW.1 y; omega
  have hdeg_S_only2 : ∀ (y : Fin n) (hyQ : y ∉ Q), y ∉ S₁ → y ∈ S₂ → G'.degree ⟨y, hyQ⟩ = G.degree y := by
    intro y hyQ hy1 hy2
    rw [induceAddEdges_deg_star_leaf G₀ Q S x₇ y hx7Q hx7S hyQ (Finset.mem_union_right S₁ hy2) (hS2_G0 y hy2).2.2.2.2]
    have hyw5 : G₀.Adj y w₅ := ((SimpleGraph.mem_neighborFinset G₀ w₅ y).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy2).2).2).symm
    have hsd : G₀.neighborFinset y \ Q = (G₀.neighborFinset y).erase w₅ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
      · rintro ⟨hzw5, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q y hyQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact hy1 h
        · exact (hS2_G0 y hy2).2.2.2.1 h
        · exact hzw5 rfl
        · exact (hS2_G0 y hy2).2.2.2.1 h
    have hdeg_y : G₀.degree y = G.degree y :=
      (hother_G0 y (hS2_G0 y hy2).2.1 (hS2_G0 y hy2).2.2.1
        (fun h => hyQ (by rw [h]; simp [Q])) (fun h => hyQ (by rw [h]; simp [Q]))).2
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ y w₅).mpr hyw5),
      SimpleGraph.card_neighborFinset_eq_degree, hdeg_y]
    have := hLW.1 y; omega
  have hdeg_other : ∀ (v : Fin n) (hvQ : v ∉ Q), v ≠ x₇ → v ∉ S → G'.degree ⟨v, hvQ⟩ = G₀.degree v := by
    intro v hvQ hv7 hvS
    rw [induceAddEdges_deg_star_other G₀ Q S x₇ v hvQ hv7 hvS]
    have hsd : G₀.neighborFinset v \ Q = G₀.neighborFinset v := by
      ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
      intro hz hzQ
      rcases hN_Q v hvQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hvS (Finset.mem_union_left S₂ h)
      · exact hv7 h
      · exact hvS (Finset.mem_union_right S₁ h)
      · exact hv7 h
    rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
  have hinter_uniq : ∀ y₁ y₂, y₁ ∈ S₁ → y₁ ∈ S₂ → y₂ ∈ S₁ → y₂ ∈ S₂ → y₁ = y₂ := by
    intro y₁ y₂ h11 h12' h21 h22'
    by_contra hne'
    exact h4c ((hS1_iff y₁).mp h11).2.2 ((hS2_iff y₁).mp h12').2.2.symm
      ((hS2_iff y₂).mp h22').2.2 ((hS1_iff y₂).mp h21).2.2.symm hw15 hne'
  have hdeg_ge_G_nonboth : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x₂ → v.1 ≠ x₄ → ¬(v.1 ∈ S₁ ∧ v.1 ∈ S₂) → G.degree v.1 ≤ G'.degree v := by
    intro v hv2 hv4 hnb
    by_cases hv7 : v.1 = x₇
    · rw [show v = ⟨x₇, hx7Q⟩ from Subtype.ext hv7, hdeg_7]; dsimp only; omega
    by_cases h1 : v.1 ∈ S₁
    · have h2 : v.1 ∉ S₂ := fun h => hnb ⟨h1, h⟩
      rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_S_only1 v.1 v.2 h1 h2]
    by_cases h2 : v.1 ∈ S₂
    · rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_S_only2 v.1 v.2 h1 h2]
    · have hvS : v.1 ∉ S := fun h => by rcases Finset.mem_union.mp h with h | h; exact h1 h; exact h2 h
      rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_other v.1 v.2 hv7 hvS,
        (hother_G0 v.1 hv2 hv4 (fun h => v.2 (by rw [h]; simp [Q])) (fun h => v.2 (by rw [h]; simp [Q]))).2]
  have hmin' : ∀ v : {x : Fin n // x ∉ Q}, 2 ≤ G'.degree v := by
    intro v
    by_cases hv2 : v.1 = x₂
    · rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_other v.1 v.2 (hv2 ▸ hx27) (hv2 ▸ hx2S), hv2, hd2_G0]
    by_cases hv4 : v.1 = x₄
    · rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_other v.1 v.2 (hv4 ▸ hx47) (hv4 ▸ hx4S), hv4, hd4_G0]
    by_cases hboth : v.1 ∈ S₁ ∧ v.1 ∈ S₂
    · rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_S_both v.1 v.2 hboth.1 hboth.2]
      have := hno_y2 v.1 ((hS1_iff v.1).mp hboth.1).2.2 ((hS2_iff v.1).mp hboth.2).2.2; omega
    · have := hLW.1 v.1; have := hdeg_ge_G_nonboth v hv2 hv4 hboth; omega
  have hx2_uniq : ∀ z : {x : Fin n // x ∉ Q}, G'.Adj ⟨x₂, hx2Q⟩ z → G'.degree z = 2 → z = ⟨x₄, hx4Q⟩ := by
    intro z h2z hdz
    rcases h2z with hG0 | ⟨_, hE⟩
    · rcases (hN2_G0 z.1).mp hG0 with hz | hz
      · have hz3 : z.1 = x₃ := hz
        by_cases hboth : z.1 ∈ S₁ ∧ z.1 ∈ S₂
        · exfalso; have := ((hS1_iff z.1).mp hboth.1).2.2; rw [hz3] at this
          exact h5c h12 h23 this.symm hu1w1.symm h1u1.symm
            (by simp [h12.ne, hx13, hw1_1.symm, hu1_1.symm, h23.ne, hw1_2.symm, hu1_2.symm, hw1_3.symm, hu1_3.symm, hw1_u1])
        · have := hdeg_ge_G_nonboth z (hz3 ▸ h23.ne.symm) (hz3 ▸ h34.ne) hboth; rw [hz3] at this; omega
      · exact Subtype.ext hz
    · rw [Finset.mem_image] at hE; obtain ⟨s, hs, heq⟩ := hE
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨_, h⟩
      · dsimp only at h; exact (hx27 h.symm).elim
      · dsimp only at h; exact (hx2S (h ▸ hs)).elim
  have hx4_uniq : ∀ z : {x : Fin n // x ∉ Q}, G'.Adj ⟨x₄, hx4Q⟩ z → G'.degree z = 2 → z = ⟨x₂, hx2Q⟩ := by
    intro z h4z hdz
    rcases h4z with hG0 | ⟨_, hE⟩
    · rcases (hN4_G0 z.1).mp hG0 with hz | hz
      · have hz3 : z.1 = x₃ := hz
        by_cases hboth : z.1 ∈ S₁ ∧ z.1 ∈ S₂
        · exfalso; have := ((hS1_iff z.1).mp hboth.1).2.2; rw [hz3] at this
          exact h5c h12 h23 this.symm hu1w1.symm h1u1.symm
            (by simp [h12.ne, hx13, hw1_1.symm, hu1_1.symm, h23.ne, hw1_2.symm, hu1_2.symm, hw1_3.symm, hu1_3.symm, hw1_u1])
        · have := hdeg_ge_G_nonboth z (hz3 ▸ h23.ne.symm) (hz3 ▸ h34.ne) hboth; rw [hz3] at this; omega
      · exact Subtype.ext hz
    · rw [Finset.mem_image] at hE; obtain ⟨s, hs, heq⟩ := hE
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨_, h⟩
      · dsimp only at h; exact (hx47 h.symm).elim
      · dsimp only at h; exact (hx4S (h ▸ hs)).elim
  have hLW' : IsLamWei G' := by
    by_cases hex : ∃ y₀, y₀ ∈ S₁ ∧ y₀ ∈ S₂
    · obtain ⟨y₀, hy01, hy02⟩ := hex
      have hy0Q : y₀ ∉ Q := (hS1_G0 y₀ hy01).1
      apply isLamWei_of_two_P2_deg2 (p₁ := ⟨x₂, hx2Q⟩) (p₂ := ⟨x₄, hx4Q⟩) (q := ⟨y₀, hy0Q⟩) hmin' hx2_uniq hx4_uniq
      · intro hdy0' a b hya hyb hda hdb
        have hdy0_3 : G.degree y₀ = 3 := by
          rw [hdeg_S_both y₀ hy0Q hy01 hy02] at hdy0'
          have := hno_y2 y₀ ((hS1_iff y₀).mp hy01).2.2 ((hS2_iff y₀).mp hy02).2.2; omega
        obtain ⟨z₀, _, _, _, hNy0⟩ := exists_third_neighbor_of_deg3 hdy0_3
          ((hS1_iff y₀).mp hy01).2.2.symm ((hS2_iff y₀).mp hy02).2.2.symm hw15
        have huniq : ∀ z : {x : Fin n // x ∉ Q}, G'.Adj ⟨y₀, hy0Q⟩ z → G'.degree z = 2 → z.1 = z₀ := by
          intro z hyz hdz
          rcases hyz with hG0 | ⟨_, hE⟩
          · have hG : G.Adj y₀ z.1 := by
              have := (SimpleGraph.mem_neighborFinset G₀ y₀ z.1).mpr hG0
              rw [(hother_G0 y₀ (hS1_G0 y₀ hy01).2.1 (hS1_G0 y₀ hy01).2.2.1
                (fun h => hy0Q (by rw [h]; simp [Q])) (fun h => hy0Q (by rw [h]; simp [Q]))).1,
                SimpleGraph.mem_neighborFinset] at this; exact this
            rcases (hNy0 z.1).mp hG with hz | hz | hz
            · exact (z.2 (by rw [hz]; simp [Q])).elim
            · exact (z.2 (by rw [hz]; simp [Q])).elim
            · exact hz
          · rw [Finset.mem_image] at hE; obtain ⟨s, _, heq⟩ := hE
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h, _⟩ | ⟨h, _⟩
            · dsimp only at h; exact ((hS1_G0 y₀ hy01).2.2.2.1 h.symm).elim
            · exfalso; rw [show z = ⟨x₇, hx7Q⟩ from Subtype.ext h.symm] at hdz; omega
        exact Subtype.ext ((huniq a hya hda).trans (huniq b hyb hdb).symm)
      · intro u v hu2 hu4 huy hv2 hv4 hvy huv hdu hdv
        have hu_2 : u.1 ≠ x₂ := fun h => hu2 (Subtype.ext h)
        have hu_4 : u.1 ≠ x₄ := fun h => hu4 (Subtype.ext h)
        have hv_2 : v.1 ≠ x₂ := fun h => hv2 (Subtype.ext h)
        have hv_4 : v.1 ≠ x₄ := fun h => hv4 (Subtype.ext h)
        have hu_nb : ¬(u.1 ∈ S₁ ∧ u.1 ∈ S₂) := fun h => huy (Subtype.ext (hinter_uniq u.1 y₀ h.1 h.2 hy01 hy02))
        have hv_nb : ¬(v.1 ∈ S₁ ∧ v.1 ∈ S₂) := fun h => hvy (Subtype.ext (hinter_uniq v.1 y₀ h.1 h.2 hy01 hy02))
        have hu7 : u.1 ≠ x₇ := fun h => by rw [show u = ⟨x₇, hx7Q⟩ from Subtype.ext h] at hdu; omega
        have hv7 : v.1 ≠ x₇ := fun h => by rw [show v = ⟨x₇, hx7Q⟩ from Subtype.ext h] at hdv; omega
        rcases huv with hG0 | ⟨_, hE⟩
        · have hG : G.Adj u.1 v.1 := by
            have := (SimpleGraph.mem_neighborFinset G₀ u.1 v.1).mpr hG0
            rw [(hother_G0 u.1 hu_2 hu_4 (fun h => u.2 (by rw [h]; simp [Q])) (fun h => u.2 (by rw [h]; simp [Q]))).1,
              SimpleGraph.mem_neighborFinset] at this; exact this
          have hduG : G.degree u.1 = 2 := by have := hLW.1 u.1; have := hdeg_ge_G_nonboth u hu_2 hu_4 hu_nb; omega
          have hdvG : G.degree v.1 = 2 := by have := hLW.1 v.1; have := hdeg_ge_G_nonboth v hv_2 hv_4 hv_nb; omega
          exact hind u.1 v.1 hG hduG hdvG
        · rw [Finset.mem_image] at hE; obtain ⟨_, _, heq⟩ := hE
          rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩; exact hu7 h.symm; exact hv7 h.symm
    · push Not at hex
      apply isLamWei_of_two_P2_deg2 (p₁ := ⟨x₂, hx2Q⟩) (p₂ := ⟨x₄, hx4Q⟩) (q := ⟨x₂, hx2Q⟩) hmin' hx2_uniq hx4_uniq
        (fun _ a b ha hb hda hdb => (hx2_uniq a ha hda).trans (hx2_uniq b hb hdb).symm)
      intro u v hu2 hu4 _ hv2 hv4 _ huv hdu hdv
      have hu_2 : u.1 ≠ x₂ := fun h => hu2 (Subtype.ext h)
      have hu_4 : u.1 ≠ x₄ := fun h => hu4 (Subtype.ext h)
      have hv_2 : v.1 ≠ x₂ := fun h => hv2 (Subtype.ext h)
      have hv_4 : v.1 ≠ x₄ := fun h => hv4 (Subtype.ext h)
      have hu_nb : ¬(u.1 ∈ S₁ ∧ u.1 ∈ S₂) := fun h => hex u.1 h.1 h.2
      have hv_nb : ¬(v.1 ∈ S₁ ∧ v.1 ∈ S₂) := fun h => hex v.1 h.1 h.2
      have hu7 : u.1 ≠ x₇ := fun h => by rw [show u = ⟨x₇, hx7Q⟩ from Subtype.ext h] at hdu; omega
      have hv7 : v.1 ≠ x₇ := fun h => by rw [show v = ⟨x₇, hx7Q⟩ from Subtype.ext h] at hdv; omega
      rcases huv with hG0 | ⟨_, hE⟩
      · have hG : G.Adj u.1 v.1 := by
          have := (SimpleGraph.mem_neighborFinset G₀ u.1 v.1).mpr hG0
          rw [(hother_G0 u.1 hu_2 hu_4 (fun h => u.2 (by rw [h]; simp [Q])) (fun h => u.2 (by rw [h]; simp [Q]))).1,
            SimpleGraph.mem_neighborFinset] at this; exact this
        have hduG : G.degree u.1 = 2 := by have := hLW.1 u.1; have := hdeg_ge_G_nonboth u hu_2 hu_4 hu_nb; omega
        have hdvG : G.degree v.1 = 2 := by have := hLW.1 v.1; have := hdeg_ge_G_nonboth v hv_2 hv_4 hv_nb; omega
        exact hind u.1 v.1 hG hduG hdvG
      · rw [Finset.mem_image] at hE; obtain ⟨_, _, heq⟩ := hE
        rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩; exact hu7 h.symm; exact hv7 h.symm
  have hleG0 : 2 * totalDominationNumber G₀ ≤ n :=
    close_by_double_fourPath ih hG0_w1u1 hG0_u1x1 hG0_x10 hG0_w5u5 hG0_u5x5 hG0_x56 hQ8 E
      (fun a b _ hE => by
        rw [Finset.mem_image] at hE; obtain ⟨z, hz, heq⟩ := hE
        rw [Sym2.eq_iff] at heq
        rcases Finset.mem_union.mp hz with hz1 | hz2
        · have hzw : G₀.Adj w₁ z := (SimpleGraph.mem_neighborFinset G₀ w₁ z).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz1).2).2
          rcases heq with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · exact Or.inr (Or.inl ⟨ha ▸ hG0_07, hb ▸ hzw⟩)
          · exact Or.inl ⟨ha ▸ hzw, hb ▸ hG0_07⟩
        · have hzw : G₀.Adj w₅ z := (SimpleGraph.mem_neighborFinset G₀ w₅ z).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz2).2).2
          rcases heq with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · exact Or.inr (Or.inr (Or.inr ⟨ha ▸ hG0_67, hb ▸ hzw⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨ha ▸ hzw, hb ▸ hG0_67⟩))) hLW'
  exact le_trans (Nat.mul_le_mul_left 2 hle0) hleG0

/-- Girth ≥ 10, alternating Case B2(d): `10 ≤ t`. Closed by double 4-path
`(w₁-u₁-x₁-x₀, w₅-u₅-x₅-x₆)` in `claim3Graph G x₂ x₄ x₁ x₅` with two-star centered at
`x_last` and `x₇`. -/
private lemma girth7_alt_diffW_ge10 {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hind : IsIndepS2 G)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 10 ≤ t')
    {x_last x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ u₁ u₅ w₁ w₅ : Fin n}
    (hl0 : G.Adj x_last x₀) (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃)
    (h34 : G.Adj x₃ x₄) (h45 : G.Adj x₄ x₅) (h56 : G.Adj x₅ x₆) (h67 : G.Adj x₆ x₇)
    (hnd9 : ([x_last, x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] : List (Fin n)).Nodup)
    (hd0 : G.degree x₀ = 2) (hd2 : G.degree x₂ = 2) (hd4 : G.degree x₄ = 2) (hd6 : G.degree x₆ = 2)
    (hu1_0 : u₁ ≠ x₀) (hu1_2 : u₁ ≠ x₂) (h1u1 : G.Adj x₁ u₁)
    (hu5_4 : u₅ ≠ x₄) (hu5_6 : u₅ ≠ x₆) (h5u5 : G.Adj x₅ u₅)
    (hN1 : ∀ z, G.Adj x₁ z ↔ z = x₀ ∨ z = x₂ ∨ z = u₁)
    (hN5 : ∀ z, G.Adj x₅ z ↔ z = x₄ ∨ z = x₆ ∨ z = u₅)
    (hdu1 : G.degree u₁ = 2) (hdu5 : G.degree u₅ = 2)
    (hw1_1 : w₁ ≠ x₁) (hw5_5 : w₅ ≠ x₅)
    (hu1w1 : G.Adj u₁ w₁) (hu5w5 : G.Adj u₅ w₅)
    (hNu1 : ∀ z, G.Adj u₁ z ↔ z = x₁ ∨ z = w₁)
    (hNu5 : ∀ z, G.Adj u₅ z ↔ z = x₅ ∨ z = w₅) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b d : Fin n}, G.Adj a b → G.Adj b d → G.Adj d a → False :=
    fun hab hbd hda => no_triangle_of_girth_ge4 (by omega) hshort hab hbd hda
  have h4c : ∀ {a b d e : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b ≠ e → False :=
    fun hab hbd hde hea had hbe => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbd hde hea had hbe
  have h5c : ∀ {a b d e f : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f a →
      ([a, b, d, e, f] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfa hnd => no_fiveCycle_nodup (by omega) hshort hab hbd hde hef hfa hnd
  have h6c : ∀ {a b d e f g : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f g → G.Adj g a →
      ([a, b, d, e, f, g] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfg hga hnd => no_sixCycle_nodup (by omega) hshort hab hbd hde hef hfg hga hnd
  have h7c : ∀ {a b d e f g h : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f g → G.Adj g h → G.Adj h a →
      ([a, b, d, e, f, g, h] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfg hgh hha hnd => no_sevenCycle_nodup (by omega) hshort hab hbd hde hef hfg hgh hha hnd
  have h8c : ∀ {a b d e f g h k : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f g → G.Adj g h → G.Adj h k → G.Adj k a →
      ([a, b, d, e, f, g, h, k] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfg hgh hhk hka hnd => no_eightCycle_nodup (by omega) hshort hab hbd hde hef hfg hgh hhk hka hnd
  have h9c : ∀ {a b d e f g h k m : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f g → G.Adj g h → G.Adj h k → G.Adj k m → G.Adj m a →
      ([a, b, d, e, f, g, h, k, m] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfg hgh hhk hkm hma hnd => no_nineCycle_nodup (by omega) hshort hab hbd hde hef hfg hgh hhk hkm hma hnd
  have hne : ∀ i j : Fin 9, i ≠ j →
      ([x_last, x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] : List (Fin n))[i.1] ≠
      ([x_last, x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] : List (Fin n))[j.1] := fun i j hij h =>
    hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd9).mp h))
  have hxl1 : x_last ≠ x₁ := hne 0 2 (by decide)
  have hxl2 : x_last ≠ x₂ := hne 0 3 (by decide)
  have hxl3 : x_last ≠ x₃ := hne 0 4 (by decide)
  have hxl4 : x_last ≠ x₄ := hne 0 5 (by decide)
  have hxl5 : x_last ≠ x₅ := hne 0 6 (by decide)
  have hxl6 : x_last ≠ x₆ := hne 0 7 (by decide)
  have hxl7 : x_last ≠ x₇ := hne 0 8 (by decide)
  have hx02 : x₀ ≠ x₂ := hne 1 3 (by decide)
  have hx03 : x₀ ≠ x₃ := hne 1 4 (by decide)
  have hx04 : x₀ ≠ x₄ := hne 1 5 (by decide)
  have hx05 : x₀ ≠ x₅ := hne 1 6 (by decide)
  have hx06 : x₀ ≠ x₆ := hne 1 7 (by decide)
  have hx07 : x₀ ≠ x₇ := hne 1 8 (by decide)
  have hx13 : x₁ ≠ x₃ := hne 2 4 (by decide)
  have hx14 : x₁ ≠ x₄ := hne 2 5 (by decide)
  have hx15 : x₁ ≠ x₅ := hne 2 6 (by decide)
  have hx16 : x₁ ≠ x₆ := hne 2 7 (by decide)
  have hx17 : x₁ ≠ x₇ := hne 2 8 (by decide)
  have hx24 : x₂ ≠ x₄ := hne 3 5 (by decide)
  have hx25 : x₂ ≠ x₅ := hne 3 6 (by decide)
  have hx26 : x₂ ≠ x₆ := hne 3 7 (by decide)
  have hx27 : x₂ ≠ x₇ := hne 3 8 (by decide)
  have hx35 : x₃ ≠ x₅ := hne 4 6 (by decide)
  have hx36 : x₃ ≠ x₆ := hne 4 7 (by decide)
  have hx37 : x₃ ≠ x₇ := hne 4 8 (by decide)
  have hx46 : x₄ ≠ x₆ := hne 5 7 (by decide)
  have hx47 : x₄ ≠ x₇ := hne 5 8 (by decide)
  have hx57 : x₅ ≠ x₇ := hne 6 8 (by decide)
  have hdl : 3 ≤ G.degree x_last := by have := hLW.1 x_last; have := hind x₀ x_last hl0.symm hd0; omega
  have hd1 : 3 ≤ G.degree x₁ := by have := hLW.1 x₁; have := hind x₀ x₁ h01 hd0; omega
  have hd3 : 3 ≤ G.degree x₃ := by have := hLW.1 x₃; have := hind x₂ x₃ h23 hd2; omega
  have hd5 : 3 ≤ G.degree x₅ := by have := hLW.1 x₅; have := hind x₄ x₅ h45 hd4; omega
  have hd7 : 3 ≤ G.degree x₇ := by have := hLW.1 x₇; have := hind x₆ x₇ h67 hd6; omega
  have hdw1 : 3 ≤ G.degree w₁ := by have := hLW.1 w₁; have := hind u₁ w₁ hu1w1 hdu1; omega
  have hdw5 : 3 ≤ G.degree w₅ := by have := hLW.1 w₅; have := hind u₅ w₅ hu5w5 hdu5; omega
  have hN0 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x_last := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
    have : t = x_last := by rcases (hiff x_last).mp hl0.symm with h | h; exact (hxl1 h).elim; exact h.symm
    subst this; exact hiff
  have hN2 : ∀ z, G.Adj x₂ z ↔ z = x₃ ∨ z = x₁ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd2 h23
    have : t = x₁ := by rcases (hiff x₁).mp h12.symm with h | h; exact (hx13 h).elim; exact h.symm
    subst this; exact hiff
  have hN4 : ∀ z, G.Adj x₄ z ↔ z = x₃ ∨ z = x₅ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd4 h34.symm
    have : t = x₅ := by rcases (hiff x₅).mp h45 with h | h; exact (hx35 h.symm).elim; exact h.symm
    subst this; exact hiff
  have hN6 : ∀ z, G.Adj x₆ z ↔ z = x₅ ∨ z = x₇ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd6 h56.symm
    have : t = x₇ := by rcases (hiff x₇).mp h67 with h | h; exact (hx57 h.symm).elim; exact h.symm
    subst this; exact hiff
  have hu1_l : u₁ ≠ x_last := ne_of_deg_ne G (by omega)
  have hu1_1 : u₁ ≠ x₁ := h1u1.ne.symm
  have hu1_3 : u₁ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hu1_5 : u₁ ≠ x₅ := ne_of_deg_ne G (by omega)
  have hu1_7 : u₁ ≠ x₇ := ne_of_deg_ne G (by omega)
  have hu1_4 : u₁ ≠ x₄ := fun h => by subst h; rcases (hN4 x₁).mp h1u1.symm with h | h; exact hx13 h; exact hx15 h
  have hu1_6 : u₁ ≠ x₆ := fun h => by subst h; rcases (hN6 x₁).mp h1u1.symm with h | h; exact hx15 h; exact hx17 h
  have hu5_l : u₅ ≠ x_last := ne_of_deg_ne G (by omega)
  have hu5_5 : u₅ ≠ x₅ := h5u5.ne.symm
  have hu5_1 : u₅ ≠ x₁ := ne_of_deg_ne G (by omega)
  have hu5_3 : u₅ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hu5_7 : u₅ ≠ x₇ := ne_of_deg_ne G (by omega)
  have hu5_0 : u₅ ≠ x₀ := fun h => by subst h; rcases (hN0 x₅).mp h5u5.symm with h | h; exact hx15.symm h; exact hxl5.symm h
  have hu5_2 : u₅ ≠ x₂ := fun h => by subst h; rcases (hN2 x₅).mp h5u5.symm with h | h; exact hx35.symm h; exact hx15.symm h
  have hu15 : u₁ ≠ u₅ := fun h =>
    h6c h12 h23 h34 h45 h5u5 (h ▸ h1u1.symm)
      (by simp [h12.ne, hx13, hx14, hx15, hu5_1.symm, h23.ne, hx24, hx25, hu5_2.symm,
        h34.ne, hx35, hu5_3.symm, h45.ne, hu5_4.symm, hu5_5.symm])
  have hw1_0 : w₁ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw1_2 : w₁ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hw1_4 : w₁ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hw1_6 : w₁ ≠ x₆ := ne_of_deg_ne G (by omega)
  have hw1_u1 : w₁ ≠ u₁ := hu1w1.ne.symm
  have hw1_u5 : w₁ ≠ u₅ := ne_of_deg_ne G (by omega)
  have hw1_l : w₁ ≠ x_last := fun h => h4c hl0 h01 h1u1 (h ▸ hu1w1) hxl1 hu1_0.symm
  have hw1_3 : w₁ ≠ x₃ := fun h => h4c h12 h23 (h ▸ hu1w1.symm) h1u1.symm hx13 hu1_2.symm
  have hw1_5 : w₁ ≠ x₅ := fun h =>
    h6c h12 h23 h34 h45 (h ▸ hu1w1.symm) h1u1.symm
      (by simp [h12.ne, hx13, hx14, hx15, hu1_1.symm, h23.ne, hx24, hx25, hu1_2.symm,
        h34.ne, hx35, hu1_3.symm, h45.ne, hu1_4.symm, hu1_5.symm])
  have hw1_7 : w₁ ≠ x₇ := fun h =>
    h8c h12 h23 h34 h45 h56 h67 (h ▸ hu1w1.symm) h1u1.symm
      (by simp [h12.ne, hx13, hx14, hx15, hx16, hx17, hu1_1.symm, h23.ne, hx24, hx25, hx26, hx27, hu1_2.symm,
        h34.ne, hx35, hx36, hx37, hu1_3.symm, h45.ne, hx46, hx47, hu1_4.symm, h56.ne, hx57, hu1_5.symm,
        h67.ne, hu1_6.symm, hu1_7.symm])
  have hw5_0 : w₅ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw5_2 : w₅ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hw5_4 : w₅ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hw5_6 : w₅ ≠ x₆ := ne_of_deg_ne G (by omega)
  have hw5_u5 : w₅ ≠ u₅ := hu5w5.ne.symm
  have hw5_u1 : w₅ ≠ u₁ := ne_of_deg_ne G (by omega)
  have hw5_3 : w₅ ≠ x₃ := fun h => h4c h34 h45 h5u5 (h ▸ hu5w5) hx35 hu5_4.symm
  have hw5_7 : w₅ ≠ x₇ := fun h => h4c h56 h67 (h ▸ hu5w5.symm) h5u5.symm hx57 hu5_6.symm
  have hw5_1 : w₅ ≠ x₁ := fun h =>
    h6c h12 h23 h34 h45 h5u5 (h ▸ hu5w5)
      (by simp [h12.ne, hx13, hx14, hx15, hu5_1.symm, h23.ne, hx24, hx25, hu5_2.symm,
        h34.ne, hx35, hu5_3.symm, h45.ne, hu5_4.symm, hu5_5.symm])
  have hw5_l : w₅ ≠ x_last := fun h =>
    h8c hl0 h01 h12 h23 h34 h45 h5u5 (h ▸ hu5w5)
      (by simp [hl0.ne, hxl1, hxl2, hxl3, hxl4, hxl5, hu5_l.symm, h01.ne, hx02, hx04, hx05, hu5_0.symm,
        h12.ne, hx13, hx14, hx15, hu5_1.symm, h23.ne, hx24, hx25, hu5_2.symm, h34.ne, hx35, hu5_3.symm,
        h45.ne, hu5_4.symm, hu5_5.symm, hx03])
  have hw15 : w₁ ≠ w₅ := fun h =>
    h8c h12 h23 h34 h45 h5u5 hu5w5 (h ▸ hu1w1.symm) h1u1.symm
      (by simp [h12.ne, hx13, hx14, hx15, hu5_1.symm, hw5_1.symm, hu1_1.symm, h23.ne, hx24, hx25, hu5_2.symm, hw5_2.symm, hu1_2.symm,
        h34.ne, hx35, hu5_3.symm, hw5_3.symm, hu1_3.symm, h45.ne, hu5_4.symm, hw5_4.symm, hu1_4.symm,
        hu5_5.symm, hw5_5.symm, hu1_5.symm, hw5_u5.symm, hu15.symm, hw5_u1])
  have hnw15 : ¬G.Adj w₁ w₅ := fun h =>
    h9c h12 h23 h34 h45 h5u5 hu5w5 h.symm hu1w1.symm h1u1.symm
      (by simp [h12.ne, hx13, hx14, hx15, hu5_1.symm, hw5_1.symm, hw1_1.symm, hu1_1.symm,
        h23.ne, hx24, hx25, hu5_2.symm, hw5_2.symm, hw1_2.symm, hu1_2.symm,
        h34.ne, hx35, hu5_3.symm, hw5_3.symm, hw1_3.symm, hu1_3.symm,
        h45.ne, hu5_4.symm, hw5_4.symm, hw1_4.symm, hu1_4.symm,
        hu5_5.symm, hw5_5.symm, hw1_5.symm, hu1_5.symm,
        hw5_u5.symm, hw1_u5.symm, hu15.symm, hw15.symm, hw5_u1, hw1_u1])
  have hnw1_l : ¬G.Adj w₁ x_last := fun h =>
    h5c hl0 h01 h1u1 hu1w1 h
      (by simp [hl0.ne, hxl1, hu1_l.symm, hw1_l.symm, h01.ne, hu1_0.symm, hw1_0.symm, hu1_1.symm, hw1_1.symm, hw1_u1.symm])
  have hnw5_l : ¬G.Adj w₅ x_last := fun h =>
    h9c hl0 h01 h12 h23 h34 h45 h5u5 hu5w5 h
      (by simp [hl0.ne, hxl1, hxl2, hxl3, hxl4, hxl5, hu5_l.symm, hw5_l.symm,
        h01.ne, hx02, hx03, hx04, hx05, hu5_0.symm, hw5_0.symm,
        h12.ne, hx13, hx14, hx15, hu5_1.symm, hw5_1.symm, h23.ne, hx24, hx25, hu5_2.symm, hw5_2.symm,
        h34.ne, hx35, hu5_3.symm, hw5_3.symm, h45.ne, hu5_4.symm, hw5_4.symm, hu5_5.symm, hw5_5.symm, hw5_u5.symm])
  have hnw1_7 : ¬G.Adj w₁ x₇ := fun h =>
    h9c h12 h23 h34 h45 h56 h67 h.symm hu1w1.symm h1u1.symm
      (by simp [h12.ne, hx13, hx14, hx15, hx16, hx17, hw1_1.symm, hu1_1.symm,
        h23.ne, hx24, hx25, hx26, hx27, hw1_2.symm, hu1_2.symm,
        h34.ne, hx35, hx36, hx37, hw1_3.symm, hu1_3.symm, h45.ne, hx46, hx47, hw1_4.symm, hu1_4.symm,
        h56.ne, hx57, hw1_5.symm, hu1_5.symm, h67.ne, hw1_6.symm, hu1_6.symm, hw1_7.symm, hu1_7.symm, hw1_u1])
  have hnw5_7 : ¬G.Adj w₅ x₇ := fun h =>
    h5c h56 h67 h.symm hu5w5.symm h5u5.symm
      (by simp [h56.ne, hx57, hw5_5.symm, hu5_5.symm, h67.ne, hw5_6.symm, hu5_6.symm, hw5_7.symm, hu5_7.symm, hw5_u5])
  have hnw1_5 : ¬G.Adj w₁ x₅ := fun h =>
    h7c h12 h23 h34 h45 h.symm hu1w1.symm h1u1.symm
      (by simp [h12.ne, hx13, hx14, hx15, hw1_1.symm, hu1_1.symm, h23.ne, hx24, hx25, hw1_2.symm, hu1_2.symm,
        h34.ne, hx35, hw1_3.symm, hu1_3.symm, h45.ne, hw1_4.symm, hu1_4.symm, hw1_5.symm, hu1_5.symm, hw1_u1])
  have hnw5_1 : ¬G.Adj w₅ x₁ := fun h =>
    h7c h12 h23 h34 h45 h5u5 hu5w5 h
      (by simp [h12.ne, hx13, hx14, hx15, hu5_1.symm, hw5_1.symm, h23.ne, hx24, hx25, hu5_2.symm, hw5_2.symm,
        h34.ne, hx35, hu5_3.symm, hw5_3.symm, h45.ne, hu5_4.symm, hw5_4.symm, hu5_5.symm, hw5_5.symm, hw5_u5.symm])
  have hnl5 : ¬G.Adj x_last x₅ := fun h =>
    h7c hl0 h01 h12 h23 h34 h45 h.symm
      (by simp [hl0.ne, hxl1, hxl2, hxl3, hxl4, hxl5, h01.ne, hx02, hx03, hx04, hx05,
        h12.ne, hx13, hx14, hx15, h23.ne, hx24, hx25, h34.ne, hx35, h45.ne])
  have hn17 : ¬G.Adj x₁ x₇ := fun h =>
    h7c h12 h23 h34 h45 h56 h67 h.symm
      (by simp [h12.ne, hx13, hx14, hx15, hx16, hx17, h23.ne, hx24, hx25, hx26, hx27,
        h34.ne, hx35, hx36, hx37, h45.ne, hx46, hx47, h56.ne, hx57, h67.ne])
  let G₀ := claim3Graph G x₂ x₄ x₁ x₅
  obtain ⟨hle0, hN2_G0, hN4_G0, hd2_G0, hd4_G0, hnf1_G0, hd1_G0, hnf5_G0, hd5_G0, hother_G0⟩ :=
    claim3Graph_spec hLW hind hx24 hx15 hd2 hd4 hN2 hN4
  have hG0_w1u1 : G₀.Adj w₁ u₁ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).1, SimpleGraph.mem_neighborFinset]; exact hu1w1.symm
  have hG0_u1x1 : G₀.Adj u₁ x₁ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 u₁ hu1_2 hu1_4 hu1_1 hu1_5).1, SimpleGraph.mem_neighborFinset]; exact h1u1.symm
  have hG0_x10 : G₀.Adj x₁ x₀ := by
    rw [← SimpleGraph.mem_neighborFinset, hnf1_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]; exact ⟨hx02, h01.symm⟩
  have hG0_w5u5 : G₀.Adj w₅ u₅ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 w₅ hw5_2 hw5_4 hw5_1 hw5_5).1, SimpleGraph.mem_neighborFinset]; exact hu5w5.symm
  have hG0_u5x5 : G₀.Adj u₅ x₅ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 u₅ hu5_2 hu5_4 hu5_1 hu5_5).1, SimpleGraph.mem_neighborFinset]; exact h5u5.symm
  have hG0_x56 : G₀.Adj x₅ x₆ := by
    rw [← SimpleGraph.mem_neighborFinset, hnf5_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]; exact ⟨hx46.symm, h56⟩
  have hG0_0l : G₀.Adj x₀ x_last := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₀ hx02 hx04 h01.ne hx05).1, SimpleGraph.mem_neighborFinset]; exact hl0.symm
  have hG0_67 : G₀.Adj x₆ x₇ := by
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₆ hx26.symm hx46.symm hx16.symm h56.ne.symm).1, SimpleGraph.mem_neighborFinset]; exact h67
  let Q : Finset (Fin n) := {w₁, u₁, x₁, x₀, w₅, u₅, x₅, x₆}
  let S₁ : Finset (Fin n) := (G₀.neighborFinset w₁).erase u₁
  let S₂ : Finset (Fin n) := (G₀.neighborFinset w₅).erase u₅
  let E : Finset (Sym2 (Fin n)) := S₁.image (fun z => s(x_last, z)) ∪ S₂.image (fun z => s(x₇, z))
  have hQ8 : Q.card = 8 := by
    dsimp only [Q]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair h56.ne]
    · simp [hu5_5, hu5_6]
    · simp [hw5_u5, hw5_5, hw5_6]
    · simp [hw5_0.symm, hu5_0.symm, hx05, hx06]
    · simp [h01.ne.symm, hw5_1.symm, hu5_1.symm, hx15, hx16]
    · simp [hu1_1, hu1_0, hw5_u1.symm, hu15, hu1_5, hu1_6]
    · simp [hw1_u1, hw1_1, hw1_0, hw15, hw1_u5, hw1_5, hw1_6]
  have hS1_iff : ∀ z, z ∈ S₁ ↔ z ≠ u₁ ∧ G.Adj w₁ z := by
    intro z; dsimp only [S₁, G₀]
    rw [Finset.mem_erase, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).1, SimpleGraph.mem_neighborFinset]
  have hS2_iff : ∀ z, z ∈ S₂ ↔ z ≠ u₅ ∧ G.Adj w₅ z := by
    intro z; dsimp only [S₂, G₀]
    rw [Finset.mem_erase, (hother_G0 w₅ hw5_2 hw5_4 hw5_1 hw5_5).1, SimpleGraph.mem_neighborFinset]
  have hS1_card : S₁.card = G.degree w₁ - 1 := by
    dsimp only [S₁]
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ w₁ u₁).mpr hG0_w1u1),
      SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 w₁ hw1_2 hw1_4 hw1_1 hw1_5).2]
  have hS2_card : S₂.card = G.degree w₅ - 1 := by
    dsimp only [S₂]
    rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ w₅ u₅).mpr hG0_w5u5),
      SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 w₅ hw5_2 hw5_4 hw5_1 hw5_5).2]
  have hxlQ : x_last ∉ Q := by simp [Q, hw1_l.symm, hu1_l.symm, hxl1, hl0.ne, hw5_l.symm, hu5_l.symm, hxl5, hxl6]
  have hx7Q : x₇ ∉ Q := by simp [Q, hw1_7.symm, hu1_7.symm, hx17.symm, hx07.symm, hw5_7.symm, hu5_7.symm, hx57.symm, h67.ne.symm]
  have hx2Q : x₂ ∉ Q := by simp [Q, hw1_2.symm, hu1_2.symm, h12.ne.symm, hx02.symm, hw5_2.symm, hu5_2.symm, hx25, hx26]
  have hx4Q : x₄ ∉ Q := by simp [Q, hw1_4.symm, hu1_4.symm, hx14.symm, hx04.symm, hw5_4.symm, hu5_4.symm, h45.ne, hx46]
  have hxlS1 : x_last ∉ S₁ := fun h => hnw1_l ((hS1_iff x_last).mp h).2
  have hxlS2 : x_last ∉ S₂ := fun h => hnw5_l ((hS2_iff x_last).mp h).2
  have hx7S1 : x₇ ∉ S₁ := fun h => hnw1_7 ((hS1_iff x₇).mp h).2
  have hx7S2 : x₇ ∉ S₂ := fun h => hnw5_7 ((hS2_iff x₇).mp h).2
  have hx2S1 : x₂ ∉ S₁ := fun h => by
    rcases (hN2 w₁).mp ((hS1_iff x₂).mp h).2.symm with h1 | h1; exact hw1_3 h1; exact hw1_1 h1
  have hx2S2 : x₂ ∉ S₂ := fun h => by
    rcases (hN2 w₅).mp ((hS2_iff x₂).mp h).2.symm with h1 | h1; exact hw5_3 h1; exact hw5_1 h1
  have hx4S1 : x₄ ∉ S₁ := fun h => by
    rcases (hN4 w₁).mp ((hS1_iff x₄).mp h).2.symm with h1 | h1; exact hw1_3 h1; exact hw1_5 h1
  have hx4S2 : x₄ ∉ S₂ := fun h => by
    rcases (hN4 w₅).mp ((hS2_iff x₄).mp h).2.symm with h1 | h1; exact hw5_3 h1; exact hw5_5 h1
  have hS1_G0 : ∀ z ∈ S₁, z ∉ Q ∧ ¬G₀.Adj x_last z := by
    intro z hz; rw [hS1_iff] at hz
    have hz1 : z ≠ x₁ := fun h => htri h1u1 hu1w1 (h ▸ hz.2)
    have hz0 : z ≠ x₀ := fun h => by subst h; rcases (hN0 w₁).mp hz.2.symm with h | h; exact hw1_1 h; exact hw1_l h
    have hzw5 : z ≠ w₅ := fun h => hnw15 (h ▸ hz.2)
    have hzu5 : z ≠ u₅ := fun h => by subst h; rcases (hNu5 w₁).mp hz.2.symm with h | h; exact hw1_5 h; exact hw15 h
    have hz5 : z ≠ x₅ := fun h => hnw1_5 (h ▸ hz.2)
    have hz6 : z ≠ x₆ := fun h => by subst h; rcases (hN6 w₁).mp hz.2.symm with h | h; exact hw1_5 h; exact hw1_7 h
    have hzl : z ≠ x_last := fun h => hnw1_l (h ▸ hz.2)
    refine ⟨by simp [Q, hz.2.ne.symm, hz.1, hz1, hz0, hzw5, hzu5, hz5, hz6], fun hadj => ?_⟩
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x_last hxl2 hxl4 hxl1 hxl5).1, SimpleGraph.mem_neighborFinset] at hadj
    exact h6c hl0 h01 h1u1 hu1w1 hz.2 hadj.symm
      (by simp [hl0.ne, hxl1, hu1_l.symm, hw1_l.symm, hzl.symm, h01.ne, hu1_0.symm, hw1_0.symm, hz0.symm,
        hu1_1.symm, hw1_1.symm, hz1.symm, hw1_u1.symm, hz.1.symm, hz.2.ne])
  have hS2_G0 : ∀ z ∈ S₂, z ∉ Q ∧ ¬G₀.Adj x₇ z := by
    intro z hz; rw [hS2_iff] at hz
    have hzw1 : z ≠ w₁ := fun h => hnw15 (h ▸ hz.2).symm
    have hzu1 : z ≠ u₁ := fun h => by subst h; rcases (hNu1 w₅).mp hz.2.symm with h | h; exact hw5_1 h; exact hw15 h.symm
    have hz1 : z ≠ x₁ := fun h => hnw5_1 (h ▸ hz.2)
    have hz0 : z ≠ x₀ := fun h => by subst h; rcases (hN0 w₅).mp hz.2.symm with h | h; exact hw5_1 h; exact hw5_l h
    have hz5 : z ≠ x₅ := fun h => htri h5u5 hu5w5 (h ▸ hz.2)
    have hz6 : z ≠ x₆ := fun h => by subst h; rcases (hN6 w₅).mp hz.2.symm with h | h; exact hw5_5 h; exact hw5_7 h
    have hz7 : z ≠ x₇ := fun h => hnw5_7 (h ▸ hz.2)
    refine ⟨by simp [Q, hzw1, hzu1, hz1, hz0, hz.2.ne.symm, hz.1, hz5, hz6], fun hadj => ?_⟩
    rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₇ hx27.symm hx47.symm hx17.symm hx57.symm).1,
      SimpleGraph.mem_neighborFinset] at hadj
    exact h6c h56 h67 hadj hz.2.symm hu5w5.symm h5u5.symm
      (by simp [h56.ne, hx57, hz5.symm, hw5_5.symm, hu5_5.symm, h67.ne, hz6.symm, hw5_6.symm, hu5_6.symm,
        hz7.symm, hw5_7.symm, hu5_7.symm, hz.2.ne.symm, hz.1, hw5_u5])
  have hN_Q : ∀ v, v ∉ Q → ∀ q ∈ Q, G₀.Adj v q →
      (v ∈ S₁ ∧ q = w₁) ∨ (v = x_last ∧ q = x₀) ∨ (v ∈ S₂ ∧ q = w₅) ∨ (v = x₇ ∧ q = x₆) := by
    intro v hvQ q hq hvq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq <;> rw [hq] at hvq ⊢
    · exact Or.inl ⟨Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
        (SimpleGraph.mem_neighborFinset G₀ w₁ v).mpr hvq.symm⟩, rfl⟩
    · exfalso
      have hvu : G.Adj u₁ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ u₁ v).mpr hvq.symm
        rw [(hother_G0 u₁ hu1_2 hu1_4 hu1_1 hu1_5).1, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hNu1 v).mp hvu with rfl | rfl <;> exact hvQ (by simp [Q])
    · exfalso
      have hv1 : v ≠ x₂ ∧ G.Adj x₁ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₁ v).mpr hvq.symm
        rw [hnf1_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN1 v).mp hv1.2 with rfl | rfl | rfl
      · exact hvQ (by simp [Q])
      · exact hv1.1 rfl
      · exact hvQ (by simp [Q])
    · have hv0 : G.Adj x₀ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₀ v).mpr hvq.symm
        rw [(hother_G0 x₀ hx02 hx04 h01.ne hx05).1, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN0 v).mp hv0 with rfl | rfl
      · exact (hvQ (by simp [Q])).elim
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
        (SimpleGraph.mem_neighborFinset G₀ w₅ v).mpr hvq.symm⟩, rfl⟩))
    · exfalso
      have hvu : G.Adj u₅ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ u₅ v).mpr hvq.symm
        rw [(hother_G0 u₅ hu5_2 hu5_4 hu5_1 hu5_5).1, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hNu5 v).mp hvu with rfl | rfl <;> exact hvQ (by simp [Q])
    · exfalso
      have hv5 : v ≠ x₄ ∧ G.Adj x₅ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₅ v).mpr hvq.symm
        rw [hnf5_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN5 v).mp hv5.2 with rfl | rfl | rfl
      · exact hv5.1 rfl
      · exact hvQ (by simp [Q])
      · exact hvQ (by simp [Q])
    · have hv6 : G.Adj x₆ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₆ v).mpr hvq.symm
        rw [(hother_G0 x₆ hx26.symm hx46.symm hx16.symm h56.ne.symm).1, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN6 v).mp hv6 with rfl | rfl
      · exact (hvQ (by simp [Q])).elim
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let G' := induceAddEdges G₀ Q E
  have hdeg_l : G'.degree ⟨x_last, hxlQ⟩ = G.degree x_last - 1 + S₁.card := by
    rw [induceAddEdges_deg_twostar_c1 G₀ Q S₁ S₂ x_last x₇ hxlQ hxl7 hxlS1 hxlS2 hS1_G0]
    have hsd : G₀.neighborFinset x_last \ Q = (G₀.neighborFinset x_last).erase x₀ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
      · rintro ⟨hz0, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q x_last hxlQ z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hxlS1 h
        · exact hz0 rfl
        · exact hxlS2 h
        · exact hxl7 h
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ x_last x₀).mpr hG0_0l.symm),
      SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 x_last hxl2 hxl4 hxl1 hxl5).2]
  have hdeg_7 : G'.degree ⟨x₇, hx7Q⟩ = G.degree x₇ - 1 + S₂.card := by
    rw [induceAddEdges_deg_twostar_c2 G₀ Q S₁ S₂ x_last x₇ hx7Q hxl7 hx7S1 hx7S2 hS2_G0]
    have hsd : G₀.neighborFinset x₇ \ Q = (G₀.neighborFinset x₇).erase x₆ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
      · rintro ⟨hz6, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q x₇ hx7Q z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · exact hx7S1 h
        · exact hxl7.symm h
        · exact hx7S2 h
        · exact hz6 rfl
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ x₇ x₆).mpr hG0_67.symm),
      SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 x₇ hx27.symm hx47.symm hx17.symm hx57.symm).2]
  have hdeg_l_ge3 : 3 ≤ G'.degree ⟨x_last, hxlQ⟩ := by rw [hdeg_l, hS1_card]; omega
  have hdeg_7_ge3 : 3 ≤ G'.degree ⟨x₇, hx7Q⟩ := by rw [hdeg_7, hS2_card]; omega
  have hdeg_other : ∀ (v : Fin n) (hvQ : v ∉ Q), v ≠ x_last → v ≠ x₇ → G'.degree ⟨v, hvQ⟩ = G₀.degree v := by
    intro v hvQ hvl hv7
    rw [induceAddEdges_deg_twostar_other G₀ Q S₁ S₂ x_last x₇ v hxlQ hx7Q hxl7 hvQ hvl hv7
      (fun h => (hS1_G0 v h).2) (fun h => (hS2_G0 v h).2)]
    by_cases h1 : v ∈ S₁ <;> by_cases h2 : v ∈ S₂
    · simp only [h1, h2, ↓reduceIte]
      have hvw1 : G₀.Adj v w₁ := ((SimpleGraph.mem_neighborFinset G₀ w₁ v).mp (Finset.mem_erase.mp h1).2).symm
      have hvw5 : G₀.Adj v w₅ := ((SimpleGraph.mem_neighborFinset G₀ w₅ v).mp (Finset.mem_erase.mp h2).2).symm
      have hsd : G₀.neighborFinset v \ Q = ((G₀.neighborFinset v).erase w₁).erase w₅ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), fun h => hzQ (by rw [h]; simp [Q]), hz⟩
        · rintro ⟨hzw5, hzw1, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q v hvQ z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
          · exact hzw1 rfl
          · exact hvl h
          · exact hzw5 rfl
          · exact hv7 h
      rw [hsd, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw15.symm, (SimpleGraph.mem_neighborFinset G₀ v w₅).mpr hvw5⟩),
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ v w₁).mpr hvw1),
        SimpleGraph.card_neighborFinset_eq_degree]
      have h2le : 2 ≤ G₀.degree v := by
        have : ({w₁, w₅} : Finset (Fin n)) ⊆ G₀.neighborFinset v := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl; exact hvw1; exact hvw5
        have := Finset.card_le_card this
        rw [Finset.card_pair hw15, SimpleGraph.card_neighborFinset_eq_degree] at this; exact this
      omega
    · simp only [h1, h2, ↓reduceIte, Nat.add_zero]
      have hvw1 : G₀.Adj v w₁ := ((SimpleGraph.mem_neighborFinset G₀ w₁ v).mp (Finset.mem_erase.mp h1).2).symm
      have hsd : G₀.neighborFinset v \ Q = (G₀.neighborFinset v).erase w₁ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
        · rintro ⟨hzw1, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q v hvQ z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact hzw1 rfl
          · exact hvl h
          · exact h2 h
          · exact hv7 h
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ v w₁).mpr hvw1),
        SimpleGraph.card_neighborFinset_eq_degree]
      have : 1 ≤ G₀.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w₁, (SimpleGraph.mem_neighborFinset G₀ v w₁).mpr hvw1⟩
      omega
    · simp only [h1, h2, ↓reduceIte, Nat.add_zero]
      have hvw5 : G₀.Adj v w₅ := ((SimpleGraph.mem_neighborFinset G₀ w₅ v).mp (Finset.mem_erase.mp h2).2).symm
      have hsd : G₀.neighborFinset v \ Q = (G₀.neighborFinset v).erase w₅ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (by rw [h]; simp [Q]), hz⟩
        · rintro ⟨hzw5, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q v hvQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
          · exact h1 h
          · exact hvl h
          · exact hzw5 rfl
          · exact hv7 h
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ v w₅).mpr hvw5),
        SimpleGraph.card_neighborFinset_eq_degree]
      have : 1 ≤ G₀.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w₅, (SimpleGraph.mem_neighborFinset G₀ v w₅).mpr hvw5⟩
      omega
    · simp only [h1, h2, ↓reduceIte, Nat.add_zero]
      have hsd : G₀.neighborFinset v \ Q = G₀.neighborFinset v := by
        ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
        intro hz hzQ
        rcases hN_Q v hvQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h1 h
        · exact hvl h
        · exact h2 h
        · exact hv7 h
      rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
  have hdeg_ge_G : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x₂ → v.1 ≠ x₄ → G.degree v.1 ≤ G'.degree v := by
    intro v hv2 hv4
    by_cases hvl : v.1 = x_last
    · rw [show v = ⟨x_last, hxlQ⟩ from Subtype.ext hvl, hdeg_l, hS1_card]; dsimp only; omega
    by_cases hv7 : v.1 = x₇
    · rw [show v = ⟨x₇, hx7Q⟩ from Subtype.ext hv7, hdeg_7, hS2_card]; dsimp only; omega
    rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_other v.1 v.2 hvl hv7,
      (hother_G0 v.1 hv2 hv4 (fun h => v.2 (by rw [h]; simp [Q])) (fun h => v.2 (by rw [h]; simp [Q]))).2]
  have hLW' : IsLamWei G' := by
    apply isLamWei_of_two_P2_deg2 (p₁ := ⟨x₂, hx2Q⟩) (p₂ := ⟨x₄, hx4Q⟩) (q := ⟨x₂, hx2Q⟩)
    · intro v
      by_cases h2 : v.1 = x₂
      · rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_other v.1 v.2 (h2 ▸ hxl2.symm) (h2 ▸ hx27), h2, hd2_G0]
      by_cases h4 : v.1 = x₄
      · rw [show v = ⟨v.1, v.2⟩ from rfl, hdeg_other v.1 v.2 (h4 ▸ hxl4.symm) (h4 ▸ hx47), h4, hd4_G0]
      have := hLW.1 v.1; have := hdeg_ge_G v h2 h4; omega
    · intro z h2z hdz
      rcases h2z with hG0 | ⟨_, hE⟩
      · rcases (hN2_G0 z.1).mp hG0 with hz | hz
        · have := hdeg_ge_G z (hz ▸ h23.ne.symm) (hz ▸ h34.ne); rw [hz] at this; omega
        · exact Subtype.ext hz
      · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hE
        rcases hE with ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩ <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨h, _⟩ | ⟨_, h⟩
          · dsimp only at h; exact (hxl2 h).elim
          · dsimp only at h; exact (hx2S1 (h ▸ hs)).elim
        · rcases heq with ⟨h, _⟩ | ⟨_, h⟩
          · dsimp only at h; exact (hx27 h.symm).elim
          · dsimp only at h; exact (hx2S2 (h ▸ hs)).elim
    · intro z h4z hdz
      rcases h4z with hG0 | ⟨_, hE⟩
      · rcases (hN4_G0 z.1).mp hG0 with hz | hz
        · have := hdeg_ge_G z (hz ▸ h23.ne.symm) (hz ▸ h34.ne); rw [hz] at this; omega
        · exact Subtype.ext hz
      · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hE
        rcases hE with ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩ <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨h, _⟩ | ⟨_, h⟩
          · dsimp only at h; exact (hxl4 h).elim
          · dsimp only at h; exact (hx4S1 (h ▸ hs)).elim
        · rcases heq with ⟨h, _⟩ | ⟨_, h⟩
          · dsimp only at h; exact (hx47 h.symm).elim
          · dsimp only at h; exact (hx4S2 (h ▸ hs)).elim
    · intro _ a b ha hb hda hdb
      have huniq : ∀ z : {x : Fin n // x ∉ Q}, G'.Adj ⟨x₂, hx2Q⟩ z → G'.degree z = 2 → z = ⟨x₄, hx4Q⟩ := by
        intro z h2z hdz
        rcases h2z with hG0 | ⟨_, hE⟩
        · rcases (hN2_G0 z.1).mp hG0 with hz | hz
          · have := hdeg_ge_G z (hz ▸ h23.ne.symm) (hz ▸ h34.ne); rw [hz] at this; omega
          · exact Subtype.ext hz
        · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hE
          rcases hE with ⟨s, hs, heq⟩ | ⟨s, hs, heq⟩ <;> rw [Sym2.eq_iff] at heq
          · rcases heq with ⟨h, _⟩ | ⟨_, h⟩
            · dsimp only at h; exact (hxl2 h).elim
            · dsimp only at h; exact (hx2S1 (h ▸ hs)).elim
          · rcases heq with ⟨h, _⟩ | ⟨_, h⟩
            · dsimp only at h; exact (hx27 h.symm).elim
            · dsimp only at h; exact (hx2S2 (h ▸ hs)).elim
      exact (huniq a ha hda).trans (huniq b hb hdb).symm
    · intro u v hu2 hu4 _ hv2 hv4 _ huv hdu hdv
      have hu_2 : u.1 ≠ x₂ := fun h => hu2 (Subtype.ext h)
      have hu_4 : u.1 ≠ x₄ := fun h => hu4 (Subtype.ext h)
      have hv_2 : v.1 ≠ x₂ := fun h => hv2 (Subtype.ext h)
      have hv_4 : v.1 ≠ x₄ := fun h => hv4 (Subtype.ext h)
      have hul : u.1 ≠ x_last := fun h => by rw [show u = ⟨x_last, hxlQ⟩ from Subtype.ext h] at hdu; omega
      have hu7 : u.1 ≠ x₇ := fun h => by rw [show u = ⟨x₇, hx7Q⟩ from Subtype.ext h] at hdu; omega
      have hvl : v.1 ≠ x_last := fun h => by rw [show v = ⟨x_last, hxlQ⟩ from Subtype.ext h] at hdv; omega
      have hv7 : v.1 ≠ x₇ := fun h => by rw [show v = ⟨x₇, hx7Q⟩ from Subtype.ext h] at hdv; omega
      rcases huv with hG0 | ⟨_, hE⟩
      · have hG : G.Adj u.1 v.1 := by
          have := (SimpleGraph.mem_neighborFinset G₀ u.1 v.1).mpr hG0
          rw [(hother_G0 u.1 hu_2 hu_4 (fun h => u.2 (by rw [h]; simp [Q])) (fun h => u.2 (by rw [h]; simp [Q]))).1,
            SimpleGraph.mem_neighborFinset] at this; exact this
        have hduG : G.degree u.1 = 2 := by have := hLW.1 u.1; have := hdeg_ge_G u hu_2 hu_4; omega
        have hdvG : G.degree v.1 = 2 := by have := hLW.1 v.1; have := hdeg_ge_G v hv_2 hv_4; omega
        exact hind u.1 v.1 hG hduG hdvG
      · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hE
        rcases hE with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;> rw [Sym2.eq_iff] at heq
        · rcases heq with ⟨h, _⟩ | ⟨h, _⟩; exact hul h.symm; exact hvl h.symm
        · rcases heq with ⟨h, _⟩ | ⟨h, _⟩; exact hu7 h.symm; exact hv7 h.symm
  have hleG0 : 2 * totalDominationNumber G₀ ≤ n :=
    close_by_double_fourPath ih hG0_w1u1 hG0_u1x1 hG0_x10 hG0_w5u5 hG0_u5x5 hG0_x56 hQ8 E
      (fun a b _ hE => by
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hE
        rcases hE with ⟨z, hz, heq⟩ | ⟨z, hz, heq⟩ <;> rw [Sym2.eq_iff] at heq
        · have hzw : G₀.Adj w₁ z := (SimpleGraph.mem_neighborFinset G₀ w₁ z).mp (Finset.mem_erase.mp hz).2
          rcases heq with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · exact Or.inr (Or.inl ⟨ha ▸ hG0_0l, hb ▸ hzw⟩)
          · exact Or.inl ⟨ha ▸ hzw, hb ▸ hG0_0l⟩
        · have hzw : G₀.Adj w₅ z := (SimpleGraph.mem_neighborFinset G₀ w₅ z).mp (Finset.mem_erase.mp hz).2
          rcases heq with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · exact Or.inr (Or.inr (Or.inr ⟨ha ▸ hG0_67, hb ▸ hzw⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨ha ▸ hzw, hb ▸ hG0_67⟩))) hLW'
  exact le_trans (Nat.mul_le_mul_left 2 hle0) hleG0

/-- Dispatcher for alternating even shortest cycles of length `t ≥ 8` when `d(c 1) = 3` and
all neighbors of `c 1` other than `c 2` have degree 2. -/
private lemma girth7_alt_with_x1_deg3 {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hind : IsIndepS2 G)
    {t : ℕ} {c : Fin t → Fin n} (hc : IsSimpleCycle G t c)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → t ≤ t')
    (ht8 : 8 ≤ t) (heven : t % 2 = 0)
    (halt : ∀ i : Fin t, G.degree (c i) = 2 ↔ i.1 % 2 = 0)
    (hd1 : G.degree (c ⟨1, by omega⟩) = 3)
    (h1S2 : ∀ z, G.Adj (c ⟨1, by omega⟩) z → z ≠ c ⟨2, by omega⟩ → G.degree z = 2) :
    2 * totalDominationNumber G ≤ n := by
  have hshort8 : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 8 ≤ t' :=
    fun t' c' hc' => le_trans ht8 (hshort t' c' hc')
  let x_last := c ⟨t - 1, by omega⟩
  let x₀ := c ⟨0, by omega⟩
  let x₁ := c ⟨1, by omega⟩
  let x₂ := c ⟨2, by omega⟩
  let x₃ := c ⟨3, by omega⟩
  let x₄ := c ⟨4, by omega⟩
  let x₅ := c ⟨5, by omega⟩
  let x₆ := c ⟨6, by omega⟩
  let x₇ := c ⟨7, by omega⟩
  have hadj_step : ∀ k (hk : k + 1 < t), G.Adj (c ⟨k, by omega⟩) (c ⟨k + 1, hk⟩) := by
    intro k hk; have h := hc.2.2 ⟨k, by omega⟩
    simpa [Nat.mod_eq_of_lt hk] using h
  have hl0 : G.Adj x_last x₀ := by
    have h := hc.2.2 ⟨t - 1, by omega⟩
    have hmod : (t - 1 + 1) % t = 0 := by rw [show t - 1 + 1 = t by omega, Nat.mod_self]
    convert h using 2; exact Fin.ext hmod.symm
  have h01 : G.Adj x₀ x₁ := hadj_step 0 (by omega)
  have h12 : G.Adj x₁ x₂ := hadj_step 1 (by omega)
  have h23 : G.Adj x₂ x₃ := hadj_step 2 (by omega)
  have h34 : G.Adj x₃ x₄ := hadj_step 3 (by omega)
  have h45 : G.Adj x₄ x₅ := hadj_step 4 (by omega)
  have h56 : G.Adj x₅ x₆ := hadj_step 5 (by omega)
  have h67 : G.Adj x₆ x₇ := hadj_step 6 (by omega)
  have hd0 : G.degree x₀ = 2 := (halt ⟨0, by omega⟩).mpr (by simp)
  have hd2 : G.degree x₂ = 2 := (halt ⟨2, by omega⟩).mpr (by simp)
  have hd4 : G.degree x₄ = 2 := (halt ⟨4, by omega⟩).mpr (by simp)
  have hd6 : G.degree x₆ = 2 := (halt ⟨6, by omega⟩).mpr (by simp)
  have hd5_ge3 : 3 ≤ G.degree x₅ := by
    have := hLW.1 x₅; have : G.degree x₅ ≠ 2 := fun h => by have h5 := (halt ⟨5, by omega⟩).mp h; simp at h5
    omega
  have hcinj : ∀ (i j : ℕ) (hi : i < t) (hj : j < t), i ≠ j → c ⟨i, hi⟩ ≠ c ⟨j, hj⟩ :=
    fun _ _ _ _ hij h => hij (congrArg Fin.val (hc.2.1 h))
  have hnd7 : ([x_last, x₀, x₁, x₂, x₃, x₄, x₅] : List (Fin n)).Nodup := by
    change ([⟨t - 1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩].map c).Nodup
    apply List.Nodup.map hc.2.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Fin.ext_iff, not_false_eq_true]
    repeat' (first | constructor | omega)
  by_cases hx5_hi : 4 ≤ G.degree x₅ ∨ ∃ a, G.Adj x₅ a ∧ a ≠ x₄ ∧ 3 ≤ G.degree a
  · exact girth7_alt_single ih hLW hind hshort8 hl0 h01 h12 h23 h34 h45 hnd7 hd0 hd2 hd4 hd1 h1S2 hx5_hi
  · push Not at hx5_hi
    have hd5 : G.degree x₅ = 3 := by omega
    have h5S2 : ∀ z, G.Adj x₅ z → z ≠ x₄ → G.degree z = 2 := fun z h5z hz4 => by
      have := hx5_hi.2 z h5z hz4; have := hLW.1 z; omega
    obtain ⟨u₁, hu1_0, hu1_2, h1u1, hN1⟩ := exists_third_neighbor_of_deg3 hd1 h01.symm h12 (hcinj 0 2 (by omega) (by omega) (by omega))
    obtain ⟨u₅, hu5_4, hu5_6, h5u5, hN5⟩ := exists_third_neighbor_of_deg3 hd5 h45.symm h56 (hcinj 4 6 (by omega) (by omega) (by omega))
    have hdu1 : G.degree u₁ = 2 := h1S2 u₁ h1u1 hu1_2
    have hdu5 : G.degree u₅ = 2 := h5S2 u₅ h5u5 hu5_4
    obtain ⟨w₁, hw1_1, hu1w1, hNu1⟩ := exists_other_neighbor_of_deg2 hdu1 h1u1.symm
    obtain ⟨w₅, hw5_5, hu5w5, hNu5⟩ := exists_other_neighbor_of_deg2 hdu5 h5u5.symm
    by_cases ht_eq : t = 8
    · subst ht_eq
      have h70 : G.Adj x₇ x₀ := hl0
      have hnd8 : ([x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] : List (Fin n)).Nodup := by
        change ([(0 : Fin 8), 1, 2, 3, 4, 5, 6, 7].map c).Nodup
        exact List.Nodup.map hc.2.1 (by decide)
      by_cases hw15 : w₁ = w₅
      · subst hw15
        exact girth7_alt_sameW ih hLW hind hshort8 h01 h12 h23 h34 h45 h56 h67 h70 hnd8
          hd0 hd2 hd4 hd6 hu1_0 hu1_2 h1u1 hu5_4 hu5_6 h5u5 hN1 hN5 hdu1 hdu5 hw1_1 hw5_5 hu1w1 hu5w5 hNu1 hNu5
      · by_cases hy2 : ∃ y, G.Adj w₁ y ∧ G.Adj w₅ y ∧ G.degree y = 2
        · obtain ⟨y, hw1y, hw5y, hdy⟩ := hy2
          exact girth7_alt_t8_y2 ih hLW hind hshort8 h01 h12 h23 h34 h45 h56 h67 h70 hnd8
            hd0 hd2 hd4 hd6 hu1_0 hu1_2 h1u1 hu5_4 hu5_6 h5u5 hN1 hN5 hdu1 hdu5 hw1_1 hw5_5 hu1w1 hu5w5 hNu1 hNu5
            hw15 hw1y hw5y hdy
        · push Not at hy2
          have hno_y2 : ∀ y, G.Adj w₁ y → G.Adj w₅ y → 3 ≤ G.degree y := fun y h1 h5 => by
            have := hLW.1 y; have := hy2 y h1 h5; omega
          exact girth7_alt_diffW_t8 ih hLW hind hshort8 h01 h12 h23 h34 h45 h56 h67 h70 hnd8
            hd0 hd2 hd4 hd6 hu1_0 hu1_2 h1u1 hu5_4 hu5_6 h5u5 hN1 hN5 hdu1 hdu5 hw1_1 hw5_5 hu1w1 hu5w5 hNu1 hNu5
            hw15 hno_y2
    · have ht10 : 10 ≤ t := by omega
      have hshort10 : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 10 ≤ t' :=
        fun t' c' hc' => le_trans ht10 (hshort t' c' hc')
      have hnd9 : ([x_last, x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇] : List (Fin n)).Nodup := by
        change ([⟨t - 1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩].map c).Nodup
        apply List.Nodup.map hc.2.1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Fin.ext_iff, not_false_eq_true]
        repeat' (first | constructor | omega)
      exact girth7_alt_diffW_ge10 ih hLW hind hshort10 hl0 h01 h12 h23 h34 h45 h56 h67 hnd9
        hd0 hd2 hd4 hd6 hu1_0 hu1_2 h1u1 hu5_4 hu5_6 h5u5 hN1 hN5 hdu1 hdu5 hw1_1 hw5_5 hu1w1 hu5w5 hNu1 hNu5

/-- **Girth ≥ 7 claim:** If the shortest simple cycle in `G` has length `t ≥ 7`, then
`2 * totalDominationNumber G ≤ n`. -/
private lemma claim_girth_ge7 (hL6 : LWLemma6) {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G)
    {t : ℕ} {c : Fin t → Fin n} (hc : IsSimpleCycle G t c)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → t ≤ t')
    (ht7 : 7 ≤ t) :
    2 * totalDominationNumber G ≤ n := by
  have ht0 : 0 < t := by omega
  have hshort7 : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 7 ≤ t' :=
    fun t' c' hc' => le_trans ht7 (hshort t' c' hc')
  by_cases hconsec : ∃ i : Fin t, 3 ≤ G.degree (c i) ∧ 3 ≤ G.degree (c (cycShift ht0 i 1))
  · -- Case A: two adjacent degree-≥3 vertices on the cycle
    obtain ⟨i, hdi, hdi1⟩ := hconsec
    have h4 := claim2_four_consec hLW hmin hind hc hshort (by omega) i
    have hk_ex : ∃ k : Fin t, 3 ≤ G.degree (c k) ∧ 3 ≤ G.degree (c (cycShift ht0 k 1)) ∧
        G.degree (c (cycShift ht0 k 2)) = 2 := by
      rcases h4 with h0 | h1 | h2 | h3
      · omega
      · omega
      · exact ⟨i, hdi, hdi1, h2⟩
      · by_cases h2 : G.degree (c (cycShift ht0 i 2)) = 2
        · exact ⟨i, hdi, hdi1, h2⟩
        · have hd2_ge3 : 3 ≤ G.degree (c (cycShift ht0 i 2)) := by have := hLW.1 (c (cycShift ht0 i 2)); omega
          have hsh1 : cycShift ht0 (cycShift ht0 i 1) 1 = cycShift ht0 i 2 :=
            Fin.ext (by dsimp [cycShift]; rw [Nat.mod_add_mod])
          have hsh2 : cycShift ht0 (cycShift ht0 i 1) 2 = cycShift ht0 i 3 :=
            Fin.ext (by dsimp [cycShift]; rw [Nat.mod_add_mod])
          refine ⟨cycShift ht0 i 1, hdi1, ?_, ?_⟩
          · exact (congrArg (fun j => G.degree (c j)) hsh1).symm ▸ hd2_ge3
          · exact (congrArg (fun j => G.degree (c j)) hsh2).trans h3
    obtain ⟨k, hdk, hdk1, hdk2⟩ := hk_ex
    let rot_idx : Fin t := ⟨(k.1 + (t - 1)) % t, Nat.mod_lt _ ht0⟩
    have hc1 := (cycle_rotate hc rot_idx).1
    let c₁ : Fin t → Fin n := fun j => c (cycShift ht0 j rot_idx.1)
    have hc1_1 : c₁ ⟨1, by omega⟩ = c k := by
      dsimp only [c₁]; congr 1; apply Fin.ext; dsimp [cycShift, rot_idx]
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl t), ← Nat.add_mod]
      have : 1 + (k.1 + (t - 1)) = k.1 + t := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
    have hc1_2 : c₁ ⟨2, by omega⟩ = c (cycShift ht0 k 1) := by
      dsimp only [c₁]; congr 1; apply Fin.ext; dsimp [cycShift, rot_idx]
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl t), ← Nat.add_mod]
      have : 2 + (k.1 + (t - 1)) = (k.1 + 1) + t := by omega
      rw [this, Nat.add_mod_right]
    have hc1_3 : c₁ ⟨3, by omega⟩ = c (cycShift ht0 k 2) := by
      dsimp only [c₁]; congr 1; apply Fin.ext; dsimp [cycShift, rot_idx]
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl t), ← Nat.add_mod]
      have : 3 + (k.1 + (t - 1)) = (k.1 + 2) + t := by omega
      rw [this, Nat.add_mod_right]
    let x_last := c₁ ⟨t - 1, by omega⟩
    let x₀ := c₁ ⟨0, by omega⟩
    let x₁ := c₁ ⟨1, by omega⟩
    let x₂ := c₁ ⟨2, by omega⟩
    let x₃ := c₁ ⟨3, by omega⟩
    let x₄ := c₁ ⟨4, by omega⟩
    have hadj_step : ∀ j (hj : j + 1 < t), G.Adj (c₁ ⟨j, by omega⟩) (c₁ ⟨j + 1, hj⟩) := by
      intro j hj; have h := hc1.2.2 ⟨j, by omega⟩
      simpa [Nat.mod_eq_of_lt hj] using h
    have hl0 : G.Adj x_last x₀ := by
      have h := hc1.2.2 ⟨t - 1, by omega⟩
      have hmod : (t - 1 + 1) % t = 0 := by rw [show t - 1 + 1 = t by omega, Nat.mod_self]
      convert h using 2; exact Fin.ext hmod.symm
    have h01 : G.Adj x₀ x₁ := hadj_step 0 (by omega)
    have h12 : G.Adj x₁ x₂ := hadj_step 1 (by omega)
    have h23 : G.Adj x₂ x₃ := hadj_step 2 (by omega)
    have h34 : G.Adj x₃ x₄ := hadj_step 3 (by omega)
    have hd1 : 3 ≤ G.degree x₁ := (congrArg (fun v => G.degree v) hc1_1).symm ▸ hdk
    have hd2 : 3 ≤ G.degree x₂ := (congrArg (fun v => G.degree v) hc1_2).symm ▸ hdk1
    have hd3 : G.degree x₃ = 2 := (congrArg (fun v => G.degree v) hc1_3).trans hdk2
    have hcinj : ∀ (a b : ℕ) (ha : a < t) (hb : b < t), a ≠ b → c₁ ⟨a, ha⟩ ≠ c₁ ⟨b, hb⟩ :=
      fun _ _ _ _ hab h => hab (congrArg Fin.val (hc1.2.1 h))
    by_cases hx1_hi : 4 ≤ G.degree x₁ ∨ ∃ a, G.Adj x₁ a ∧ a ≠ x₂ ∧ 3 ≤ G.degree a
    · exact girth7_consec_high_single ih hLW hmin hind hshort7 h12 h23 h34 (hcinj 2 4 (by omega) (by omega) (by omega)) hd1 hd2 hd3 hx1_hi
    · push Not at hx1_hi
      have hd1_3 : G.degree x₁ = 3 := by omega
      have h1S2 : ∀ u, G.Adj x₁ u → u ≠ x₂ → G.degree u = 2 := fun u h1u hu2 => by
        have := hx1_hi.2 u h1u hu2; have := hLW.1 u; omega
      have hd0 : G.degree x₀ = 2 := h1S2 x₀ h01.symm (hcinj 0 2 (by omega) (by omega) (by omega))
      by_cases hx2_hi : 4 ≤ G.degree x₂ ∨ ∃ a, G.Adj x₂ a ∧ a ≠ x₁ ∧ 3 ≤ G.degree a
      · exact girth7_consec_high_single ih hLW hmin hind hshort7 h12.symm h01.symm hl0.symm
          (hcinj 1 (t - 1) (by omega) (by omega) (by omega)) hd2 hd1 hd0 hx2_hi
      · push Not at hx2_hi
        have hd2_3 : G.degree x₂ = 3 := by omega
        have h2S2 : ∀ u, G.Adj x₂ u → u ≠ x₁ → G.degree u = 2 := fun u h2u hu1 => by
          have := hx2_hi.2 u h2u hu1; have := hLW.1 u; omega
        have hnd6 : ([x_last, x₀, x₁, x₂, x₃, x₄] : List (Fin n)).Nodup := by
          change ([⟨t - 1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩].map c₁).Nodup
          apply List.Nodup.map hc1.2.1
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Fin.ext_iff, not_false_eq_true]
          repeat' (first | constructor | omega)
        exact girth7_consec_high_pair ih hLW hind hshort7 hl0 h01 h12 h23 h34 hnd6 hd0 hd3 hd1_3 hd2_3 h1S2 h2S2
  · -- Case B: no two adjacent degree-≥3 vertices on the cycle -> strictly alternating even cycle of length ≥ 8
    push Not at hconsec
    obtain ⟨i₀, hi₀⟩ := claim2_meets_S2 hLW hmin hind hc hshort
    have hc1 := (cycle_rotate hc i₀).1
    let c₁ : Fin t → Fin n := fun j => c (cycShift ht0 j i₀.1)
    have hc1_0 : G.degree (c₁ ⟨0, ht0⟩) = 2 := by
      dsimp only [c₁]
      have h0eq : cycShift ht0 ⟨0, ht0⟩ i₀.1 = i₀ := Fin.ext (by simp [cycShift, Nat.mod_eq_of_lt i₀.2])
      exact (congrArg (fun j => G.degree (c j)) h0eq).trans hi₀
    have hno_consec1 : ∀ j : Fin t, 3 ≤ G.degree (c₁ j) → G.degree (c₁ (cycShift ht0 j 1)) = 2 := by
      intro j hdj
      have h := hconsec (cycShift ht0 j i₀.1) hdj
      have hshift : cycShift ht0 (cycShift ht0 j i₀.1) 1 = cycShift ht0 (cycShift ht0 j 1) i₀.1 := by
        apply Fin.ext; dsimp [cycShift]
        rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
      have h' : G.degree (c₁ (cycShift ht0 j 1)) < 3 := (congrArg (fun k => G.degree (c k)) hshift) ▸ h
      have := hLW.1 (c₁ (cycShift ht0 j 1)); omega
    have halt : ∀ j : Fin t, G.degree (c₁ j) = 2 ↔ j.1 % 2 = 0 := by
      intro ⟨k, hk⟩
      induction k with
      | zero => exact ⟨fun _ => by simp, fun _ => hc1_0⟩
      | succ m ihm =>
        have hm := ihm (by omega)
        have hstep : cycShift ht0 ⟨m, by omega⟩ 1 = ⟨m + 1, hk⟩ :=
          Fin.ext (by dsimp [cycShift]; exact Nat.mod_eq_of_lt hk)
        have hadj : G.Adj (c₁ ⟨m, by omega⟩) (c₁ ⟨m + 1, hk⟩) := by
          have h := hc1.2.2 ⟨m, by omega⟩
          have hmod : (m + 1) % t = m + 1 := Nat.mod_eq_of_lt hk
          convert h using 2; exact Fin.ext hmod.symm
        by_cases hme : m % 2 = 0
        · have hdm : G.degree (c₁ ⟨m, by omega⟩) = 2 := hm.mpr hme
          have hdm1 : G.degree (c₁ ⟨m + 1, hk⟩) ≠ 2 := hind _ _ hadj hdm
          constructor
          · intro h; exact (hdm1 h).elim
          · intro h; dsimp only at h; omega
        · have hdm : 3 ≤ G.degree (c₁ ⟨m, by omega⟩) := by
            have := hLW.1 (c₁ ⟨m, by omega⟩)
            have : G.degree (c₁ ⟨m, by omega⟩) ≠ 2 := fun h => hme (hm.mp h)
            omega
          have hdm1 : G.degree (c₁ ⟨m + 1, hk⟩) = 2 := by
            have := hno_consec1 ⟨m, by omega⟩ hdm; rwa [hstep] at this
          exact ⟨fun _ => by dsimp only; omega, fun _ => hdm1⟩
    have heven : t % 2 = 0 := by
      have hadj_wrap : G.Adj (c₁ ⟨t - 1, by omega⟩) (c₁ ⟨0, ht0⟩) := by
        have h := hc1.2.2 ⟨t - 1, by omega⟩
        have hmod : (t - 1 + 1) % t = 0 := by rw [show t - 1 + 1 = t by omega, Nat.mod_self]
        convert h using 2; exact Fin.ext hmod.symm
      have hne2 : G.degree (c₁ ⟨t - 1, by omega⟩) ≠ 2 := fun h => hind _ _ hadj_wrap h hc1_0
      have : (t - 1) % 2 ≠ 0 := fun h => hne2 ((halt ⟨t - 1, by omega⟩).mpr h)
      omega
    have ht8 : 8 ≤ t := by omega
    have hshort8 : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 8 ≤ t' :=
      fun t' c' hc' => le_trans ht8 (hshort t' c' hc')
    let x₁ := c₁ ⟨1, by omega⟩
    let x₂ := c₁ ⟨2, by omega⟩
    let x₃ := c₁ ⟨3, by omega⟩
    let x₄ := c₁ ⟨4, by omega⟩
    let x₅ := c₁ ⟨5, by omega⟩
    have hadj_step : ∀ j (hj : j + 1 < t), G.Adj (c₁ ⟨j, by omega⟩) (c₁ ⟨j + 1, hj⟩) := by
      intro j hj; have h := hc1.2.2 ⟨j, by omega⟩; simpa [Nat.mod_eq_of_lt hj] using h
    have h12 : G.Adj x₁ x₂ := hadj_step 1 (by omega)
    have h23 : G.Adj x₂ x₃ := hadj_step 2 (by omega)
    have h34 : G.Adj x₃ x₄ := hadj_step 3 (by omega)
    have h45 : G.Adj x₄ x₅ := hadj_step 4 (by omega)
    have hd2 : G.degree x₂ = 2 := (halt ⟨2, by omega⟩).mpr (by simp)
    have hd4 : G.degree x₄ = 2 := (halt ⟨4, by omega⟩).mpr (by simp)
    have hcinj : ∀ (a b : ℕ) (ha : a < t) (hb : b < t), a ≠ b → c₁ ⟨a, ha⟩ ≠ c₁ ⟨b, hb⟩ :=
      fun _ _ _ _ hab h => hab (congrArg Fin.val (hc1.2.1 h))
    have hN2 : ∀ z, G.Adj x₂ z ↔ z = x₃ ∨ z = x₁ := by
      obtain ⟨s, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd2 h23
      have : s = x₁ := by rcases (hiff x₁).mp h12.symm with h | h; exact (hcinj 1 3 (by omega) (by omega) (by omega) h).elim; exact h.symm
      subst this; exact hiff
    have hN4 : ∀ z, G.Adj x₄ z ↔ z = x₃ ∨ z = x₅ := by
      obtain ⟨s, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd4 h34.symm
      have : s = x₅ := by rcases (hiff x₅).mp h45 with h | h; exact (hcinj 5 3 (by omega) (by omega) (by omega) h).elim; exact h.symm
      subst this; exact hiff
    rcases claim3 hL6 ih hLW hind (hcinj 2 4 (by omega) (by omega) (by omega)) (hcinj 1 5 (by omega) (by omega) (by omega)) hd2 hd4 hN2 hN4 with
      hdone | ⟨hd1_3, h1S2⟩ | ⟨hd5_3, h5S2⟩ | ⟨_, _, z, h1z, h5z, hdz⟩ | ⟨_, _, h15, _⟩
    · exact hdone
    · exact girth7_alt_with_x1_deg3 ih hLW hind hc1 hshort ht8 heven halt hd1_3 h1S2
    · -- Reverse-rotated cycle c₂(j) = c₁((6 + t - j) % t) maps 1 ↦ x₅, 2 ↦ x₄
      have hc1_rot := (cycle_rotate hc1 ⟨6, by omega⟩).1
      have hc2 := (cycle_reverse hc1_rot).1
      let c₂ : Fin t → Fin n := fun j => c₁ (cycShift ht0 ⟨(t - j.1) % t, Nat.mod_lt _ ht0⟩ 6)
      have hc2_idx : ∀ j : Fin t, (cycShift ht0 ⟨(t - j.1) % t, Nat.mod_lt _ ht0⟩ 6).1 =
          if j.1 ≤ 6 then 6 - j.1 else t + 6 - j.1 := by
        intro j; dsimp only [cycShift]
        by_cases hj0 : j.1 = 0
        · simp [hj0, Nat.mod_eq_of_lt (by omega : 6 < t)]
        · rw [Nat.mod_eq_of_lt (by omega : t - j.1 < t)]
          split_ifs with hle
          · have : t - j.1 + 6 = (6 - j.1) + t := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have : t - j.1 + 6 = t + 6 - j.1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
      have hc2_1 : c₂ ⟨1, by omega⟩ = x₅ := by
        dsimp only [c₂, x₅]; congr 1; apply Fin.ext; rw [hc2_idx ⟨1, by omega⟩]; simp
      have hc2_2 : c₂ ⟨2, by omega⟩ = x₄ := by
        dsimp only [c₂, x₄]; congr 1; apply Fin.ext; rw [hc2_idx ⟨2, by omega⟩]; simp
      have halt2 : ∀ j : Fin t, G.degree (c₂ j) = 2 ↔ j.1 % 2 = 0 := by
        intro j
        rw [halt, hc2_idx]
        split_ifs with hle <;> omega
      have hd1' : G.degree (c₂ ⟨1, by omega⟩) = 3 := by rw [hc2_1]; exact hd5_3
      have h1S2' : ∀ z, G.Adj (c₂ ⟨1, by omega⟩) z → z ≠ c₂ ⟨2, by omega⟩ → G.degree z = 2 := by
        rw [hc2_1, hc2_2]; exact h5S2
      exact girth7_alt_with_x1_deg3 ih hLW hind hc2 hshort ht8 heven halt2 hd1' h1S2'
    · exfalso
      have hd1_ne : G.degree x₁ ≠ 2 := fun h => by have h1 := (halt ⟨1, by omega⟩).mp h; simp at h1
      have hd3_ne : G.degree x₃ ≠ 2 := fun h => by have h3 := (halt ⟨3, by omega⟩).mp h; simp at h3
      have hd5_ne : G.degree x₅ ≠ 2 := fun h => by have h5 := (halt ⟨5, by omega⟩).mp h; simp at h5
      have hz1 : z ≠ x₁ := ne_of_deg_ne G (by omega)
      have hz3 : z ≠ x₃ := ne_of_deg_ne G (by omega)
      have hz5 : z ≠ x₅ := ne_of_deg_ne G (by omega)
      have hz2 : z ≠ x₂ := fun h => by
        subst h; rcases (hN2 x₅).mp h5z.symm with h1 | h1
        · exact hcinj 5 3 (by omega) (by omega) (by omega) h1
        · exact hcinj 5 1 (by omega) (by omega) (by omega) h1
      have hz4 : z ≠ x₄ := fun h => by
        subst h; rcases (hN4 x₁).mp h1z.symm with h1 | h1
        · exact hcinj 1 3 (by omega) (by omega) (by omega) h1
        · exact hcinj 1 5 (by omega) (by omega) (by omega) h1
      exact no_sixCycle_nodup (by omega) hshort8 h12 h23 h34 h45 h5z h1z.symm (by
        dsimp only [x₁, x₂, x₃, x₄, x₅] at hz1 hz2 hz3 hz4 hz5 ⊢
        simp [hcinj 1 2 (by omega) (by omega) (by omega), hcinj 1 3 (by omega) (by omega) (by omega),
          hcinj 1 4 (by omega) (by omega) (by omega), hcinj 1 5 (by omega) (by omega) (by omega),
          hcinj 2 3 (by omega) (by omega) (by omega), hcinj 2 4 (by omega) (by omega) (by omega),
          hcinj 2 5 (by omega) (by omega) (by omega), hcinj 3 4 (by omega) (by omega) (by omega),
          hcinj 3 5 (by omega) (by omega) (by omega), hcinj 4 5 (by omega) (by omega) (by omega),
          hz1.symm, hz2.symm, hz3.symm, hz4.symm, hz5.symm])
    · exfalso
      exact no_fiveCycle_nodup (by omega) hshort8 h12 h23 h34 h45 h15.symm (by
        change ([⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩].map c₁).Nodup
        apply List.Nodup.map hc1.2.1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Fin.ext_iff, not_false_eq_true]
        repeat' (first | constructor | omega))

/-! ## 11. Main Theorem: Lam–Wei (2007) Theorem 3 from Lemma 6 -/

/-- Strong-induction form of Lam–Wei Theorem 3 on `Fin n`. -/
private lemma lam_wei_of_lemma6_fin (hL6 : LWLemma6) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsLamWei G → 2 * totalDominationNumber G ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    -- Inner strong induction on `G.edgeFinset.card` to reduce to edge-minimal graphs
    have hinner : ∀ (m : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.edgeFinset.card = m → IsLamWei G → 2 * totalDominationNumber G ≤ n := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ihm =>
        intro G _ hmcard hLW
        -- Check if G has a removable edge
        by_cases hmin : IsEdgeMinimal G
        · -- Base case n = 0
          by_cases hn0 : n = 0
          · subst hn0
            have h0 : totalDominationNumber G = 0 := by
              have hle : totalDominationNumber G ≤ (∅ : Finset (Fin 0)).card :=
                totalDominationNumber_le (fun v => Fin.elim0 v)
              simpa using hle
            omega
          have hn : 0 < n := Nat.pos_of_ne_zero hn0
          -- If δ(G) ≥ 3, close immediately via Thomassé–Yeo
          by_cases h3 : ∀ v : Fin n, 3 ≤ G.degree v
          · simpa [Fintype.card_fin] using close_of_minDegree_ge_three h3
          -- If G is disconnected, close by IH on each component
          by_cases hconn : G.Connected
          · -- If S₂(G) is not independent, close directly via hL6 + IH
            by_cases hind : IsIndepS2 G
            · -- Connected, edge-minimal, S₂ ≠ ∅, S₂ independent: take optimal shortest cycle
              have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
              obtain ⟨t, c, hc, hshort, hmax⟩ := exists_optimal_shortest_cycle hne hLW.1
              have ht3 : 3 ≤ t := hc.1
              by_cases ht_3 : t = 3
              · subst ht_3; exact claim4 hL6 ih hLW hmin hind hconn hc
              by_cases ht_4 : t = 4
              · subst ht_4; exact claim5 hL6 ih hLW hmin hind hconn hc hshort
              by_cases ht_5 : t = 5
              · subst ht_5; exact claim6 hL6 ih hLW hmin hind hconn hc hshort
              by_cases ht_6 : t = 6
              · subst ht_6; exact claim7 hL6 ih hLW hmin hind hconn hc hshort hmax
              exact claim_girth_ge7 hL6 ih hLW hmin hind hc hshort (by omega)
            · have hP2 : ∃ x₁ x₂ : Fin n, G.Adj x₁ x₂ ∧ G.degree x₁ = 2 ∧ G.degree x₂ = 2 := by
                unfold IsIndepS2 at hind
                push Not at hind
                exact hind
              exact theorem_of_has_P2 hL6 ih G hLW hP2
          · exact close_of_disconnected ih hLW hconn hn
        · -- Removable edge exists: delete it and apply inner IH
          unfold IsEdgeMinimal at hmin
          push Not at hmin
          obtain ⟨u, v, huv, hLW_del⟩ := hmin
          let G₁ := G.deleteEdges {s(u, v)}
          have hsub : G₁ ≤ G := SimpleGraph.deleteEdges_le {s(u, v)}
          have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
          have hnotmem : s(u, v) ∉ G₁.edgeFinset := by
            rw [SimpleGraph.mem_edgeFinset]
            exact fun h => (SimpleGraph.deleteEdges_adj.mp h).2 (Set.mem_singleton _)
          have hlt_card : G₁.edgeFinset.card < m := by
            rw [← hmcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hsub (SimpleGraph.mem_edgeFinset.mp he)),
              fun heq => hnotmem (heq ▸ hmem)⟩
          have hle_td : totalDominationNumber G ≤ totalDominationNumber G₁ :=
            totalDominationNumber_anti hsub (hasNoIsolated_of_two_le_degree hLW_del.1)
          have hle_G1 : 2 * totalDominationNumber G₁ ≤ n := ihm G₁.edgeFinset.card hlt_card G₁ rfl hLW_del
          omega
    intro G _ hLW
    exact hinner G.edgeFinset.card G rfl hLW

/-- **Lam–Wei (2007) Theorem 3** (from Lemma 6): every finite graph `G` with minimum degree ≥ 2
and no `P₃` in `S₂(G)` satisfies `2 * totalDominationNumber G ≤ Fintype.card V`. -/
theorem lam_wei_of_lemma6
    (hL6 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, 2 ≤ G.degree v) →
      (∀ v : Fin n, G.degree v = 2 →
        ∀ u w : Fin n, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w) →
      (∀ u v : Fin n, G.Adj u v →
        ¬ ((∀ w : Fin n, 2 ≤ (G.deleteEdges {s(u, v)}).degree w) ∧
           (∀ w : Fin n, (G.deleteEdges {s(u, v)}).degree w = 2 →
             ∀ a b : Fin n, (G.deleteEdges {s(u, v)}).Adj w a → (G.deleteEdges {s(u, v)}).Adj w b →
               (G.deleteEdges {s(u, v)}).degree a = 2 → (G.deleteEdges {s(u, v)}).degree b = 2 → a = b))) →
      (∃ x₁ x₂ : Fin n, G.Adj x₁ x₂ ∧ G.degree x₁ = 2 ∧ G.degree x₂ = 2) →
      ∃ (Q : Finset (Fin n)) (G' : SimpleGraph {v : Fin n // v ∉ Q}) (_ : DecidableRel G'.Adj),
        Q.Nonempty ∧
        (∀ v, 2 ≤ G'.degree v) ∧
        (∀ v, G'.degree v = 2 →
          ∀ u w, G'.Adj v u → G'.Adj v w → G'.degree u = 2 → G'.degree w = 2 → u = w) ∧
        2 * totalDominationNumber G ≤ 2 * totalDominationNumber G' + Q.card)
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hnoP3 : ∀ v : V, G.degree v = 2 →
      ∀ u w : V, G.Adj v u → G.Adj v w → G.degree u = 2 → G.degree w = 2 → u = w) :
    2 * totalDominationNumber G ≤ Fintype.card V := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let _ : DecidableRel H.Adj := fun a b =>
    decidable_of_iff (G.Adj (e.symm a) (e.symm b)) (by
      simp only [H, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
      constructor
      · intro h; exact ⟨e.symm a, e.symm b, h, e.apply_symm_apply a, e.apply_symm_apply b⟩
      · rintro ⟨x, y, hxy, rfl, rfl⟩; simpa using hxy)
  let iso : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [H, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨x, y, hxy, hx, hy⟩; rw [← e.injective hx, ← e.injective hy]; exact hxy
        · intro hab; exact ⟨a, b, hab, rfl, rfl⟩ }
  have hLW_H : IsLamWei H := isLamWei_iso iso ⟨hmin, hnoP3⟩
  rw [totalDominationNumber_iso iso]
  exact lam_wei_of_lemma6_fin hL6 (Fintype.card V) H hLW_H
