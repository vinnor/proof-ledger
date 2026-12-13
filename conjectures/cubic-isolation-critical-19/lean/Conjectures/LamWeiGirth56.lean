import Conjectures.LamWeiBase

set_option autoImplicit false

open SimpleGraph

/-!
# Lam–Wei (2007) Theorem 3 — Claims 6 and 7 (Girths `t = 5` and `t = 6`)
-/

/-! ## 8. Claim 6 (`t = 5`, Girth 5) -/

/-- Claim 6 Case 2: `d(u₃) = 2` and `3 ≤ d(u₄)`. -/
private lemma claim6_case2 (hL6 : LWLemma6) {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 5 ≤ t')
    {x₀ x₁ x₂ x₃ x₄ u₃ u₄ w₃ : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄)
    (h40 : G.Adj x₄ x₀) (h3u3 : G.Adj x₃ u₃) (h4u4 : G.Adj x₄ u₄) (hu3w : G.Adj u₃ w₃)
    (hd0 : G.degree x₀ = 2) (hd2 : G.degree x₂ = 2) (hdu3 : G.degree u₃ = 2)
    (hd3 : G.degree x₃ = 3) (hd4 : G.degree x₄ = 3) (hdu4 : 3 ≤ G.degree u₄)
    (hN0 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x₄)
    (hN2 : ∀ z, G.Adj x₂ z ↔ z = x₁ ∨ z = x₃)
    (hN3 : ∀ z, G.Adj x₃ z ↔ z = x₂ ∨ z = x₄ ∨ z = u₃)
    (hN4 : ∀ z, G.Adj x₄ z ↔ z = x₀ ∨ z = x₃ ∨ z = u₄)
    (hNu3 : ∀ z, G.Adj u₃ z ↔ z = x₃ ∨ z = w₃)
    (hx02 : x₀ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx14 : x₁ ≠ x₄)
    (hu32 : u₃ ≠ x₂) (hu40 : u₄ ≠ x₀) (hw3_ne3 : w₃ ≠ x₃) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b c : Fin n}, G.Adj a b → G.Adj b c → G.Adj c a → False :=
    fun hab hbc hca => no_triangle_of_girth_ge4 (by omega) hshort hab hbc hca
  have h4c : ∀ {a b c d : Fin n}, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False :=
    fun hab hbc hcd hda hac hbd => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbc hcd hda hac hbd
  have hd1 : 3 ≤ G.degree x₁ := by have := hLW.1 x₁; have := hind x₀ x₁ h01 hd0; omega
  have hdw3 : 3 ≤ G.degree w₃ := by have := hLW.1 w₃; have := hind u₃ w₃ hu3w hdu3; omega
  have hx34 : x₃ ≠ x₄ := h34.ne
  have hx03 : x₀ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hx24 : x₂ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hu34 : u₃ ≠ u₄ := ne_of_deg_ne G (by omega)
  have hu3_ne0 : u₃ ≠ x₀ := by
    intro h; rcases (hN0 x₃).mp (h ▸ h3u3.symm) with h' | h'
    · exact hx13 h'.symm
    · exact hx34 h'
  have hu3_ne4 : u₃ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hu4_ne2 : u₄ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hu4_ne3 : u₄ ≠ x₃ := by
    intro h
    have hsub : G.neighborFinset x₄ ⊆ {x₀, x₃} := by
      intro z hz; rw [SimpleGraph.mem_neighborFinset, hN4, h] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hd4] at hle
    have := Finset.card_le_two (a := x₀) (b := x₃); omega
  have hw3_ne0 : w₃ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw3_ne1 : w₃ ≠ x₁ := by
    intro h; exact h4c h12 h23 h3u3 (h ▸ hu3w) hx13 hu32.symm
  have hw3_ne2 : w₃ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hw3_ne4 : w₃ ≠ x₄ := by intro h; exact htri h34 (h ▸ hu3w.symm) h3u3.symm
  have hw3_ne_u4 : w₃ ≠ u₄ := by
    intro h; exact h4c h34 h4u4 (h ▸ hu3w.symm) h3u3.symm hu4_ne3.symm hu3_ne4.symm
  have hno_c : ∀ z, G.Adj x₄ z → G.Adj u₄ z → G.degree z ≠ 2 := fun z h4z hu4z _ =>
    htri h4u4 hu4z h4z.symm
  have hu4_spec : G.degree u₄ = 3 ∧ ∀ z, G.Adj u₄ z → z ≠ x₄ → G.degree z = 2 := by
    rcases claim1_no_common_S2 hLW hmin hind h4u4 (by omega) hdu4 hno_c with ⟨_, h⟩ | h
    · have := h x₃ h34.symm hu4_ne3.symm; omega
    · exact h
  obtain ⟨a, b, hab, ha4, hb4, hu4a, hu4b, hNu4⟩ := exists_two_other_of_deg3 hu4_spec.1 h4u4.symm
  have hda : G.degree a = 2 := hu4_spec.2 a hu4a ha4
  have hdb : G.degree b = 2 := hu4_spec.2 b hu4b hb4
  have hxa : a ≠ x₀ ∧ a ≠ x₁ ∧ a ≠ x₂ ∧ a ≠ x₃ ∧ a ≠ x₄ ∧ a ≠ u₃ ∧ a ≠ u₄ ∧ a ≠ w₃ := by
    refine ⟨?_, ne_of_deg_ne G (by omega), ?_, ne_of_deg_ne G (by omega), ha4, ?_, hu4a.ne.symm, ne_of_deg_ne G (by omega)⟩
    · intro h; rcases (hN0 u₄).mp (h ▸ hu4a.symm) with h' | h'
      · exact htri h40 h01 (h' ▸ h4u4.symm)
      · exact h4u4.ne h'.symm
    · intro h; rcases (hN2 u₄).mp (h ▸ hu4a.symm) with h' | h'
      · exact htri h40 h01 (h' ▸ h4u4.symm)
      · exact hu4_ne3 h'
    · intro h; rcases (hNu3 u₄).mp (h ▸ hu4a.symm) with h' | h'
      · exact hu4_ne3 h'
      · exact hw3_ne_u4 h'.symm
  have hxb : b ≠ x₀ ∧ b ≠ x₁ ∧ b ≠ x₂ ∧ b ≠ x₃ ∧ b ≠ x₄ ∧ b ≠ u₃ ∧ b ≠ u₄ ∧ b ≠ w₃ := by
    refine ⟨?_, ne_of_deg_ne G (by omega), ?_, ne_of_deg_ne G (by omega), hb4, ?_, hu4b.ne.symm, ne_of_deg_ne G (by omega)⟩
    · intro h; rcases (hN0 u₄).mp (h ▸ hu4b.symm) with h' | h'
      · exact htri h40 h01 (h' ▸ h4u4.symm)
      · exact h4u4.ne h'.symm
    · intro h; rcases (hN2 u₄).mp (h ▸ hu4b.symm) with h' | h'
      · exact htri h40 h01 (h' ▸ h4u4.symm)
      · exact hu4_ne3 h'
    · intro h; rcases (hNu3 u₄).mp (h ▸ hu4b.symm) with h' | h'
      · exact hu4_ne3 h'
      · exact hw3_ne_u4 h'.symm
  have hclose_adj : ∀ {c : Fin n}, G.degree c = 2 → G.Adj u₄ c → G.Adj w₃ c → c ≠ u₃ →
      2 * totalDominationNumber G ≤ n := by
    intro c hdc hu4c hw3c hcu3
    have hNc : ∀ z, G.Adj c z ↔ z = w₃ ∨ z = u₄ := by
      obtain ⟨t, htne, hct, hiff⟩ := exists_other_neighbor_of_deg2 hdc hw3c.symm
      have htu4 : t = u₄ := by
        rcases (hiff u₄).mp hu4c.symm with rfl | rfl
        · exact (hw3_ne_u4 rfl).elim
        · rfl
      subst htu4; exact hiff
    rcases claim3 hL6 ih hLW hind hcu3.symm hu4_ne3.symm hdu3 hdc
      (fun z => by rw [hNu3]; tauto) hNc with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, z, h3z, hu4z, hz2⟩ | ⟨_, _, h3u4, _⟩
    · exact h
    · have := h x₄ h34 hu3_ne4.symm; omega
    · have := h x₄ h4u4.symm (ne_of_deg_ne G (by omega)); omega
    · rcases (hN3 z).mp h3z with rfl | rfl | rfl
      · rcases (hN2 u₄).mp hu4z.symm with h' | h'
        · exact (htri h40 h01 (h' ▸ h4u4.symm)).elim
        · exact (hu4_ne3 h').elim
      · omega
      · exact (h4c h34 h4u4 hu4z h3u3.symm hu4_ne3.symm hu3_ne4.symm).elim
    · exact (htri h34 h4u4 h3u4.symm).elim
  by_cases hwa : G.Adj w₃ a
  · exact hclose_adj hda hu4a hwa hxa.2.2.2.2.2.1
  by_cases hwb : G.Adj w₃ b
  · exact hclose_adj hdb hu4b hwb hxb.2.2.2.2.2.1
  -- Neither a nor b is adjacent to w₃: pass to G₀ = claim3Graph G x₀ x₂ x₄ x₃, 4-path u₃-x₃-x₄-u₄!
  let G₀ := claim3Graph G x₀ x₂ x₄ x₃
  obtain ⟨hle0, hN0_G0, hN2_G0, hd0_G0, hd2_G0, hnf4_G0, hd4_G0, hnf3_G0, hd3_G0, hother_G0⟩ :=
    claim3Graph_spec hLW hind hx02 hx34.symm hd0 hd2 hN0 hN2
  let Q : Finset (Fin n) := {u₃, x₃, x₄, u₄}
  have hQ4 : Q.card = 4 := by
    simp [Q, Finset.card_insert_of_notMem, h3u3.ne.symm, hu3_ne4, hu34, hx34, hu4_ne3.symm, h4u4.ne]
  let E : Finset (Sym2 (Fin n)) := {s(a, w₃), s(b, w₃)}
  let G' := induceAddEdges G₀ Q E
  have hG0_u3x3 : G₀.Adj u₃ x₃ := by
    have := (hother_G0 u₃ hu3_ne0 hu32 hu3_ne4 h3u3.ne.symm).1
    rw [← SimpleGraph.mem_neighborFinset, this, SimpleGraph.mem_neighborFinset]; exact h3u3.symm
  have hG0_x3x4 : G₀.Adj x₃ x₄ := by
    rw [← SimpleGraph.mem_neighborFinset, hnf3_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hx24.symm, h34⟩
  have hG0_x4u4 : G₀.Adj x₄ u₄ := by
    rw [← SimpleGraph.mem_neighborFinset, hnf4_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hu40, h4u4⟩
  have hG0_u3w : G₀.Adj u₃ w₃ := by
    have := (hother_G0 u₃ hu3_ne0 hu32 hu3_ne4 h3u3.ne.symm).1
    rw [← SimpleGraph.mem_neighborFinset, this, SimpleGraph.mem_neighborFinset]; exact hu3w
  have hG0_u4a : G₀.Adj u₄ a := by
    have := (hother_G0 u₄ hu40 hu4_ne2 h4u4.ne.symm hu4_ne3).1
    rw [← SimpleGraph.mem_neighborFinset, this, SimpleGraph.mem_neighborFinset]; exact hu4a
  have hG0_u4b : G₀.Adj u₄ b := by
    have := (hother_G0 u₄ hu40 hu4_ne2 h4u4.ne.symm hu4_ne3).1
    rw [← SimpleGraph.mem_neighborFinset, this, SimpleGraph.mem_neighborFinset]; exact hu4b
  have hN_Q_G0 : ∀ v : Fin n, v ∉ Q → ∀ q ∈ Q, G₀.Adj v q →
      (v = w₃ ∧ q = u₃) ∨ (v = a ∧ q = u₄) ∨ (v = b ∧ q = u₄) := by
    intro v hvQ q hqQ hvq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hvQ hqQ
    push Not at hvQ
    rcases hqQ with hq | hq | hq | hq
    · rw [hq] at hvq ⊢
      have hnf := (hother_G0 u₃ hu3_ne0 hu32 hu3_ne4 h3u3.ne.symm).1
      have hG : G.Adj u₃ v := (SimpleGraph.mem_neighborFinset G u₃ v).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ u₃ v).mpr hvq.symm)
      rcases (hNu3 v).mp hG with rfl | rfl
      · exact (hvQ.2.1 rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
    · rw [hq] at hvq ⊢
      have hv_mem : v ∈ (G.neighborFinset x₃).erase x₂ := by
        rw [← hnf3_G0, SimpleGraph.mem_neighborFinset]; exact hvq.symm
      rcases Finset.mem_erase.mp hv_mem with ⟨hv2, hvG⟩
      rcases (hN3 v).mp ((SimpleGraph.mem_neighborFinset G x₃ v).mp hvG) with rfl | rfl | rfl
      · exact (hv2 rfl).elim
      · exact (hvQ.2.2.1 rfl).elim
      · exact (hvQ.1 rfl).elim
    · rw [hq] at hvq ⊢
      have hv_mem : v ∈ (G.neighborFinset x₄).erase x₀ := by
        rw [← hnf4_G0, SimpleGraph.mem_neighborFinset]; exact hvq.symm
      rcases Finset.mem_erase.mp hv_mem with ⟨hv0, hvG⟩
      rcases (hN4 v).mp ((SimpleGraph.mem_neighborFinset G x₄ v).mp hvG) with rfl | rfl | rfl
      · exact (hv0 rfl).elim
      · exact (hvQ.2.1 rfl).elim
      · exact (hvQ.2.2.2 rfl).elim
    · rw [hq] at hvq ⊢
      have hnf := (hother_G0 u₄ hu40 hu4_ne2 h4u4.ne.symm hu4_ne3).1
      have hG : G.Adj u₄ v := (SimpleGraph.mem_neighborFinset G u₄ v).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ u₄ v).mpr hvq.symm)
      rcases (hNu4 v).mp hG with rfl | rfl | rfl
      · exact (hvQ.2.2.1 rfl).elim
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have haQ : a ∉ Q := by simp [Q, hxa.2.2.2.1, hxa.2.2.2.2.1, hxa.2.2.2.2.2.1, hxa.2.2.2.2.2.2.1]
  have hbQ : b ∉ Q := by simp [Q, hxb.2.2.2.1, hxb.2.2.2.2.1, hxb.2.2.2.2.2.1, hxb.2.2.2.2.2.2.1]
  have hwQ : w₃ ∉ Q := by simp [Q, hu3w.ne.symm, hw3_ne3, hw3_ne4, hw3_ne_u4]
  have hx0Q : x₀ ∉ Q := by simp [Q, hu3_ne0.symm, hx03, h40.ne.symm, hu40.symm]
  have hx2Q : x₂ ∉ Q := by simp [Q, hu32.symm, h23.ne, hx24, hu4_ne2.symm]
  have hG0_nwa : ¬G₀.Adj w₃ a := fun h => by
    have hnf := (hother_G0 w₃ hw3_ne0 hw3_ne2 hw3_ne4 hw3_ne3).1
    exact hwa ((SimpleGraph.mem_neighborFinset G w₃ a).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ w₃ a).mpr h))
  have hG0_nwb : ¬G₀.Adj w₃ b := fun h => by
    have hnf := (hother_G0 w₃ hw3_ne0 hw3_ne2 hw3_ne4 hw3_ne3).1
    exact hwb ((SimpleGraph.mem_neighborFinset G w₃ b).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ w₃ b).mpr h))
  have hdeg_a' : G'.degree ⟨a, haQ⟩ = 2 := by
    rw [induceAddEdges_deg_star2_left G₀ Q haQ hwQ hab hxa.2.2.2.2.2.2.2 (fun h => hG0_nwa h.symm)]
    have hsd : G₀.neighborFinset a \ Q = (G₀.neighborFinset a).erase u₄ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
      · rintro ⟨hzu, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q_G0 a haQ z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact hxa.2.2.2.2.2.2.2 h
        · exact hzu rfl
        · exact hab h
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ a u₄).mpr hG0_u4a.symm),
      SimpleGraph.card_neighborFinset_eq_degree,
      (hother_G0 a hxa.1 hxa.2.2.1 hxa.2.2.2.2.1 hxa.2.2.2.1).2, hda]
  have hdeg_b' : G'.degree ⟨b, hbQ⟩ = 2 := by
    rw [induceAddEdges_deg_star2_right G₀ Q hbQ hwQ hab hxb.2.2.2.2.2.2.2 (fun h => hG0_nwb h.symm)]
    have hsd : G₀.neighborFinset b \ Q = (G₀.neighborFinset b).erase u₄ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
      · rintro ⟨hzu, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q_G0 b hbQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · exact hxb.2.2.2.2.2.2.2 h
        · exact hab.symm h
        · exact hzu rfl
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ b u₄).mpr hG0_u4b.symm),
      SimpleGraph.card_neighborFinset_eq_degree,
      (hother_G0 b hxb.1 hxb.2.2.1 hxb.2.2.2.2.1 hxb.2.2.2.1).2, hdb]
  have hdeg_w' : G'.degree ⟨w₃, hwQ⟩ = G.degree w₃ + 1 := by
    rw [induceAddEdges_deg_star2_center G₀ Q haQ hbQ hwQ hab hxa.2.2.2.2.2.2.2 hxb.2.2.2.2.2.2.2
      (fun h => hG0_nwa h.symm) (fun h => hG0_nwb h.symm)]
    have hsd : G₀.neighborFinset w₃ \ Q = (G₀.neighborFinset w₃).erase u₃ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
      · rintro ⟨hzu, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q_G0 w₃ hwQ z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hzu rfl
        · exact hxa.2.2.2.2.2.2.2 h.symm
        · exact hxb.2.2.2.2.2.2.2 h.symm
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ w₃ u₃).mpr hG0_u3w.symm),
      SimpleGraph.card_neighborFinset_eq_degree,
      (hother_G0 w₃ hw3_ne0 hw3_ne2 hw3_ne4 hw3_ne3).2]; omega
  have hdeg_other' : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ a → v.1 ≠ b → v.1 ≠ w₃ →
      G'.degree v = G₀.degree v.1 := by
    intro v hva hvb hvw
    rw [induceAddEdges_deg_star2_other G₀ Q v hva hvb hvw]
    have hsd : G₀.neighborFinset v.1 \ Q = G₀.neighborFinset v.1 := by
      ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
      intro hz hzQ
      rcases hN_Q_G0 v.1 v.2 z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hvw h
      · exact hva h
      · exact hvb h
    rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
  have hdeg_eq_G : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x₀ → v.1 ≠ x₂ → v.1 ≠ w₃ →
      G'.degree v = G.degree v.1 := by
    intro v hv0 hv2 hvw
    by_cases hva : v.1 = a
    · have : v = ⟨a, haQ⟩ := Subtype.ext hva; rw [this, hdeg_a', hda]
    by_cases hvb : v.1 = b
    · have : v = ⟨b, hbQ⟩ := Subtype.ext hvb; rw [this, hdeg_b', hdb]
    rw [hdeg_other' v hva hvb hvw]
    exact (hother_G0 v.1 hv0 hv2 (fun h => v.2 (h ▸ by simp [Q])) (fun h => v.2 (h ▸ by simp [Q]))).2
  have hLW' : IsLamWei G' := by
    apply isLamWei_of_two_P2 ⟨x₀, hx0Q⟩ ⟨x₂, hx2Q⟩ ⟨x₀, hx0Q⟩
    · intro v
      by_cases hv0 : v.1 = x₀
      · rw [hdeg_other' v (hv0 ▸ hxa.1.symm) (hv0 ▸ hxb.1.symm) (hv0 ▸ hw3_ne0.symm), hv0, hd0_G0]
      by_cases hv2 : v.1 = x₂
      · rw [hdeg_other' v (hv2 ▸ hxa.2.2.1.symm) (hv2 ▸ hxb.2.2.1.symm) (hv2 ▸ hw3_ne2.symm), hv2, hd2_G0]
      by_cases hvw : v.1 = w₃
      · have : v = ⟨w₃, hwQ⟩ := Subtype.ext hvw; rw [this, hdeg_w']; omega
      rw [hdeg_eq_G v hv0 hv2 hvw]; exact hLW.1 v.1
    · intro z hz hdz
      have hz0 : G₀.Adj x₀ z.1 := by
        rcases hz with hG0 | ⟨_, hE⟩
        · exact hG0
        · simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hE
          rcases hE with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
          · exact (hxa.1.symm h).elim
          · exact (hw3_ne0.symm h).elim
          · exact (hxb.1.symm h).elim
          · exact (hw3_ne0.symm h).elim
      rcases (hN0_G0 z.1).mp hz0 with h | h
      · rw [hdeg_eq_G z (h ▸ h01.ne.symm) (h ▸ h12.ne) (h ▸ hw3_ne1.symm), h] at hdz; omega
      · exact Subtype.ext h
    · intro z hz hdz
      have hz2 : G₀.Adj x₂ z.1 := by
        rcases hz with hG0 | ⟨_, hE⟩
        · exact hG0
        · simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hE
          rcases hE with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
          · exact (hxa.2.2.1.symm h).elim
          · exact (hw3_ne2.symm h).elim
          · exact (hxb.2.2.1.symm h).elim
          · exact (hw3_ne2.symm h).elim
      rcases (hN2_G0 z.1).mp hz2 with h | h
      · rw [hdeg_eq_G z (h ▸ h01.ne.symm) (h ▸ h12.ne) (h ▸ hw3_ne1.symm), h] at hdz; omega
      · exact Subtype.ext h
    · intro u w hu hw hdu hdw
      have hsub : ∀ z : {x : Fin n // x ∉ Q}, G'.Adj ⟨x₀, hx0Q⟩ z → G'.degree z = 2 → z = ⟨x₂, hx2Q⟩ := by
        intro z hz hdz
        have hz0 : G₀.Adj x₀ z.1 := by
          rcases hz with hG0 | ⟨_, hE⟩
          · exact hG0
          · simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hE
            rcases hE with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
            · exact (hxa.1.symm h).elim
            · exact (hw3_ne0.symm h).elim
            · exact (hxb.1.symm h).elim
            · exact (hw3_ne0.symm h).elim
        rcases (hN0_G0 z.1).mp hz0 with h | h
        · rw [hdeg_eq_G z (h ▸ h01.ne.symm) (h ▸ h12.ne) (h ▸ hw3_ne1.symm), h] at hdz; omega
        · exact Subtype.ext h
      exact (hsub u hu hdu).trans (hsub w hw hdw).symm
    · intro u v hu0 hu2 _ hv0 hv2 _ huv hdu hdv
      have hu_ne0 : u.1 ≠ x₀ := fun h => hu0 (Subtype.ext h)
      have hu_ne2 : u.1 ≠ x₂ := fun h => hu2 (Subtype.ext h)
      have hv_ne0 : v.1 ≠ x₀ := fun h => hv0 (Subtype.ext h)
      have hv_ne2 : v.1 ≠ x₂ := fun h => hv2 (Subtype.ext h)
      have hu_new : u.1 ≠ w₃ := by intro h; have : u = ⟨w₃, hwQ⟩ := Subtype.ext h; rw [this, hdeg_w'] at hdu; omega
      have hv_new : v.1 ≠ w₃ := by intro h; have : v = ⟨w₃, hwQ⟩ := Subtype.ext h; rw [this, hdeg_w'] at hdv; omega
      have huvG : G.Adj u.1 v.1 := by
        rcases huv with hG0 | ⟨_, hE⟩
        · have hnf := (hother_G0 u.1 hu_ne0 hu_ne2 (fun h => u.2 (h ▸ by simp [Q])) (fun h => u.2 (h ▸ by simp [Q]))).1
          exact (SimpleGraph.mem_neighborFinset G u.1 v.1).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ u.1 v.1).mpr hG0)
        · simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hE
          rcases hE with (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)
          · exact (hv_new h).elim
          · exact (hu_new h).elim
          · exact (hv_new h).elim
          · exact (hu_new h).elim
      rw [hdeg_eq_G u hu_ne0 hu_ne2 hu_new] at hdu
      rw [hdeg_eq_G v hv_ne0 hv_ne2 hv_new] at hdv
      exact hind u.1 v.1 huvG hdu hdv
  have hleG0 : 2 * totalDominationNumber G₀ ≤ n :=
    close_by_fourPath ih hG0_u3x3 hG0_x3x4 hG0_x4u4 hQ4 E (fun p q _ hE => by
      simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hE
      rcases hE with (⟨hp, hq⟩ | ⟨hp, hq⟩) | (⟨hp, hq⟩ | ⟨hp, hq⟩)
      · exact Or.inr ⟨hp ▸ hG0_u4a, hq ▸ hG0_u3w⟩
      · exact Or.inl ⟨hp ▸ hG0_u3w, hq ▸ hG0_u4a⟩
      · exact Or.inr ⟨hp ▸ hG0_u4b, hq ▸ hG0_u3w⟩
      · exact Or.inl ⟨hp ▸ hG0_u3w, hq ▸ hG0_u4b⟩) hLW'
  exact le_trans (Nat.mul_le_mul_left 2 hle0) hleG0

/-- Claim 6 Case 1.1 helper: `w₃ = w₄` and `d(x₁) = 3` with outside neighbor `u₁ ∈ S₂`. -/
private lemma claim6_sameW_d3 (hL6 : LWLemma6) {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hind : IsIndepS2 G) (hconn : G.Connected)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 5 ≤ t')
    {x₀ x₁ x₂ x₃ x₄ u₃ u₄ w₃ : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄)
    (h40 : G.Adj x₄ x₀) (h3u3 : G.Adj x₃ u₃) (h4u4 : G.Adj x₄ u₄)
    (hu3w : G.Adj u₃ w₃) (hu4w : G.Adj u₄ w₃)
    (hd0 : G.degree x₀ = 2) (hd2 : G.degree x₂ = 2)
    (hdu3 : G.degree u₃ = 2) (hdu4 : G.degree u₄ = 2)
    (hd1 : G.degree x₁ = 3) (hd3 : G.degree x₃ = 3) (hd4 : G.degree x₄ = 3)
    (hN0 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x₄)
    (hN2 : ∀ z, G.Adj x₂ z ↔ z = x₁ ∨ z = x₃)
    (hN3 : ∀ z, G.Adj x₃ z ↔ z = x₂ ∨ z = x₄ ∨ z = u₃)
    (hN4 : ∀ z, G.Adj x₄ z ↔ z = x₀ ∨ z = x₃ ∨ z = u₄)
    (hNu3 : ∀ z, G.Adj u₃ z ↔ z = x₃ ∨ z = w₃)
    (hNu4 : ∀ z, G.Adj u₄ z ↔ z = x₄ ∨ z = w₃)
    (hx02 : x₀ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx14 : x₁ ≠ x₄)
    (hu32 : u₃ ≠ x₂) (hu40 : u₄ ≠ x₀) (hw3_ne3 : w₃ ≠ x₃) (hw3_ne4 : w₃ ≠ x₄)
    (hu1_deg2 : ∀ z, G.Adj x₁ z → z ≠ x₂ → G.degree z = 2) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b c : Fin n}, G.Adj a b → G.Adj b c → G.Adj c a → False :=
    fun hab hbc hca => no_triangle_of_girth_ge4 (by omega) hshort hab hbc hca
  have h4c : ∀ {a b c d : Fin n}, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False :=
    fun hab hbc hcd hda hac hbd => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbc hcd hda hac hbd
  have hdw3 : 3 ≤ G.degree w₃ := by have := hLW.1 w₃; have := hind u₃ w₃ hu3w hdu3; omega
  have hx34 : x₃ ≠ x₄ := h34.ne
  have hu34 : u₃ ≠ u₄ := fun h => htri h34 (h ▸ h4u4) h3u3.symm
  have hw3_ne_x1 : w₃ ≠ x₁ := fun h => h4c h12 h23 h3u3 (h ▸ hu3w) hx13 hu32.symm
  have hx03 : x₀ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hx24 : x₂ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hu3_ne0 : u₃ ≠ x₀ := by
    intro h; rcases (hN0 x₃).mp (h ▸ h3u3.symm) with h' | h'
    · exact hx13 h'.symm
    · exact hx34 h'
  have hu4_ne2 : u₄ ≠ x₂ := by
    intro h; rcases (hN2 x₄).mp (h ▸ h4u4.symm) with h' | h'
    · exact hx14 h'.symm
    · exact hx34 h'.symm
  have hx1_neu3 : x₁ ≠ u₃ := ne_of_deg_ne G (by omega)
  have hx1_neu4 : x₁ ≠ u₄ := ne_of_deg_ne G (by omega)
  have hx3_neu4 : x₃ ≠ u₄ := ne_of_deg_ne G (by omega)
  have hx4_neu3 : x₄ ≠ u₃ := ne_of_deg_ne G (by omega)
  have hw3_ne0 : w₃ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw3_ne2 : w₃ ≠ x₂ := ne_of_deg_ne G (by omega)
  obtain ⟨u₁, hu10, hu12, h1u1, hN1⟩ := exists_third_neighbor_of_deg3 hd1 h01.symm h12 hx02
  have hdu1 : G.degree u₁ = 2 := hu1_deg2 u₁ h1u1 hu12
  obtain ⟨z₁, hz1_ne1, hu1z1, hNu1⟩ := exists_other_neighbor_of_deg2 hdu1 h1u1.symm
  have hdz1 : 3 ≤ G.degree z₁ := by have := hLW.1 z₁; have := hind u₁ z₁ hu1z1 hdu1; omega
  have hu1_ne : u₁ ≠ x₀ ∧ u₁ ≠ x₁ ∧ u₁ ≠ x₂ ∧ u₁ ≠ x₃ ∧ u₁ ≠ x₄ ∧ u₁ ≠ u₃ ∧ u₁ ≠ u₄ ∧ u₁ ≠ w₃ := by
    refine ⟨hu10, h1u1.ne.symm, hu12, ne_of_deg_ne G (by omega), ne_of_deg_ne G (by omega), ?_, ?_, ne_of_deg_ne G (by omega)⟩
    · intro h; rcases (hNu3 x₁).mp (h ▸ h1u1.symm) with h' | h'
      · exact hx13 h'
      · exact hw3_ne_x1 h'.symm
    · intro h; rcases (hNu4 x₁).mp (h ▸ h1u1.symm) with h' | h'
      · exact hx14 h'
      · exact hw3_ne_x1 h'.symm
  have hz1_ne3 : z₁ ≠ x₃ := fun h => h4c h12 h23 (h ▸ hu1z1.symm) h1u1.symm hx13 hu12.symm
  have hz1_ne4 : z₁ ≠ x₄ := fun h => h4c h01 h1u1 (h ▸ hu1z1) h40 hu10.symm hx14
  have hz1_ne0 : z₁ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hz1_ne2 : z₁ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hz1_neu3 : z₁ ≠ u₃ := ne_of_deg_ne G (by omega)
  have hz1_neu4 : z₁ ≠ u₄ := ne_of_deg_ne G (by omega)
  have hQ8_core : ({x₀, x₁, x₂, x₃, x₄, u₃, u₄} : Finset (Fin n)).card = 7 := by
    simp [Finset.card_insert_of_notMem, h01.ne, hx02, hx03, h40.ne.symm,
      hu3_ne0.symm, hu40.symm, h12.ne, hx13, hx14, hx1_neu3, hx1_neu4,
      h23.ne, hx24, hu32.symm, hu4_ne2.symm, hx34, h3u3.ne, hx3_neu4, hx4_neu3, h4u4.ne, hu34]
  by_cases hz1w : z₁ = w₃
  · rcases hz1w with rfl
    by_cases hdw3_3 : G.degree z₁ = 3
    · -- Closed 9-vertex component!
      let S : Finset (Fin n) := {x₀, x₁, x₂, x₃, x₄, u₃, u₄, u₁, z₁}
      let D : Finset (Fin n) := {x₁, u₁, x₃, x₄}
      have hS9 : S.card = 9 := by
        have hw3_not : z₁ ∉ ({x₀, x₁, x₂, x₃, x₄, u₃, u₄, u₁} : Finset (Fin n)) := by
          simp [hw3_ne_x1, hw3_ne3, hw3_ne4, hw3_ne0, hw3_ne2,
            hu3w.ne.symm, hu4w.ne.symm, hu1_ne.2.2.2.2.2.2.2.symm]
        have hu1_not : u₁ ∉ ({x₀, x₁, x₂, x₃, x₄, u₃, u₄} : Finset (Fin n)) := by
          simp [hu1_ne.1, hu1_ne.2.1, hu1_ne.2.2.1, hu1_ne.2.2.2.1, hu1_ne.2.2.2.2.1,
            hu1_ne.2.2.2.2.2.1, hu1_ne.2.2.2.2.2.2.1]
        have h8 : ({x₀, x₁, x₂, x₃, x₄, u₃, u₄, u₁} : Finset (Fin n)).card = 8 := by
          have : ({x₀, x₁, x₂, x₃, x₄, u₃, u₄, u₁} : Finset (Fin n)) = insert u₁ {x₀, x₁, x₂, x₃, x₄, u₃, u₄} := by
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
            · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
          rw [this, Finset.card_insert_of_notMem hu1_not, hQ8_core]
        have : S = insert z₁ {x₀, x₁, x₂, x₃, x₄, u₃, u₄, u₁} := by
          ext z; simp only [S, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
        rw [this, Finset.card_insert_of_notMem hw3_not, h8]
      have hNw3 : ∀ z, G.Adj z₁ z ↔ z = u₃ ∨ z = u₄ ∨ z = u₁ := by
        obtain ⟨t, ht3, ht4, hwt, hiff⟩ := exists_third_neighbor_of_deg3 hdw3_3 hu3w.symm hu4w.symm hu34
        have htu1 : t = u₁ := by
          rcases (hiff u₁).mp hu1z1.symm with rfl | rfl | rfl
          · exact (hu1_ne.2.2.2.2.2.1 rfl).elim
          · exact (hu1_ne.2.2.2.2.2.2.1 rfl).elim
          · rfl
        subst htu1; exact hiff
      refine close_of_closed_tds hconn (S := S) (D := D) ⟨x₀, by simp [S]⟩ (fun v hv w hvw => ?_)
        (fun v hv => ?_) (by have hDle : D.card ≤ 4 := Finset.card_le_four; omega)
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases (hN0 w).mp hvw with rfl | rfl <;> simp
        · rcases (hN1 w).mp hvw with rfl | rfl | rfl <;> simp
        · rcases (hN2 w).mp hvw with rfl | rfl <;> simp
        · rcases (hN3 w).mp hvw with rfl | rfl | rfl <;> simp
        · rcases (hN4 w).mp hvw with rfl | rfl | rfl <;> simp
        · rcases (hNu3 w).mp hvw with rfl | rfl <;> simp
        · rcases (hNu4 w).mp hvw with rfl | rfl <;> simp
        · rcases (hNu1 w).mp hvw with rfl | rfl <;> simp
        · rcases (hNw3 w).mp hvw with rfl | rfl | rfl <;> simp
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨x₁, by simp [D], h01.symm⟩
        · exact ⟨u₁, by simp [D], h1u1.symm⟩
        · exact ⟨x₁, by simp [D], h12⟩
        · exact ⟨x₄, by simp [D], h34.symm⟩
        · exact ⟨x₃, by simp [D], h34⟩
        · exact ⟨x₃, by simp [D], h3u3⟩
        · exact ⟨x₄, by simp [D], h4u4⟩
        · exact ⟨x₁, by simp [D], h1u1⟩
        · exact ⟨u₁, by simp [D], hu1z1⟩
    · -- 4 ≤ d(z₁): attachZ on Q₈ = {x₀, x₁, x₂, x₃, x₄, u₃, u₄, u₁} at a := z₁!
      let Q : Finset (Fin n) := {x₀, x₁, x₂, x₃, x₄, u₃, u₄, u₁}
      let D₀ : Finset (Fin n) := {x₁, u₁, x₃, x₄}
      have hu1_not : u₁ ∉ ({x₀, x₁, x₂, x₃, x₄, u₃, u₄} : Finset (Fin n)) := by
        simp [hu1_ne.1, hu1_ne.2.1, hu1_ne.2.2.1, hu1_ne.2.2.2.1, hu1_ne.2.2.2.2.1,
          hu1_ne.2.2.2.2.2.1, hu1_ne.2.2.2.2.2.2.1]
      have hQ8 : Q.card = 8 := by
        have : Q = insert u₁ {x₀, x₁, x₂, x₃, x₄, u₃, u₄} := by
          ext z; simp only [Q, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
        rw [this, Finset.card_insert_of_notMem hu1_not, hQ8_core]
      have hwQ : z₁ ∉ Q := by
        simp [Q, hw3_ne_x1, hw3_ne3, hw3_ne4, hw3_ne0, hw3_ne2,
          hu3w.ne.symm, hu4w.ne.symm, hu1_ne.2.2.2.2.2.2.2.symm]
      have hw_out : 1 ≤ (G.neighborFinset z₁ \ Q).card := by
        have hsub : G.neighborFinset z₁ ∩ Q ⊆ ({u₃, u₄, u₁} : Finset (Fin n)) := by
          intro z hz
          rcases Finset.mem_inter.mp hz with ⟨hwz, hzQ⟩
          have hadj : G.Adj z₁ z := (SimpleGraph.mem_neighborFinset G z₁ z).mp hwz
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hzQ
          rcases hzQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rcases (hN0 z₁).mp hadj.symm with h' | h'
            · exact (hw3_ne_x1 h').elim
            · exact (hw3_ne4 h').elim
          · rcases (hN1 z₁).mp hadj.symm with h' | h' | h'
            · exact (hw3_ne0 h').elim
            · exact (hw3_ne2 h').elim
            · exact (hu1_ne.2.2.2.2.2.2.2 h'.symm).elim
          · rcases (hN2 z₁).mp hadj.symm with h' | h'
            · exact (hw3_ne_x1 h').elim
            · exact (hw3_ne3 h').elim
          · rcases (hN3 z₁).mp hadj.symm with h' | h' | h'
            · exact (hw3_ne2 h').elim
            · exact (hw3_ne4 h').elim
            · exact (hu3w.ne.symm h').elim
          · rcases (hN4 z₁).mp hadj.symm with h' | h' | h'
            · exact (hw3_ne0 h').elim
            · exact (hw3_ne3 h').elim
            · exact (hu4w.ne.symm h').elim
          · simp
          · simp
          · simp
        have hle3 : (G.neighborFinset z₁ ∩ Q).card ≤ 3 :=
          (Finset.card_le_card hsub).trans Finset.card_le_three
        have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset z₁) Q
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
        omega
      refine close_by_induce_attachZ_single ih hLW.1 hind (Q := Q) (D₀ := D₀) (a := z₁) (k := 4)
        hwQ (by omega) (by omega) (Finset.card_le_four) (fun q hq => ?_) ⟨u₁, by simp [D₀], hu1z1⟩
        (fun v hvQ ⟨q, hq, hvq⟩ => ?_) hw_out
      · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨x₁, by simp [D₀], h01.symm⟩
        · exact ⟨u₁, by simp [D₀], h1u1.symm⟩
        · exact ⟨x₁, by simp [D₀], h12⟩
        · exact ⟨x₄, by simp [D₀], h34.symm⟩
        · exact ⟨x₃, by simp [D₀], h34⟩
        · exact ⟨x₃, by simp [D₀], h3u3⟩
        · exact ⟨x₄, by simp [D₀], h4u4⟩
        · exact ⟨x₁, by simp [D₀], h1u1⟩
      · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hvQ hq
        push Not at hvQ
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases (hN0 v).mp hvq.symm with rfl | rfl; exact (hvQ.2.1 rfl).elim; exact (hvQ.2.2.2.2.1 rfl).elim
        · rcases (hN1 v).mp hvq.symm with rfl | rfl | rfl
          · exact (hvQ.1 rfl).elim
          · exact (hvQ.2.2.1 rfl).elim
          · exact (hvQ.2.2.2.2.2.2.2 rfl).elim
        · rcases (hN2 v).mp hvq.symm with rfl | rfl; exact (hvQ.2.1 rfl).elim; exact (hvQ.2.2.2.1 rfl).elim
        · rcases (hN3 v).mp hvq.symm with rfl | rfl | rfl
          · exact (hvQ.2.2.1 rfl).elim
          · exact (hvQ.2.2.2.2.1 rfl).elim
          · exact (hvQ.2.2.2.2.2.1 rfl).elim
        · rcases (hN4 v).mp hvq.symm with rfl | rfl | rfl
          · exact (hvQ.1 rfl).elim
          · exact (hvQ.2.2.2.1 rfl).elim
          · exact (hvQ.2.2.2.2.2.2.1 rfl).elim
        · rcases (hNu3 v).mp hvq.symm with rfl | rfl; exact (hvQ.2.2.2.1 rfl).elim; rfl
        · rcases (hNu4 v).mp hvq.symm with rfl | rfl; exact (hvQ.2.2.2.2.1 rfl).elim; rfl
        · rcases (hNu1 v).mp hvq.symm with rfl | rfl; exact (hvQ.2.1 rfl).elim; rfl
  -- Now z₁ ≠ w₃
  by_cases hz1w_adj : G.Adj z₁ w₃
  · -- Claim 3 on (u₁, x₂, x₁, z₁, x₃) closes immediately!
    rcases claim3 hL6 ih hLW hind hu12 hz1_ne3 hdu1 hd2 hNu1 hN2 with
      h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, z, hz1z, h3z, hz2⟩ | ⟨_, _, hz13, _⟩
    · exact h
    · have := h w₃ hz1w_adj (ne_of_deg_ne G (by omega)); omega
    · have := h x₄ h34 hx24.symm; omega
    · rcases (hN3 z).mp h3z with rfl | rfl | rfl
      · rcases (hN2 z₁).mp hz1z.symm with h' | h'
        · exact (hz1_ne1 h').elim
        · exact (hz1_ne3 h').elim
      · omega
      · rcases (hNu3 z₁).mp hz1z.symm with h' | h'
        · exact (hz1_ne3 h').elim
        · exact (hz1w h').elim
    · rcases (hN3 z₁).mp hz13.symm with h' | h' | h'
      · exact (hz1_ne2 h').elim
      · exact (hz1_ne4 h').elim
      · exact (hz1_neu3 h').elim
  · -- z₁ ≠ w₃ and ¬G.Adj z₁ w₃: domBlock on Q₈ = {x₀, x₁, x₂, x₃, x₄, u₃, u₄, w₃}, E = star(u₁, N(w₃)\{u₃,u₄})!
    let Q : Finset (Fin n) := {x₀, x₁, x₂, x₃, x₄, u₃, u₄, w₃}
    let S : Finset (Fin n) := G.neighborFinset w₃ \ {u₃, u₄}
    let E : Finset (Sym2 (Fin n)) := S.image (fun y => s(u₁, y))
    let G' := induceAddEdges G Q E
    let D₀ : Finset (Fin n) := {x₁, x₂, w₃, u₄}
    have hw3_not : w₃ ∉ ({x₀, x₁, x₂, x₃, x₄, u₃, u₄} : Finset (Fin n)) := by
      simp [hw3_ne_x1, hw3_ne3, hw3_ne4, hw3_ne0, hw3_ne2, hu3w.ne.symm, hu4w.ne.symm]
    have hQ8 : Q.card = 8 := by
      have : Q = insert w₃ {x₀, x₁, x₂, x₃, x₄, u₃, u₄} := by
        ext z; simp only [Q, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      rw [this, Finset.card_insert_of_notMem hw3_not, hQ8_core]
    have hu1Q : u₁ ∉ Q := by
      simp [Q, hu1_ne.1, hu1_ne.2.1, hu1_ne.2.2.1, hu1_ne.2.2.2.1, hu1_ne.2.2.2.2.1,
        hu1_ne.2.2.2.2.2.1, hu1_ne.2.2.2.2.2.2.1, hu1_ne.2.2.2.2.2.2.2]
    have hScard : S.card = G.degree w₃ - 2 := by
      have hsub : ({u₃, u₄} : Finset (Fin n)) ⊆ G.neighborFinset w₃ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz
        · rw [hz]; exact (SimpleGraph.mem_neighborFinset G w₃ u₃).mpr hu3w.symm
        · rw [hz]; exact (SimpleGraph.mem_neighborFinset G w₃ u₄).mpr hu4w.symm
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hu34]
    have hS_props : ∀ y ∈ S, y ∉ Q ∧ ¬G.Adj u₁ y ∧ y ≠ u₁ := by
      intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hwy, hyu⟩
      have hadj : G.Adj w₃ y := (SimpleGraph.mem_neighborFinset G w₃ y).mp hwy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyu
      have hyQ : y ∉ Q := by
        simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_, ?_, ?_, hyu.1, hyu.2, hadj.ne.symm⟩
        · intro h; rcases (hN0 w₃).mp (h ▸ hadj.symm) with h' | h'
          · exact hw3_ne_x1 h'
          · exact hw3_ne4 h'
        · intro h; rcases (hN1 w₃).mp (h ▸ hadj.symm) with h' | h' | h'
          · exact hw3_ne0 h'
          · exact hw3_ne2 h'
          · exact hu1_ne.2.2.2.2.2.2.2 h'.symm
        · intro h; rcases (hN2 w₃).mp (h ▸ hadj.symm) with h' | h'
          · exact hw3_ne_x1 h'
          · exact hw3_ne3 h'
        · intro h; rcases (hN3 w₃).mp (h ▸ hadj.symm) with h' | h' | h'
          · exact hw3_ne2 h'
          · exact hw3_ne4 h'
          · exact hu3w.ne.symm h'
        · intro h; rcases (hN4 w₃).mp (h ▸ hadj.symm) with h' | h' | h'
          · exact hw3_ne0 h'
          · exact hw3_ne3 h'
          · exact hu4w.ne.symm h'
      have hy_neu1 : y ≠ u₁ := by
        intro h; rcases (hNu1 w₃).mp (h ▸ hadj.symm) with h' | h'
        · exact hw3_ne_x1 h'
        · exact hz1w h'.symm
      have hnu1y : ¬G.Adj u₁ y := by
        intro h; rcases (hNu1 y).mp h with rfl | rfl
        · exact hyQ (by simp [Q])
        · exact hz1w_adj hadj.symm
      exact ⟨hyQ, hnu1y, hy_neu1⟩
    have hu1S : u₁ ∉ S := fun h => (hS_props u₁ h).2.2 rfl
    have hN_Q : ∀ v : Fin n, v ∉ Q → ∀ q ∈ Q, G.Adj v q → (v = u₁ ∧ q = x₁) ∨ (v ∈ S ∧ q = w₃) := by
      intro v hvQ q hq hvq
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hvQ hq
      push Not at hvQ
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hq
      · rcases (hN0 v).mp hvq.symm with rfl | rfl; exact (hvQ.2.1 rfl).elim; exact (hvQ.2.2.2.2.1 rfl).elim
      · rcases (hN1 v).mp hvq.symm with rfl | rfl | rfl
        · exact (hvQ.1 rfl).elim
        · exact (hvQ.2.2.1 rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
      · rcases (hN2 v).mp hvq.symm with rfl | rfl; exact (hvQ.2.1 rfl).elim; exact (hvQ.2.2.2.1 rfl).elim
      · rcases (hN3 v).mp hvq.symm with rfl | rfl | rfl
        · exact (hvQ.2.2.1 rfl).elim
        · exact (hvQ.2.2.2.2.1 rfl).elim
        · exact (hvQ.2.2.2.2.2.1 rfl).elim
      · rcases (hN4 v).mp hvq.symm with rfl | rfl | rfl
        · exact (hvQ.1 rfl).elim
        · exact (hvQ.2.2.2.1 rfl).elim
        · exact (hvQ.2.2.2.2.2.2.1 rfl).elim
      · rcases (hNu3 v).mp hvq.symm with rfl | rfl; exact (hvQ.2.2.2.1 rfl).elim; exact (hvQ.2.2.2.2.2.2.2 rfl).elim
      · rcases (hNu4 v).mp hvq.symm with rfl | rfl; exact (hvQ.2.2.2.2.1 rfl).elim; exact (hvQ.2.2.2.2.2.2.2 rfl).elim
      · rw [hq] at hvq ⊢
        exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G w₃ v).mpr hvq.symm,
          by simp [hvQ.2.2.2.2.2.1, hvQ.2.2.2.2.2.2.1]⟩, rfl⟩
    have hdeg_u1' : G'.degree ⟨u₁, hu1Q⟩ = 1 + S.card := by
      rw [induceAddEdges_deg_star_center G Q S u₁ hu1Q hu1S (fun y hy => ⟨(hS_props y hy).1, (hS_props y hy).2.1⟩)]
      have hsd : G.neighborFinset u₁ \ Q = {z₁} := by
        ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, hNu1, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hzQ⟩; exact (hzQ (by simp [Q])).elim; rfl
        · rintro rfl; refine ⟨Or.inr rfl, ?_⟩
          simp [Q, hz1_ne1, hz1_ne3, hz1_ne4, hz1w, hz1_ne0, hz1_ne2, hz1_neu3, hz1_neu4]
      rw [hsd, Finset.card_singleton]
    have hdeg_other' : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ u₁ → G'.degree v = G.degree v.1 := by
      intro v hvu1
      by_cases hvS : v.1 ∈ S
      · rw [induceAddEdges_deg_star_leaf G Q S u₁ v.1 hu1Q hu1S v.2 hvS (hS_props v.1 hvS).2.1]
        have hsd : G.neighborFinset v.1 \ Q = (G.neighborFinset v.1).erase w₃ := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
          · rintro ⟨hzw, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
            rcases hN_Q v.1 v.2 z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩
            · exact hvu1 h
            · exact hzw rfl
        have hwv : G.Adj v.1 w₃ := ((SimpleGraph.mem_neighborFinset G w₃ v.1).mp (Finset.mem_sdiff.mp hvS).1).symm
        rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G v.1 w₃).mpr hwv),
          SimpleGraph.card_neighborFinset_eq_degree]
        have := hLW.1 v.1; omega
      · rw [induceAddEdges_deg_star_other G Q S u₁ v.1 v.2 hvu1 hvS]
        have hsd : G.neighborFinset v.1 \ Q = G.neighborFinset v.1 := by
          ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
          intro hz hzQ
          rcases hN_Q v.1 v.2 z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩
          · exact hvu1 h
          · exact hvS h
        rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
    have hLW' : IsLamWei G' := by
      by_cases hS1 : S.card = 1
      · obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hS1
        have hyS : y ∈ S := by rw [hy_eq]; simp
        have hyQ : y ∉ Q := (hS_props y hyS).1
        have hdeg_eq_all : ∀ v : {x : Fin n // x ∉ Q}, G'.degree v = G.degree v.1 := by
          intro v
          by_cases hvu1 : v.1 = u₁
          · have : v = ⟨u₁, hu1Q⟩ := Subtype.ext hvu1; rw [this, hdeg_u1', hS1, hdu1]
          · exact hdeg_other' v hvu1
        have hE_iff : ∀ a b : Fin n, s(a, b) ∈ E ↔ (a = u₁ ∧ b = y) ∨ (a = y ∧ b = u₁) := by
          intro a b; simp only [E, hy_eq, Finset.image_singleton, Finset.mem_singleton, Sym2.eq_iff]
        refine ⟨fun v => by rw [hdeg_eq_all]; exact hLW.1 v.1, fun v hv u w hvu hvw hu hw => ?_⟩
        rw [hdeg_eq_all] at hv hu hw
        have huniq : ∀ z : {x : Fin n // x ∉ Q}, G'.Adj v z → G.degree z.1 = 2 →
            (v.1 = u₁ ∧ z.1 = y) ∨ (v.1 = y ∧ z.1 = u₁) := by
          intro z hz hdz
          rcases hz with hG | ⟨_, hE_z⟩
          · exact (hind v.1 z.1 hG hv hdz).elim
          · exact (hE_iff v.1 z.1).mp hE_z
        rcases huniq u hvu hu with ⟨hv1, hu1⟩ | ⟨hvy, hu1⟩
        · rcases huniq w hvw hw with ⟨_, hw1⟩ | ⟨hvy, _⟩
          · exact Subtype.ext (hu1.trans hw1.symm)
          · exact ((hS_props y hyS).2.2 (hvy.symm.trans hv1)).elim
        · rcases huniq w hvw hw with ⟨hv1, _⟩ | ⟨_, hw1⟩
          · exact ((hS_props y hyS).2.2 (hvy.symm.trans hv1)).elim
          · exact Subtype.ext (hu1.trans hw1.symm)
      · refine ⟨fun v => ?_, fun v hv u _ hvu _ hu _ => ?_⟩
        · by_cases hvu1 : v.1 = u₁
          · have : v = ⟨u₁, hu1Q⟩ := Subtype.ext hvu1; rw [this, hdeg_u1']; omega
          · rw [hdeg_other' v hvu1]; exact hLW.1 v.1
        · have hv_ne : v.1 ≠ u₁ := fun h => by
            have : v = ⟨u₁, hu1Q⟩ := Subtype.ext h; rw [this, hdeg_u1'] at hv; omega
          have hu_ne : u.1 ≠ u₁ := fun h => by
            have : u = ⟨u₁, hu1Q⟩ := Subtype.ext h; rw [this, hdeg_u1'] at hu; omega
          rw [hdeg_other' v hv_ne] at hv
          rw [hdeg_other' u hu_ne] at hu
          rcases hvu with hG | ⟨_, hE_vu⟩
          · exact (hind v.1 u.1 hG hv hu).elim
          · rw [Finset.mem_image] at hE_vu
            obtain ⟨y, _, hy_eq⟩ := hE_vu
            rw [Sym2.eq_iff] at hy_eq
            rcases hy_eq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hv_ne h1.symm).elim
            · exact (hu_ne h1.symm).elim
    refine close_by_domBlock ih (Q := Q) (D₀ := D₀) (k := 4) E ⟨x₀, by simp [Q]⟩ (by omega)
      Finset.card_le_four (fun q hq => ?_) (fun a b _ hEab => ?_) hLW'
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨x₁, by simp [D₀], h01.symm⟩
      · exact ⟨x₂, by simp [D₀], h12.symm⟩
      · exact ⟨x₁, by simp [D₀], h12⟩
      · exact ⟨x₂, by simp [D₀], h23⟩
      · exact ⟨u₄, by simp [D₀], h4u4.symm⟩
      · exact ⟨w₃, by simp [D₀], hu3w.symm⟩
      · exact ⟨w₃, by simp [D₀], hu4w.symm⟩
      · exact ⟨u₄, by simp [D₀], hu4w⟩
    · rw [Finset.mem_image] at hEab
      obtain ⟨y, hyS, hy_eq⟩ := hEab
      rw [Sym2.eq_iff] at hy_eq
      rcases hy_eq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨w₃, by simp [D₀], (SimpleGraph.mem_neighborFinset G w₃ b.1).mp (Finset.mem_sdiff.mp hyS).1⟩
      · exact ⟨x₁, by simp [D₀], h1u1⟩

set_option maxHeartbeats 400000 in
/-- Claim 6 Case 1.4: `w₃ ≠ w₄`, `G.Adj w₃ w₄`, `d(w₃) = d(w₄) = 3`. -/
private lemma claim6_diffW_adj_d3 (hL6 : LWLemma6) {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 5 ≤ t')
    {x₀ x₁ x₂ x₃ x₄ u₃ u₄ w₃ w₄ : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h34 : G.Adj x₃ x₄)
    (h40 : G.Adj x₄ x₀) (h3u3 : G.Adj x₃ u₃) (h4u4 : G.Adj x₄ u₄)
    (hu3w : G.Adj u₃ w₃) (hu4w : G.Adj u₄ w₄) (hw34 : G.Adj w₃ w₄)
    (hd0 : G.degree x₀ = 2) (hd2 : G.degree x₂ = 2)
    (hdu3 : G.degree u₃ = 2) (hdu4 : G.degree u₄ = 2)
    (hd3 : G.degree x₃ = 3) (hd4 : G.degree x₄ = 3)
    (hdw3 : G.degree w₃ = 3) (hdw4 : G.degree w₄ = 3)
    (hN0 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x₄)
    (hN2 : ∀ z, G.Adj x₂ z ↔ z = x₁ ∨ z = x₃)
    (hN3 : ∀ z, G.Adj x₃ z ↔ z = x₂ ∨ z = x₄ ∨ z = u₃)
    (hN4 : ∀ z, G.Adj x₄ z ↔ z = x₀ ∨ z = x₃ ∨ z = u₄)
    (hNu3 : ∀ z, G.Adj u₃ z ↔ z = x₃ ∨ z = w₃)
    (hNu4 : ∀ z, G.Adj u₄ z ↔ z = x₄ ∨ z = w₄)
    (hx02 : x₀ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx14 : x₁ ≠ x₄)
    (hu32 : u₃ ≠ x₂) (hu40 : u₄ ≠ x₀) (hw3_ne3 : w₃ ≠ x₃) (hw4_ne4 : w₄ ≠ x₄) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b c : Fin n}, G.Adj a b → G.Adj b c → G.Adj c a → False :=
    fun hab hbc hca => no_triangle_of_girth_ge4 (by omega) hshort hab hbc hca
  have h4c : ∀ {a b c d : Fin n}, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False :=
    fun hab hbc hcd hda hac hbd => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbc hcd hda hac hbd
  have hd1 : 3 ≤ G.degree x₁ := by have := hLW.1 x₁; have := hind x₀ x₁ h01 hd0; omega
  have hx34 : x₃ ≠ x₄ := h34.ne
  have hx03 : x₀ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hx24 : x₂ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hu34 : u₃ ≠ u₄ := fun h => htri h34 (h ▸ h4u4) h3u3.symm
  have hu3_ne0 : u₃ ≠ x₀ := by
    intro h; rcases (hN0 x₃).mp (h ▸ h3u3.symm) with h' | h'
    · exact hx13 h'.symm
    · exact hx34 h'
  have hu4_ne2 : u₄ ≠ x₂ := by
    intro h; rcases (hN2 x₄).mp (h ▸ h4u4.symm) with h' | h'
    · exact hx14 h'.symm
    · exact hx34 h'.symm
  have hw3_ne4 : w₃ ≠ x₄ := fun h => htri h34 (h ▸ hu3w.symm) h3u3.symm
  have hw4_ne3 : w₄ ≠ x₃ := fun h => htri h34 h4u4 (h ▸ hu4w)
  have hw3_ne1 : w₃ ≠ x₁ := fun h => h4c h12 h23 h3u3 (h ▸ hu3w) hx13 hu32.symm
  have hw4_ne1 : w₄ ≠ x₁ := fun h => h4c h40 h01 (h ▸ hu4w.symm) h4u4.symm hx14.symm hu40.symm
  have hu3_ne_w4 : u₃ ≠ w₄ := ne_of_deg_ne G (by omega)
  have hu4_ne_w3 : u₄ ≠ w₃ := ne_of_deg_ne G (by omega)
  have hw3_ne0 : w₃ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw3_ne2 : w₃ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hw4_ne0 : w₄ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw4_ne2 : w₄ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hu3_ne4 : u₃ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hu4_ne3 : u₄ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hx1_neu3 : x₁ ≠ u₃ := ne_of_deg_ne G (by omega)
  have hx1_neu4 : x₁ ≠ u₄ := ne_of_deg_ne G (by omega)
  obtain ⟨a₃, ha3_u3, ha3_w4, hw3a3, hNw3⟩ := exists_third_neighbor_of_deg3 hdw3 hu3w.symm hw34 hu3_ne_w4
  obtain ⟨a₄, ha4_u4, ha4_w3, hw4a4, hNw4⟩ := exists_third_neighbor_of_deg3 hdw4 hu4w.symm hw34.symm hu4_ne_w3
  have ha34 : a₃ ≠ a₄ := fun h => htri hw34 (h ▸ hw4a4) hw3a3.symm
  have ha3_out : a₃ ≠ x₀ ∧ a₃ ≠ x₂ ∧ a₃ ≠ x₃ ∧ a₃ ≠ x₄ ∧ a₃ ≠ u₃ ∧ a₃ ≠ u₄ ∧ a₃ ≠ w₃ ∧ a₃ ≠ w₄ := by
    refine ⟨?_, ?_, ?_, ?_, ha3_u3, ?_, hw3a3.ne.symm, ha3_w4⟩
    · intro h; rcases (hN0 w₃).mp (h ▸ hw3a3.symm) with h' | h'
      · exact hw3_ne1 h'
      · exact hw3_ne4 h'
    · intro h; rcases (hN2 w₃).mp (h ▸ hw3a3.symm) with h' | h'
      · exact hw3_ne1 h'
      · exact hw3_ne3 h'
    · intro h; exact htri h3u3 hu3w (h ▸ hw3a3)
    · intro h; exact h4c h34 (h ▸ hw3a3.symm) hu3w.symm h3u3.symm hw3_ne3.symm hu3_ne4.symm
    · intro h; exact htri hw34 hu4w.symm (h ▸ hw3a3.symm)
  have ha4_out : a₄ ≠ x₀ ∧ a₄ ≠ x₂ ∧ a₄ ≠ x₃ ∧ a₄ ≠ x₄ ∧ a₄ ≠ u₃ ∧ a₄ ≠ u₄ ∧ a₄ ≠ w₃ ∧ a₄ ≠ w₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ha4_u4, ha4_w3, hw4a4.ne.symm⟩
    · intro h; rcases (hN0 w₄).mp (h ▸ hw4a4.symm) with h' | h'
      · exact hw4_ne1 h'
      · exact hw4_ne4 h'
    · intro h; rcases (hN2 w₄).mp (h ▸ hw4a4.symm) with h' | h'
      · exact hw4_ne1 h'
      · exact hw4_ne3 h'
    · intro h; exact h4c h34 h4u4 hu4w (h ▸ hw4a4) hu4_ne3.symm hw4_ne4.symm
    · intro h; exact htri h4u4 hu4w (h ▸ hw4a4)
    · intro h; exact htri hw34 (h ▸ hw4a4) hu3w
  have hQ8_card : ({x₂, x₃, u₃, w₃, x₀, x₄, u₄, w₄} : Finset (Fin n)).card = 8 := by
    simp [Finset.card_insert_of_notMem, h23.ne, hu32.symm, hw3_ne2.symm,
      hx02.symm, hx24, hu4_ne2.symm, hw4_ne2.symm,
      h3u3.ne, hw3_ne3.symm, hx03.symm, hx34, hu4_ne3.symm, hw4_ne3.symm,
      hu3w.ne, hu3_ne0, hu3_ne4, hu34, hu3_ne_w4,
      hw3_ne0, hw3_ne4, hu4_ne_w3.symm, hw34.ne,
      h40.ne.symm, hu40.symm, hw4_ne0.symm, h4u4.ne, hw4_ne4.symm, hu4w.ne]
  -- Helper for Subcase 1.4a (a₃ = x₁, symmetrically a₄ = x₁): attachZ_single on Q₉ at a₄!
  have hcase_eq_x1 : ∀ {y₀ y₂ y₃ y₄ v₃ v₄ z₃ z₄ b₄ : Fin n},
      G.Adj y₀ x₁ → G.Adj x₁ y₂ → G.Adj y₂ y₃ → G.Adj y₃ y₄ → G.Adj y₄ y₀ →
      G.Adj y₃ v₃ → G.Adj y₄ v₄ → G.Adj v₃ z₃ → G.Adj v₄ z₄ → G.Adj z₃ z₄ →
      G.Adj z₃ x₁ → G.Adj z₄ b₄ →
      G.degree y₀ = 2 → G.degree y₂ = 2 → G.degree v₃ = 2 → G.degree v₄ = 2 →
      G.degree y₃ = 3 → G.degree y₄ = 3 → G.degree z₃ = 3 → G.degree z₄ = 3 →
      (∀ z, G.Adj y₀ z ↔ z = x₁ ∨ z = y₄) → (∀ z, G.Adj y₂ z ↔ z = x₁ ∨ z = y₃) →
      (∀ z, G.Adj y₃ z ↔ z = y₂ ∨ z = y₄ ∨ z = v₃) → (∀ z, G.Adj y₄ z ↔ z = y₀ ∨ z = y₃ ∨ z = v₄) →
      (∀ z, G.Adj v₃ z ↔ z = y₃ ∨ z = z₃) → (∀ z, G.Adj v₄ z ↔ z = y₄ ∨ z = z₄) →
      (∀ z, G.Adj z₃ z ↔ z = v₃ ∨ z = z₄ ∨ z = x₁) → (∀ z, G.Adj z₄ z ↔ z = v₄ ∨ z = z₃ ∨ z = b₄) →
      ({y₂, y₃, v₃, z₃, y₀, y₄, v₄, z₄} : Finset (Fin n)).card = 8 →
      y₀ ≠ y₂ →
      x₁ ∉ ({y₂, y₃, v₃, z₃, y₀, y₄, v₄, z₄} : Finset (Fin n)) →
      b₄ ∉ ({x₁, y₂, y₃, v₃, z₃, y₀, y₄, v₄, z₄} : Finset (Fin n)) →
      2 * totalDominationNumber G ≤ n := by
    intro y₀ y₂ y₃ y₄ v₃ v₄ z₃ z₄ b₄
      hy01 hy12 hy23 hy34 hy40 hy3v3 hy4v4 hv3z3 hv4z4 hz34 hz3x1 hz4b4
      hdy0 hdy2 hdv3 hdv4 hdy3 hdy4 hdz3 hdz4
      hNy0 hNy2 hNy3 hNy4 hNv3 hNv4 hNz3 hNz4 hQ8c hy02 hx1_not hb4_not
    have hd1_3 : G.degree x₁ = 3 := by
      have hno : ∀ z, G.Adj x₁ z → G.Adj z₃ z → G.degree z ≠ 2 := fun z h1z hz3z _ =>
        htri hz3x1 h1z hz3z.symm
      rcases claim1_no_common_S2 hLW hmin hind hz3x1.symm hd1 (by omega) hno with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · have := h z₄ hz34 (fun h' => hx1_not (by simp [h'])); omega
    have hNx1 : ∀ z, G.Adj x₁ z ↔ z = y₀ ∨ z = y₂ ∨ z = z₃ := by
      obtain ⟨t, ht0, ht2, h1t, hiff⟩ := exists_third_neighbor_of_deg3 hd1_3 hy01.symm hy12 hy02
      have htz3 : t = z₃ := by
        rcases (hiff z₃).mp hz3x1.symm with h' | h' | rfl
        · exact (ne_of_deg_ne G (by omega) h').elim
        · exact (ne_of_deg_ne G (by omega) h').elim
        · rfl
      subst htz3; exact hiff
    let Q : Finset (Fin n) := {x₁, y₂, y₃, v₃, z₃, y₀, y₄, v₄, z₄}
    let D₀ : Finset (Fin n) := {y₃, y₄, z₃, z₄}
    have hQ9 : Q.card = 9 := by
      rw [show Q = insert x₁ {y₂, y₃, v₃, z₃, y₀, y₄, v₄, z₄} from rfl,
        Finset.card_insert_of_notMem hx1_not, hQ8c]
    have hQ_to_b4 : ∀ v : Fin n, v ∉ Q → (∃ q ∈ Q, G.Adj v q) → v = b₄ := by
      intro v hvQ ⟨q, hq, hvq⟩
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hvQ hq
      push Not at hvQ
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases (hNx1 v).mp hvq.symm with rfl | rfl | rfl
        · exact (hvQ.2.2.2.2.2.1 rfl).elim
        · exact (hvQ.2.1 rfl).elim
        · exact (hvQ.2.2.2.2.1 rfl).elim
      · rcases (hNy2 v).mp hvq.symm with rfl | rfl
        · exact (hvQ.1 rfl).elim
        · exact (hvQ.2.2.1 rfl).elim
      · rcases (hNy3 v).mp hvq.symm with rfl | rfl | rfl
        · exact (hvQ.2.1 rfl).elim
        · exact (hvQ.2.2.2.2.2.2.1 rfl).elim
        · exact (hvQ.2.2.2.1 rfl).elim
      · rcases (hNv3 v).mp hvq.symm with rfl | rfl
        · exact (hvQ.2.2.1 rfl).elim
        · exact (hvQ.2.2.2.2.1 rfl).elim
      · rcases (hNz3 v).mp hvq.symm with rfl | rfl | rfl
        · exact (hvQ.2.2.2.1 rfl).elim
        · exact (hvQ.2.2.2.2.2.2.2.2 rfl).elim
        · exact (hvQ.1 rfl).elim
      · rcases (hNy0 v).mp hvq.symm with rfl | rfl
        · exact (hvQ.1 rfl).elim
        · exact (hvQ.2.2.2.2.2.2.1 rfl).elim
      · rcases (hNy4 v).mp hvq.symm with rfl | rfl | rfl
        · exact (hvQ.2.2.2.2.2.1 rfl).elim
        · exact (hvQ.2.2.1 rfl).elim
        · exact (hvQ.2.2.2.2.2.2.2.1 rfl).elim
      · rcases (hNv4 v).mp hvq.symm with rfl | rfl
        · exact (hvQ.2.2.2.2.2.2.1 rfl).elim
        · exact (hvQ.2.2.2.2.2.2.2.2 rfl).elim
      · rcases (hNz4 v).mp hvq.symm with rfl | rfl | rfl
        · exact (hvQ.2.2.2.2.2.2.2.1 rfl).elim
        · exact (hvQ.2.2.2.2.1 rfl).elim
        · rfl
    have hb4_out : 1 ≤ (G.neighborFinset b₄ \ Q).card := by
      have hsub : G.neighborFinset b₄ ∩ Q ⊆ {z₄} := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hbz, hzQ⟩
        have hadj : G.Adj b₄ z := (SimpleGraph.mem_neighborFinset G b₄ z).mp hbz
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hzQ
        simp only [Finset.mem_singleton]
        rcases hzQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases (hNx1 b₄).mp hadj.symm with h' | h' | h' <;> exact (hb4_not (by simp [h'])).elim
        · rcases (hNy2 b₄).mp hadj.symm with h' | h' <;> exact (hb4_not (by simp [h'])).elim
        · rcases (hNy3 b₄).mp hadj.symm with h' | h' | h' <;> exact (hb4_not (by simp [h'])).elim
        · rcases (hNv3 b₄).mp hadj.symm with h' | h' <;> exact (hb4_not (by simp [h'])).elim
        · rcases (hNz3 b₄).mp hadj.symm with h' | h' | h' <;> exact (hb4_not (by simp [h'])).elim
        · rcases (hNy0 b₄).mp hadj.symm with h' | h' <;> exact (hb4_not (by simp [h'])).elim
        · rcases (hNy4 b₄).mp hadj.symm with h' | h' | h' <;> exact (hb4_not (by simp [h'])).elim
        · rcases (hNv4 b₄).mp hadj.symm with h' | h' <;> exact (hb4_not (by simp [h'])).elim
        · rfl
      have hle1 : (G.neighborFinset b₄ ∩ Q).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset b₄) Q
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hpart
      have := hLW.1 b₄; omega
    refine close_by_induce_attachZ_single ih hLW.1 hind (Q := Q) (D₀ := D₀) (a := b₄) (k := 4)
      hb4_not (by omega) (by omega) Finset.card_le_four (fun q hq => ?_) ⟨z₄, by simp [D₀], hz4b4⟩
      hQ_to_b4 hb4_out
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨z₃, by simp [D₀], hz3x1⟩
    · exact ⟨y₃, by simp [D₀], hy23.symm⟩
    · exact ⟨y₄, by simp [D₀], hy34.symm⟩
    · exact ⟨y₃, by simp [D₀], hy3v3⟩
    · exact ⟨z₄, by simp [D₀], hz34.symm⟩
    · exact ⟨y₄, by simp [D₀], hy40⟩
    · exact ⟨y₃, by simp [D₀], hy34⟩
    · exact ⟨y₄, by simp [D₀], hy4v4⟩
    · exact ⟨z₃, by simp [D₀], hz34⟩
  have hx1_not8 : x₁ ∉ ({x₂, x₃, u₃, w₃, x₀, x₄, u₄, w₄} : Finset (Fin n)) := by
    simp [h12.ne, hx13, hx1_neu3, hw3_ne1.symm, h01.ne.symm, hx14, hx1_neu4, hw4_ne1.symm]
  by_cases ha3x1 : a₃ = x₁
  · rcases ha3x1 with rfl
    exact hcase_eq_x1 h01 h12 h23 h34 h40 h3u3 h4u4 hu3w hu4w hw34 hw3a3 hw4a4
      hd0 hd2 hdu3 hdu4 hd3 hd4 hdw3 hdw4 hN0 hN2 hN3 hN4 hNu3 hNu4 hNw3 hNw4 hQ8_card hx02 hx1_not8
      (by simp [ha34.symm, ha4_out.1, ha4_out.2.1, ha4_out.2.2.1, ha4_out.2.2.2.1,
        ha4_out.2.2.2.2.1, ha4_out.2.2.2.2.2.1, ha4_out.2.2.2.2.2.2.1, ha4_out.2.2.2.2.2.2.2])
  by_cases ha4x1 : a₄ = x₁
  · rcases ha4x1 with rfl
    have hQ8_swap : ({x₀, x₄, u₄, w₄, x₂, x₃, u₃, w₃} : Finset (Fin n)).card = 8 := by
      have : ({x₀, x₄, u₄, w₄, x₂, x₃, u₃, w₃} : Finset (Fin n)) = {x₂, x₃, u₃, w₃, x₀, x₄, u₄, w₄} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      rw [this, hQ8_card]
    exact hcase_eq_x1 h12.symm h01.symm h40.symm h34.symm h23.symm h4u4 h3u3 hu4w hu3w hw34.symm hw4a4 hw3a3
      hd2 hd0 hdu4 hdu3 hd4 hd3 hdw4 hdw3 hN2 hN0 hN4 hN3 hNu4 hNu3 hNw4 hNw3 hQ8_swap hx02.symm
      (by intro h; apply hx1_not8; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with h | h | h | h | h | h | h | h <;> simp [h])
      (by simp [ha34, ha3_out.1, ha3_out.2.1, ha3_out.2.2.1, ha3_out.2.2.2.1,
        ha3_out.2.2.2.2.1, ha3_out.2.2.2.2.2.1, ha3_out.2.2.2.2.2.2.1, ha3_out.2.2.2.2.2.2.2])
  -- Helper for Subcase 1.4b (G.Adj x₁ a₃, symmetrically G.Adj x₁ a₄)
  have hcase_adj_x1 : ∀ {y₀ y₂ y₃ y₄ v₃ v₄ z₃ z₄ b₃ b₄ : Fin n},
      G.Adj y₀ x₁ → G.Adj x₁ y₂ → G.Adj y₂ y₃ → G.Adj y₃ y₄ → G.Adj y₄ y₀ →
      G.Adj y₃ v₃ → G.Adj y₄ v₄ → G.Adj v₃ z₃ → G.Adj v₄ z₄ → G.Adj z₃ z₄ →
      G.Adj z₃ b₃ → G.Adj z₄ b₄ → G.Adj x₁ b₃ →
      G.degree y₀ = 2 → G.degree y₂ = 2 → G.degree v₃ = 2 → G.degree v₄ = 2 →
      G.degree y₃ = 3 → G.degree y₄ = 3 → G.degree z₃ = 3 → G.degree z₄ = 3 →
      (∀ z, G.Adj y₀ z ↔ z = x₁ ∨ z = y₄) → (∀ z, G.Adj y₂ z ↔ z = x₁ ∨ z = y₃) →
      (∀ z, G.Adj y₃ z ↔ z = y₂ ∨ z = y₄ ∨ z = v₃) → (∀ z, G.Adj y₄ z ↔ z = y₀ ∨ z = y₃ ∨ z = v₄) →
      (∀ z, G.Adj v₃ z ↔ z = y₃ ∨ z = z₃) → (∀ z, G.Adj v₄ z ↔ z = y₄ ∨ z = z₄) →
      (∀ z, G.Adj z₃ z ↔ z = v₃ ∨ z = z₄ ∨ z = b₃) → (∀ z, G.Adj z₄ z ↔ z = v₄ ∨ z = z₃ ∨ z = b₄) →
      ({y₀, x₁, y₂, y₃, y₄, v₃, z₃, b₃} : Finset (Fin n)).card = 8 →
      y₀ ≠ y₂ → v₃ ≠ y₂ →
      v₄ ∉ ({y₀, x₁, y₂, y₃, y₄, v₃, z₃, b₃} : Finset (Fin n)) →
      z₄ ∉ ({y₀, x₁, y₂, y₃, y₄, v₃, z₃, b₃} : Finset (Fin n)) →
      b₄ ∉ ({y₀, x₁, y₂, y₃, y₄, v₃, z₃, b₃} : Finset (Fin n)) →
      b₃ ∉ ({x₁, y₂, y₃, v₃, z₃, y₀, y₄, v₄, z₄} : Finset (Fin n)) →
      x₁ ∉ ({y₂, y₃, v₃, z₃, y₀, y₄, v₄, z₄} : Finset (Fin n)) →
      b₄ ≠ v₄ → b₄ ≠ z₄ →
      2 * totalDominationNumber G ≤ n := by
    intro y₀ y₂ y₃ y₄ v₃ v₄ z₃ z₄ b₃ b₄
      hy01 hy12 hy23 hy34 hy40 hy3v3 hy4v4 hv3z3 hv4z4 hz34 hz3b3 hz4b4 hx1b3
      hdy0 hdy2 hdv3 hdv4 hdy3 hdy4 hdz3 hdz4
      hNy0 hNy2 hNy3 hNy4 hNv3 hNv4 hNz3 hNz4 hQ8_new hy02 hv3y2
      hv4_notQ hz4_notQ hb4_notQ hb3_not hx1_not hb4v4 hb4z4
    have hdb3 : G.degree b₃ = 2 := by
      by_contra h
      have hge3 : 3 ≤ G.degree b₃ := by have := hLW.1 b₃; omega
      have hno : ∀ z, G.Adj z₃ z → G.Adj b₃ z → G.degree z ≠ 2 := fun z hz1 hz2 _ =>
        htri hz3b3 hz2 hz1.symm
      rcases claim1_no_common_S2 hLW hmin hind hz3b3 (by omega) hge3 hno with ⟨_, h'⟩ | ⟨_, h'⟩
      · have := h' z₄ hz34 (fun h'' => hb3_not (by simp [h''])); omega
      · have := h' x₁ hx1b3.symm (fun h'' => hx1_not (by simp [h''])); omega
    have hNb3 : ∀ z, G.Adj b₃ z ↔ z = z₃ ∨ z = x₁ := by
      obtain ⟨t, htne, hbt, hiff⟩ := exists_other_neighbor_of_deg2 hdb3 hz3b3.symm
      have htx1 : t = x₁ := by
        rcases (hiff x₁).mp hx1b3.symm with h' | rfl
        · exact (hx1_not (by simp [h'])).elim
        · rfl
      subst htx1; exact hiff
    have hz3x1 : z₃ ≠ x₁ := fun h => hx1_not (by simp [h])
    have hd1_3 : G.degree x₁ = 3 ∨ 2 * totalDominationNumber G ≤ n := by
      rcases claim3 hL6 ih hLW hind hv3y2 hz3x1 hdv3 hdy2 hNv3
        (fun z => (hNy2 z).trans or_comm) with
        h | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
      · exact Or.inr h
      · have := h z₄ hz34 (ne_of_deg_ne G (by omega)); omega
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inl h
    rcases hd1_3 with hd1_3 | hdone
    swap; · exact hdone
    have hNx1 : ∀ z, G.Adj x₁ z ↔ z = y₀ ∨ z = y₂ ∨ z = b₃ := by
      obtain ⟨t, ht0, ht2, h1t, hiff⟩ := exists_third_neighbor_of_deg3 hd1_3 hy01.symm hy12 hy02
      have htb3 : t = b₃ := by
        rcases (hiff b₃).mp hx1b3 with h' | h' | rfl
        · exact (hb3_not (by simp [h'])).elim
        · exact (hb3_not (by simp [h'])).elim
        · rfl
      subst htb3; exact hiff
    let Q : Finset (Fin n) := {y₀, x₁, y₂, y₃, y₄, v₃, z₃, b₃}
    let G' := induceAddEdges G Q {s(v₄, b₄)}
    have hnv4b4 : ¬G.Adj v₄ b₄ := by
      intro h; rcases (hNv4 b₄).mp h with rfl | rfl
      · exact hb4_notQ (by simp)
      · exact hb4z4 rfl
    have hN_Q : ∀ v : Fin n, v ∉ Q → ∀ q ∈ Q, G.Adj v q → (v = v₄ ∧ q = y₄) ∨ (v = z₄ ∧ q = z₃) := by
      intro v hvQ q hq hvq
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hvQ hq
      push Not at hvQ
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases (hNy0 v).mp hvq.symm with rfl | rfl; exact (hvQ.2.1 rfl).elim; exact (hvQ.2.2.2.2.1 rfl).elim
      · rcases (hNx1 v).mp hvq.symm with rfl | rfl | rfl
        · exact (hvQ.1 rfl).elim
        · exact (hvQ.2.2.1 rfl).elim
        · exact (hvQ.2.2.2.2.2.2.2 rfl).elim
      · rcases (hNy2 v).mp hvq.symm with rfl | rfl; exact (hvQ.2.1 rfl).elim; exact (hvQ.2.2.2.1 rfl).elim
      · rcases (hNy3 v).mp hvq.symm with rfl | rfl | rfl
        · exact (hvQ.2.2.1 rfl).elim
        · exact (hvQ.2.2.2.2.1 rfl).elim
        · exact (hvQ.2.2.2.2.2.1 rfl).elim
      · rcases (hNy4 v).mp hvq.symm with rfl | rfl | rfl
        · exact (hvQ.1 rfl).elim
        · exact (hvQ.2.2.2.1 rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
      · rcases (hNv3 v).mp hvq.symm with rfl | rfl; exact (hvQ.2.2.2.1 rfl).elim; exact (hvQ.2.2.2.2.2.2.1 rfl).elim
      · rcases (hNz3 v).mp hvq.symm with rfl | rfl | rfl
        · exact (hvQ.2.2.2.2.2.1 rfl).elim
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hvQ.2.2.2.2.2.2.2 rfl).elim
      · rcases (hNb3 v).mp hvq.symm with rfl | rfl; exact (hvQ.2.2.2.2.2.2.1 rfl).elim; exact (hvQ.2.1 rfl).elim
    have hdeg_v4' : G'.degree ⟨v₄, hv4_notQ⟩ = 2 := by
      rw [induceAddEdges_deg_pair_left G Q hv4_notQ hb4_notQ hb4v4.symm hnv4b4]
      have hsd : G.neighborFinset v₄ \ Q = {z₄} := by
        ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, hNv4, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hzQ⟩; exact (hzQ (by simp [Q])).elim; rfl
        · rintro rfl; exact ⟨Or.inr rfl, hz4_notQ⟩
      rw [hsd, Finset.card_singleton]
    have hdeg_b4' : G'.degree ⟨b₄, hb4_notQ⟩ = G.degree b₄ + 1 := by
      rw [induceAddEdges_deg_pair_right G Q hv4_notQ hb4_notQ hb4v4.symm hnv4b4]
      have hsd : G.neighborFinset b₄ \ Q = G.neighborFinset b₄ := by
        ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
        intro hz hzQ
        rcases hN_Q b₄ hb4_notQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩
        · exact hb4v4 h
        · exact hb4z4 h
      rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
    have hdeg_z4' : G'.degree ⟨z₄, hz4_notQ⟩ = 2 := by
      rw [induceAddEdges_deg_pair_other G Q ⟨z₄, hz4_notQ⟩ hv4z4.ne.symm hz4b4.ne]
      have hsd : G.neighborFinset z₄ \ Q = {v₄, b₄} := by
        ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, hNz4,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hzQ⟩
          · exact Or.inl rfl
          · exact (hzQ (by simp [Q])).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hv4_notQ⟩
          · exact ⟨Or.inr (Or.inr rfl), hb4_notQ⟩
      rw [hsd, Finset.card_pair hb4v4.symm]
    have hdeg_other' : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ v₄ → v.1 ≠ z₄ → v.1 ≠ b₄ →
        G'.degree v = G.degree v.1 := by
      intro v hv4 hvz4 hvb4
      rw [induceAddEdges_deg_pair_other G Q v hv4 hvb4]
      have hsd : G.neighborFinset v.1 \ Q = G.neighborFinset v.1 := by
        ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
        intro hz hzQ
        rcases hN_Q v.1 v.2 z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩
        · exact hv4 h
        · exact hvz4 h
      rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
    have hLW' : IsLamWei G' := by
      apply isLamWei_of_two_P2 ⟨v₄, hv4_notQ⟩ ⟨z₄, hz4_notQ⟩ ⟨v₄, hv4_notQ⟩
      · intro v
        by_cases h1 : v.1 = v₄; · have : v = ⟨v₄, hv4_notQ⟩ := Subtype.ext h1; rw [this, hdeg_v4']
        by_cases h2 : v.1 = z₄; · have : v = ⟨z₄, hz4_notQ⟩ := Subtype.ext h2; rw [this, hdeg_z4']
        by_cases h3 : v.1 = b₄; · have : v = ⟨b₄, hb4_notQ⟩ := Subtype.ext h3; rw [this, hdeg_b4']; have := hLW.1 b₄; omega
        rw [hdeg_other' v h1 h2 h3]; exact hLW.1 v.1
      · intro z hz hdz
        rcases hz with hG | ⟨_, hE⟩
        · rcases (hNv4 z.1).mp hG with h | h
          · exact (z.2 (h ▸ by simp [Q])).elim
          · exact Subtype.ext h
        · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
          rcases hE with ⟨_, h⟩ | ⟨h, _⟩
          · have : z = ⟨b₄, hb4_notQ⟩ := Subtype.ext h; rw [this, hdeg_b4'] at hdz; have := hLW.1 b₄; omega
          · exact (hb4v4.symm h).elim
      · intro z hz hdz
        rcases hz with hG | ⟨_, hE⟩
        · rcases (hNz4 z.1).mp hG with h | h | h
          · exact Subtype.ext h
          · exact (z.2 (h ▸ by simp [Q])).elim
          · have : z = ⟨b₄, hb4_notQ⟩ := Subtype.ext h; rw [this, hdeg_b4'] at hdz; have := hLW.1 b₄; omega
        · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
          rcases hE with ⟨h, _⟩ | ⟨h, _⟩
          · exact (hv4z4.ne.symm h).elim
          · exact (hz4b4.ne h).elim
      · intro u w hu hw hdu hdw
        have hsub : ∀ z : {x : Fin n // x ∉ Q}, G'.Adj ⟨v₄, hv4_notQ⟩ z → G'.degree z = 2 → z = ⟨z₄, hz4_notQ⟩ := by
          intro z hz hdz
          rcases hz with hG | ⟨_, hE⟩
          · rcases (hNv4 z.1).mp hG with h | h
            · exact (z.2 (h ▸ by simp [Q])).elim
            · exact Subtype.ext h
          · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
            rcases hE with ⟨_, h⟩ | ⟨h, _⟩
            · have : z = ⟨b₄, hb4_notQ⟩ := Subtype.ext h; rw [this, hdeg_b4'] at hdz; have := hLW.1 b₄; omega
            · exact (hb4v4.symm h).elim
        exact (hsub u hu hdu).trans (hsub w hw hdw).symm
      · intro u v hu1 hu2 _ hv1 hv2 _ huv hdu hdv
        have hu_v4 : u.1 ≠ v₄ := fun h => hu1 (Subtype.ext h)
        have hu_z4 : u.1 ≠ z₄ := fun h => hu2 (Subtype.ext h)
        have hv_v4 : v.1 ≠ v₄ := fun h => hv1 (Subtype.ext h)
        have hv_z4 : v.1 ≠ z₄ := fun h => hv2 (Subtype.ext h)
        have hu_b4 : u.1 ≠ b₄ := by intro h; have : u = ⟨b₄, hb4_notQ⟩ := Subtype.ext h; rw [this, hdeg_b4'] at hdu; have := hLW.1 b₄; omega
        have hv_b4 : v.1 ≠ b₄ := by intro h; have : v = ⟨b₄, hb4_notQ⟩ := Subtype.ext h; rw [this, hdeg_b4'] at hdv; have := hLW.1 b₄; omega
        have huvG : G.Adj u.1 v.1 := by
          rcases huv with hG | ⟨_, hE⟩
          · exact hG
          · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
            rcases hE with ⟨h, _⟩ | ⟨h, _⟩
            · exact (hu_v4 h).elim
            · exact (hu_b4 h).elim
        rw [hdeg_other' u hu_v4 hu_z4 hu_b4] at hdu
        rw [hdeg_other' v hv_v4 hv_z4 hv_b4] at hdv
        exact hind u.1 v.1 huvG hdu hdv
    let D1 : Finset (Fin n) := {z₄, x₁, y₂, y₃}
    let D2 : Finset (Fin n) := {x₁, y₃, y₄, b₃}
    refine close_by_block_pair ih (Q := Q) (a := v₄) (b := b₄) (k := 4)
      hv4_notQ hb4_notQ ⟨y₀, by simp [Q]⟩ (by have hQc : Q.card = 8 := hQ8_new; omega) hLW'
      (Dab := D1) (Da := D1) (Db := D2) (D0 := D2)
      Finset.card_le_four Finset.card_le_four Finset.card_le_four Finset.card_le_four
      (fun q hq => Or.inr (Or.inr ?_)) ⟨⟨z₄, by simp [D1], hv4z4.symm⟩, ⟨z₄, by simp [D1], hz4b4⟩⟩
      (fun q hq => Or.inr ?_) ⟨z₄, by simp [D1], hz4b4⟩
      (fun q hq => Or.inr ?_) ⟨y₄, by simp [D2], hy4v4⟩ (fun q hq => ?_)
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨x₁, by simp [D1], hy01.symm⟩
      · exact ⟨y₂, by simp [D1], hy12.symm⟩
      · exact ⟨x₁, by simp [D1], hy12⟩
      · exact ⟨y₂, by simp [D1], hy23⟩
      · exact ⟨y₃, by simp [D1], hy34⟩
      · exact ⟨y₃, by simp [D1], hy3v3⟩
      · exact ⟨z₄, by simp [D1], hz34.symm⟩
      · exact ⟨x₁, by simp [D1], hx1b3⟩
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨x₁, by simp [D1], hy01.symm⟩
      · exact ⟨y₂, by simp [D1], hy12.symm⟩
      · exact ⟨x₁, by simp [D1], hy12⟩
      · exact ⟨y₂, by simp [D1], hy23⟩
      · exact ⟨y₃, by simp [D1], hy34⟩
      · exact ⟨y₃, by simp [D1], hy3v3⟩
      · exact ⟨z₄, by simp [D1], hz34.symm⟩
      · exact ⟨x₁, by simp [D1], hx1b3⟩
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨x₁, by simp [D2], hy01.symm⟩
      · exact ⟨b₃, by simp [D2], hx1b3.symm⟩
      · exact ⟨x₁, by simp [D2], hy12⟩
      · exact ⟨y₄, by simp [D2], hy34.symm⟩
      · exact ⟨y₃, by simp [D2], hy34⟩
      · exact ⟨y₃, by simp [D2], hy3v3⟩
      · exact ⟨b₃, by simp [D2], hz3b3.symm⟩
      · exact ⟨x₁, by simp [D2], hx1b3⟩
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨x₁, by simp [D2], hy01.symm⟩
      · exact ⟨b₃, by simp [D2], hx1b3.symm⟩
      · exact ⟨x₁, by simp [D2], hy12⟩
      · exact ⟨y₄, by simp [D2], hy34.symm⟩
      · exact ⟨y₃, by simp [D2], hy34⟩
      · exact ⟨y₃, by simp [D2], hy3v3⟩
      · exact ⟨b₃, by simp [D2], hz3b3.symm⟩
      · exact ⟨x₁, by simp [D2], hx1b3⟩
  by_cases h1a3 : G.Adj x₁ a₃
  · have hQ8_a : ({x₀, x₁, x₂, x₃, x₄, u₃, w₃, a₃} : Finset (Fin n)).card = 8 := by
      simp [Finset.card_insert_of_notMem, h01.ne, hx02, hx03, h40.ne.symm, hu3_ne0.symm, hw3_ne0.symm, ha3_out.1.symm,
        h12.ne, hx13, hx14, hx1_neu3, hw3_ne1.symm, Ne.symm ha3x1,
        h23.ne, hx24, hu32.symm, hw3_ne2.symm, ha3_out.2.1.symm,
        hx34, h3u3.ne, hw3_ne3.symm, ha3_out.2.2.1.symm,
        hu3_ne4.symm, hw3_ne4.symm, ha3_out.2.2.2.1.symm,
        hu3w.ne, ha3_out.2.2.2.2.1.symm, hw3a3.ne]
    exact hcase_adj_x1 h01 h12 h23 h34 h40 h3u3 h4u4 hu3w hu4w hw34 hw3a3 hw4a4 h1a3
      hd0 hd2 hdu3 hdu4 hd3 hd4 hdw3 hdw4 hN0 hN2 hN3 hN4 hNu3 hNu4 hNw3 hNw4 hQ8_a hx02 hu32
      (by simp [hu40, hx1_neu4.symm, hu4_ne2, hu4_ne3, h4u4.ne.symm, hu34.symm, hu4_ne_w3, ha3_out.2.2.2.2.2.1.symm])
      (by simp [hw4_ne0, hw4_ne1, hw4_ne2, hw4_ne3, hw4_ne4, hu3_ne_w4.symm, hw34.ne.symm, ha3_out.2.2.2.2.2.2.2.symm])
      (by simp [ha4_out.1, ha4x1, ha4_out.2.1, ha4_out.2.2.1, ha4_out.2.2.2.1, ha4_out.2.2.2.2.1, ha4_out.2.2.2.2.2.2.1, ha34.symm])
      (by simp [ha3x1, ha3_out.1, ha3_out.2.1, ha3_out.2.2.1, ha3_out.2.2.2.1,
        ha3_out.2.2.2.2.1, ha3_out.2.2.2.2.2.1, ha3_out.2.2.2.2.2.2.1, ha3_out.2.2.2.2.2.2.2])
      hx1_not8 ha4_out.2.2.2.2.2.1 ha4_out.2.2.2.2.2.2.2
  by_cases h1a4 : G.Adj x₁ a₄
  · have hQ8_b : ({x₂, x₁, x₀, x₄, x₃, u₄, w₄, a₄} : Finset (Fin n)).card = 8 := by
      simp [Finset.card_insert_of_notMem, h12.ne.symm, hx02.symm, hx24, h23.ne, hu4_ne2.symm, hw4_ne2.symm, ha4_out.2.1.symm,
        h01.ne.symm, hx14, hx13, hx1_neu4, hw4_ne1.symm, Ne.symm ha4x1,
        h40.ne.symm, hx03, hu40.symm, hw4_ne0.symm, ha4_out.1.symm,
        hx34.symm, h4u4.ne, hw4_ne4.symm, ha4_out.2.2.2.1.symm,
        hu4_ne3.symm, hw4_ne3.symm, ha4_out.2.2.1.symm,
        hu4w.ne, ha4_out.2.2.2.2.2.1.symm, hw4a4.ne]
    exact hcase_adj_x1 h12.symm h01.symm h40.symm h34.symm h23.symm h4u4 h3u3 hu4w hu3w hw34.symm hw4a4 hw3a3 h1a4
      hd2 hd0 hdu4 hdu3 hd4 hd3 hdw4 hdw3 hN2 hN0
      hN4 hN3 hNu4 hNu3 hNw4 hNw3 hQ8_b hx02.symm hu40
      (by simp [hu32, hx1_neu3.symm, hu3_ne0, hu3_ne4, h3u3.ne.symm, hu34, hu3_ne_w4, ha4_out.2.2.2.2.1.symm])
      (by simp [hw3_ne2, hw3_ne1, hw3_ne0, hw3_ne4, hw3_ne3, hu4_ne_w3.symm, hw34.ne, ha4_out.2.2.2.2.2.2.1.symm])
      (by simp [ha3_out.2.1, ha3x1, ha3_out.1, ha3_out.2.2.2.1, ha3_out.2.2.1, ha3_out.2.2.2.2.2.1, ha3_out.2.2.2.2.2.2.2, ha34])
      (by simp [ha4x1, ha4_out.1, ha4_out.2.1, ha4_out.2.2.1, ha4_out.2.2.2.1,
        ha4_out.2.2.2.2.1, ha4_out.2.2.2.2.2.1, ha4_out.2.2.2.2.2.2.1, ha4_out.2.2.2.2.2.2.2])
      (by intro h; apply hx1_not8; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with h | h | h | h | h | h | h | h <;> simp [h])
      ha3_out.2.2.2.2.1 ha3_out.2.2.2.2.2.2.1
  -- Subcase 1.4c: double 4-path on G: P₁ = x₂-x₃-u₃-w₃, P₂ = x₀-x₄-u₄-w₄, E = {s(a₃, x₁), s(a₄, x₁)}!
  let Q : Finset (Fin n) := {x₂, x₃, u₃, w₃, x₀, x₄, u₄, w₄}
  let E : Finset (Sym2 (Fin n)) := {s(a₃, x₁), s(a₄, x₁)}
  let G' := induceAddEdges G Q E
  have ha3Q : a₃ ∉ Q := by
    simp [Q, ha3_out.1, ha3_out.2.1, ha3_out.2.2.1, ha3_out.2.2.2.1,
      ha3_out.2.2.2.2.1, ha3_out.2.2.2.2.2.1, ha3_out.2.2.2.2.2.2.1, ha3_out.2.2.2.2.2.2.2]
  have ha4Q : a₄ ∉ Q := by
    simp [Q, ha4_out.1, ha4_out.2.1, ha4_out.2.2.1, ha4_out.2.2.2.1,
      ha4_out.2.2.2.2.1, ha4_out.2.2.2.2.2.1, ha4_out.2.2.2.2.2.2.1, ha4_out.2.2.2.2.2.2.2]
  have hN_Q : ∀ v : Fin n, v ∉ Q → ∀ q ∈ Q, G.Adj v q →
      (v = x₁ ∧ (q = x₀ ∨ q = x₂)) ∨ (v = a₃ ∧ q = w₃) ∨ (v = a₄ ∧ q = w₄) := by
    intro v hvQ q hq hvq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hvQ hq
    push Not at hvQ
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (hN2 v).mp hvq.symm with rfl | rfl; exact Or.inl ⟨rfl, Or.inr rfl⟩; exact (hvQ.2.1 rfl).elim
    · rcases (hN3 v).mp hvq.symm with rfl | rfl | rfl
      · exact (hvQ.1 rfl).elim
      · exact (hvQ.2.2.2.2.2.1 rfl).elim
      · exact (hvQ.2.2.1 rfl).elim
    · rcases (hNu3 v).mp hvq.symm with rfl | rfl; exact (hvQ.2.1 rfl).elim; exact (hvQ.2.2.2.1 rfl).elim
    · rcases (hNw3 v).mp hvq.symm with rfl | rfl | rfl
      · exact (hvQ.2.2.1 rfl).elim
      · exact (hvQ.2.2.2.2.2.2.2 rfl).elim
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases (hN0 v).mp hvq.symm with rfl | rfl; exact Or.inl ⟨rfl, Or.inl rfl⟩; exact (hvQ.2.2.2.2.2.1 rfl).elim
    · rcases (hN4 v).mp hvq.symm with rfl | rfl | rfl
      · exact (hvQ.2.2.2.2.1 rfl).elim
      · exact (hvQ.2.1 rfl).elim
      · exact (hvQ.2.2.2.2.2.2.1 rfl).elim
    · rcases (hNu4 v).mp hvq.symm with rfl | rfl; exact (hvQ.2.2.2.2.2.1 rfl).elim; exact (hvQ.2.2.2.2.2.2.2 rfl).elim
    · rcases (hNw4 v).mp hvq.symm with rfl | rfl | rfl
      · exact (hvQ.2.2.2.2.2.2.1 rfl).elim
      · exact (hvQ.2.2.2.1 rfl).elim
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hdeg_all : ∀ v : {x : Fin n // x ∉ Q}, G'.degree v = G.degree v.1 := by
    intro v
    by_cases hv1 : v.1 = x₁
    · have : v = ⟨x₁, hx1_not8⟩ := Subtype.ext hv1; rw [this]
      rw [induceAddEdges_deg_star2_center G Q ha3Q ha4Q hx1_not8 ha34 ha3x1 ha4x1
        (fun h => h1a3 h.symm) (fun h => h1a4 h.symm)]
      have hsub : G.neighborFinset x₁ ∩ Q = {x₀, x₂} := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hzQ⟩
          rcases hN_Q x₁ hx1_not8 z hzQ hz with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact h
          · exact (ha3x1 h.symm).elim
          · exact (ha4x1 h.symm).elim
        · rintro (rfl | rfl)
          · exact ⟨h01.symm, by simp [Q]⟩
          · exact ⟨h12, by simp [Q]⟩
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset x₁) Q
      rw [hsub, Finset.card_pair hx02, SimpleGraph.card_neighborFinset_eq_degree] at hpart
      omega
    by_cases hva3 : v.1 = a₃
    · have : v = ⟨a₃, ha3Q⟩ := Subtype.ext hva3; rw [this]
      rw [induceAddEdges_deg_star2_left G Q ha3Q hx1_not8 ha34 ha3x1 (fun h => h1a3 h.symm)]
      have hsd : G.neighborFinset a₃ \ Q = (G.neighborFinset a₃).erase w₃ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
        · rintro ⟨hzw, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q a₃ ha3Q z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
          · exact ha3x1 h
          · exact hzw rfl
          · exact ha34 h
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G a₃ w₃).mpr hw3a3.symm),
        SimpleGraph.card_neighborFinset_eq_degree]
      dsimp only; have := hLW.1 a₃; omega
    by_cases hva4 : v.1 = a₄
    · have : v = ⟨a₄, ha4Q⟩ := Subtype.ext hva4; rw [this]
      rw [induceAddEdges_deg_star2_right G Q ha4Q hx1_not8 ha34 ha4x1 (fun h => h1a4 h.symm)]
      have hsd : G.neighborFinset a₄ \ Q = (G.neighborFinset a₄).erase w₄ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
        · rintro ⟨hzw, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q a₄ ha4Q z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
          · exact ha4x1 h
          · exact ha34.symm h
          · exact hzw rfl
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G a₄ w₄).mpr hw4a4.symm),
        SimpleGraph.card_neighborFinset_eq_degree]
      dsimp only; have := hLW.1 a₄; omega
    rw [induceAddEdges_deg_star2_other G Q v hva3 hva4 hv1]
    have hsd : G.neighborFinset v.1 \ Q = G.neighborFinset v.1 := by
      ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
      intro hz hzQ
      rcases hN_Q v.1 v.2 z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hv1 h
      · exact hva3 h
      · exact hva4 h
    rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
  have hLW' : IsLamWei G' := by
    apply isLamWei_induceAddEdges_of_noS2Edge hind Q E
    · intro v; rw [hdeg_all]; exact hLW.1 v.1
    · intro v hv; rw [hdeg_all] at hv; exact hv
    · intro u w hE hdu hdw
      simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hE
      rcases hE with (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)
      · rw [h] at hdw; omega
      · rw [h] at hdu; omega
      · rw [h] at hdw; omega
      · rw [h] at hdu; omega
  exact close_by_double_fourPath ih h23 h3u3 hu3w h40.symm h4u4 hu4w hQ8_card E
    (fun u v _ hE => by
      simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hE
      rcases hE with (⟨hu, hv⟩ | ⟨hu, hv⟩) | (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact Or.inr (Or.inl ⟨hu ▸ hw3a3, hv ▸ h12.symm⟩)
      · exact Or.inl ⟨hu ▸ h12.symm, hv ▸ hw3a3⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hu ▸ hw4a4, hv ▸ h01⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hu ▸ h01, hv ▸ hw4a4⟩))) hLW'

/-- **Lam–Wei Claim 6 (`t = 5`, girth 5):** Every edge-minimal connected Lam–Wei graph with
`S₂` independent and a shortest cycle of length 5 satisfies `2 * γ_t(G) ≤ n`. -/
lemma claim6 (hL6 : LWLemma6) {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G) (hconn : G.Connected)
    {c : Fin 5 → Fin n} (hc : IsSimpleCycle G 5 c)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 5 ≤ t') :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b d : Fin n}, G.Adj a b → G.Adj b d → G.Adj d a → False :=
    fun hab hbd hda => no_triangle_of_girth_ge4 (by omega) hshort hab hbd hda
  have h4c : ∀ {a b d e : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b ≠ e → False :=
    fun hab hbd hde hea had hbe => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbd hde hea had hbe
  -- Step 1: Rotate/reverse so c₀, c₂ ∈ S₂ and c₁, c₃, c₄ ∉ S₂.
  obtain ⟨i₀, hi₀⟩ := claim2_meets_S2 hLW hmin hind hc hshort
  have hrot := cycle_rotate hc i₀
  let c1 : Fin 5 → Fin n := fun i => c (cycShift (by omega) i i₀.1)
  have hc1 : IsSimpleCycle G 5 c1 := hrot.1
  have hd_c1_0 : G.degree (c1 0) = 2 := by
    have h0 : cycShift (by omega : 0 < 5) 0 i₀.1 = i₀ := Fin.ext (by simp [cycShift, Nat.mod_eq_of_lt i₀.2])
    rw [show c1 0 = c i₀ from congrArg c h0]; exact hi₀
  have hfour := claim2_four_consec hLW hmin hind hc1 hshort (by omega) ⟨1, by omega⟩
  have hd_c1_1 : G.degree (c1 1) ≠ 2 := hind _ _ (hc1.2.2 0) hd_c1_0
  have hd_c1_4 : G.degree (c1 4) ≠ 2 := hind _ _ (hc1.2.2 4).symm hd_c1_0
  have hc1_2_or_3 : G.degree (c1 2) = 2 ∨ G.degree (c1 3) = 2 := by
    dsimp [cycShift] at hfour
    rcases hfour with h | h | h | h
    · exact (hd_c1_1 h).elim
    · exact Or.inl h
    · exact Or.inr h
    · exact (hd_c1_4 h).elim
  have hex_c2 : ∃ c2 : Fin 5 → Fin n, IsSimpleCycle G 5 c2 ∧
      G.degree (c2 0) = 2 ∧ G.degree (c2 2) = 2 := by
    rcases hc1_2_or_3 with h2 | h3
    · exact ⟨c1, hc1, hd_c1_0, h2⟩
    · have hrev := cycle_reverse hc1
      exact ⟨fun i => c1 ⟨(5 - i.1) % 5, Nat.mod_lt _ (by omega)⟩, hrev.1, hd_c1_0, h3⟩
  obtain ⟨c2, hc2, hd0_raw, hd2_raw⟩ := hex_c2
  let x₀ := c2 0; let x₁ := c2 1; let x₂ := c2 2; let x₃ := c2 3; let x₄ := c2 4
  have hd0 : G.degree x₀ = 2 := hd0_raw
  have hd2 : G.degree x₂ = 2 := hd2_raw
  have h01 : G.Adj x₀ x₁ := hc2.2.2 0
  have h12 : G.Adj x₁ x₂ := hc2.2.2 1
  have h23 : G.Adj x₂ x₃ := hc2.2.2 2
  have h34 : G.Adj x₃ x₄ := hc2.2.2 3
  have h40 : G.Adj x₄ x₀ := hc2.2.2 4
  have hx02 : x₀ ≠ x₂ := fun h => by have := hc2.2.1 h; omega
  have hx34 : x₃ ≠ x₄ := fun h => by have := hc2.2.1 h; omega
  have hx14 : x₁ ≠ x₄ := fun h => by have := hc2.2.1 h; omega
  have hx13 : x₁ ≠ x₃ := fun h => by have := hc2.2.1 h; omega
  have hx03 : x₀ ≠ x₃ := fun h => by have := hc2.2.1 h; omega
  have hx24 : x₂ ≠ x₄ := fun h => by have := hc2.2.1 h; omega
  have hd1 : 3 ≤ G.degree x₁ := by have := hLW.1 x₁; have := hind x₀ x₁ h01 hd0; omega
  have hd3_ge : 3 ≤ G.degree x₃ := by have := hLW.1 x₃; have := hind x₂ x₃ h23 hd2; omega
  have hd4_ge : 3 ≤ G.degree x₄ := by have := hLW.1 x₄; have := hind x₀ x₄ h40.symm hd0; omega
  have hN0 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x₄ := by
    obtain ⟨t, htne, h0t, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
    have ht4 : t = x₄ := by
      rcases (hiff x₄).mp h40.symm with h | h
      · exact (hx14 h.symm).elim
      · exact h.symm
    subst ht4; exact hiff
  have hN2 : ∀ z, G.Adj x₂ z ↔ z = x₁ ∨ z = x₃ := by
    obtain ⟨t, htne, h2t, hiff⟩ := exists_other_neighbor_of_deg2 hd2 h12.symm
    have ht3 : t = x₃ := by
      rcases (hiff x₃).mp h23 with h | h
      · exact (hx13 h.symm).elim
      · exact h.symm
    subst ht3; exact hiff
  -- Step 2: Claim 3 on (x₀, x₂, x₁, x₄, x₃) forces d(x₃) = d(x₄) = 3 and d(u₃) = 2 ∨ d(u₄) = 2.
  have h34_spec : G.degree x₃ = 3 ∧ G.degree x₄ = 3 ∧
      ((∃ z, G.Adj x₄ z ∧ z ≠ x₀ ∧ G.degree z = 2) ∨
       (∃ z, G.Adj x₃ z ∧ z ≠ x₂ ∧ G.degree z = 2)) ∨ 2 * totalDominationNumber G ≤ n := by
    rcases claim3 hL6 ih hLW hind hx02 hx34.symm hd0 hd2 hN0 hN2 with
      h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, z, h4z, h3z, _⟩ | ⟨hd4, hd3, _, hex⟩
    · exact Or.inr h
    · have := h x₃ h34.symm hx03.symm; omega
    · have := h x₄ h34 hx24.symm; omega
    · exact (htri h34 h4z h3z.symm).elim
    · exact Or.inl ⟨hd3, hd4, hex⟩
  rcases h34_spec with ⟨hd3, hd4, hex⟩ | hdone
  swap; · exact hdone
  obtain ⟨u₃, hu32, hu34', h3u3, hN3⟩ := exists_third_neighbor_of_deg3 hd3 h23.symm h34 hx24
  obtain ⟨u₄, hu40, hu43, h4u4, hN4⟩ := exists_third_neighbor_of_deg3 hd4 h40 h34.symm hx03
  have hu3_or_u4 : G.degree u₃ = 2 ∨ G.degree u₄ = 2 := by
    rcases hex with ⟨z, h4z, hz0, hz2⟩ | ⟨z, h3z, hz2', hz2⟩
    · rcases (hN4 z).mp h4z with rfl | rfl | rfl
      · exact (hz0 rfl).elim
      · omega
      · exact Or.inr hz2
    · rcases (hN3 z).mp h3z with rfl | rfl | rfl
      · exact (hz2' rfl).elim
      · omega
      · exact Or.inl hz2
  -- Case 2: one of u₃, u₄ has degree 2 and the other has degree ≥ 3.
  by_cases hdu3 : G.degree u₃ = 2
  swap
  · have hdu4 : G.degree u₄ = 2 := hu3_or_u4.resolve_left hdu3
    have hdu3_ge3 : 3 ≤ G.degree u₃ := by have := hLW.1 u₃; omega
    obtain ⟨w₄, hw4_ne4, hu4w, hNu4⟩ := exists_other_neighbor_of_deg2 hdu4 h4u4.symm
    exact claim6_case2 hL6 ih hLW hmin hind hshort h12.symm h01.symm h40.symm h34.symm h23.symm
      h4u4 h3u3 hu4w hd2 hd0 hdu4 hd4 hd3 hdu3_ge3 hN2 hN0 hN4 hN3 hNu4
      hx02.symm hx14 hx13 hu40 hu32 hw4_ne4
  obtain ⟨w₃, hw3_ne3, hu3w, hNu3⟩ := exists_other_neighbor_of_deg2 hdu3 h3u3.symm
  by_cases hdu4 : G.degree u₄ = 2
  swap
  · have hdu4_ge3 : 3 ≤ G.degree u₄ := by have := hLW.1 u₄; omega
    exact claim6_case2 hL6 ih hLW hmin hind hshort h01 h12 h23 h34 h40
      h3u3 h4u4 hu3w hd0 hd2 hdu3 hd3 hd4 hdu4_ge3 hN0 hN2 hN3 hN4 hNu3
      hx02 hx13 hx14 hu32 hu40 hw3_ne3
  -- Case 1: Both d(u₃) = 2 and d(u₄) = 2!
  obtain ⟨w₄, hw4_ne4, hu4w, hNu4⟩ := exists_other_neighbor_of_deg2 hdu4 h4u4.symm
  have hdw3 : 3 ≤ G.degree w₃ := by have := hLW.1 w₃; have := hind u₃ w₃ hu3w hdu3; omega
  have hdw4 : 3 ≤ G.degree w₄ := by have := hLW.1 w₄; have := hind u₄ w₄ hu4w hdu4; omega
  have hu34 : u₃ ≠ u₄ := fun h => htri h34 (h ▸ h4u4) h3u3.symm
  have hw3_ne1 : w₃ ≠ x₁ := fun h => h4c h12 h23 h3u3 (h ▸ hu3w) hx13 hu32.symm
  have hw4_ne1 : w₄ ≠ x₁ := fun h => h4c h40 h01 (h ▸ hu4w.symm) h4u4.symm hx14.symm hu40.symm
  have hw3_ne4 : w₃ ≠ x₄ := fun h => htri h34 (h ▸ hu3w.symm) h3u3.symm
  have hw4_ne3 : w₄ ≠ x₃ := fun h => htri h34 h4u4 (h ▸ hu4w)
  -- Subcase 1.1: w₃ = w₄
  by_cases hw34_eq : w₃ = w₄
  · rcases hw34_eq with rfl
    rcases claim3 hL6 ih hLW hind hu32.symm hw3_ne1.symm hd2 hdu3
      (fun z => (hN2 z).trans or_comm) hNu3 with
      h | ⟨hd1_3, h1⟩ | ⟨hdw3_3, hw1⟩ | ⟨hd1_3, _, z, h1z, hwz, hz2⟩ | ⟨hd1_3, hdw3_3, h1w3, _⟩
    · exact h
    · exact claim6_sameW_d3 hL6 ih hLW hind hconn hshort h01 h12 h23 h34 h40 h3u3 h4u4
        hu3w hu4w hd0 hd2 hdu3 hdu4 hd1_3 hd3 hd4 hN0 hN2 hN3 hN4 hNu3 hNu4
        hx02 hx13 hx14 hu32 hu40 hw3_ne3 hw3_ne4 h1
    · exact claim6_sameW_d3 hL6 ih hLW hind hconn hshort hu4w hu3w.symm h3u3.symm h34 h4u4
        h23.symm h40 h12.symm h01 hdu4 hdu3 hd2 hd0 hdw3_3 hd3 hd4
        (fun z => (hNu4 z).trans or_comm) (fun z => (hNu3 z).trans or_comm)
        (fun z => by rw [hN3]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
        (fun z => by rw [hN4]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
        (fun z => (hN2 z).trans or_comm) (fun z => (hN0 z).trans or_comm)
        hu34.symm hw3_ne3 hw3_ne4 hu32.symm hu40.symm hx13 hx14 hw1
    · have h1_all2 : ∀ t, G.Adj x₁ t → t ≠ x₂ → G.degree t = 2 := by
        obtain ⟨t₀, ht00, ht02, h1t0, hN1⟩ := exists_third_neighbor_of_deg3 hd1_3 h01.symm h12 hx02
        have hzt0 : z = t₀ := by
          rcases (hN1 z).mp h1z with rfl | rfl | rfl
          · rcases (hN0 w₃).mp hwz.symm with h' | h'
            · exact (hw3_ne1 h').elim
            · exact (hw3_ne4 h').elim
          · rcases (hN2 w₃).mp hwz.symm with h' | h'
            · exact (hw3_ne1 h').elim
            · exact (hw3_ne3 h').elim
          · rfl
        subst hzt0
        intro t h1t ht2
        rcases (hN1 t).mp h1t with rfl | rfl | rfl
        · exact hd0
        · exact (ht2 rfl).elim
        · exact hz2
      exact claim6_sameW_d3 hL6 ih hLW hind hconn hshort h01 h12 h23 h34 h40 h3u3 h4u4
        hu3w hu4w hd0 hd2 hdu3 hdu4 hd1_3 hd3 hd4 hN0 hN2 hN3 hN4 hNu3 hNu4
        hx02 hx13 hx14 hu32 hu40 hw3_ne3 hw3_ne4 h1_all2
    · have hN1 : ∀ z, G.Adj x₁ z ↔ z = x₀ ∨ z = x₂ ∨ z = w₃ := by
        obtain ⟨t, _, _, _, hiff⟩ := exists_third_neighbor_of_deg3 hd1_3 h01.symm h12 hx02
        have : t = w₃ := by
          rcases (hiff w₃).mp h1w3 with h' | h' | rfl
          · exact (ne_of_deg_ne G (by omega) h').elim
          · exact (ne_of_deg_ne G (by omega) h').elim
          · rfl
        subst this; exact hiff
      have hNw3 : ∀ z, G.Adj w₃ z ↔ z = u₃ ∨ z = u₄ ∨ z = x₁ := by
        obtain ⟨t, _, _, _, hiff⟩ := exists_third_neighbor_of_deg3 hdw3_3 hu3w.symm hu4w.symm hu34
        have : t = x₁ := by
          rcases (hiff x₁).mp h1w3.symm with h' | h' | rfl
          · exact (ne_of_deg_ne G (by omega) h').elim
          · exact (ne_of_deg_ne G (by omega) h').elim
          · rfl
        subst this; exact hiff
      have hu3_ne0 : u₃ ≠ x₀ := by
        intro h; rcases (hN0 x₃).mp (h ▸ h3u3.symm) with h' | h'
        · exact hx13 h'.symm
        · exact hx34 h'
      have hu4_ne2 : u₄ ≠ x₂ := by
        intro h; rcases (hN2 x₄).mp (h ▸ h4u4.symm) with h' | h'
        · exact hx14 h'.symm
        · exact hx34 h'.symm
      let S : Finset (Fin n) := {x₀, x₁, x₂, x₃, x₄, u₃, u₄, w₃}
      let D : Finset (Fin n) := {x₁, w₃, x₃, x₄}
      have hS8 : S.card = 8 := by
        simp [S, Finset.card_insert_of_notMem, h01.ne, hx02, hx03, h40.ne.symm,
          hu3_ne0.symm, hu40.symm, ne_of_deg_ne G (by omega : G.degree x₀ ≠ G.degree w₃),
          h12.ne, hx13, hx14, ne_of_deg_ne G (by omega : G.degree x₁ ≠ G.degree u₃),
          ne_of_deg_ne G (by omega : G.degree x₁ ≠ G.degree u₄), hw3_ne1.symm,
          h23.ne, hx24, hu32.symm, hu4_ne2.symm, ne_of_deg_ne G (by omega : G.degree x₂ ≠ G.degree w₃),
          hx34, h3u3.ne, ne_of_deg_ne G (by omega : G.degree x₃ ≠ G.degree u₄), hw3_ne3.symm,
          ne_of_deg_ne G (by omega : G.degree x₄ ≠ G.degree u₃), h4u4.ne, hw3_ne4.symm,
          hu34, hu3w.ne, hu4w.ne]
      refine close_of_closed_tds hconn (S := S) (D := D) ⟨x₀, by simp [S]⟩ (fun v hv w hvw => ?_)
        (fun v hv => ?_) (by have hDle : D.card ≤ 4 := Finset.card_le_four; omega)
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases (hN0 w).mp hvw with rfl | rfl <;> simp
        · rcases (hN1 w).mp hvw with rfl | rfl | rfl <;> simp
        · rcases (hN2 w).mp hvw with rfl | rfl <;> simp
        · rcases (hN3 w).mp hvw with rfl | rfl | rfl <;> simp
        · rcases (hN4 w).mp hvw with rfl | rfl | rfl <;> simp
        · rcases (hNu3 w).mp hvw with rfl | rfl <;> simp
        · rcases (hNu4 w).mp hvw with rfl | rfl <;> simp
        · rcases (hNw3 w).mp hvw with rfl | rfl | rfl <;> simp
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨x₁, by simp [D], h01.symm⟩
        · exact ⟨w₃, by simp [D], h1w3.symm⟩
        · exact ⟨x₁, by simp [D], h12⟩
        · exact ⟨x₄, by simp [D], h34.symm⟩
        · exact ⟨x₃, by simp [D], h34⟩
        · exact ⟨x₃, by simp [D], h3u3⟩
        · exact ⟨x₄, by simp [D], h4u4⟩
        · exact ⟨x₁, by simp [D], h1w3⟩
  -- Now w₃ ≠ w₄! Prepare G₀ = claim3Graph G x₀ x₂ x₄ x₃ for Subcases 1.2 and 1.3.
  let G₀ := claim3Graph G x₀ x₂ x₄ x₃
  obtain ⟨hle0, hN0_G0, hN2_G0, hd0_G0, hd2_G0, hnf4_G0, hd4_G0, hnf3_G0, hd3_G0, hother_G0⟩ :=
    claim3Graph_spec hLW hind hx02 hx34.symm hd0 hd2 hN0 hN2
  let Q : Finset (Fin n) := {u₃, x₃, x₄, u₄}
  have hu3_ne0 : u₃ ≠ x₀ := by
    intro h; rcases (hN0 x₃).mp (h ▸ h3u3.symm) with h' | h'
    · exact hx13 h'.symm
    · exact hx34 h'
  have hu3_ne4 : u₃ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hu4_ne2 : u₄ ≠ x₂ := by
    intro h; rcases (hN2 x₄).mp (h ▸ h4u4.symm) with h' | h'
    · exact hx14 h'.symm
    · exact hx34 h'.symm
  have hu4_ne3 : u₄ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hw3_ne0 : w₃ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw3_ne2 : w₃ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hw4_ne0 : w₄ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw4_ne2 : w₄ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hw3_neu4 : w₃ ≠ u₄ := ne_of_deg_ne G (by omega)
  have hw4_neu3 : w₄ ≠ u₃ := ne_of_deg_ne G (by omega)
  have hQ4 : Q.card = 4 := by
    simp [Q, Finset.card_insert_of_notMem, h3u3.ne.symm, hu3_ne4, hu34, hx34, hu4_ne3.symm, h4u4.ne]
  have hG0_u3x3 : G₀.Adj u₃ x₃ := by
    have := (hother_G0 u₃ hu3_ne0 hu32 hu3_ne4 h3u3.ne.symm).1
    rw [← SimpleGraph.mem_neighborFinset, this, SimpleGraph.mem_neighborFinset]; exact h3u3.symm
  have hG0_x3x4 : G₀.Adj x₃ x₄ := by
    rw [← SimpleGraph.mem_neighborFinset, hnf3_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hx24.symm, h34⟩
  have hG0_x4u4 : G₀.Adj x₄ u₄ := by
    rw [← SimpleGraph.mem_neighborFinset, hnf4_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hu40, h4u4⟩
  have hG0_u3w : G₀.Adj u₃ w₃ := by
    have := (hother_G0 u₃ hu3_ne0 hu32 hu3_ne4 h3u3.ne.symm).1
    rw [← SimpleGraph.mem_neighborFinset, this, SimpleGraph.mem_neighborFinset]; exact hu3w
  have hG0_u4w : G₀.Adj u₄ w₄ := by
    have := (hother_G0 u₄ hu40 hu4_ne2 h4u4.ne.symm hu4_ne3).1
    rw [← SimpleGraph.mem_neighborFinset, this, SimpleGraph.mem_neighborFinset]; exact hu4w
  have hN_Q_G0 : ∀ v : Fin n, v ∉ Q → ∀ q ∈ Q, G₀.Adj v q →
      (v = w₃ ∧ q = u₃) ∨ (v = w₄ ∧ q = u₄) := by
    intro v hvQ q hq hvq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hvQ hq
    push Not at hvQ
    rcases hq with hq | hq | hq | hq
    · rw [hq] at hvq ⊢
      have hnf := (hother_G0 u₃ hu3_ne0 hu32 hu3_ne4 h3u3.ne.symm).1
      have hG : G.Adj u₃ v := (SimpleGraph.mem_neighborFinset G u₃ v).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ u₃ v).mpr hvq.symm)
      rcases (hNu3 v).mp hG with rfl | rfl; exact (hvQ.2.1 rfl).elim; exact Or.inl ⟨rfl, rfl⟩
    · rw [hq] at hvq ⊢
      have hv_mem : v ∈ (G.neighborFinset x₃).erase x₂ := by
        rw [← hnf3_G0, SimpleGraph.mem_neighborFinset]; exact hvq.symm
      rcases Finset.mem_erase.mp hv_mem with ⟨hv2, hvG⟩
      rcases (hN3 v).mp ((SimpleGraph.mem_neighborFinset G x₃ v).mp hvG) with rfl | rfl | rfl
      · exact (hv2 rfl).elim
      · exact (hvQ.2.2.1 rfl).elim
      · exact (hvQ.1 rfl).elim
    · rw [hq] at hvq ⊢
      have hv_mem : v ∈ (G.neighborFinset x₄).erase x₀ := by
        rw [← hnf4_G0, SimpleGraph.mem_neighborFinset]; exact hvq.symm
      rcases Finset.mem_erase.mp hv_mem with ⟨hv0, hvG⟩
      rcases (hN4 v).mp ((SimpleGraph.mem_neighborFinset G x₄ v).mp hvG) with rfl | rfl | rfl
      · exact (hv0 rfl).elim
      · exact (hvQ.2.1 rfl).elim
      · exact (hvQ.2.2.2 rfl).elim
    · rw [hq] at hvq ⊢
      have hnf := (hother_G0 u₄ hu40 hu4_ne2 h4u4.ne.symm hu4_ne3).1
      have hG : G.Adj u₄ v := (SimpleGraph.mem_neighborFinset G u₄ v).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ u₄ v).mpr hvq.symm)
      rcases (hNu4 v).mp hG with rfl | rfl; exact (hvQ.2.2.1 rfl).elim; exact Or.inr ⟨rfl, rfl⟩
  have hw3Q : w₃ ∉ Q := by simp [Q, hu3w.ne.symm, hw3_ne3, hw3_ne4, hw3_neu4]
  have hw4Q : w₄ ∉ Q := by simp [Q, hw4_neu3, hw4_ne3, hw4_ne4, hu4w.ne.symm]
  have hx0Q : x₀ ∉ Q := by simp [Q, hu3_ne0.symm, hx03, h40.ne.symm, hu40.symm]
  have hx2Q : x₂ ∉ Q := by simp [Q, hu32.symm, h23.ne, hx24, hu4_ne2.symm]
  -- Subcase 1.2: ¬G.Adj w₃ w₄ -> 4-path u₃-x₃-x₄-u₄ in G₀ with E = {s(w₃, w₄)}!
  by_cases hw34_adj : G.Adj w₃ w₄
  swap
  · let E : Finset (Sym2 (Fin n)) := {s(w₃, w₄)}
    let G' := induceAddEdges G₀ Q E
    have hG0_nw : ¬G₀.Adj w₃ w₄ := fun h => by
      have hnf := (hother_G0 w₃ hw3_ne0 hw3_ne2 hw3_ne4 hw3_ne3).1
      exact hw34_adj ((SimpleGraph.mem_neighborFinset G w₃ w₄).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ w₃ w₄).mpr h))
    have hdeg_all : ∀ v : {x : Fin n // x ∉ Q}, G'.degree v = G₀.degree v.1 := by
      intro v
      by_cases hv3 : v.1 = w₃
      · have : v = ⟨w₃, hw3Q⟩ := Subtype.ext hv3; rw [this]
        rw [induceAddEdges_deg_pair_left G₀ Q hw3Q hw4Q hw34_eq hG0_nw]
        have hsd : G₀.neighborFinset w₃ \ Q = (G₀.neighborFinset w₃).erase u₃ := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
          · rintro ⟨hzu, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
            rcases hN_Q_G0 w₃ hw3Q z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩
            · exact hzu rfl
            · exact hw34_eq h
        rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ w₃ u₃).mpr hG0_u3w.symm),
          SimpleGraph.card_neighborFinset_eq_degree,
          (hother_G0 w₃ hw3_ne0 hw3_ne2 hw3_ne4 hw3_ne3).2]; omega
      by_cases hv4 : v.1 = w₄
      · have : v = ⟨w₄, hw4Q⟩ := Subtype.ext hv4; rw [this]
        rw [induceAddEdges_deg_pair_right G₀ Q hw3Q hw4Q hw34_eq hG0_nw]
        have hsd : G₀.neighborFinset w₄ \ Q = (G₀.neighborFinset w₄).erase u₄ := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
          · rintro ⟨hzu, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
            rcases hN_Q_G0 w₄ hw4Q z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩
            · exact hw34_eq h.symm
            · exact hzu rfl
        rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ w₄ u₄).mpr hG0_u4w.symm),
          SimpleGraph.card_neighborFinset_eq_degree,
          (hother_G0 w₄ hw4_ne0 hw4_ne2 hw4_ne4 hw4_ne3).2]; omega
      rw [induceAddEdges_deg_pair_other G₀ Q v hv3 hv4]
      have hsd : G₀.neighborFinset v.1 \ Q = G₀.neighborFinset v.1 := by
        ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
        intro hz hzQ
        rcases hN_Q_G0 v.1 v.2 z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩
        · exact hv3 h
        · exact hv4 h
      rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
    have hdeg_G : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x₀ → v.1 ≠ x₂ → G'.degree v = G.degree v.1 := by
      intro v hv0 hv2
      rw [hdeg_all]
      exact (hother_G0 v.1 hv0 hv2 (fun h => v.2 (h ▸ by simp [Q])) (fun h => v.2 (h ▸ by simp [Q]))).2
    have hLW' : IsLamWei G' := by
      apply isLamWei_of_two_P2 ⟨x₀, hx0Q⟩ ⟨x₂, hx2Q⟩ ⟨x₀, hx0Q⟩
      · intro v
        by_cases h0 : v.1 = x₀; · rw [hdeg_all, h0, hd0_G0]
        by_cases h2 : v.1 = x₂; · rw [hdeg_all, h2, hd2_G0]
        rw [hdeg_G v h0 h2]; exact hLW.1 v.1
      · intro z hz hdz
        rcases hz with hG0 | ⟨_, hE⟩
        · rcases (hN0_G0 z.1).mp hG0 with h | h
          · rw [hdeg_G z (h ▸ h01.ne.symm) (h ▸ h12.ne), h] at hdz; omega
          · exact Subtype.ext h
        · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
          rcases hE with ⟨h, _⟩ | ⟨h, _⟩
          · exact (hw3_ne0.symm h).elim
          · exact (hw4_ne0.symm h).elim
      · intro z hz hdz
        rcases hz with hG0 | ⟨_, hE⟩
        · rcases (hN2_G0 z.1).mp hG0 with h | h
          · rw [hdeg_G z (h ▸ h01.ne.symm) (h ▸ h12.ne), h] at hdz; omega
          · exact Subtype.ext h
        · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
          rcases hE with ⟨h, _⟩ | ⟨h, _⟩
          · exact (hw3_ne2.symm h).elim
          · exact (hw4_ne2.symm h).elim
      · intro u w hu hw hdu hdw
        have hsub : ∀ z : {x : Fin n // x ∉ Q}, G'.Adj ⟨x₀, hx0Q⟩ z → G'.degree z = 2 → z = ⟨x₂, hx2Q⟩ := by
          intro z hz hdz
          rcases hz with hG0 | ⟨_, hE⟩
          · rcases (hN0_G0 z.1).mp hG0 with h | h
            · rw [hdeg_G z (h ▸ h01.ne.symm) (h ▸ h12.ne), h] at hdz; omega
            · exact Subtype.ext h
          · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
            rcases hE with ⟨h, _⟩ | ⟨h, _⟩
            · exact (hw3_ne0.symm h).elim
            · exact (hw4_ne0.symm h).elim
        exact (hsub u hu hdu).trans (hsub w hw hdw).symm
      · intro u v hu0 hu2 _ hv0 hv2 _ huv hdu hdv
        have hu_0 : u.1 ≠ x₀ := fun h => hu0 (Subtype.ext h)
        have hu_2 : u.1 ≠ x₂ := fun h => hu2 (Subtype.ext h)
        have hv_0 : v.1 ≠ x₀ := fun h => hv0 (Subtype.ext h)
        have hv_2 : v.1 ≠ x₂ := fun h => hv2 (Subtype.ext h)
        rw [hdeg_G u hu_0 hu_2] at hdu
        rw [hdeg_G v hv_0 hv_2] at hdv
        rcases huv with hG0 | ⟨_, hE⟩
        · have hnf := (hother_G0 u.1 hu_0 hu_2 (fun h => u.2 (h ▸ by simp [Q])) (fun h => u.2 (h ▸ by simp [Q]))).1
          have hG : G.Adj u.1 v.1 := (SimpleGraph.mem_neighborFinset G u.1 v.1).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ u.1 v.1).mpr hG0)
          exact hind u.1 v.1 hG hdu hdv
        · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
          rcases hE with ⟨h, _⟩ | ⟨h, _⟩
          · rw [h] at hdu; omega
          · rw [h] at hdu; omega
    have hleG0 : 2 * totalDominationNumber G₀ ≤ n :=
      close_by_fourPath ih hG0_u3x3 hG0_x3x4 hG0_x4u4 hQ4 E (fun p q _ hE => by
        rw [Finset.mem_singleton, Sym2.eq_iff] at hE
        rcases hE with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · exact Or.inl ⟨hp ▸ hG0_u3w, hq ▸ hG0_u4w⟩
        · exact Or.inr ⟨hp ▸ hG0_u4w, hq ▸ hG0_u3w⟩) hLW'
    exact le_trans (Nat.mul_le_mul_left 2 hle0) hleG0
  -- Subcase 1.3: G.Adj w₃ w₄ ∧ (4 ≤ d(w₃) ∨ 4 ≤ d(w₄)) -> 4-path u₃-x₃-x₄-u₄ in G₀ with E = ∅!
  by_cases hge4 : 4 ≤ G.degree w₃ ∨ 4 ≤ G.degree w₄
  · let G' := induceAddEdges G₀ Q ∅
    have hdeg_w3' : G'.degree ⟨w₃, hw3Q⟩ = G.degree w₃ - 1 := by
      rw [induceAddEdges_empty_degree]
      have hsd : G₀.neighborFinset w₃ \ Q = (G₀.neighborFinset w₃).erase u₃ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
        · rintro ⟨hzu, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q_G0 w₃ hw3Q z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩
          · exact hzu rfl
          · exact hw34_eq h
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ w₃ u₃).mpr hG0_u3w.symm),
        SimpleGraph.card_neighborFinset_eq_degree,
        (hother_G0 w₃ hw3_ne0 hw3_ne2 hw3_ne4 hw3_ne3).2]
    have hdeg_w4' : G'.degree ⟨w₄, hw4Q⟩ = G.degree w₄ - 1 := by
      rw [induceAddEdges_empty_degree]
      have hsd : G₀.neighborFinset w₄ \ Q = (G₀.neighborFinset w₄).erase u₄ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
        · rintro ⟨hzu, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q_G0 w₄ hw4Q z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩
          · exact hw34_eq h.symm
          · exact hzu rfl
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ w₄ u₄).mpr hG0_u4w.symm),
        SimpleGraph.card_neighborFinset_eq_degree,
        (hother_G0 w₄ hw4_ne0 hw4_ne2 hw4_ne4 hw4_ne3).2]
    have hdeg_other' : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ w₃ → v.1 ≠ w₄ →
        G'.degree v = G₀.degree v.1 := by
      intro v hv3 hv4
      rw [induceAddEdges_empty_degree]
      have hsd : G₀.neighborFinset v.1 \ Q = G₀.neighborFinset v.1 := by
        ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
        intro hz hzQ
        rcases hN_Q_G0 v.1 v.2 z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩
        · exact hv3 h
        · exact hv4 h
      rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
    have hdeg_G : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x₀ → v.1 ≠ x₂ → v.1 ≠ w₃ → v.1 ≠ w₄ →
        G'.degree v = G.degree v.1 := by
      intro v hv0 hv2 hv3 hv4
      rw [hdeg_other' v hv3 hv4]
      exact (hother_G0 v.1 hv0 hv2 (fun h => v.2 (h ▸ by simp [Q])) (fun h => v.2 (h ▸ by simp [Q]))).2
    have hG0_w34 : G₀.Adj w₃ w₄ := by
      have := (hother_G0 w₃ hw3_ne0 hw3_ne2 hw3_ne4 hw3_ne3).1
      rw [← SimpleGraph.mem_neighborFinset, this, SimpleGraph.mem_neighborFinset]; exact hw34_adj
    have hbig_small : ∃ (wb ws : {x : Fin n // x ∉ Q}),
        (wb.1 = w₃ ∧ ws.1 = w₄ ∨ wb.1 = w₄ ∧ ws.1 = w₃) ∧
        3 ≤ G'.degree wb ∧ G'.degree ws = 2 ∧ G'.Adj wb ws := by
      rcases hge4 with h3 | h4
      · have hs := (claim1_of_deg_ge4 hLW hmin hind hw34_adj h3 hdw4).1
        exact ⟨⟨w₃, hw3Q⟩, ⟨w₄, hw4Q⟩, Or.inl ⟨rfl, rfl⟩, by omega, by omega,
          (induceAddEdges_empty_adj G₀ Q _ _).mpr hG0_w34⟩
      · have hs := (claim1_of_deg_ge4 hLW hmin hind hw34_adj.symm h4 hdw3).1
        exact ⟨⟨w₄, hw4Q⟩, ⟨w₃, hw3Q⟩, Or.inr ⟨rfl, rfl⟩, by omega, by omega,
          (induceAddEdges_empty_adj G₀ Q _ _).mpr hG0_w34.symm⟩
    obtain ⟨wb, ws, hws_cases, hdb_ge3, hds_2, hG'_bs⟩ := hbig_small
    have hLW' : IsLamWei G' := by
      apply isLamWei_of_two_P2 ⟨x₀, hx0Q⟩ ⟨x₂, hx2Q⟩ ws
      · intro v
        by_cases h0 : v.1 = x₀; · rw [hdeg_other' v (h0 ▸ hw3_ne0.symm) (h0 ▸ hw4_ne0.symm), h0, hd0_G0]
        by_cases h2 : v.1 = x₂; · rw [hdeg_other' v (h2 ▸ hw3_ne2.symm) (h2 ▸ hw4_ne2.symm), h2, hd2_G0]
        by_cases h3 : v.1 = w₃; · have : v = ⟨w₃, hw3Q⟩ := Subtype.ext h3; rw [this, hdeg_w3']; omega
        by_cases h4 : v.1 = w₄; · have : v = ⟨w₄, hw4Q⟩ := Subtype.ext h4; rw [this, hdeg_w4']; omega
        rw [hdeg_G v h0 h2 h3 h4]; exact hLW.1 v.1
      · intro z hz hdz
        rw [induceAddEdges_empty_adj] at hz
        rcases (hN0_G0 z.1).mp hz with h | h
        · rw [hdeg_G z (h ▸ h01.ne.symm) (h ▸ h12.ne) (h ▸ hw3_ne1.symm) (h ▸ hw4_ne1.symm), h] at hdz; omega
        · exact Subtype.ext h
      · intro z hz hdz
        rw [induceAddEdges_empty_adj] at hz
        rcases (hN2_G0 z.1).mp hz with h | h
        · rw [hdeg_G z (h ▸ h01.ne.symm) (h ▸ h12.ne) (h ▸ hw3_ne1.symm) (h ▸ hw4_ne1.symm), h] at hdz; omega
        · exact Subtype.ext h
      · intro u w hu hw hdu hdw
        obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hds_2 hG'_bs.symm
        have hu_t : u = t := by rcases (hiff u).mp hu with rfl | rfl; omega; rfl
        have hw_t : w = t := by rcases (hiff w).mp hw with rfl | rfl; omega; rfl
        exact hu_t.trans hw_t.symm
      · intro u v hu0 hu2 hus hv0 hv2 hvs huv hdu hdv
        rw [induceAddEdges_empty_adj] at huv
        have hu_0 : u.1 ≠ x₀ := fun h => hu0 (Subtype.ext h)
        have hu_2 : u.1 ≠ x₂ := fun h => hu2 (Subtype.ext h)
        have hv_0 : v.1 ≠ x₀ := fun h => hv0 (Subtype.ext h)
        have hv_2 : v.1 ≠ x₂ := fun h => hv2 (Subtype.ext h)
        have hu_w : u.1 ≠ w₃ ∧ u.1 ≠ w₄ := by
          rcases hws_cases with ⟨hb, hs⟩ | ⟨hb, hs⟩
          · exact ⟨fun h => by have : u = wb := Subtype.ext (h.trans hb.symm); rw [this] at hdu; omega,
              fun h => hus (Subtype.ext (h.trans hs.symm))⟩
          · exact ⟨fun h => hus (Subtype.ext (h.trans hs.symm)),
              fun h => by have : u = wb := Subtype.ext (h.trans hb.symm); rw [this] at hdu; omega⟩
        have hv_w : v.1 ≠ w₃ ∧ v.1 ≠ w₄ := by
          rcases hws_cases with ⟨hb, hs⟩ | ⟨hb, hs⟩
          · exact ⟨fun h => by have : v = wb := Subtype.ext (h.trans hb.symm); rw [this] at hdv; omega,
              fun h => hvs (Subtype.ext (h.trans hs.symm))⟩
          · exact ⟨fun h => hvs (Subtype.ext (h.trans hs.symm)),
              fun h => by have : v = wb := Subtype.ext (h.trans hb.symm); rw [this] at hdv; omega⟩
        rw [hdeg_G u hu_0 hu_2 hu_w.1 hu_w.2] at hdu
        rw [hdeg_G v hv_0 hv_2 hv_w.1 hv_w.2] at hdv
        have hnf := (hother_G0 u.1 hu_0 hu_2 (fun h => u.2 (h ▸ by simp [Q])) (fun h => u.2 (h ▸ by simp [Q]))).1
        have hG : G.Adj u.1 v.1 := (SimpleGraph.mem_neighborFinset G u.1 v.1).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ u.1 v.1).mpr huv)
        exact hind u.1 v.1 hG hdu hdv
    have hleG0 : 2 * totalDominationNumber G₀ ≤ n :=
      close_by_fourPath ih hG0_u3x3 hG0_x3x4 hG0_x4u4 hQ4 ∅ (fun _ _ _ h => (Finset.notMem_empty _ h).elim) hLW'
    exact le_trans (Nat.mul_le_mul_left 2 hle0) hleG0
  -- Subcase 1.4: G.Adj w₃ w₄ ∧ d(w₃) = d(w₄) = 3!
  push Not at hge4
  exact claim6_diffW_adj_d3 hL6 ih hLW hmin hind hshort h01 h12 h23 h34 h40 h3u3 h4u4
    hu3w hu4w hw34_adj hd0 hd2 hdu3 hdu4 hd3 hd4 (by omega) (by omega)
    hN0 hN2 hN3 hN4 hNu3 hNu4 hx02 hx13 hx14 hu32 hu40 hw3_ne3 hw4_ne4


/-! ## 9. Claim 7 (`t = 6`, Girth 6) -/

/-- Degree formulas for adding two vertex-disjoint edges `{s(a, b), s(c, d)}`. -/
private lemma induceAddEdges_deg_twoPairs_first {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (a b c d : V)
    (haQ : a ∉ Q) (hbQ : b ∉ Q) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hnab : ¬G.Adj a b) :
    (induceAddEdges G Q {s(a, b), s(c, d)}).degree ⟨a, haQ⟩ =
      (G.neighborFinset a \ Q).card + 1 := by
  rw [induceAddEdges_degree]
  have hfilt : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ a ∧
      s(a, u) ∈ ({s(a, b), s(c, d)} : Finset (Sym2 V))) = {b} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨_, _, (rfl | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)⟩
      · rfl
      · exact (hab h).elim
      · exact (hac h).elim
      · exact (had h).elim
    · rintro rfl
      exact ⟨hbQ, hab.symm, Or.inl (Or.inl rfl)⟩
  rw [hfilt, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_singleton_right, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    intro h; exact hnab h.1

private lemma induceAddEdges_deg_twoPairs_second {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (a b c d : V)
    (haQ : a ∉ Q) (hbQ : b ∉ Q) (hab : a ≠ b) (hbc : b ≠ c) (hbd : b ≠ d)
    (hnab : ¬G.Adj a b) :
    (induceAddEdges G Q {s(a, b), s(c, d)}).degree ⟨b, hbQ⟩ =
      (G.neighborFinset b \ Q).card + 1 := by
  rw [induceAddEdges_degree]
  have hfilt : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ b ∧
      s(b, u) ∈ ({s(a, b), s(c, d)} : Finset (Sym2 V))) = {a} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨_, _, (⟨h, _⟩ | rfl) | (⟨h, _⟩ | ⟨h, _⟩)⟩
      · exact (hab h.symm).elim
      · rfl
      · exact (hbc h).elim
      · exact (hbd h).elim
    · rintro rfl
      exact ⟨haQ, hab, Or.inl (Or.inr rfl)⟩
  rw [hfilt, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_singleton_right, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    intro h; exact hnab h.1.symm

private lemma induceAddEdges_deg_twoPairs_third {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (a b c d : V)
    (hcQ : c ∉ Q) (hdQ : d ∉ Q) (hcd : c ≠ d) (hca : c ≠ a) (hcb : c ≠ b)
    (hncd : ¬G.Adj c d) :
    (induceAddEdges G Q {s(a, b), s(c, d)}).degree ⟨c, hcQ⟩ =
      (G.neighborFinset c \ Q).card + 1 := by
  rw [induceAddEdges_degree]
  have hfilt : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ c ∧
      s(c, u) ∈ ({s(a, b), s(c, d)} : Finset (Sym2 V))) = {d} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨_, _, (⟨h, _⟩ | ⟨h, _⟩) | (rfl | ⟨h, _⟩)⟩
      · exact (hca h).elim
      · exact (hcb h).elim
      · rfl
      · exact (hcd h).elim
    · rintro rfl
      exact ⟨hdQ, hcd.symm, Or.inr (Or.inl rfl)⟩
  rw [hfilt, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_singleton_right, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    intro h; exact hncd h.1

private lemma induceAddEdges_deg_twoPairs_fourth {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (a b c d : V)
    (hcQ : c ∉ Q) (hdQ : d ∉ Q) (hcd : c ≠ d) (hda : d ≠ a) (hdb : d ≠ b)
    (hncd : ¬G.Adj c d) :
    (induceAddEdges G Q {s(a, b), s(c, d)}).degree ⟨d, hdQ⟩ =
      (G.neighborFinset d \ Q).card + 1 := by
  rw [induceAddEdges_degree]
  have hfilt : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ d ∧
      s(d, u) ∈ ({s(a, b), s(c, d)} : Finset (Sym2 V))) = {c} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨_, _, (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | rfl)⟩
      · exact (hda h).elim
      · exact (hdb h).elim
      · exact (hcd h.symm).elim
      · rfl
    · rintro rfl
      exact ⟨hcQ, hcd, Or.inr (Or.inr rfl)⟩
  rw [hfilt, Finset.card_union_of_disjoint]
  · simp
  · rw [Finset.disjoint_singleton_right, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    intro h; exact hncd h.1.symm

private lemma induceAddEdges_deg_twoPairs_other {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (a b c d v : V)
    (hvQ : v ∉ Q) (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (hvd : v ≠ d) :
    (induceAddEdges G Q {s(a, b), s(c, d)}).degree ⟨v, hvQ⟩ =
      (G.neighborFinset v \ Q).card := by
  rw [induceAddEdges_degree]
  have hfilt : Finset.univ.filter (fun u : V => u ∉ Q ∧ u ≠ v ∧
      s(v, u) ∈ ({s(a, b), s(c, d)} : Finset (Sym2 V))) = ∅ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff, Finset.notMem_empty, iff_false]
    rintro ⟨_, _, (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)⟩
    · exact hva h
    · exact hvb h
    · exact hvc h
    · exact hvd h
  rw [hfilt, Finset.union_empty]

/-- Helper: if a 6-cycle has three `S₂`-vertices at distinct positions, its `S₂`-count is ≥ 3. -/
private lemma card_S2_ge_three_of_6cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v0 v1 v2 v3 v4 v5 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3)
    (h34 : G.Adj v3 v4) (h45 : G.Adj v4 v5) (h50 : G.Adj v5 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5] : List V).Nodup)
    (hd0 : G.degree v0 = 2) (hd2 : G.degree v2 = 2) (hd4 : G.degree v4 = 2) :
    ∃ f : Fin 6 → V, IsSimpleCycle G 6 f ∧
      3 ≤ (Finset.univ.filter (fun i : Fin 6 => G.degree (f i) = 2)).card := by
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
  refine ⟨f, hf, ?_⟩
  have hsub : ({(0 : Fin 6), 2, 4} : Finset (Fin 6)) ⊆
      Finset.univ.filter (fun i : Fin 6 => G.degree (f i) = 2) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hi with rfl | rfl | rfl
    · exact hd0
    · exact hd2
    · exact hd4
  have hcard3 : ({(0 : Fin 6), 2, 4} : Finset (Fin 6)).card = 3 := by decide
  calc 3 = ({(0 : Fin 6), 2, 4} : Finset (Fin 6)).card := hcard3.symm
    _ ≤ (Finset.univ.filter (fun i : Fin 6 => G.degree (f i) = 2)).card := Finset.card_le_card hsub

/-- Claim 7, Case 2a: `x₀, x₃ ∈ S₂`, `x₁, x₂, x₄, x₅ ∉ S₂`, no 6-cycle has ≥ 3 `S₂`-vertices,
and `x₁` has either degree ≥ 4 or a non-cycle neighbor of degree ≥ 3. -/
private lemma claim7_case2a (hL6 : LWLemma6) {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 6 ≤ t')
    (hno3 : ∀ c' : Fin 6 → Fin n, IsSimpleCycle G 6 c' →
      (Finset.univ.filter (fun i : Fin 6 => G.degree (c' i) = 2)).card ≤ 2)
    {x₀ x₁ x₂ x₃ x₄ x₅ : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃)
    (h34 : G.Adj x₃ x₄) (h45 : G.Adj x₄ x₅) (h50 : G.Adj x₅ x₀)
    (hnd6 : ([x₀, x₁, x₂, x₃, x₄, x₅] : List (Fin n)).Nodup)
    (hd0 : G.degree x₀ = 2) (hd3 : G.degree x₃ = 2)
    (hd1 : 3 ≤ G.degree x₁) (hd2 : 3 ≤ G.degree x₂)
    (hd4 : 3 ≤ G.degree x₄) (hd5 : 3 ≤ G.degree x₅)
    (hx1_hi : 4 ≤ G.degree x₁ ∨ ∃ u₁, G.Adj x₁ u₁ ∧ u₁ ≠ x₀ ∧ u₁ ≠ x₂ ∧ 3 ≤ G.degree u₁) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b d : Fin n}, G.Adj a b → G.Adj b d → G.Adj d a → False :=
    fun hab hbd hda => no_triangle_of_girth_ge4 (by omega) hshort hab hbd hda
  have h4c : ∀ {a b d e : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b ≠ e → False :=
    fun hab hbd hde hea had hbe => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbd hde hea had hbe
  have h5c : ∀ {a b d e f : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f a →
      ([a, b, d, e, f] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfa hnd => no_fiveCycle_nodup (by omega) hshort hab hbd hde hef hfa hnd
  have hx02 : x₀ ≠ x₂ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.1
  have hx03 : x₀ ≠ x₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.2.1
  have hx04 : x₀ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.2.2.1
  have hx13 : x₁ ≠ x₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.1
  have hx14 : x₁ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.2.1
  have hx15 : x₁ ≠ x₅ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.2.2.1
  have hx24 : x₂ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.1.2.1
  have hx25 : x₂ ≠ x₅ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.1.2.2.1
  have hx35 : x₃ ≠ x₅ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.2.1.2.1
  have hN0 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x₅ := by
    obtain ⟨t, htne, htadj, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
    have htx5 : t = x₅ := by
      rcases (hiff x₅).mp h50.symm with h1 | h2
      · exact (hx15 h1.symm).elim
      · exact h2.symm
    subst htx5; exact hiff
  have hN3 : ∀ z, G.Adj x₃ z ↔ z = x₂ ∨ z = x₄ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd3 h23.symm
    have htx4 : t = x₄ := by
      rcases (hiff x₄).mp h34 with h1 | h2
      · exact (hx24 h1.symm).elim
      · exact h2.symm
    subst htx4; exact hiff
  -- Step 1: claim1_no_common_S2 on (x₁, x₂) forces d(x₂) = 3 and u₂ ∈ S₂.
  have h12_S2 := claim1_no_common_S2 hLW hmin hind h12 hd1 hd2 (fun z h1z h2z _ => htri h12 h2z h1z.symm)
  have hx2_spec : G.degree x₂ = 3 ∧ ∀ z, G.Adj x₂ z → z ≠ x₁ → G.degree z = 2 := by
    rcases h12_S2 with ⟨hd1_3, hall1⟩ | h2
    · exfalso
      rcases hx1_hi with h4 | ⟨u₁, h1u1, _, hu12, hdu1⟩
      · omega
      · have := hall1 u₁ h1u1 hu12; omega
    · exact h2
  obtain ⟨hd2_eq3, hx2_S2⟩ := hx2_spec
  obtain ⟨u₂, hu2_ne1, hu2_ne3, h2u2, hN2⟩ := exists_third_neighbor_of_deg3 hd2_eq3 h12.symm h23 hx13
  have hdu2 : G.degree u₂ = 2 := hx2_S2 u₂ h2u2 hu2_ne1
  obtain ⟨w₂, hw2_ne2, hu2w, hNu2⟩ := exists_other_neighbor_of_deg2 hdu2 h2u2.symm
  have hdw2 : 3 ≤ G.degree w₂ := by
    have := hLW.1 w₂; have := hind u₂ w₂ hu2w hdu2; omega
  -- Distinctness of u₂, w₂ from V(C)
  have hu2_ne0 : u₂ ≠ x₀ := by
    intro h; subst h; rcases (hN0 x₂).mp h2u2.symm with h | h; exact h12.ne.symm h; exact hx25 h
  have hu2_ne2 : u₂ ≠ x₂ := h2u2.ne.symm
  have hu2_ne4 : u₂ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hu2_ne5 : u₂ ≠ x₅ := ne_of_deg_ne G (by omega)
  have hw2_ne0 : w₂ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw2_ne3 : w₂ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hw2_ne1 : w₂ ≠ x₁ := fun h => htri h12 h2u2 (h ▸ hu2w)
  have hw2_ne4 : w₂ ≠ x₄ := fun h => h4c h23 h34 (h ▸ hu2w.symm) h2u2.symm hx24 hu2_ne3.symm
  have hw2_ne5 : w₂ ≠ x₅ := by
    intro h; subst h
    exact h5c h01 h12 h2u2 hu2w h50 (by simp [h01.ne, hx02, hu2_ne0.symm, h50.ne.symm, h12.ne, hu2_ne1.symm, hx15, hu2_ne2.symm, hx25, hu2_ne5])
  have hnw2_x4 : ¬G.Adj w₂ x₄ := fun h =>
    h5c h23 h34 h.symm hu2w.symm h2u2.symm (by simp [h23.ne, hx24, hw2_ne2.symm, hu2_ne2.symm, h34.ne, hw2_ne3.symm, hu2_ne3.symm, hw2_ne4.symm, hu2_ne4.symm, hu2w.ne.symm])
  -- Helper: no degree-2 common neighbor of w₂ and x₄
  have hno_z2 : ∀ z, G.Adj w₂ z → G.Adj x₄ z → G.degree z ≠ 2 := by
    intro z hwz h4z hdz
    have hz_ne_w2 : z ≠ w₂ := hwz.ne.symm
    have hz_ne_x4 : z ≠ x₄ := h4z.ne.symm
    have hz_ne_x2 : z ≠ x₂ := ne_of_deg_ne G (by omega)
    have hz_ne_x3 : z ≠ x₃ := by
      intro h; subst h; rcases (hN3 w₂).mp hwz.symm with h | h; exact hw2_ne2 h; exact hw2_ne4 h
    have hz_ne_u2 : z ≠ u₂ := by
      intro h; subst h; rcases (hNu2 x₄).mp h4z.symm with h | h; exact hx24.symm h; exact hw2_ne4.symm h
    have hnd_z : ([z, x₄, x₃, x₂, u₂, w₂] : List (Fin n)).Nodup := by
      simp [hz_ne_x4, hz_ne_x3, hz_ne_x2, hz_ne_u2, hz_ne_w2, h34.ne.symm, hx24.symm, hu2_ne4.symm,
        hw2_ne4.symm, h23.ne.symm, hu2_ne3.symm, hw2_ne3.symm, hu2_ne2.symm, hw2_ne2.symm, hu2w.ne]
    obtain ⟨f, hf, h3⟩ := card_S2_ge_three_of_6cycle h4z.symm h34.symm h23.symm h2u2 hu2w hwz hnd_z hdz hd3 hdu2
    have := hno3 f hf; omega
  -- Split on whether w₂ and x₄ share a common neighbor
  by_cases hcomm : ∃ y, G.Adj w₂ y ∧ G.Adj x₄ y
  · obtain ⟨y, hw2y, hx4y⟩ := hcomm
    have hdy3 : 3 ≤ G.degree y := by have := hLW.1 y; have := hno_z2 y hw2y hx4y; omega
    have hy_neu2 : y ≠ u₂ := ne_of_deg_ne G (by omega)
    rcases claim3 hL6 ih hLW hind hu2_ne3 hw2_ne4 hdu2 hd3 hNu2 hN3 with
      hle | ⟨_, hall_w2⟩ | ⟨_, hall_x4⟩ | ⟨_, _, z, hwz, h4z, hdz⟩ | ⟨_, _, hwadj, _⟩
    · exact hle
    · have := hall_w2 y hw2y hy_neu2; omega
    · have := hall_x4 x₅ h45 hx35.symm; omega
    · exact (hno_z2 z hwz h4z hdz).elim
    · exact (hnw2_x4 hwadj).elim
  · push Not at hcomm
    -- 4-path w₂ - u₂ - x₂ - x₃, star at x₄ from S = (N(w₂)).erase u₂
    let Q : Finset (Fin n) := {w₂, u₂, x₂, x₃}
    let S : Finset (Fin n) := (G.neighborFinset w₂).erase u₂
    let E : Finset (Sym2 (Fin n)) := S.image (fun y => s(x₄, y))
    have hQ4 : Q.card = 4 := by
      dsimp only [Q]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h23.ne]
      · simp [hu2_ne2, hu2_ne3]
      · simp [hu2w.ne.symm, hw2_ne2, hw2_ne3]
    have hx4Q : x₄ ∉ Q := by simp [Q, hw2_ne4.symm, hu2_ne4.symm, hx24.symm, h34.ne.symm]
    have hx1Q : x₁ ∉ Q := by simp [Q, hw2_ne1.symm, hu2_ne1.symm, h12.ne, hx13]
    have hx0Q : x₀ ∉ Q := by simp [Q, hw2_ne0.symm, hu2_ne0.symm, hx02, hx03]
    have hx4S : x₄ ∉ S := by
      simp only [S, Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_and]; intro _; exact hnw2_x4
    have hx1S : x₁ ∉ S := by
      simp only [S, Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_and]
      intro _ h; exact h4c h12 h2u2 hu2w h hu2_ne1.symm hw2_ne2.symm
    have hS_prop : ∀ y ∈ S, y ∉ Q ∧ ¬G.Adj x₄ y := by
      intro y hy
      rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
      refine ⟨?_, hcomm y hy.2⟩
      simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hy.2.ne.symm, hy.1, fun h => htri h2u2 hu2w (h ▸ hy.2), fun h => ?_⟩
      subst h; rcases (hN3 w₂).mp hy.2.symm with h | h; exact hw2_ne2 h; exact hw2_ne4 h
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
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
        · rintro ⟨hz3, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q x₄ hx4Q z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
          · exact hx4S h
          · exact hx14.symm h
          · exact hz3 rfl
      have hSc : S.card = G.degree w₂ - 1 := by
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G w₂ u₂).mpr hu2w.symm),
          SimpleGraph.card_neighborFinset_eq_degree]
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x₄ x₃).mpr h34.symm),
        SimpleGraph.card_neighborFinset_eq_degree, hSc]; omega
    have hdeg_S' : ∀ (y : Fin n) (hyQ : y ∉ Q), y ∈ S → G'.degree ⟨y, hyQ⟩ = G.degree y := by
      intro y hyQ hyS
      rw [induceAddEdges_deg_star_leaf G Q S x₄ y hx4Q hx4S hyQ hyS (hS_prop y hyS).2]
      have hyw : G.Adj y w₂ := ((SimpleGraph.mem_neighborFinset G w₂ y).mp (Finset.mem_erase.mp hyS).2).symm
      have hy_nex4 : y ≠ x₄ := fun h => hx4S (h ▸ hyS)
      have hy_nex1 : y ≠ x₁ := fun h => hx1S (h ▸ hyS)
      have hsd : G.neighborFinset y \ Q = (G.neighborFinset y).erase w₂ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
        · rintro ⟨hzw, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q y hyQ z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact hzw rfl
          · exact hy_nex1 h
          · exact hy_nex4 h
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G y w₂).mpr hyw),
        SimpleGraph.card_neighborFinset_eq_degree]
      have := hLW.1 y; omega
    have hdeg_x1' : G'.degree ⟨x₁, hx1Q⟩ = G.degree x₁ - 1 := by
      rw [induceAddEdges_deg_star_other G Q S x₄ x₁ hx1Q hx14 hx1S]
      have hsd : G.neighborFinset x₁ \ Q = (G.neighborFinset x₁).erase x₂ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
        · rintro ⟨hz2, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q x₁ hx1Q z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
          · exact hx1S h
          · exact hz2 rfl
          · exact hx14 h
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x₁ x₂).mpr h12),
        SimpleGraph.card_neighborFinset_eq_degree]
    have hdeg_other' : ∀ (v : Fin n) (hvQ : v ∉ Q), v ≠ x₄ → v ∉ S → v ≠ x₁ →
        G'.degree ⟨v, hvQ⟩ = G.degree v := by
      intro v hvQ hv4 hvS hv1
      rw [induceAddEdges_deg_star_other G Q S x₄ v hvQ hv4 hvS]
      have hsd : G.neighborFinset v \ Q = G.neighborFinset v := by
        ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
        intro hz hzQ
        rcases hN_Q v hvQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hvS h
        · exact hv1 h
        · exact hv4 h
      rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
    have hdeg_ge3_or_eq : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x₁ →
        3 ≤ G'.degree v ∨ G'.degree v = G.degree v.1 := by
      intro v hv1
      by_cases hv4 : v.1 = x₄
      · left; have : v = ⟨x₄, hx4Q⟩ := Subtype.ext hv4; rw [this]; omega
      by_cases hvS : v.1 ∈ S
      · right; exact hdeg_S' v.1 v.2 hvS
      · right; exact hdeg_other' v.1 v.2 hv4 hvS hv1
    have hLW' : IsLamWei G' := by
      apply isLamWei_of_one_special_deg2 ⟨x₁, hx1Q⟩
      · intro v
        by_cases hv1 : v.1 = x₁
        · have : v = ⟨x₁, hx1Q⟩ := Subtype.ext hv1; rw [this, hdeg_x1']; omega
        · rcases hdeg_ge3_or_eq v hv1 with h | h; omega; rw [h]; exact hLW.1 v.1
      · intro hdx1_2 u w hu hw hdu hdw
        have hd1_eq3 : G.degree x₁ = 3 := by rw [hdeg_x1'] at hdx1_2; omega
        obtain ⟨u₁, h1u1, hu10, hu12, hdu1⟩ : ∃ u₁, G.Adj x₁ u₁ ∧ u₁ ≠ x₀ ∧ u₁ ≠ x₂ ∧ 3 ≤ G.degree u₁ := by
          rcases hx1_hi with h4 | h; omega; exact h
        have hu1Q : u₁ ∉ Q := by
          simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => h4c h12 h2u2 hu2w (h ▸ h1u1.symm) hu2_ne1.symm hw2_ne2.symm,
            fun h => by subst h; rcases (hNu2 x₁).mp h1u1.symm with h | h; exact h12.ne h; exact hw2_ne1.symm h,
            hu12, fun h => by subst h; exact htri h12 h23 h1u1.symm⟩
        have hdu1' : 3 ≤ G'.degree ⟨u₁, hu1Q⟩ := by
          rcases hdeg_ge3_or_eq ⟨u₁, hu1Q⟩ h1u1.ne.symm with h | h; exact h; rw [h]; exact hdu1
        have hG'_x1u1 : G'.Adj ⟨x₁, hx1Q⟩ ⟨u₁, hu1Q⟩ := Or.inl h1u1
        obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdx1_2 hG'_x1u1
        have hu_t : u = t := by rcases (hiff u).mp hu with rfl | rfl; omega; rfl
        have hw_t : w = t := by rcases (hiff w).mp hw with rfl | rfl; omega; rfl
        exact hu_t.trans hw_t.symm
      · intro u v hu1 hv1 huv hdu hdv
        have hu_1 : u.1 ≠ x₁ := fun h => hu1 (Subtype.ext h)
        have hv_1 : v.1 ≠ x₁ := fun h => hv1 (Subtype.ext h)
        have hduG : G.degree u.1 = 2 := by
          rcases hdeg_ge3_or_eq u hu_1 with h | h; omega; omega
        have hdvG : G.degree v.1 = 2 := by
          rcases hdeg_ge3_or_eq v hv_1 with h | h; omega; omega
        rcases huv with hG | ⟨_, hE⟩
        · exact hind u.1 v.1 hG hduG hdvG
        · rw [Finset.mem_image] at hE
          obtain ⟨y, _, heq⟩ := hE
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h, _⟩ | ⟨h, _⟩
          · rw [← h] at hduG; omega
          · rw [← h] at hdvG; omega
    exact close_by_fourPath ih hu2w.symm h2u2.symm h23 hQ4 E (fun a b _ hE => by
      rw [Finset.mem_image] at hE
      obtain ⟨y, hyS, heq⟩ := hE
      have hwy : G.Adj w₂ y := (SimpleGraph.mem_neighborFinset G w₂ y).mp (Finset.mem_erase.mp hyS).2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr ⟨ha ▸ h34, hb ▸ hwy⟩
      · exact Or.inl ⟨hb ▸ hwy, ha ▸ h34⟩) hLW'

/-- Claim 7, Case 2b: `x₀, x₃ ∈ S₂`, all four `x₁, x₂, x₄, x₅` have degree 3 with outside `S₂`-neighbors,
and no 6-cycle has ≥ 3 `S₂`-vertices. Closed via double 4-path reduction. -/
private lemma claim7_case2b {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hind : IsIndepS2 G)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 6 ≤ t')
    (hno3 : ∀ c' : Fin 6 → Fin n, IsSimpleCycle G 6 c' →
      (Finset.univ.filter (fun i : Fin 6 => G.degree (c' i) = 2)).card ≤ 2)
    {x₀ x₁ x₂ x₃ x₄ x₅ : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃)
    (h34 : G.Adj x₃ x₄) (h45 : G.Adj x₄ x₅) (h50 : G.Adj x₅ x₀)
    (hnd6 : ([x₀, x₁, x₂, x₃, x₄, x₅] : List (Fin n)).Nodup)
    (hd0 : G.degree x₀ = 2) (hd3 : G.degree x₃ = 2)
    (hd1 : G.degree x₁ = 3) (hd2 : G.degree x₂ = 3)
    (hd4 : G.degree x₄ = 3) (hd5 : G.degree x₅ = 3)
    (h1S2 : ∀ u, G.Adj x₁ u → u ≠ x₀ → u ≠ x₂ → G.degree u = 2)
    (h2S2 : ∀ u, G.Adj x₂ u → u ≠ x₁ → u ≠ x₃ → G.degree u = 2)
    (h4S2 : ∀ u, G.Adj x₄ u → u ≠ x₃ → u ≠ x₅ → G.degree u = 2)
    (h5S2 : ∀ u, G.Adj x₅ u → u ≠ x₄ → u ≠ x₀ → G.degree u = 2) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b d : Fin n}, G.Adj a b → G.Adj b d → G.Adj d a → False :=
    fun hab hbd hda => no_triangle_of_girth_ge4 (by omega) hshort hab hbd hda
  have h4c : ∀ {a b d e : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b ≠ e → False :=
    fun hab hbd hde hea had hbe => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbd hde hea had hbe
  have h5c : ∀ {a b d e f : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f a →
      ([a, b, d, e, f] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfa hnd => no_fiveCycle_nodup (by omega) hshort hab hbd hde hef hfa hnd
  have hx02 : x₀ ≠ x₂ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.1
  have hx03 : x₀ ≠ x₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.2.1
  have hx04 : x₀ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.2.2.1
  have hx13 : x₁ ≠ x₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.1
  have hx14 : x₁ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.2.1
  have hx15 : x₁ ≠ x₅ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.2.2.1
  have hx24 : x₂ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.1.2.1
  have hx25 : x₂ ≠ x₅ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.1.2.2.1
  have hx35 : x₃ ≠ x₅ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.2.1.2.1
  have hN0 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x₅ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
    have htx5 : t = x₅ := by rcases (hiff x₅).mp h50.symm with h | h; exact (hx15 h.symm).elim; exact h.symm
    subst htx5; exact hiff
  have hN3 : ∀ z, G.Adj x₃ z ↔ z = x₂ ∨ z = x₄ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd3 h23.symm
    have htx4 : t = x₄ := by rcases (hiff x₄).mp h34 with h | h; exact (hx24 h.symm).elim; exact h.symm
    subst htx4; exact hiff
  obtain ⟨u₁, hu1_0, hu1_2, h1u1, hN1⟩ := exists_third_neighbor_of_deg3 hd1 h01.symm h12 hx02
  obtain ⟨u₂, hu2_1, hu2_3, h2u2, hN2⟩ := exists_third_neighbor_of_deg3 hd2 h12.symm h23 hx13
  obtain ⟨u₄, hu4_3, hu4_5, h4u4, hN4⟩ := exists_third_neighbor_of_deg3 hd4 h34.symm h45 hx35
  obtain ⟨u₅, hu5_4, hu5_0, h5u5, hN5⟩ := exists_third_neighbor_of_deg3 hd5 h45.symm h50 hx04.symm
  have hdu1 : G.degree u₁ = 2 := h1S2 u₁ h1u1 hu1_0 hu1_2
  have hdu2 : G.degree u₂ = 2 := h2S2 u₂ h2u2 hu2_1 hu2_3
  have hdu4 : G.degree u₄ = 2 := h4S2 u₄ h4u4 hu4_3 hu4_5
  have hdu5 : G.degree u₅ = 2 := h5S2 u₅ h5u5 hu5_4 hu5_0
  obtain ⟨w₁, hw1_1, hu1w1, hNu1⟩ := exists_other_neighbor_of_deg2 hdu1 h1u1.symm
  obtain ⟨w₂, hw2_2, hu2w2, hNu2⟩ := exists_other_neighbor_of_deg2 hdu2 h2u2.symm
  obtain ⟨w₄, hw4_4, hu4w4, hNu4⟩ := exists_other_neighbor_of_deg2 hdu4 h4u4.symm
  obtain ⟨w₅, hw5_5, hu5w5, hNu5⟩ := exists_other_neighbor_of_deg2 hdu5 h5u5.symm
  have hdw1 : 3 ≤ G.degree w₁ := by have := hLW.1 w₁; have := hind u₁ w₁ hu1w1 hdu1; omega
  have hdw2 : 3 ≤ G.degree w₂ := by have := hLW.1 w₂; have := hind u₂ w₂ hu2w2 hdu2; omega
  -- Distinctness of u₁, u₂, u₄, u₅ from V(C) and each other
  have hu1_1 : u₁ ≠ x₁ := h1u1.ne.symm
  have hu1_3 : u₁ ≠ x₃ := fun h => by subst h; rcases (hN3 x₁).mp h1u1.symm with h | h; exact h12.ne h; exact hx14 h
  have hu1_4 : u₁ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hu1_5 : u₁ ≠ x₅ := ne_of_deg_ne G (by omega)
  have hu2_0 : u₂ ≠ x₀ := fun h => by subst h; rcases (hN0 x₂).mp h2u2.symm with h | h; exact h12.ne.symm h; exact hx25 h
  have hu2_2 : u₂ ≠ x₂ := h2u2.ne.symm
  have hu2_4 : u₂ ≠ x₄ := ne_of_deg_ne G (by omega)
  have hu2_5 : u₂ ≠ x₅ := ne_of_deg_ne G (by omega)
  have hu4_0 : u₄ ≠ x₀ := fun h => by subst h; rcases (hN0 x₄).mp h4u4.symm with h | h; exact hx14.symm h; exact h45.ne h
  have hu4_1 : u₄ ≠ x₁ := ne_of_deg_ne G (by omega)
  have hu4_2 : u₄ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hu4_4 : u₄ ≠ x₄ := h4u4.ne.symm
  have hu5_1 : u₅ ≠ x₁ := ne_of_deg_ne G (by omega)
  have hu5_2 : u₅ ≠ x₂ := ne_of_deg_ne G (by omega)
  have hu5_3 : u₅ ≠ x₃ := fun h => by subst h; rcases (hN3 x₅).mp h5u5.symm with h | h; exact hx25.symm h; exact h45.ne.symm h
  have hu5_5 : u₅ ≠ x₅ := h5u5.ne.symm
  have hu12 : u₁ ≠ u₂ := fun h => htri h12 h2u2 (h ▸ h1u1.symm)
  have hu14 : u₁ ≠ u₄ := fun h =>
    h5c h12 h23 h34 h4u4 (h ▸ h1u1.symm) (by simp [h12.ne, hx13, hx14, hu4_1.symm, h23.ne, hx24, hu4_2.symm, h34.ne, hu4_3.symm, hu4_4.symm])
  have hu15 : u₁ ≠ u₅ := fun h => h4c h01 h1u1 (h ▸ h5u5.symm) h50 hu1_0.symm hx15
  have hu24 : u₂ ≠ u₄ := fun h => h4c h23 h34 h4u4 (h ▸ h2u2.symm) hx24 hu4_3.symm
  have hu25 : u₂ ≠ u₅ := fun h =>
    h5c h01 h12 h2u2 (h ▸ h5u5.symm) h50 (by simp [h01.ne, hx02, hu2_0.symm, h50.ne.symm, h12.ne, hu2_1.symm, hx15, hu2_2.symm, hx25, hu2_5])
  have hu45 : u₄ ≠ u₅ := fun h => htri h45 h5u5 (h ▸ h4u4.symm)
  -- Distinctness of w₁, w₂ from Q₈ and u₄, u₅
  have hw1_0 : w₁ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw1_3 : w₁ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hw1_u1 : w₁ ≠ u₁ := hu1w1.ne.symm
  have hw1_u2 : w₁ ≠ u₂ := ne_of_deg_ne G (by omega)
  have hw1_u4 : w₁ ≠ u₄ := ne_of_deg_ne G (by omega)
  have hw1_u5 : w₁ ≠ u₅ := ne_of_deg_ne G (by omega)
  have hw1_2 : w₁ ≠ x₂ := fun h => htri h12 (h ▸ hu1w1.symm) h1u1.symm
  have hw1_5 : w₁ ≠ x₅ := fun h => h4c h01 h1u1 (h ▸ hu1w1) h50 hu1_0.symm hx15
  have hw1_4 : w₁ ≠ x₄ := fun h =>
    h5c h01 h1u1 (h ▸ hu1w1) h45 h50 (by simp [h01.ne, hu1_0.symm, hx04, h50.ne.symm, hu1_1.symm, hx14, hx15, hu1_4, hu1_5, h45.ne])
  have hw2_0 : w₂ ≠ x₀ := ne_of_deg_ne G (by omega)
  have hw2_3 : w₂ ≠ x₃ := ne_of_deg_ne G (by omega)
  have hw2_u1 : w₂ ≠ u₁ := ne_of_deg_ne G (by omega)
  have hw2_u2 : w₂ ≠ u₂ := hu2w2.ne.symm
  have hw2_u4 : w₂ ≠ u₄ := ne_of_deg_ne G (by omega)
  have hw2_u5 : w₂ ≠ u₅ := ne_of_deg_ne G (by omega)
  have hw2_1 : w₂ ≠ x₁ := fun h => htri h12 h2u2 (h ▸ hu2w2)
  have hw2_4 : w₂ ≠ x₄ := fun h => h4c h23 h34 (h ▸ hu2w2.symm) h2u2.symm hx24 hu2_3.symm
  have hw2_5 : w₂ ≠ x₅ := fun h =>
    h5c h01 h12 h2u2 (h ▸ hu2w2) h50 (by simp [h01.ne, hx02, hu2_0.symm, h50.ne.symm, h12.ne, hu2_1.symm, hx15, hu2_2.symm, hx25, hu2_5])
  have hw12 : w₁ ≠ w₂ := fun h =>
    h5c h12 h2u2 (h ▸ hu2w2) hu1w1.symm h1u1.symm (by simp [h12.ne, hu2_1.symm, hw1_1.symm, hu1_1.symm, hu2_2.symm, hw1_2.symm, hu1_2.symm, hw1_u2.symm, hu12.symm, hw1_u1])
  -- Non-adjacency of (w₁, u₅) and (w₂, u₄) via hno3
  have hnw1u5 : ¬G.Adj w₁ u₅ := by
    intro h
    have hnd : ([u₁, x₁, x₀, x₅, u₅, w₁] : List (Fin n)).Nodup := by
      simp [hu1_1, hu1_0, hu1_5, hu15, hw1_u1.symm, h01.ne.symm, hx15, hu5_1.symm, hw1_1.symm,
        h50.ne.symm, hu5_0.symm, hw1_0.symm, hu5_5.symm, hw1_5.symm, hw1_u5.symm]
    obtain ⟨f, hf, h3⟩ := card_S2_ge_three_of_6cycle h1u1.symm h01.symm h50.symm h5u5 h.symm hu1w1.symm hnd hdu1 hd0 hdu5
    have := hno3 f hf; omega
  have hnw2u4 : ¬G.Adj w₂ u₄ := by
    intro h
    have hnd : ([u₂, x₂, x₃, x₄, u₄, w₂] : List (Fin n)).Nodup := by
      simp [hu2_2, hu2_3, hu2_4, hu24, hw2_u2.symm, h23.ne, hx24, hu4_2.symm, hw2_2.symm,
        h34.ne, hu4_3.symm, hw2_3.symm, hu4_4.symm, hw2_4.symm, hw2_u4.symm]
    obtain ⟨f, hf, h3⟩ := card_S2_ge_three_of_6cycle h2u2.symm h23 h34 h4u4 h.symm hu2w2.symm hnd hdu2 hd3 hdu4
    have := hno3 f hf; omega
  -- Double 4-path reduction: P₁ = u₁-x₁-x₀-x₅, P₂ = u₂-x₂-x₃-x₄, E = {s(w₁, u₅), s(w₂, u₄)}
  let Q : Finset (Fin n) := {u₁, x₁, x₀, x₅, u₂, x₂, x₃, x₄}
  let E : Finset (Sym2 (Fin n)) := {s(w₁, u₅), s(w₂, u₄)}
  have hQ8 : Q.card = 8 := by
    dsimp only [Q]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair h34.ne]
    · simp [h23.ne, hx24]
    · simp [hu2_2, hu2_3, hu2_4]
    · simp [hu2_5.symm, hx25.symm, hx35.symm, h45.ne.symm]
    · simp [h50.ne.symm, hu2_0.symm, hx02, hx03, hx04]
    · simp [h01.ne.symm, hx15, hu2_1.symm, h12.ne, hx13, hx14]
    · simp [hu1_1, hu1_0, hu1_5, hu12, hu1_2, hu1_3, hu1_4]
  have hw1Q : w₁ ∉ Q := by simp [Q, hw1_u1, hw1_1, hw1_0, hw1_5, hw1_u2, hw1_2, hw1_3, hw1_4]
  have hu5Q : u₅ ∉ Q := by simp [Q, hu15.symm, hu5_1, hu5_0, hu5_5, hu25.symm, hu5_2, hu5_3, hu5_4]
  have hw2Q : w₂ ∉ Q := by simp [Q, hw2_u1, hw2_1, hw2_0, hw2_5, hw2_u2, hw2_2, hw2_3, hw2_4]
  have hu4Q : u₄ ∉ Q := by simp [Q, hu14.symm, hu4_1, hu4_0, hu4_5, hu24.symm, hu4_2, hu4_3, hu4_4]
  have hN_Q : ∀ v, v ∉ Q → ∀ q ∈ Q, G.Adj v q →
      (v = w₁ ∧ q = u₁) ∨ (v = u₅ ∧ q = x₅) ∨ (v = w₂ ∧ q = u₂) ∨ (v = u₄ ∧ q = x₄) := by
    intro v hvQ q hq hvq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (hNu1 v).mp hvq.symm with rfl | rfl
      · exact (hvQ (by simp [Q])).elim
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases (hN1 v).mp hvq.symm with rfl | rfl | rfl <;> exact (hvQ (by simp [Q])).elim
    · rcases (hN0 v).mp hvq.symm with rfl | rfl <;> exact (hvQ (by simp [Q])).elim
    · rcases (hN5 v).mp hvq.symm with rfl | rfl | rfl
      · exact (hvQ (by simp [Q])).elim
      · exact (hvQ (by simp [Q])).elim
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases (hNu2 v).mp hvq.symm with rfl | rfl
      · exact (hvQ (by simp [Q])).elim
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rcases (hN2 v).mp hvq.symm with rfl | rfl | rfl <;> exact (hvQ (by simp [Q])).elim
    · rcases (hN3 v).mp hvq.symm with rfl | rfl <;> exact (hvQ (by simp [Q])).elim
    · rcases (hN4 v).mp hvq.symm with rfl | rfl | rfl
      · exact (hvQ (by simp [Q])).elim
      · exact (hvQ (by simp [Q])).elim
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  let G' := induceAddEdges G Q E
  have hdeg_eq : ∀ v : {x : Fin n // x ∉ Q}, G'.degree v = G.degree v.1 := by
    intro v
    by_cases h1 : v.1 = w₁
    · have : v = ⟨w₁, hw1Q⟩ := Subtype.ext h1; rw [this]
      rw [induceAddEdges_deg_twoPairs_first G Q w₁ u₅ w₂ u₄ hw1Q hu5Q hw1_u5 hw12 hw1_u4 hnw1u5]
      have hsd : G.neighborFinset w₁ \ Q = (G.neighborFinset w₁).erase u₁ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
        · rintro ⟨hzu, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q w₁ hw1Q z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact hzu rfl
          · exact hw1_u5 h
          · exact hw12 h
          · exact hw1_u4 h
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G w₁ u₁).mpr hu1w1.symm),
        SimpleGraph.card_neighborFinset_eq_degree]; dsimp only; omega
    by_cases h2 : v.1 = u₅
    · have : v = ⟨u₅, hu5Q⟩ := Subtype.ext h2; rw [this]
      rw [induceAddEdges_deg_twoPairs_second G Q w₁ u₅ w₂ u₄ hw1Q hu5Q hw1_u5 hw2_u5.symm hu45.symm hnw1u5]
      have hsd : G.neighborFinset u₅ \ Q = (G.neighborFinset u₅).erase x₅ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
        · rintro ⟨hzx, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q u₅ hu5Q z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact hw1_u5.symm h
          · exact hzx rfl
          · exact hw2_u5.symm h
          · exact hu45.symm h
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u₅ x₅).mpr h5u5.symm),
        SimpleGraph.card_neighborFinset_eq_degree]; dsimp only; omega
    by_cases h3 : v.1 = w₂
    · have : v = ⟨w₂, hw2Q⟩ := Subtype.ext h3; rw [this]
      rw [induceAddEdges_deg_twoPairs_third G Q w₁ u₅ w₂ u₄ hw2Q hu4Q hw2_u4 hw12.symm hw2_u5 hnw2u4]
      have hsd : G.neighborFinset w₂ \ Q = (G.neighborFinset w₂).erase u₂ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
        · rintro ⟨hzu, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q w₂ hw2Q z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
          · exact hw12.symm h
          · exact hw2_u5 h
          · exact hzu rfl
          · exact hw2_u4 h
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G w₂ u₂).mpr hu2w2.symm),
        SimpleGraph.card_neighborFinset_eq_degree]; dsimp only; omega
    by_cases h4 : v.1 = u₄
    · have : v = ⟨u₄, hu4Q⟩ := Subtype.ext h4; rw [this]
      rw [induceAddEdges_deg_twoPairs_fourth G Q w₁ u₅ w₂ u₄ hw2Q hu4Q hw2_u4 hw1_u4.symm hu45 hnw2u4]
      have hsd : G.neighborFinset u₄ \ Q = (G.neighborFinset u₄).erase x₄ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
        · rintro ⟨hzx, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
          rcases hN_Q u₄ hu4Q z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
          · exact hw1_u4.symm h
          · exact hu45 h
          · exact hw2_u4.symm h
          · exact hzx rfl
      rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u₄ x₄).mpr h4u4.symm),
        SimpleGraph.card_neighborFinset_eq_degree]; dsimp only; omega
    · rw [induceAddEdges_deg_twoPairs_other G Q w₁ u₅ w₂ u₄ v.1 v.2 h1 h2 h3 h4]
      have hsd : G.neighborFinset v.1 \ Q = G.neighborFinset v.1 := by
        ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
        intro hz hzQ
        rcases hN_Q v.1 v.2 z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h1 h
        · exact h2 h
        · exact h3 h
        · exact h4 h
      rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
  have hLW' : IsLamWei G' := by
    refine isLamWei_induceAddEdges_of_noS2Edge hind Q E
      (fun v => by rw [hdeg_eq v]; exact hLW.1 v.1)
      (fun v hv => by rw [hdeg_eq v] at hv; exact hv)
      (fun u v hE hdu hdv => ?_)
    simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hE
    rcases hE with (⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨_, h⟩)
    · rw [h] at hdu; omega
    · rw [h] at hdv; omega
    · rw [h] at hdu; omega
    · rw [h] at hdv; omega
  exact close_by_double_fourPath ih h1u1.symm h01.symm h50.symm h2u2.symm h23 h34 hQ8 E
    (fun u v _ hE => by
      simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hE
      rcases hE with (⟨hu, hv⟩ | ⟨hu, hv⟩) | (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact Or.inl ⟨hu ▸ hu1w1, hv ▸ h5u5⟩
      · exact Or.inr (Or.inl ⟨hu ▸ h5u5, hv ▸ hu1w1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hu ▸ hu2w2, hv ▸ h4u4⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hu ▸ h4u4, hv ▸ hu2w2⟩))) hLW'

/-- Claim 7, Case 1.1: `x₀, x₂, x₄ ∈ S₂`, `x₁, x₃, x₅ ∉ S₂`, and `4 ≤ d(x₁)`. -/
private lemma claim7_case1_ge4 (hL6 : LWLemma6) {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hind : IsIndepS2 G)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 6 ≤ t')
    {x₀ x₁ x₂ x₃ x₄ x₅ : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃)
    (h34 : G.Adj x₃ x₄) (h45 : G.Adj x₄ x₅) (h50 : G.Adj x₅ x₀)
    (hnd6 : ([x₀, x₁, x₂, x₃, x₄, x₅] : List (Fin n)).Nodup)
    (hd0 : G.degree x₀ = 2) (hd2 : G.degree x₂ = 2) (hd4 : G.degree x₄ = 2)
    (hd1 : 4 ≤ G.degree x₁) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b d : Fin n}, G.Adj a b → G.Adj b d → G.Adj d a → False :=
    fun hab hbd hda => no_triangle_of_girth_ge4 (by omega) hshort hab hbd hda
  have h4c : ∀ {a b d e : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b ≠ e → False :=
    fun hab hbd hde hea had hbe => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbd hde hea had hbe
  have h5c : ∀ {a b d e f : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f a →
      ([a, b, d, e, f] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfa hnd => no_fiveCycle_nodup (by omega) hshort hab hbd hde hef hfa hnd
  have hx02 : x₀ ≠ x₂ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.1
  have hx03 : x₀ ≠ x₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.2.1
  have hx04 : x₀ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.2.2.1
  have hx13 : x₁ ≠ x₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.1
  have hx14 : x₁ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.2.1
  have hx15 : x₁ ≠ x₅ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.2.2.1
  have hx24 : x₂ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.1.2.1
  have hx25 : x₂ ≠ x₅ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.1.2.2.1
  have hx35 : x₃ ≠ x₅ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.2.1.2.1
  have hN0 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x₅ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
    have : t = x₅ := by rcases (hiff x₅).mp h50.symm with h | h; exact (hx15 h.symm).elim; exact h.symm
    subst this; exact hiff
  have hN2 : ∀ z, G.Adj x₂ z ↔ z = x₃ ∨ z = x₁ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd2 h23
    have : t = x₁ := by rcases (hiff x₁).mp h12.symm with h | h; exact (hx13 h).elim; exact h.symm
    subst this; exact hiff
  have hN4 : ∀ z, G.Adj x₄ z ↔ z = x₃ ∨ z = x₅ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd4 h34.symm
    have : t = x₅ := by rcases (hiff x₅).mp h45 with h | h; exact (hx35 h.symm).elim; exact h.symm
    subst this; exact hiff
  -- Claim 3 on (x₂, x₄, x₃, x₁, x₅) forces d(x₅) = 3 and u₅ ∈ S₂
  rcases claim3 hL6 ih hLW hind hx24 hx15 hd2 hd4 hN2 hN4 with
    hle | ⟨h, _⟩ | ⟨hd5, h5S2⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact hle
  · omega
  · -- Claim 3 on (x₄, x₀, x₅, x₃, x₁) forces d(x₃) = 3 and u₃ ∈ S₂
    have hN4' : ∀ z, G.Adj x₄ z ↔ z = x₅ ∨ z = x₃ := fun z => by rw [hN4 z, or_comm]
    have hN0' : ∀ z, G.Adj x₀ z ↔ z = x₅ ∨ z = x₁ := fun z => by rw [hN0 z, or_comm]
    rcases claim3 hL6 ih hLW hind hx04.symm hx13.symm hd4 hd0 hN4' hN0' with
      hle | ⟨hd3, h3S2⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hle
    · obtain ⟨u₃, hu3_2, hu3_4, h3u3, hN3⟩ := exists_third_neighbor_of_deg3 hd3 h23.symm h34 hx24
      obtain ⟨u₅, hu5_4, hu5_0, h5u5, hN5⟩ := exists_third_neighbor_of_deg3 hd5 h45.symm h50 hx04.symm
      have hdu3 : G.degree u₃ = 2 := h3S2 u₃ h3u3 hu3_4
      have hdu5 : G.degree u₅ = 2 := h5S2 u₅ h5u5 hu5_4
      obtain ⟨w₃, hw3_3, hu3w3, hNu3⟩ := exists_other_neighbor_of_deg2 hdu3 h3u3.symm
      obtain ⟨w₅, hw5_5, hu5w5, hNu5⟩ := exists_other_neighbor_of_deg2 hdu5 h5u5.symm
      have hdw3 : 3 ≤ G.degree w₃ := by have := hLW.1 w₃; have := hind u₃ w₃ hu3w3 hdu3; omega
      have hdw5 : 3 ≤ G.degree w₅ := by have := hLW.1 w₅; have := hind u₅ w₅ hu5w5 hdu5; omega
      -- Distinctness of u₃, u₅, w₃, w₅
      have hu3_0 : u₃ ≠ x₀ := fun h => by subst h; rcases (hN0 x₃).mp h3u3.symm with h | h; exact hx13.symm h; exact hx35 h
      have hu3_1 : u₃ ≠ x₁ := ne_of_deg_ne G (by omega)
      have hu3_3 : u₃ ≠ x₃ := h3u3.ne.symm
      have hu3_5 : u₃ ≠ x₅ := ne_of_deg_ne G (by omega)
      have hu5_1 : u₅ ≠ x₁ := ne_of_deg_ne G (by omega)
      have hu5_2 : u₅ ≠ x₂ := fun h => by subst h; rcases (hN2 x₅).mp h5u5.symm with h | h; exact hx35.symm h; exact hx15.symm h
      have hu5_3 : u₅ ≠ x₃ := ne_of_deg_ne G (by omega)
      have hu5_5 : u₅ ≠ x₅ := h5u5.ne.symm
      have hu35 : u₃ ≠ u₅ := fun h => h4c h34 h45 h5u5 (h ▸ h3u3.symm) hx35 hu5_4.symm
      have hw3_0 : w₃ ≠ x₀ := ne_of_deg_ne G (by omega)
      have hw3_2 : w₃ ≠ x₂ := ne_of_deg_ne G (by omega)
      have hw3_4 : w₃ ≠ x₄ := ne_of_deg_ne G (by omega)
      have hw3_u3 : w₃ ≠ u₃ := hu3w3.ne.symm
      have hw3_u5 : w₃ ≠ u₅ := ne_of_deg_ne G (by omega)
      have hw3_1 : w₃ ≠ x₁ := fun h => h4c h12 h23 h3u3 (h ▸ hu3w3) hx13 hu3_2.symm
      have hw3_5 : w₃ ≠ x₅ := fun h => h4c h34 h45 (h ▸ hu3w3.symm) h3u3.symm hx35 hu3_4.symm
      have hw5_0 : w₅ ≠ x₀ := ne_of_deg_ne G (by omega)
      have hw5_2 : w₅ ≠ x₂ := ne_of_deg_ne G (by omega)
      have hw5_4 : w₅ ≠ x₄ := ne_of_deg_ne G (by omega)
      have hw5_u3 : w₅ ≠ u₃ := ne_of_deg_ne G (by omega)
      have hw5_u5 : w₅ ≠ u₅ := hu5w5.ne.symm
      have hw5_1 : w₅ ≠ x₁ := fun h => h4c h01 (h ▸ hu5w5.symm) h5u5.symm h50 hu5_0.symm hx15
      have hw5_3 : w₅ ≠ x₃ := fun h => h4c h34 h45 h5u5 (h ▸ hu5w5) hx35 hu5_4.symm
      -- Subcase 1.1a: w₅ ≠ w₃
      by_cases hw35 : w₅ ≠ w₃
      · let G₀ := claim3Graph G x₀ x₂ x₅ x₃
        have hN2_1 : ∀ z, G.Adj x₂ z ↔ z = x₁ ∨ z = x₃ := fun z => by rw [hN2 z, or_comm]
        obtain ⟨hle0, hN0_G0, hN2_G0, hd0_G0, hd2_G0, hnf5_G0, hd5_G0, hnf3_G0, hd3_G0, hother_G0⟩ :=
          claim3Graph_spec hLW hind hx02 hx35.symm hd0 hd2 hN0 hN2_1
        have hG0_34 : G₀.Adj x₃ x₄ := by
          rw [← SimpleGraph.mem_neighborFinset, hnf3_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨hx24.symm, h34⟩
        have hG0_45 : G₀.Adj x₄ x₅ := by
          rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₄ hx04.symm hx24.symm h45.ne h34.ne.symm).1,
            SimpleGraph.mem_neighborFinset]
          exact h45
        have hG0_5u5 : G₀.Adj x₅ u₅ := by
          rw [← SimpleGraph.mem_neighborFinset, hnf5_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨hu5_0, h5u5⟩
        have hG0_3u3 : G₀.Adj x₃ u₃ := by
          rw [← SimpleGraph.mem_neighborFinset, hnf3_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨hu3_2, h3u3⟩
        have hG0_u5w5 : G₀.Adj u₅ w₅ := by
          rw [← SimpleGraph.mem_neighborFinset, (hother_G0 u₅ hu5_0 hu5_2 hu5_5 hu5_3).1,
            SimpleGraph.mem_neighborFinset]
          exact hu5w5
        let Q : Finset (Fin n) := {x₃, x₄, x₅, u₅}
        let E : Finset (Sym2 (Fin n)) := {s(u₃, w₅)}
        have hQ4 : Q.card = 4 := by
          dsimp only [Q]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hu5_5.symm]
          · simp [h45.ne, hu5_4.symm]
          · simp [h34.ne, hx35, hu5_3.symm]
        have hx0Q : x₀ ∉ Q := by simp [Q, hx03, hx04, h50.ne.symm, hu5_0.symm]
        have hx2Q : x₂ ∉ Q := by simp [Q, h23.ne, hx24, hx25, hu5_2.symm]
        have hu3Q : u₃ ∉ Q := by simp [Q, hu3_3, hu3_4, hu3_5, hu35]
        have hw5Q : w₅ ∉ Q := by simp [Q, hw5_3, hw5_4, hw5_5, hw5_u5]
        have hnu3w5 : ¬G₀.Adj u₃ w₅ := by
          rw [← SimpleGraph.mem_neighborFinset, (hother_G0 u₃ hu3_0 hu3_2 hu3_5 hu3_3).1,
            SimpleGraph.mem_neighborFinset, hNu3]
          rintro (h | h); exact hw5_3 h; exact hw35 h
        have hN_Q_G0 : ∀ v, v ∉ Q → ∀ q ∈ Q, G₀.Adj v q →
            (v = u₃ ∧ q = x₃) ∨ (v = w₅ ∧ q = u₅) := by
          intro v hvQ q hq hvq
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with hq | hq | hq | hq <;> rw [hq] at hvq ⊢
          · have hv3 : v ≠ x₂ ∧ G.Adj x₃ v := by
              have := (SimpleGraph.mem_neighborFinset G₀ x₃ v).mpr hvq.symm
              rw [hnf3_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
            rcases (hN3 v).mp hv3.2 with rfl | rfl | rfl
            · exact (hv3.1 rfl).elim
            · exact (hvQ (by simp [Q])).elim
            · exact Or.inl ⟨rfl, rfl⟩
          · have hv4 : G.Adj x₄ v := by
              have := (SimpleGraph.mem_neighborFinset G₀ x₄ v).mpr hvq.symm
              rw [(hother_G0 x₄ hx04.symm hx24.symm h45.ne h34.ne.symm).1, SimpleGraph.mem_neighborFinset] at this; exact this
            rcases (hN4 v).mp hv4 with rfl | rfl <;> exact (hvQ (by simp [Q])).elim
          · have hv5 : v ≠ x₀ ∧ G.Adj x₅ v := by
              have := (SimpleGraph.mem_neighborFinset G₀ x₅ v).mpr hvq.symm
              rw [hnf5_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
            rcases (hN5 v).mp hv5.2 with rfl | rfl | rfl
            · exact (hvQ (by simp [Q])).elim
            · exact (hv5.1 rfl).elim
            · exact (hvQ (by simp [Q])).elim
          · have hvu5 : G.Adj u₅ v := by
              have := (SimpleGraph.mem_neighborFinset G₀ u₅ v).mpr hvq.symm
              rw [(hother_G0 u₅ hu5_0 hu5_2 hu5_5 hu5_3).1, SimpleGraph.mem_neighborFinset] at this; exact this
            rcases (hNu5 v).mp hvu5 with rfl | rfl
            · exact (hvQ (by simp [Q])).elim
            · exact Or.inr ⟨rfl, rfl⟩
        let G' := induceAddEdges G₀ Q E
        have hdeg_eq : ∀ v : {x : Fin n // x ∉ Q}, G'.degree v = G₀.degree v.1 := by
          intro v
          by_cases h1 : v.1 = u₃
          · have : v = ⟨u₃, hu3Q⟩ := Subtype.ext h1; rw [this]
            rw [induceAddEdges_deg_pair_left G₀ Q hu3Q hw5Q hw5_u3.symm hnu3w5]
            have hsd : G₀.neighborFinset u₃ \ Q = (G₀.neighborFinset u₃).erase x₃ := by
              ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
              constructor
              · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
              · rintro ⟨hz3, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
                rcases hN_Q_G0 u₃ hu3Q z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩
                · exact hz3 rfl
                · exact hw5_u3.symm h
            rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ u₃ x₃).mpr hG0_3u3.symm),
              SimpleGraph.card_neighborFinset_eq_degree,
              (hother_G0 u₃ hu3_0 hu3_2 hu3_5 hu3_3).2]; omega
          by_cases h2 : v.1 = w₅
          · have : v = ⟨w₅, hw5Q⟩ := Subtype.ext h2; rw [this]
            rw [induceAddEdges_deg_pair_right G₀ Q hu3Q hw5Q hw5_u3.symm hnu3w5]
            have hsd : G₀.neighborFinset w₅ \ Q = (G₀.neighborFinset w₅).erase u₅ := by
              ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
              constructor
              · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
              · rintro ⟨hzu, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
                rcases hN_Q_G0 w₅ hw5Q z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩
                · exact hw5_u3 h
                · exact hzu rfl
            rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ w₅ u₅).mpr hG0_u5w5.symm),
              SimpleGraph.card_neighborFinset_eq_degree,
              (hother_G0 w₅ hw5_0 hw5_2 hw5_5 hw5_3).2]; omega
          · rw [induceAddEdges_deg_pair_other G₀ Q v h1 h2]
            have hsd : G₀.neighborFinset v.1 \ Q = G₀.neighborFinset v.1 := by
              ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
              intro hz hzQ
              rcases hN_Q_G0 v.1 v.2 z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩
              · exact h1 h
              · exact h2 h
            rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
        have hdeg_G : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x₀ → v.1 ≠ x₂ → G'.degree v = G.degree v.1 := by
          intro v hv0 hv2
          rw [hdeg_eq v]
          exact (hother_G0 v.1 hv0 hv2 (fun h => v.2 (h ▸ by simp [Q])) (fun h => v.2 (h ▸ by simp [Q]))).2
        have hLW' : IsLamWei G' := by
          apply isLamWei_of_two_P2_deg2 ⟨x₀, hx0Q⟩ ⟨x₂, hx2Q⟩ ⟨x₀, hx0Q⟩
          · intro v
            by_cases h0 : v.1 = x₀; · rw [hdeg_eq v, h0, hd0_G0]
            by_cases h2 : v.1 = x₂; · rw [hdeg_eq v, h2, hd2_G0]
            rw [hdeg_G v h0 h2]; exact hLW.1 v.1
          · intro z hz hdz
            rcases hz with hG0 | ⟨_, hE⟩
            · rcases (hN0_G0 z.1).mp hG0 with h | h
              · rw [hdeg_G z (h ▸ h01.ne.symm) (h ▸ h12.ne), h] at hdz; omega
              · exact Subtype.ext h
            · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
              rcases hE with ⟨h, _⟩ | ⟨h, _⟩
              · exact (hu3_0 h.symm).elim
              · exact (hw5_0 h.symm).elim
          · intro z hz hdz
            rcases hz with hG0 | ⟨_, hE⟩
            · rcases (hN2_G0 z.1).mp hG0 with h | h
              · rw [hdeg_G z (h ▸ h01.ne.symm) (h ▸ h12.ne), h] at hdz; omega
              · exact Subtype.ext h
            · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
              rcases hE with ⟨h, _⟩ | ⟨h, _⟩
              · exact (hu3_2 h.symm).elim
              · exact (hw5_2 h.symm).elim
          · intro _ u w hu hw hdu hdw
            have h1 : u = ⟨x₂, hx2Q⟩ := by
              rcases hu with hG0 | ⟨_, hE⟩
              · rcases (hN0_G0 u.1).mp hG0 with h | h
                · rw [hdeg_G u (h ▸ h01.ne.symm) (h ▸ h12.ne), h] at hdu; omega
                · exact Subtype.ext h
              · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
                rcases hE with ⟨h, _⟩ | ⟨h, _⟩; exact (hu3_0 h.symm).elim; exact (hw5_0 h.symm).elim
            have h2 : w = ⟨x₂, hx2Q⟩ := by
              rcases hw with hG0 | ⟨_, hE⟩
              · rcases (hN0_G0 w.1).mp hG0 with h | h
                · rw [hdeg_G w (h ▸ h01.ne.symm) (h ▸ h12.ne), h] at hdw; omega
                · exact Subtype.ext h
              · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
                rcases hE with ⟨h, _⟩ | ⟨h, _⟩; exact (hu3_0 h.symm).elim; exact (hw5_0 h.symm).elim
            exact h1.trans h2.symm
          · intro u v hu0 hu2 _ hv0 hv2 _ huv hdu hdv
            have hu_0 : u.1 ≠ x₀ := fun h => hu0 (Subtype.ext h)
            have hu_2 : u.1 ≠ x₂ := fun h => hu2 (Subtype.ext h)
            have hv_0 : v.1 ≠ x₀ := fun h => hv0 (Subtype.ext h)
            have hv_2 : v.1 ≠ x₂ := fun h => hv2 (Subtype.ext h)
            rw [hdeg_G u hu_0 hu_2] at hdu
            rw [hdeg_G v hv_0 hv_2] at hdv
            rcases huv with hG0 | ⟨_, hE⟩
            · have hnf := (hother_G0 u.1 hu_0 hu_2 (fun h => u.2 (h ▸ by simp [Q])) (fun h => u.2 (h ▸ by simp [Q]))).1
              have hG : G.Adj u.1 v.1 := (SimpleGraph.mem_neighborFinset G u.1 v.1).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ u.1 v.1).mpr hG0)
              exact hind u.1 v.1 hG hdu hdv
            · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
              rcases hE with ⟨_, h⟩ | ⟨h, _⟩
              · rw [h] at hdv; omega
              · rw [h] at hdu; omega
        have hleG0 : 2 * totalDominationNumber G₀ ≤ n :=
          close_by_fourPath ih hG0_34 hG0_45 hG0_5u5 hQ4 E (fun a b _ hE => by
            rw [Finset.mem_singleton, Sym2.eq_iff] at hE
            rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inl ⟨ha ▸ hG0_3u3, hb ▸ hG0_u5w5⟩
            · exact Or.inr ⟨ha ▸ hG0_u5w5, hb ▸ hG0_3u3⟩) hLW'
        exact le_trans (Nat.mul_le_mul_left 2 hle0) hleG0
      · push Not at hw35
        -- Now w₅ = w₃!
        have hu3w5 : G.Adj u₃ w₅ := hw35 ▸ hu3w3
        have hNu3' : ∀ z, G.Adj u₃ z ↔ z = x₃ ∨ z = w₅ := fun z => by rw [hNu3, hw35]
        -- Split on whether w₅ and x₁ share a common neighbor
        by_cases hcomm : ∃ w, G.Adj w₅ w ∧ G.Adj x₁ w
        · -- Subcase 1.1c: ∃ w, G.Adj w₅ w ∧ G.Adj x₁ w
          obtain ⟨w, hw5w, hx1w⟩ := hcomm
          have hw_neu3 : w ≠ u₃ := by
            intro h; subst h; rcases (hNu3' x₁).mp hx1w.symm with h | h; exact hx13 h; exact hw5_1.symm h
          rcases claim3 hL6 ih hLW hind hu3_2 hw5_1 hdu3 hd2 hNu3' hN2 with
            hle | ⟨hdw5_3, hw5_S2⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
          · exact hle
          · have hdw : G.degree w = 2 := hw5_S2 w hw5w hw_neu3
            have hw_neu5 : w ≠ u₅ := fun h => h4c h01 (h ▸ hx1w) h5u5.symm h50 hu5_0.symm hx15
            have hNw5 : ∀ z, G.Adj w₅ z ↔ z = u₃ ∨ z = u₅ ∨ z = w := by
              obtain ⟨t, ht1, ht2, htw5, hiff⟩ := exists_third_neighbor_of_deg3 hdw5_3 hu3w5.symm hu5w5.symm hu35
              have htw : t = w := by
                rcases (hiff w).mp hw5w with h | h | h
                · exact (hw_neu3 h).elim
                · exact (hw_neu5 h).elim
                · exact h.symm
              subst htw; exact hiff
            have hNw : ∀ z, G.Adj w z ↔ z = w₅ ∨ z = x₁ := by
              obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdw hw5w.symm
              have htx1 : t = x₁ := by
                rcases (hiff x₁).mp hx1w.symm with h | h; exact (hw5_1 h.symm).elim; exact h.symm
              subst htx1; exact hiff
            have hw_ne0 : w ≠ x₀ := fun h => by subst h; rcases (hN0 w₅).mp hw5w.symm with h | h; exact hw5_1 h; exact hw5_5 h
            have hw_ne2 : w ≠ x₂ := fun h => by subst h; rcases (hN2 w₅).mp hw5w.symm with h | h; exact hw5_3 h; exact hw5_1 h
            have hw_ne4 : w ≠ x₄ := fun h => by subst h; rcases (hN4 w₅).mp hw5w.symm with h | h; exact hw5_3 h; exact hw5_5 h
            have hw_ne3 : w ≠ x₃ := ne_of_deg_ne G (by omega)
            have hw_ne5 : w ≠ x₅ := ne_of_deg_ne G (by omega)
            -- Triangle P₂ swap: Q = {x₀, x₂, x₃, x₄, x₅, u₃}, a = u₅, b = w₅, c = w, D₀ = {x₃, x₄, x₅}
            let Q : Finset (Fin n) := {x₀, x₂, x₃, x₄, x₅, u₃}
            let D₀ : Finset (Fin n) := {x₃, x₄, x₅}
            have hQ6 : Q.card = 6 := by
              dsimp only [Q]
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_insert_of_notMem, Finset.card_pair hu3_5.symm]
              · simp [h45.ne, hu3_4.symm]
              · simp [h34.ne, hx35, hu3_3.symm]
              · simp [h23.ne, hx24, hx25, hu3_2.symm]
              · simp [hx02, hx03, hx04, h50.ne.symm, hu3_0.symm]
            have hD0_3 : D₀.card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_le_two) 1)
            have hu5Q : u₅ ∉ Q := by simp [Q, hu5_0, hu5_2, hu5_3, hu5_4, hu5_5, hu35.symm]
            have hw5Q : w₅ ∉ Q := by simp [Q, hw5_0, hw5_2, hw5_3, hw5_4, hw5_5, hw5_u3]
            have hwQ : w ∉ Q := by simp [Q, hw_ne0, hw_ne2, hw_ne3, hw_ne4, hw_ne5, hw_neu3]
            have hx1Q : x₁ ∉ Q := by simp [Q, h01.ne.symm, h12.ne, hx13, hx14, hx15, hu3_1.symm]
            have hnu5w : ¬G.Adj u₅ w := by
              rw [hNu5]; rintro (h | h); exact hw_ne5 h; exact hw5w.ne.symm h
            have hN_Q : ∀ v, v ∉ Q → ∀ q ∈ Q, G.Adj v q →
                (v = x₁ ∧ (q = x₀ ∨ q = x₂)) ∨ (v = u₅ ∧ q = x₅) ∨ (v = w₅ ∧ q = u₃) := by
              intro v hvQ q hq hvq
              simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
              · rcases (hN0 v).mp hvq.symm with rfl | rfl
                · exact Or.inl ⟨rfl, Or.inl rfl⟩
                · exact (hvQ (by simp [Q])).elim
              · rcases (hN2 v).mp hvq.symm with rfl | rfl
                · exact (hvQ (by simp [Q])).elim
                · exact Or.inl ⟨rfl, Or.inr rfl⟩
              · rcases (hN3 v).mp hvq.symm with rfl | rfl | rfl <;> exact (hvQ (by simp [Q])).elim
              · rcases (hN4 v).mp hvq.symm with rfl | rfl <;> exact (hvQ (by simp [Q])).elim
              · rcases (hN5 v).mp hvq.symm with rfl | rfl | rfl
                · exact (hvQ (by simp [Q])).elim
                · exact (hvQ (by simp [Q])).elim
                · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · rcases (hNu3' v).mp hvq.symm with rfl | rfl
                · exact (hvQ (by simp [Q])).elim
                · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            let G' := induceAddEdges G Q {s(u₅, w)}
            have hN_u5' : ∀ z : {v : Fin n // v ∉ Q}, G'.Adj ⟨u₅, hu5Q⟩ z ↔ z.1 = w₅ ∨ z.1 = w := by
              intro z
              constructor
              · rintro (hG | ⟨_, hE⟩)
                · rcases (hNu5 z.1).mp hG with h | h
                  · exact (z.2 (h ▸ by simp [Q])).elim
                  · exact Or.inl h
                · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
                  rcases hE with ⟨_, h⟩ | ⟨h, _⟩
                  · exact Or.inr h
                  · exact (hw_neu5 h.symm).elim
              · rintro (h | h)
                · exact Or.inl (h ▸ hu5w5)
                · exact Or.inr ⟨fun heq => hw_neu5 (h ▸ congrArg Subtype.val heq).symm,
                    Finset.mem_singleton.mpr (by rw [h])⟩
            have hdeg_u5' : G'.degree ⟨u₅, hu5Q⟩ = 2 := by
              rw [induceAddEdges_deg_pair_left G Q hu5Q hwQ hw_neu5.symm hnu5w]
              have hsd : G.neighborFinset u₅ \ Q = {w₅} := by
                ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, hNu5, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hzQ⟩; exact (hzQ (by simp [Q])).elim; rfl
                · rintro rfl; exact ⟨Or.inr rfl, hw5Q⟩
              rw [hsd, Finset.card_singleton]
            have hdeg_w' : G'.degree ⟨w, hwQ⟩ = 3 := by
              rw [induceAddEdges_deg_pair_right G Q hu5Q hwQ hw_neu5.symm hnu5w]
              have hsd : G.neighborFinset w \ Q = G.neighborFinset w := by
                ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
                intro hz hzQ
                rcases hN_Q w hwQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                · exact hx1w.ne.symm h
                · exact hw_neu5 h
                · exact hw5w.ne.symm h
              rw [hsd, SimpleGraph.card_neighborFinset_eq_degree, hdw]
            have hdeg_w5' : G'.degree ⟨w₅, hw5Q⟩ = 2 := by
              rw [induceAddEdges_deg_pair_other G Q ⟨w₅, hw5Q⟩ hw5_u5 hw5w.ne]
              have hsd : G.neighborFinset w₅ \ Q = {u₅, w} := by
                ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, hNw5,
                  Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl | rfl, hzQ⟩
                  · exact (hzQ (by simp [Q])).elim
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨Or.inr (Or.inl rfl), hu5Q⟩
                  · exact ⟨Or.inr (Or.inr rfl), hwQ⟩
              rw [hsd, Finset.card_pair hw_neu5.symm]
            have hdeg_x1' : G'.degree ⟨x₁, hx1Q⟩ = G.degree x₁ - 2 := by
              rw [induceAddEdges_deg_pair_other G Q ⟨x₁, hx1Q⟩ hu5_1.symm hx1w.ne]
              have hsd : G.neighborFinset x₁ \ Q = (G.neighborFinset x₁ \ {x₀, x₂}) := by
                ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hz, hzQ⟩; exact ⟨hz, by rintro (rfl | rfl) <;> exact hzQ (by simp [Q])⟩
                · rintro ⟨hz, hnot⟩; refine ⟨hz, fun hzQ => ?_⟩
                  rcases hN_Q x₁ hx1Q z hzQ hz with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
                  · exact hnot h
                  · exact hu5_1.symm h
                  · exact hw5_1.symm h
              have hsub : ({x₀, x₂} : Finset (Fin n)) ⊆ G.neighborFinset x₁ := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl; exact h01.symm; exact h12
              rw [hsd, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
                SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hx02]
            have hdeg_other' : ∀ (v : Fin n) (hvQ : v ∉ Q), v ≠ u₅ → v ≠ w₅ → v ≠ w → v ≠ x₁ →
                G'.degree ⟨v, hvQ⟩ = G.degree v := by
              intro v hvQ hvu5 hvw5 hvw hvx1
              rw [induceAddEdges_deg_pair_other G Q ⟨v, hvQ⟩ hvu5 hvw]
              have hsd : G.neighborFinset v \ Q = G.neighborFinset v := by
                ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
                intro hz hzQ
                rcases hN_Q v hvQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
                · exact hvx1 h
                · exact hvu5 h
                · exact hvw5 h
              rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
            have hLW' : IsLamWei G' := by
              apply isLamWei_of_two_P2_deg2 ⟨u₅, hu5Q⟩ ⟨w₅, hw5Q⟩ ⟨x₁, hx1Q⟩
              · intro v
                by_cases h1 : v.1 = u₅; · have : v = ⟨u₅, hu5Q⟩ := Subtype.ext h1; rw [this, hdeg_u5']
                by_cases h2 : v.1 = w₅; · have : v = ⟨w₅, hw5Q⟩ := Subtype.ext h2; rw [this, hdeg_w5']
                by_cases h3 : v.1 = w; · have : v = ⟨w, hwQ⟩ := Subtype.ext h3; rw [this, hdeg_w']; omega
                by_cases h4 : v.1 = x₁; · have : v = ⟨x₁, hx1Q⟩ := Subtype.ext h4; rw [this, hdeg_x1']; omega
                rw [hdeg_other' v.1 v.2 h1 h2 h3 h4]; exact hLW.1 v.1
              · intro z hz hdz
                rcases (hN_u5' z).mp hz with h | h
                · exact Subtype.ext h
                · have : z = ⟨w, hwQ⟩ := Subtype.ext h; rw [this, hdeg_w'] at hdz; omega
              · intro z hz hdz
                rcases hz with hG | ⟨_, hE⟩
                · rcases (hNw5 z.1).mp hG with h | h | h
                  · exact (z.2 (h ▸ by simp [Q])).elim
                  · exact Subtype.ext h
                  · have : z = ⟨w, hwQ⟩ := Subtype.ext h; rw [this, hdeg_w'] at hdz; omega
                · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
                  rcases hE with ⟨h, _⟩ | ⟨h, _⟩; exact (hw5_u5 h).elim; exact (hw5w.ne h).elim
              · intro hdx1_2 u z hu hz hdu hdz
                have hG'_x1w : G'.Adj ⟨x₁, hx1Q⟩ ⟨w, hwQ⟩ := Or.inl hx1w
                obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdx1_2 hG'_x1w
                have hu_t : u = t := by rcases (hiff u).mp hu with rfl | rfl; rw [hdeg_w'] at hdu; omega; rfl
                have hz_t : z = t := by rcases (hiff z).mp hz with rfl | rfl; rw [hdeg_w'] at hdz; omega; rfl
                exact hu_t.trans hz_t.symm
              · intro u v hu_u5 hu_w5 hu_x1 hv_u5 hv_w5 hv_x1 huv hdu hdv
                have hu1 : u.1 ≠ u₅ := fun h => hu_u5 (Subtype.ext h)
                have hu2 : u.1 ≠ w₅ := fun h => hu_w5 (Subtype.ext h)
                have hu4 : u.1 ≠ x₁ := fun h => hu_x1 (Subtype.ext h)
                have hv1 : v.1 ≠ u₅ := fun h => hv_u5 (Subtype.ext h)
                have hv2 : v.1 ≠ w₅ := fun h => hv_w5 (Subtype.ext h)
                have hv4 : v.1 ≠ x₁ := fun h => hv_x1 (Subtype.ext h)
                have hu3 : u.1 ≠ w := fun h => by have : u = ⟨w, hwQ⟩ := Subtype.ext h; rw [this, hdeg_w'] at hdu; omega
                have hv3 : v.1 ≠ w := fun h => by have : v = ⟨w, hwQ⟩ := Subtype.ext h; rw [this, hdeg_w'] at hdv; omega
                rw [hdeg_other' u.1 u.2 hu1 hu2 hu3 hu4] at hdu
                rw [hdeg_other' v.1 v.2 hv1 hv2 hv3 hv4] at hdv
                rcases huv with hG | ⟨_, hE⟩
                · exact hind u.1 v.1 hG hdu hdv
                · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
                  rcases hE with ⟨h, _⟩ | ⟨h, _⟩; exact hu1 h; exact hu3 h
            exact close_by_triangle_p2_swap ih hu5Q hw5Q hwQ hw_neu5.symm ⟨x₀, by simp [Q]⟩
              (by omega) hD0_3 hu5w5 hw5w
              (fun q hq => by
                simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨x₅, by simp [D₀], h50⟩
                · exact ⟨x₃, by simp [D₀], h23.symm⟩
                · exact ⟨x₄, by simp [D₀], h34.symm⟩
                · exact ⟨x₃, by simp [D₀], h34⟩
                · exact ⟨x₄, by simp [D₀], h45⟩
                · exact ⟨x₃, by simp [D₀], h3u3⟩)
              ⟨x₅, by simp [D₀], h5u5⟩ hN_u5' hLW'
          · omega
          · omega
          · omega
        · -- Subcase 1.1b: w₅ = w₃ ∧ N(w₅) ∩ N(x₁) = ∅
          push Not at hcomm
          let G₀ := claim3Graph G x₂ x₄ x₁ x₅
          obtain ⟨hle0, hN2_G0, hN4_G0, hd2_G0, hd4_G0, hnf1_G0, hd1_G0, hnf5_G0, hd5_G0, hother_G0⟩ :=
            claim3Graph_spec hLW hind hx24 hx15 hd2 hd4 hN2 hN4
          have hG0_10 : G₀.Adj x₁ x₀ := by
            rw [← SimpleGraph.mem_neighborFinset, hnf1_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
            exact ⟨hx02, h01.symm⟩
          have hG0_05 : G₀.Adj x₀ x₅ := by
            rw [← SimpleGraph.mem_neighborFinset, (hother_G0 x₀ hx02 hx04 h01.ne h50.ne.symm).1,
              SimpleGraph.mem_neighborFinset]
            exact h50.symm
          have hG0_5u5 : G₀.Adj x₅ u₅ := by
            rw [← SimpleGraph.mem_neighborFinset, hnf5_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
            exact ⟨hu5_4, h5u5⟩
          have hG0_u5w5 : G₀.Adj u₅ w₅ := by
            rw [← SimpleGraph.mem_neighborFinset, (hother_G0 u₅ hu5_2 hu5_4 hu5_1 hu5_5).1,
              SimpleGraph.mem_neighborFinset]
            exact hu5w5
          let Q : Finset (Fin n) := {x₁, x₀, x₅, u₅}
          let S : Finset (Fin n) := (G₀.neighborFinset x₁).erase x₀
          let E : Finset (Sym2 (Fin n)) := S.image (fun y => s(w₅, y))
          have hQ4 : Q.card = 4 := by
            dsimp only [Q]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hu5_5.symm]
            · simp [h50.ne.symm, hu5_0.symm]
            · simp [h01.ne.symm, hx15, hu5_1.symm]
          have hx2Q : x₂ ∉ Q := by simp [Q, h12.ne.symm, hx02.symm, hx25, hu5_2.symm]
          have hx4Q : x₄ ∉ Q := by simp [Q, hx14.symm, hx04.symm, h45.ne, hu5_4.symm]
          have hw5Q : w₅ ∉ Q := by simp [Q, hw5_1, hw5_0, hw5_5, hw5_u5]
          have hnw5x1 : ¬G.Adj w₅ x₁ := fun h =>
            h5c h01 h.symm hu5w5.symm h5u5.symm h50 (by simp [h01.ne, hw5_0.symm, hu5_0.symm, h50.ne.symm, hw5_1.symm, hu5_1.symm, hx15, hw5_u5, hw5_5, hu5_5])
          have hS_iff : ∀ y, y ∈ S ↔ y ≠ x₀ ∧ y ≠ x₂ ∧ G.Adj x₁ y := by
            intro y; dsimp only [S, G₀]; rw [Finset.mem_erase, hnf1_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
          have hw5S : w₅ ∉ S := by
            rw [hS_iff]; rintro ⟨_, _, h⟩; exact hnw5x1 h.symm
          have hS_prop : ∀ y ∈ S, y ∉ Q ∧ ¬G₀.Adj w₅ y := by
            intro y hy
            rw [hS_iff] at hy
            obtain ⟨hy0, hy2, h1y⟩ := hy
            have hyQ : y ∉ Q := by
              simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨h1y.ne.symm, hy0, fun h => htri h01 (h ▸ h1y) h50,
                fun h => h4c h01 (h ▸ h1y) h5u5.symm h50 hu5_0.symm hx15⟩
            have hnw : ¬G₀.Adj w₅ y := by
              rw [← SimpleGraph.mem_neighborFinset, (hother_G0 w₅ hw5_2 hw5_4 hw5_1 hw5_5).1,
                SimpleGraph.mem_neighborFinset]
              intro h; exact hcomm y h h1y
            exact ⟨hyQ, hnw⟩
          have hN_Q_G0 : ∀ v, v ∉ Q → ∀ q ∈ Q, G₀.Adj v q →
              (v ∈ S ∧ q = x₁) ∨ (v = w₅ ∧ q = u₅) := by
            intro v hvQ q hq hvq
            simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with hq | hq | hq | hq <;> rw [hq] at hvq ⊢
            · left; exact ⟨Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
                (SimpleGraph.mem_neighborFinset G₀ x₁ v).mpr hvq.symm⟩, rfl⟩
            · exfalso
              have hv0 : G.Adj x₀ v := by
                have := (SimpleGraph.mem_neighborFinset G₀ x₀ v).mpr hvq.symm
                rw [(hother_G0 x₀ hx02 hx04 h01.ne h50.ne.symm).1, SimpleGraph.mem_neighborFinset] at this; exact this
              rcases (hN0 v).mp hv0 with rfl | rfl <;> exact hvQ (by simp [Q])
            · exfalso
              have hv5 : v ≠ x₄ ∧ G.Adj x₅ v := by
                have := (SimpleGraph.mem_neighborFinset G₀ x₅ v).mpr hvq.symm
                rw [hnf5_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
              rcases (hN5 v).mp hv5.2 with rfl | rfl | rfl
              · exact hv5.1 rfl
              · exact hvQ (by simp [Q])
              · exact hvQ (by simp [Q])
            · have hvu5 : G.Adj u₅ v := by
                have := (SimpleGraph.mem_neighborFinset G₀ u₅ v).mpr hvq.symm
                rw [(hother_G0 u₅ hu5_2 hu5_4 hu5_1 hu5_5).1, SimpleGraph.mem_neighborFinset] at this; exact this
              rcases (hNu5 v).mp hvu5 with rfl | rfl
              · exact (hvQ (by simp [Q])).elim
              · exact Or.inr ⟨rfl, rfl⟩
          let G' := induceAddEdges G₀ Q E
          have hdeg_w5' : 4 ≤ G'.degree ⟨w₅, hw5Q⟩ := by
            rw [induceAddEdges_deg_star_center G₀ Q S w₅ hw5Q hw5S hS_prop]
            have hsd : G₀.neighborFinset w₅ \ Q = (G₀.neighborFinset w₅).erase u₅ := by
              ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
              constructor
              · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
              · rintro ⟨hzu, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
                rcases hN_Q_G0 w₅ hw5Q z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩
                · exact hw5S h
                · exact hzu rfl
            have hSc : S.card = G.degree x₁ - 2 := by
              rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ x₁ x₀).mpr hG0_10),
                SimpleGraph.card_neighborFinset_eq_degree, hd1_G0]; omega
            rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ w₅ u₅).mpr hG0_u5w5.symm),
              SimpleGraph.card_neighborFinset_eq_degree,
              (hother_G0 w₅ hw5_2 hw5_4 hw5_1 hw5_5).2, hSc]; omega
          have hdeg_S' : ∀ (y : Fin n) (hyQ : y ∉ Q), y ∈ S → G'.degree ⟨y, hyQ⟩ = G₀.degree y := by
            intro y hyQ hyS
            rw [induceAddEdges_deg_star_leaf G₀ Q S w₅ y hw5Q hw5S hyQ hyS (hS_prop y hyS).2]
            have hy1 : G₀.Adj y x₁ := ((SimpleGraph.mem_neighborFinset G₀ x₁ y).mp (Finset.mem_erase.mp hyS).2).symm
            have hyw5 : y ≠ w₅ := fun h => hw5S (h ▸ hyS)
            have hsd : G₀.neighborFinset y \ Q = (G₀.neighborFinset y).erase x₁ := by
              ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
              constructor
              · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
              · rintro ⟨hz1, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
                rcases hN_Q_G0 y hyQ z hzQ hz with ⟨_, rfl⟩ | ⟨h, _⟩
                · exact hz1 rfl
                · exact hyw5 h
            rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ y x₁).mpr hy1),
              SimpleGraph.card_neighborFinset_eq_degree]
            have h1 := Finset.one_le_card.mpr ⟨x₁, (SimpleGraph.mem_neighborFinset G₀ y x₁).mpr hy1⟩
            rw [SimpleGraph.card_neighborFinset_eq_degree] at h1; omega
          have hdeg_other' : ∀ (v : Fin n) (hvQ : v ∉ Q), v ≠ w₅ → v ∉ S →
              G'.degree ⟨v, hvQ⟩ = G₀.degree v := by
            intro v hvQ hvw5 hvS
            rw [induceAddEdges_deg_star_other G₀ Q S w₅ v hvQ hvw5 hvS]
            have hsd : G₀.neighborFinset v \ Q = G₀.neighborFinset v := by
              ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
              intro hz hzQ
              rcases hN_Q_G0 v hvQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩
              · exact hvS h
              · exact hvw5 h
            rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
          have hdeg_G : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x₂ → v.1 ≠ x₄ → v.1 ≠ w₅ →
              G'.degree v = G.degree v.1 := by
            intro v hv2 hv4 hvw5
            have h1 : G'.degree v = G₀.degree v.1 := by
              by_cases hvS : v.1 ∈ S
              · exact hdeg_S' v.1 v.2 hvS
              · exact hdeg_other' v.1 v.2 hvw5 hvS
            rw [h1]
            exact (hother_G0 v.1 hv2 hv4 (fun h => v.2 (h ▸ by simp [Q])) (fun h => v.2 (h ▸ by simp [Q]))).2
          have hLW' : IsLamWei G' := by
            apply isLamWei_of_two_P2_deg2 ⟨x₂, hx2Q⟩ ⟨x₄, hx4Q⟩ ⟨x₂, hx2Q⟩
            · intro v
              by_cases h2 : v.1 = x₂
              · have hvS : v.1 ∉ S := by rw [h2, hS_iff]; rintro ⟨_, h, _⟩; exact h rfl
                rw [hdeg_other' v.1 v.2 (h2 ▸ hw5_2.symm) hvS, h2, hd2_G0]
              by_cases h4 : v.1 = x₄
              · have hvS : v.1 ∉ S := by
                  rw [h4, hS_iff]; rintro ⟨_, _, h⟩; rcases (hN4 x₁).mp h.symm with h | h; exact hx13 h; exact hx15 h
                rw [hdeg_other' v.1 v.2 (h4 ▸ hw5_4.symm) hvS, h4, hd4_G0]
              by_cases hw : v.1 = w₅
              · have : v = ⟨w₅, hw5Q⟩ := Subtype.ext hw; rw [this]; omega
              rw [hdeg_G v h2 h4 hw]; exact hLW.1 v.1
            · intro z hz hdz
              rcases hz with hG0 | ⟨_, hE⟩
              · rcases (hN2_G0 z.1).mp hG0 with h | h
                · rw [hdeg_G z (h ▸ h23.ne.symm) (h ▸ h34.ne) (h ▸ hw5_3.symm), h] at hdz; omega
                · exact Subtype.ext h
              · rw [Finset.mem_image] at hE; obtain ⟨y, hyS, heq⟩ := hE
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨h, _⟩ | ⟨_, h⟩
                · exact (hw5_2 h).elim
                · exact (((hS_iff y).mp hyS).2.1 h).elim
            · intro z hz hdz
              rcases hz with hG0 | ⟨_, hE⟩
              · rcases (hN4_G0 z.1).mp hG0 with h | h
                · rw [hdeg_G z (h ▸ h23.ne.symm) (h ▸ h34.ne) (h ▸ hw5_3.symm), h] at hdz; omega
                · exact Subtype.ext h
              · rw [Finset.mem_image] at hE; obtain ⟨y, hyS, heq⟩ := hE
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨h, _⟩ | ⟨_, h⟩
                · exact (hw5_4 h).elim
                · have hy1 : G.Adj x₁ y := ((hS_iff y).mp hyS).2.2
                  rw [h] at hy1; rcases (hN4 x₁).mp hy1.symm with h | h; exact (hx13 h).elim; exact (hx15 h).elim
            · intro _ u w hu hw hdu hdw
              have h1 : u = ⟨x₄, hx4Q⟩ := by
                rcases hu with hG0 | ⟨_, hE⟩
                · rcases (hN2_G0 u.1).mp hG0 with h | h
                  · rw [hdeg_G u (h ▸ h23.ne.symm) (h ▸ h34.ne) (h ▸ hw5_3.symm), h] at hdu; omega
                  · exact Subtype.ext h
                · rw [Finset.mem_image] at hE; obtain ⟨y, hyS, heq⟩ := hE
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨h, _⟩ | ⟨_, h⟩
                  · exact (hw5_2 h).elim
                  · exact (((hS_iff y).mp hyS).2.1 h).elim
              have h2 : w = ⟨x₄, hx4Q⟩ := by
                rcases hw with hG0 | ⟨_, hE⟩
                · rcases (hN2_G0 w.1).mp hG0 with h | h
                  · rw [hdeg_G w (h ▸ h23.ne.symm) (h ▸ h34.ne) (h ▸ hw5_3.symm), h] at hdw; omega
                  · exact Subtype.ext h
                · rw [Finset.mem_image] at hE; obtain ⟨y, hyS, heq⟩ := hE
                  rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨h, _⟩ | ⟨_, h⟩
                  · exact (hw5_2 h).elim
                  · exact (((hS_iff y).mp hyS).2.1 h).elim
              exact h1.trans h2.symm
            · intro u v hu2 hu4 _ hv2 hv4 _ huv hdu hdv
              have hu_2 : u.1 ≠ x₂ := fun h => hu2 (Subtype.ext h)
              have hu_4 : u.1 ≠ x₄ := fun h => hu4 (Subtype.ext h)
              have hv_2 : v.1 ≠ x₂ := fun h => hv2 (Subtype.ext h)
              have hv_4 : v.1 ≠ x₄ := fun h => hv4 (Subtype.ext h)
              have hu_w : u.1 ≠ w₅ := fun h => by have : u = ⟨w₅, hw5Q⟩ := Subtype.ext h; rw [this] at hdu; omega
              have hv_w : v.1 ≠ w₅ := fun h => by have : v = ⟨w₅, hw5Q⟩ := Subtype.ext h; rw [this] at hdv; omega
              rw [hdeg_G u hu_2 hu_4 hu_w] at hdu
              rw [hdeg_G v hv_2 hv_4 hv_w] at hdv
              rcases huv with hG0 | ⟨_, hE⟩
              · have hnf := (hother_G0 u.1 hu_2 hu_4 (fun h => u.2 (h ▸ by simp [Q])) (fun h => u.2 (h ▸ by simp [Q]))).1
                have hG : G.Adj u.1 v.1 := (SimpleGraph.mem_neighborFinset G u.1 v.1).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ u.1 v.1).mpr hG0)
                exact hind u.1 v.1 hG hdu hdv
              · rw [Finset.mem_image] at hE; obtain ⟨_, _, heq⟩ := hE
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨h, _⟩ | ⟨h, _⟩
                · exact hu_w h.symm
                · exact hv_w h.symm
          have hleG0 : 2 * totalDominationNumber G₀ ≤ n :=
            close_by_fourPath ih hG0_10 hG0_05 hG0_5u5 hQ4 E (fun a b _ hE => by
              rw [Finset.mem_image] at hE; obtain ⟨y, hyS, heq⟩ := hE
              have h1y : G₀.Adj x₁ y := (SimpleGraph.mem_neighborFinset G₀ x₁ y).mp (Finset.mem_erase.mp hyS).2
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact Or.inr ⟨ha ▸ hG0_u5w5, hb ▸ h1y⟩
              · exact Or.inl ⟨hb ▸ h1y, ha ▸ hG0_u5w5⟩) hLW'
          exact le_trans (Nat.mul_le_mul_left 2 hle0) hleG0
    · omega
    · omega
    · omega
  · omega
  · omega

/-- Claim 7, Case 1.2a helper: `x₀, x₂, x₄ ∈ S₂`, `d(x₁) = d(x₃) = d(x₅) = 3`,
outside neighbors `u₁, u₃`, and `N(u₁) ∩ N(u₃) = ∅`. -/
private lemma claim7_case1_all3_disj {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hind : IsIndepS2 G)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 6 ≤ t')
    {x₀ x₁ x₂ x₃ x₄ x₅ u₁ u₃ : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃)
    (h34 : G.Adj x₃ x₄) (h45 : G.Adj x₄ x₅) (h50 : G.Adj x₅ x₀)
    (hnd6 : ([x₀, x₁, x₂, x₃, x₄, x₅] : List (Fin n)).Nodup)
    (hd0 : G.degree x₀ = 2) (hd2 : G.degree x₂ = 2) (hd4 : G.degree x₄ = 2)
    (hd5 : G.degree x₅ = 3)
    (hu1_0 : u₁ ≠ x₀) (hu1_2 : u₁ ≠ x₂) (h1u1 : G.Adj x₁ u₁)
    (hu3_2 : u₃ ≠ x₂) (hu3_4 : u₃ ≠ x₄) (h3u3 : G.Adj x₃ u₃)
    (hN1 : ∀ z, G.Adj x₁ z ↔ z = x₀ ∨ z = x₂ ∨ z = u₁)
    (hN3 : ∀ z, G.Adj x₃ z ↔ z = x₂ ∨ z = x₄ ∨ z = u₃)
    (hdisj : ∀ z, G.Adj u₁ z → ¬G.Adj u₃ z) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b d : Fin n}, G.Adj a b → G.Adj b d → G.Adj d a → False :=
    fun hab hbd hda => no_triangle_of_girth_ge4 (by omega) hshort hab hbd hda
  have h4c : ∀ {a b d e : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b ≠ e → False :=
    fun hab hbd hde hea had hbe => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbd hde hea had hbe
  have h5c : ∀ {a b d e f : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f a →
      ([a, b, d, e, f] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfa hnd => no_fiveCycle_nodup (by omega) hshort hab hbd hde hef hfa hnd
  have hx02 : x₀ ≠ x₂ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.1
  have hx03 : x₀ ≠ x₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.2.1
  have hx04 : x₀ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.2.2.1
  have hx13 : x₁ ≠ x₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.1
  have hx14 : x₁ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.2.1
  have hx15 : x₁ ≠ x₅ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.2.2.1
  have hx24 : x₂ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.1.2.1
  have hx25 : x₂ ≠ x₅ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.1.2.2.1
  have hx35 : x₃ ≠ x₅ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.2.1.2.1
  have hN0 : ∀ z, G.Adj x₀ z ↔ z = x₅ ∨ z = x₁ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h50.symm
    have : t = x₁ := by rcases (hiff x₁).mp h01 with h | h; exact (hx15 h).elim; exact h.symm
    subst this; exact hiff
  have hN2 : ∀ z, G.Adj x₂ z ↔ z = x₁ ∨ z = x₃ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd2 h12.symm
    have : t = x₃ := by rcases (hiff x₃).mp h23 with h | h; exact (hx13 h.symm).elim; exact h.symm
    subst this; exact hiff
  have hN4 : ∀ z, G.Adj x₄ z ↔ z = x₅ ∨ z = x₃ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd4 h45
    have : t = x₃ := by rcases (hiff x₃).mp h34.symm with h | h; exact (hx35 h).elim; exact h.symm
    subst this; exact hiff
  have hu1_1 : u₁ ≠ x₁ := h1u1.ne.symm
  have hu1_3 : u₁ ≠ x₃ := fun h => htri h12 h23 (h ▸ h1u1.symm)
  have hu1_4 : u₁ ≠ x₄ := fun h => by subst h; rcases (hN4 x₁).mp h1u1.symm with h | h; exact hx15 h; exact hx13 h
  have hu1_5 : u₁ ≠ x₅ := fun h => htri h01 (h ▸ h1u1) h50
  have hu3_0 : u₃ ≠ x₀ := fun h => by subst h; rcases (hN0 x₃).mp h3u3.symm with h | h; exact hx35 h; exact hx13.symm h
  have hu3_1 : u₃ ≠ x₁ := fun h => htri h12 h23 (h ▸ h3u3)
  have hu3_3 : u₃ ≠ x₃ := h3u3.ne.symm
  have hu3_5 : u₃ ≠ x₅ := fun h => htri h34 h45 (h ▸ h3u3.symm)
  have hu13 : u₁ ≠ u₃ := fun h => h4c h12 h23 h3u3 (h ▸ h1u1.symm) hx13 hu3_2.symm
  have hnu1u3 : ¬G.Adj u₁ u₃ := fun h =>
    h5c h12 h23 h3u3 h.symm h1u1.symm (by simp [h12.ne, hx13, hu3_1.symm, hu1_1.symm, h23.ne, hu3_2.symm, hu1_2.symm, hu3_3.symm, hu1_3.symm, hu13.symm])
  -- G₀ = claim3Graph G x₀ x₄ x₁ x₃
  let G₀ := claim3Graph G x₀ x₄ x₁ x₃
  obtain ⟨hle0, hN0_G0, hN4_G0, hd0_G0, hd4_G0, hnf1_G0, hd1_G0, hnf3_G0, hd3_G0, hother_G0⟩ :=
    claim3Graph_spec hLW hind hx04 hx13 hd0 hd4 hN0 hN4
  have hG0_u1x1 : G₀.Adj u₁ x₁ := by
    rw [SimpleGraph.adj_comm, ← SimpleGraph.mem_neighborFinset, hnf1_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hu1_0, h1u1⟩
  have hG0_12 : G₀.Adj x₁ x₂ := by
    rw [← SimpleGraph.mem_neighborFinset, hnf1_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hx02.symm, h12⟩
  have hG0_23 : G₀.Adj x₂ x₃ := by
    rw [SimpleGraph.adj_comm, ← SimpleGraph.mem_neighborFinset, hnf3_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hx24, h23.symm⟩
  have hG0_3u3 : G₀.Adj x₃ u₃ := by
    rw [← SimpleGraph.mem_neighborFinset, hnf3_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨hu3_4, h3u3⟩
  let Q : Finset (Fin n) := {u₁, x₁, x₂, x₃}
  let S : Finset (Fin n) := (G₀.neighborFinset u₁).erase x₁
  let E : Finset (Sym2 (Fin n)) := S.image (fun z => s(u₃, z))
  have hQ4 : Q.card = 4 := by
    dsimp only [Q]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h23.ne]
    · simp [h12.ne, hx13]
    · simp [hu1_1, hu1_2, hu1_3]
  have hx0Q : x₀ ∉ Q := by simp [Q, hu1_0.symm, h01.ne, hx02, hx03]
  have hx4Q : x₄ ∉ Q := by simp [Q, hu1_4.symm, hx14.symm, hx24.symm, h34.ne.symm]
  have hu3Q : u₃ ∉ Q := by simp [Q, hu13.symm, hu3_1, hu3_2, hu3_3]
  have hnf_u1_eq : G₀.neighborFinset u₁ = G.neighborFinset u₁ :=
    (hother_G0 u₁ hu1_0 hu1_4 hu1_1 hu1_3).1
  have hnf_u3_eq : G₀.neighborFinset u₃ = G.neighborFinset u₃ :=
    (hother_G0 u₃ hu3_0 hu3_4 hu3_1 hu3_3).1
  have hu3S : u₃ ∉ S := by
    simp only [S, hnf_u1_eq, Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_and]
    intro _; exact hnu1u3
  have hx0S : x₀ ∉ S := by
    simp only [S, hnf_u1_eq, Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_and]
    intro _ h; rcases (hN0 u₁).mp h.symm with h | h; exact hu1_5 h; exact hu1_1 h
  have hx4S : x₄ ∉ S := by
    simp only [S, hnf_u1_eq, Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_and]
    intro _ h; rcases (hN4 u₁).mp h.symm with h | h; exact hu1_5 h; exact hu1_3 h
  have hS_prop : ∀ z ∈ S, z ∉ Q ∧ ¬G₀.Adj u₃ z := by
    intro z hz
    simp only [S, hnf_u1_eq, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hz
    refine ⟨?_, ?_⟩
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hz.2.ne.symm, hz.1, fun h => ?_, fun h => h4c h12 h23 (h ▸ hz.2.symm) h1u1.symm hx13 hu1_2.symm⟩
      subst h; rcases (hN2 u₁).mp hz.2.symm with h | h; exact hu1_1 h; exact hu1_3 h
    · rw [← SimpleGraph.mem_neighborFinset, hnf_u3_eq, SimpleGraph.mem_neighborFinset]
      exact hdisj z hz.2
  have hN_Q_G0 : ∀ v, v ∉ Q → ∀ q ∈ Q, G₀.Adj v q →
      (v ∈ S ∧ q = u₁) ∨ (v = u₃ ∧ q = x₃) := by
    intro v hvQ q hq hvq
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq | hq | hq | hq <;> rw [hq] at hvq ⊢
    · left; exact ⟨Finset.mem_erase.mpr ⟨fun h => hvQ (by rw [h]; simp [Q]),
        (SimpleGraph.mem_neighborFinset G₀ u₁ v).mpr hvq.symm⟩, rfl⟩
    · exfalso
      have hv1 : v ≠ x₀ ∧ G.Adj x₁ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₁ v).mpr hvq.symm
        rw [hnf1_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN1 v).mp hv1.2 with rfl | rfl | rfl
      · exact hv1.1 rfl
      · exact hvQ (by simp [Q])
      · exact hvQ (by simp [Q])
    · exfalso
      have hv2 : G.Adj x₂ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₂ v).mpr hvq.symm
        rw [(hother_G0 x₂ hx02.symm hx24 h12.ne.symm h23.ne).1, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN2 v).mp hv2 with rfl | rfl <;> exact hvQ (by simp [Q])
    · have hv3 : v ≠ x₄ ∧ G.Adj x₃ v := by
        have := (SimpleGraph.mem_neighborFinset G₀ x₃ v).mpr hvq.symm
        rw [hnf3_G0, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at this; exact this
      rcases (hN3 v).mp hv3.2 with rfl | rfl | rfl
      · exact (hvQ (by simp [Q])).elim
      · exact (hv3.1 rfl).elim
      · exact Or.inr ⟨rfl, rfl⟩
  let G' := induceAddEdges G₀ Q E
  have hdeg_u3' : G'.degree ⟨u₃, hu3Q⟩ = (G.degree u₃ - 1) + (G.degree u₁ - 1) := by
    rw [induceAddEdges_deg_star_center G₀ Q S u₃ hu3Q hu3S hS_prop]
    have hsd : G₀.neighborFinset u₃ \ Q = (G₀.neighborFinset u₃).erase x₃ := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hz, hzQ⟩; exact ⟨fun h => hzQ (h ▸ by simp [Q]), hz⟩
      · rintro ⟨hz3, hz⟩; refine ⟨hz, fun hzQ => ?_⟩
        rcases hN_Q_G0 u₃ hu3Q z hzQ hz with ⟨h, _⟩ | ⟨_, rfl⟩
        · exact hu3S h
        · exact hz3 rfl
    have hSc : S.card = G.degree u₁ - 1 := by
      rw [show S = (G.neighborFinset u₁).erase x₁ from by simp only [S, hnf_u1_eq],
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u₁ x₁).mpr h1u1.symm),
        SimpleGraph.card_neighborFinset_eq_degree]
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ u₃ x₃).mpr hG0_3u3.symm),
      SimpleGraph.card_neighborFinset_eq_degree, (hother_G0 u₃ hu3_0 hu3_4 hu3_1 hu3_3).2, hSc]
  have hdeg_S' : ∀ (z : Fin n) (hzQ : z ∉ Q), z ∈ S → G'.degree ⟨z, hzQ⟩ = G₀.degree z := by
    intro z hzQ hzS
    rw [induceAddEdges_deg_star_leaf G₀ Q S u₃ z hu3Q hu3S hzQ hzS (hS_prop z hzS).2]
    have hzu1 : G₀.Adj z u₁ := ((SimpleGraph.mem_neighborFinset G₀ u₁ z).mp (Finset.mem_erase.mp hzS).2).symm
    have hzu3 : z ≠ u₃ := fun h => hu3S (h ▸ hzS)
    have hsd : G₀.neighborFinset z \ Q = (G₀.neighborFinset z).erase u₁ := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hy, hyQ⟩; exact ⟨fun h => hyQ (h ▸ by simp [Q]), hy⟩
      · rintro ⟨hyu, hy⟩; refine ⟨hy, fun hyQ => ?_⟩
        rcases hN_Q_G0 z hzQ y hyQ hy with ⟨_, rfl⟩ | ⟨h, _⟩
        · exact hyu rfl
        · exact hzu3 h
    rw [hsd, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G₀ z u₁).mpr hzu1),
      SimpleGraph.card_neighborFinset_eq_degree]
    have h1 := Finset.one_le_card.mpr ⟨u₁, (SimpleGraph.mem_neighborFinset G₀ z u₁).mpr hzu1⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree] at h1; omega
  have hdeg_other' : ∀ (v : Fin n) (hvQ : v ∉ Q), v ≠ u₃ → v ∉ S →
      G'.degree ⟨v, hvQ⟩ = G₀.degree v := by
    intro v hvQ hvu3 hvS
    rw [induceAddEdges_deg_star_other G₀ Q S u₃ v hvQ hvu3 hvS]
    have hsd : G₀.neighborFinset v \ Q = G₀.neighborFinset v := by
      ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
      intro hz hzQ
      rcases hN_Q_G0 v hvQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩
      · exact hvS h
      · exact hvu3 h
    rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
  have hdeg_G : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x₀ → v.1 ≠ x₄ → v.1 ≠ u₃ →
      G'.degree v = G.degree v.1 := by
    intro v hv0 hv4 hvu3
    have h1 : G'.degree v = G₀.degree v.1 := by
      by_cases hvS : v.1 ∈ S
      · exact hdeg_S' v.1 v.2 hvS
      · exact hdeg_other' v.1 v.2 hvu3 hvS
    rw [h1]
    exact (hother_G0 v.1 hv0 hv4 (fun h => v.2 (h ▸ by simp [Q])) (fun h => v.2 (h ▸ by simp [Q]))).2
  have hLW' : IsLamWei G' := by
    apply isLamWei_of_two_P2_deg2 ⟨x₀, hx0Q⟩ ⟨x₄, hx4Q⟩ ⟨u₃, hu3Q⟩
    · intro v
      by_cases h0 : v.1 = x₀
      · rw [hdeg_other' v.1 v.2 (h0 ▸ hu3_0.symm) (h0 ▸ hx0S), h0, hd0_G0]
      by_cases h4 : v.1 = x₄
      · rw [hdeg_other' v.1 v.2 (h4 ▸ hu3_4.symm) (h4 ▸ hx4S), h4, hd4_G0]
      by_cases hu : v.1 = u₃
      · have : v = ⟨u₃, hu3Q⟩ := Subtype.ext hu; rw [this, hdeg_u3']
        have := hLW.1 u₃; have := hLW.1 u₁; omega
      rw [hdeg_G v h0 h4 hu]; exact hLW.1 v.1
    · intro z hz hdz
      rcases hz with hG0 | ⟨_, hE⟩
      · rcases (hN0_G0 z.1).mp hG0 with h | h
        · rw [hdeg_G z (h ▸ h50.ne) (h ▸ h45.ne.symm) (h ▸ hu3_5.symm), h] at hdz; omega
        · exact Subtype.ext h
      · rw [Finset.mem_image] at hE; obtain ⟨y, hyS, heq⟩ := hE
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩
        · exact (hu3_0 h).elim
        · exact (hx0S (by dsimp only at h; rw [← h]; exact hyS)).elim
    · intro z hz hdz
      rcases hz with hG0 | ⟨_, hE⟩
      · rcases (hN4_G0 z.1).mp hG0 with h | h
        · rw [hdeg_G z (h ▸ h50.ne) (h ▸ h45.ne.symm) (h ▸ hu3_5.symm), h] at hdz; omega
        · exact Subtype.ext h
      · rw [Finset.mem_image] at hE; obtain ⟨y, hyS, heq⟩ := hE
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨_, h⟩
        · exact (hu3_4 h).elim
        · exact (hx4S (by dsimp only at h; rw [← h]; exact hyS)).elim
    · intro hdu3_2 u _ hu _ hdu _
      -- If G'.degree u₃ = 2 then G.degree u₃ = 2 AND G.degree u₁ = 2, so u₃ has NO S₂(G')-neighbor!
      exfalso
      have hd_u3 : G.degree u₃ = 2 := by have := hLW.1 u₃; have := hLW.1 u₁; rw [hdeg_u3'] at hdu3_2; omega
      have hd_u1 : G.degree u₁ = 2 := by have := hLW.1 u₃; have := hLW.1 u₁; rw [hdeg_u3'] at hdu3_2; omega
      rcases hu with hG0 | ⟨_, hE⟩
      · have hG : G.Adj u₃ u.1 := (SimpleGraph.mem_neighborFinset G u₃ u.1).mp (hnf_u3_eq ▸ (SimpleGraph.mem_neighborFinset G₀ u₃ u.1).mpr hG0)
        have hu_ne0 : u.1 ≠ x₀ := fun h => by rw [h] at hG; rcases (hN0 u₃).mp hG.symm with h | h; exact hu3_5 h; exact hu3_1 h
        have hu_ne4 : u.1 ≠ x₄ := fun h => by rw [h] at hG; rcases (hN4 u₃).mp hG.symm with h | h; exact hu3_5 h; exact hu3_3 h
        have hu_neu3 : u.1 ≠ u₃ := hG.ne.symm
        rw [hdeg_G u hu_ne0 hu_ne4 hu_neu3] at hdu
        exact hind u₃ u.1 hG hd_u3 hdu
      · rw [Finset.mem_image] at hE; obtain ⟨y, hyS, heq⟩ := hE
        rw [Sym2.eq_iff] at heq
        have hyu : y = u.1 := by
          rcases heq with ⟨_, h⟩ | ⟨_, h⟩
          · exact h
          · exact (hu3S (by dsimp only at h; rw [← h]; exact hyS)).elim
        have huS : u.1 ∈ S := hyu ▸ hyS
        have hG : G.Adj u₁ u.1 := by
          rw [← hyu]; exact (SimpleGraph.mem_neighborFinset G u₁ y).mp (hnf_u1_eq ▸ (Finset.mem_erase.mp hyS).2)
        have hu_ne0 : u.1 ≠ x₀ := fun h => hx0S (h ▸ huS)
        have hu_ne4 : u.1 ≠ x₄ := fun h => hx4S (h ▸ huS)
        have hu_neu3 : u.1 ≠ u₃ := fun h => hu3S (h ▸ huS)
        rw [hdeg_G u hu_ne0 hu_ne4 hu_neu3] at hdu
        exact hind u₁ u.1 hG hd_u1 hdu
    · intro u v hu0 hu4 hu3 hv0 hv4 hv3 huv hdu hdv
      have hu_0 : u.1 ≠ x₀ := fun h => hu0 (Subtype.ext h)
      have hu_4 : u.1 ≠ x₄ := fun h => hu4 (Subtype.ext h)
      have hu_3 : u.1 ≠ u₃ := fun h => hu3 (Subtype.ext h)
      have hv_0 : v.1 ≠ x₀ := fun h => hv0 (Subtype.ext h)
      have hv_4 : v.1 ≠ x₄ := fun h => hv4 (Subtype.ext h)
      have hv_3 : v.1 ≠ u₃ := fun h => hv3 (Subtype.ext h)
      rw [hdeg_G u hu_0 hu_4 hu_3] at hdu
      rw [hdeg_G v hv_0 hv_4 hv_3] at hdv
      rcases huv with hG0 | ⟨_, hE⟩
      · have hnf := (hother_G0 u.1 hu_0 hu_4 (fun h => u.2 (h ▸ by simp [Q])) (fun h => u.2 (h ▸ by simp [Q]))).1
        have hG : G.Adj u.1 v.1 := (SimpleGraph.mem_neighborFinset G u.1 v.1).mp (hnf ▸ (SimpleGraph.mem_neighborFinset G₀ u.1 v.1).mpr hG0)
        exact hind u.1 v.1 hG hdu hdv
      · rw [Finset.mem_image] at hE; obtain ⟨_, _, heq⟩ := hE
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩
        · exact hu_3 h.symm
        · exact hv_3 h.symm
  have hleG0 : 2 * totalDominationNumber G₀ ≤ n :=
    close_by_fourPath ih hG0_u1x1 hG0_12 hG0_23 hQ4 E (fun a b _ hE => by
      rw [Finset.mem_image] at hE; obtain ⟨z, hzS, heq⟩ := hE
      have hu1z : G₀.Adj u₁ z := (SimpleGraph.mem_neighborFinset G₀ u₁ z).mp (Finset.mem_erase.mp hzS).2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr ⟨ha ▸ hG0_3u3, hb ▸ hu1z⟩
      · exact Or.inl ⟨hb ▸ hu1z, ha ▸ hG0_3u3⟩) hLW'
  exact le_trans (Nat.mul_le_mul_left 2 hle0) hleG0

/-- Claim 7, Case 1.2: `x₀, x₂, x₄ ∈ S₂` and `d(x₁) = d(x₃) = d(x₅) = 3`. -/
private lemma claim7_case1_all3 (hL6 : LWLemma6) {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G) (hconn : G.Connected)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 6 ≤ t')
    {x₀ x₁ x₂ x₃ x₄ x₅ : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃)
    (h34 : G.Adj x₃ x₄) (h45 : G.Adj x₄ x₅) (h50 : G.Adj x₅ x₀)
    (hnd6 : ([x₀, x₁, x₂, x₃, x₄, x₅] : List (Fin n)).Nodup)
    (hd0 : G.degree x₀ = 2) (hd2 : G.degree x₂ = 2) (hd4 : G.degree x₄ = 2)
    (hd1 : G.degree x₁ = 3) (hd3 : G.degree x₃ = 3) (hd5 : G.degree x₅ = 3) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b d : Fin n}, G.Adj a b → G.Adj b d → G.Adj d a → False :=
    fun hab hbd hda => no_triangle_of_girth_ge4 (by omega) hshort hab hbd hda
  have h4c : ∀ {a b d e : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b ≠ e → False :=
    fun hab hbd hde hea had hbe => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbd hde hea had hbe
  have h5c : ∀ {a b d e f : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e f → G.Adj f a →
      ([a, b, d, e, f] : List (Fin n)).Nodup → False :=
    fun hab hbd hde hef hfa hnd => no_fiveCycle_nodup (by omega) hshort hab hbd hde hef hfa hnd
  have hx02 : x₀ ≠ x₂ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.1
  have hx03 : x₀ ≠ x₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.2.1
  have hx04 : x₀ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.1.2.2.2.1
  have hx13 : x₁ ≠ x₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.1
  have hx14 : x₁ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.2.1
  have hx15 : x₁ ≠ x₅ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.1.2.2.2.1
  have hx24 : x₂ ≠ x₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.1.2.1
  have hx25 : x₂ ≠ x₅ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.1.2.2.1
  have hx35 : x₃ ≠ x₅ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd6; exact hnd6.2.2.2.1.2.1
  have hN0 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x₅ := by
    obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
    have : t = x₅ := by rcases (hiff x₅).mp h50.symm with h | h; exact (hx15 h.symm).elim; exact h.symm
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
  obtain ⟨u₃, hu3_2, hu3_4, h3u3, hN3⟩ := exists_third_neighbor_of_deg3 hd3 h23.symm h34 hx24
  obtain ⟨u₅, hu5_4, hu5_0, h5u5, hN5⟩ := exists_third_neighbor_of_deg3 hd5 h45.symm h50 hx04.symm
  -- Subcase 1.2a: if any pair among (u₁, u₃), (u₃, u₅), (u₅, u₁) has disjoint neighborhoods
  by_cases h13 : ∃ w, G.Adj u₁ w ∧ G.Adj u₃ w
  swap
  · push Not at h13
    exact claim7_case1_all3_disj ih hLW hind hshort h01 h12 h23 h34 h45 h50 hnd6
      hd0 hd2 hd4 hd5 hu1_0 hu1_2 h1u1 hu3_2 hu3_4 h3u3 hN1 hN3 h13
  by_cases h35 : ∃ w, G.Adj u₃ w ∧ G.Adj u₅ w
  swap
  · push Not at h35
    have hnd_r1 : ([x₂, x₃, x₄, x₅, x₀, x₁] : List (Fin n)).Nodup := by
      simp [h23.ne, hx24, hx25, hx02.symm, h12.ne.symm, h34.ne, hx35, hx03.symm, hx13.symm,
        h45.ne, hx04.symm, hx14.symm, h50.ne, hx15.symm, h01.ne]
    exact claim7_case1_all3_disj ih hLW hind hshort h23 h34 h45 h50 h01 h12 hnd_r1
      hd2 hd4 hd0 hd1 hu3_2 hu3_4 h3u3 hu5_4 hu5_0 h5u5 hN3 hN5 h35
  by_cases h51 : ∃ w, G.Adj u₅ w ∧ G.Adj u₁ w
  swap
  · push Not at h51
    have hnd_r2 : ([x₄, x₅, x₀, x₁, x₂, x₃] : List (Fin n)).Nodup := by
      simp [h45.ne, hx04.symm, hx14.symm, hx24.symm, h34.ne.symm, h50.ne, hx15.symm, hx25.symm,
        hx35.symm, h01.ne, hx02, hx03, h12.ne, hx13, h23.ne]
    exact claim7_case1_all3_disj ih hLW hind hshort h45 h50 h01 h12 h23 h34 hnd_r2
      hd4 hd0 hd2 hd3 hu5_4 hu5_0 h5u5 hu1_0 hu1_2 h1u1 hN5 hN1 h51
  obtain ⟨w₃, hu1w3, hu3w3⟩ := h13
  obtain ⟨w₁, hu3w1, hu5w1⟩ := h35
  obtain ⟨w₅, hu5w5, hu1w5⟩ := h51
  -- Distinctness of u₁, u₃, u₅
  have hu1_1 : u₁ ≠ x₁ := h1u1.ne.symm
  have hu1_3 : u₁ ≠ x₃ := fun h => htri h12 h23 (h ▸ h1u1.symm)
  have hu1_4 : u₁ ≠ x₄ := fun h => by subst h; rcases (hN4 x₁).mp h1u1.symm with h | h; exact hx13 h; exact hx15 h
  have hu1_5 : u₁ ≠ x₅ := fun h => htri h01 (h ▸ h1u1) h50
  have hu3_0 : u₃ ≠ x₀ := fun h => by subst h; rcases (hN0 x₃).mp h3u3.symm with h | h; exact hx13.symm h; exact hx35 h
  have hu3_1 : u₃ ≠ x₁ := fun h => htri h12 h23 (h ▸ h3u3)
  have hu3_3 : u₃ ≠ x₃ := h3u3.ne.symm
  have hu3_5 : u₃ ≠ x₅ := fun h => htri h34 h45 (h ▸ h3u3.symm)
  have hu5_1 : u₅ ≠ x₁ := fun h => htri h01 (h ▸ h5u5.symm) h50
  have hu5_2 : u₅ ≠ x₂ := fun h => by subst h; rcases (hN2 x₅).mp h5u5.symm with h | h; exact hx35.symm h; exact hx15.symm h
  have hu5_3 : u₅ ≠ x₃ := fun h => htri h34 h45 (h ▸ h5u5)
  have hu5_5 : u₅ ≠ x₅ := h5u5.ne.symm
  have hu13 : u₁ ≠ u₃ := fun h => h4c h12 h23 h3u3 (h ▸ h1u1.symm) hx13 hu3_2.symm
  have hu35 : u₃ ≠ u₅ := fun h => h4c h34 h45 h5u5 (h ▸ h3u3.symm) hx35 hu5_4.symm
  have hu15 : u₁ ≠ u₅ := fun h => h4c h01 h1u1 (h ▸ h5u5.symm) h50 hu1_0.symm hx15
  have hnu1u3 : ¬G.Adj u₁ u₃ := fun h =>
    h5c h12 h23 h3u3 h.symm h1u1.symm (by simp [h12.ne, hx13, hu3_1.symm, hu1_1.symm, h23.ne, hu3_2.symm, hu1_2.symm, hu3_3.symm, hu1_3.symm, hu13.symm])
  have hnu3u5 : ¬G.Adj u₃ u₅ := fun h =>
    h5c h34 h45 h5u5 h.symm h3u3.symm (by simp [h34.ne, hx35, hu5_3.symm, hu3_3.symm, h45.ne, hu5_4.symm, hu3_4.symm, hu5_5.symm, hu3_5.symm, hu35.symm])
  have hnu1u5 : ¬G.Adj u₁ u₅ := fun h =>
    h5c h01 h1u1 h h5u5.symm h50 (by simp [h01.ne, hu1_0.symm, hu5_0.symm, h50.ne.symm, hu1_1.symm, hu5_1.symm, hx15, hu15, hu1_5, hu5_5])
  have hw_out : ∀ w, (G.Adj u₁ w ∧ G.Adj u₃ w) ∨ (G.Adj u₃ w ∧ G.Adj u₅ w) ∨ (G.Adj u₅ w ∧ G.Adj u₁ w) →
      w ≠ x₀ ∧ w ≠ x₁ ∧ w ≠ x₂ ∧ w ≠ x₃ ∧ w ≠ x₄ ∧ w ≠ x₅ ∧ w ≠ u₁ ∧ w ≠ u₃ ∧ w ≠ u₅ := by
    intro w hw
    have h0 : w ≠ x₀ := by
      intro h; subst h
      rcases hw with ⟨h1, _⟩ | ⟨h3, _⟩ | ⟨_, h1⟩
      · rcases (hN0 u₁).mp h1.symm with h | h; exact hu1_1 h; exact hu1_5 h
      · rcases (hN0 u₃).mp h3.symm with h | h; exact hu3_1 h; exact hu3_5 h
      · rcases (hN0 u₁).mp h1.symm with h | h; exact hu1_1 h; exact hu1_5 h
    have h2 : w ≠ x₂ := by
      intro h; subst h
      rcases hw with ⟨h1, _⟩ | ⟨h3, _⟩ | ⟨_, h1⟩
      · rcases (hN2 u₁).mp h1.symm with h | h; exact hu1_3 h; exact hu1_1 h
      · rcases (hN2 u₃).mp h3.symm with h | h; exact hu3_3 h; exact hu3_1 h
      · rcases (hN2 u₁).mp h1.symm with h | h; exact hu1_3 h; exact hu1_1 h
    have h4 : w ≠ x₄ := by
      intro h; subst h
      rcases hw with ⟨h1, _⟩ | ⟨h3, _⟩ | ⟨_, h1⟩
      · rcases (hN4 u₁).mp h1.symm with h | h; exact hu1_3 h; exact hu1_5 h
      · rcases (hN4 u₃).mp h3.symm with h | h; exact hu3_3 h; exact hu3_5 h
      · rcases (hN4 u₁).mp h1.symm with h | h; exact hu1_3 h; exact hu1_5 h
    have h1 : w ≠ x₁ := by
      intro h; subst h
      rcases hw with ⟨_, h3⟩ | ⟨h3, _⟩ | ⟨h5, _⟩
      · exact h4c h12 h23 h3u3 h3 hx13 hu3_2.symm
      · exact h4c h12 h23 h3u3 h3 hx13 hu3_2.symm
      · exact h4c h01 h5.symm h5u5.symm h50 hu5_0.symm hx15
    have h3 : w ≠ x₃ := by
      intro h; subst h
      rcases hw with ⟨h1, _⟩ | ⟨_, h5⟩ | ⟨h5, _⟩
      · exact h4c h12 h23 h1.symm h1u1.symm hx13 hu1_2.symm
      · exact h4c h34 h45 h5u5 h5 hx35 hu5_4.symm
      · exact h4c h34 h45 h5u5 h5 hx35 hu5_4.symm
    have h5 : w ≠ x₅ := by
      intro h; subst h
      rcases hw with ⟨h1, _⟩ | ⟨h3, _⟩ | ⟨_, h1⟩
      · exact h4c h01 h1u1 h1 h50 hu1_0.symm hx15
      · exact h4c h34 h45 h3.symm h3u3.symm hx35 hu3_4.symm
      · exact h4c h01 h1u1 h1 h50 hu1_0.symm hx15
    have hu1 : w ≠ u₁ := by
      intro h; subst h
      rcases hw with ⟨h1, _⟩ | ⟨h3, _⟩ | ⟨_, h1⟩
      · exact h1.ne rfl
      · exact hnu1u3 h3.symm
      · exact h1.ne rfl
    have hu3 : w ≠ u₃ := by
      intro h; subst h
      rcases hw with ⟨_, h3⟩ | ⟨h3, _⟩ | ⟨h5, _⟩
      · exact h3.ne rfl
      · exact h3.ne rfl
      · exact hnu3u5 h5.symm
    have hu5 : w ≠ u₅ := by
      intro h; subst h
      rcases hw with ⟨h1, _⟩ | ⟨_, h5⟩ | ⟨h5, _⟩
      · exact hnu1u5 h1
      · exact h5.ne rfl
      · exact h5.ne rfl
    exact ⟨h0, h1, h2, h3, h4, h5, hu1, hu3, hu5⟩
  -- Subcase 1.2b(i): ∃ w adjacent to all three of u₁, u₃, u₅
  by_cases hstar : ∃ w, G.Adj w u₁ ∧ G.Adj w u₃ ∧ G.Adj w u₅
  · obtain ⟨w, hwu1, hwu3, hwu5⟩ := hstar
    obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5, hwu1_ne, hwu3_ne, hwu5_ne⟩ :=
      hw_out w (Or.inl ⟨hwu1.symm, hwu3.symm⟩)
    have hdw3 : 3 ≤ G.degree w := by
      have hsub : ({u₁, u₃, u₅} : Finset (Fin n)) ⊆ G.neighborFinset w := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl | rfl; exact hwu1; exact hwu3; exact hwu5
      have hc3 : ({u₁, u₃, u₅} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hu13, hu15]), Finset.card_pair hu35]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact hc3 ▸ Finset.card_le_card hsub
    have hnw0 : ¬G.Adj w x₀ := fun h => by rcases (hN0 w).mp h.symm with h | h; exact hw1 h; exact hw5 h
    have hnw2 : ¬G.Adj w x₂ := fun h => by rcases (hN2 w).mp h.symm with h | h; exact hw3 h; exact hw1 h
    have hnw4 : ¬G.Adj w x₄ := fun h => by rcases (hN4 w).mp h.symm with h | h; exact hw3 h; exact hw5 h
    -- Propagate d = 2 from any u_a to any other u_b via claim3
    have hprop2 : ∀ {xa xb xc xd ua ub : Fin n},
        G.Adj xb xa → G.Adj xb xc → G.Adj xa ua → G.Adj xc ub →
        G.Adj w ua → G.Adj w ub → G.degree xb = 2 →
        (∀ z, G.Adj xb z ↔ z = xa ∨ z = xc) →
        (∀ z, G.Adj xc z ↔ z = xb ∨ z = xd ∨ z = ub) →
        ¬G.Adj w xb → ¬G.Adj w xd →
        xb ≠ ua → xc ≠ w → xa ≠ w → xb ≠ ub → ua ≠ ub →
        G.degree ua = 2 →
        2 * totalDominationNumber G ≤ n ∨ G.degree ub = 2 := by
      intro xa xb xc xd ua ub hba hbc haa hcb hwa hwb hdb hNb hNc hnw_xb hnw_xd hbu hcw haw hbub huab hdua
      have hNua : ∀ z, G.Adj ua z ↔ z = xa ∨ z = w := by
        obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdua haa.symm
        have : t = w := by rcases (hiff w).mp hwa.symm with h | h; exact (haw h.symm).elim; exact h.symm
        subst this; exact hiff
      rcases claim3 hL6 ih hLW hind hbu hcw hdb hdua hNb hNua with
        hle | ⟨_, hall_c⟩ | ⟨_, hall_w⟩ | ⟨_, _, z, hcz, hwz, hdz⟩ | ⟨_, _, hcwadj, _⟩
      · exact Or.inl hle
      · exact Or.inr (hall_c ub hcb hbub.symm)
      · exact Or.inr (hall_w ub hwb huab.symm)
      · rcases (hNc z).mp hcz with rfl | rfl | rfl
        · exact (hnw_xb hwz).elim
        · exact (hnw_xd hwz).elim
        · exact Or.inr hdz
      · exact (htri hcb hwb.symm hcwadj.symm).elim
    -- At least one of u₁, u₃, u₅ has degree 2
    have hsome2 : G.degree u₁ = 2 ∨ G.degree u₃ = 2 ∨ G.degree u₅ = 2 := by
      by_contra hall
      push Not at hall
      have hd_u1 : 3 ≤ G.degree u₁ := by have := hLW.1 u₁; omega
      have hd_u3 : 3 ≤ G.degree u₃ := by have := hLW.1 u₃; omega
      rcases claim1_no_common_S2 hLW hmin hind hwu1 hdw3 hd_u1 (fun z hwz hu1z _ => htri hwu1 hu1z hwz.symm) with
        ⟨_, hall_w⟩ | ⟨_, hall_u1⟩
      · have := hall_w u₃ hwu3 hu13.symm; omega
      · have := hall_u1 x₁ h1u1.symm hw1.symm; omega
    -- Deduce all three have degree 2 (or close immediately)
    have hall2 : 2 * totalDominationNumber G ≤ n ∨
        (G.degree u₁ = 2 ∧ G.degree u₃ = 2 ∧ G.degree u₅ = 2) := by
      have hN0_15 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x₅ := hN0
      have hN0_51 : ∀ z, G.Adj x₀ z ↔ z = x₅ ∨ z = x₁ := fun z => by rw [hN0, or_comm]
      have hN2_13 : ∀ z, G.Adj x₂ z ↔ z = x₁ ∨ z = x₃ := fun z => by rw [hN2, or_comm]
      have hN2_31 : ∀ z, G.Adj x₂ z ↔ z = x₃ ∨ z = x₁ := hN2
      have hN4_35 : ∀ z, G.Adj x₄ z ↔ z = x₃ ∨ z = x₅ := hN4
      have hN4_53 : ∀ z, G.Adj x₄ z ↔ z = x₅ ∨ z = x₃ := fun z => by rw [hN4, or_comm]
      have hN1_20 : ∀ z, G.Adj x₁ z ↔ z = x₂ ∨ z = x₀ ∨ z = u₁ := fun z => by
        rw [hN1]; exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
          fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)⟩
      have hN3_42 : ∀ z, G.Adj x₃ z ↔ z = x₄ ∨ z = x₂ ∨ z = u₃ := fun z => by
        rw [hN3]; exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
          fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)⟩
      have hN5_04 : ∀ z, G.Adj x₅ z ↔ z = x₀ ∨ z = x₄ ∨ z = u₅ := fun z => by
        rw [hN5]; exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h),
          fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)⟩
      rcases hsome2 with h1 | h3 | h5
      · rcases hprop2 h12.symm h23 h1u1 h3u3 hwu1 hwu3 hd2 hN2_13 hN3 hnw2 hnw4 hu1_2.symm hw3.symm hw1.symm hu3_2.symm hu13 h1 with hle | h3
        · exact Or.inl hle
        rcases hprop2 h01 h50.symm h1u1 h5u5 hwu1 hwu5 hd0 hN0_15 hN5_04 hnw0 hnw4 hu1_0.symm hw5.symm hw1.symm hu5_0.symm hu15 h1 with hle | h5
        · exact Or.inl hle
        exact Or.inr ⟨h1, h3, h5⟩
      · rcases hprop2 h23 h12.symm h3u3 h1u1 hwu3 hwu1 hd2 hN2_31 hN1_20 hnw2 hnw0 hu3_2.symm hw1.symm hw3.symm hu1_2.symm hu13.symm h3 with hle | h1
        · exact Or.inl hle
        rcases hprop2 h34.symm h45 h3u3 h5u5 hwu3 hwu5 hd4 hN4_35 hN5 hnw4 hnw0 hu3_4.symm hw5.symm hw3.symm hu5_4.symm hu35 h3 with hle | h5
        · exact Or.inl hle
        exact Or.inr ⟨h1, h3, h5⟩
      · rcases hprop2 h50.symm h01 h5u5 h1u1 hwu5 hwu1 hd0 hN0_51 hN1 hnw0 hnw2 hu5_0.symm hw1.symm hw5.symm hu1_0.symm hu15.symm h5 with hle | h1
        · exact Or.inl hle
        rcases hprop2 h45 h34.symm h5u5 h3u3 hwu5 hwu3 hd4 hN4_53 hN3_42 hnw4 hnw2 hu5_4.symm hw3.symm hw5.symm hu3_4.symm hu35.symm h5 with hle | h3
        · exact Or.inl hle
        exact Or.inr ⟨h1, h3, h5⟩
    rcases hall2 with hle | ⟨hdu1, hdu3, hdu5⟩
    · exact hle
    have hNu1 : ∀ z, G.Adj u₁ z ↔ z = x₁ ∨ z = w := by
      obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdu1 h1u1.symm
      have : t = w := by rcases (hiff w).mp hwu1.symm with h | h; exact (hw1 h).elim; exact h.symm
      subst this; exact hiff
    have hNu3 : ∀ z, G.Adj u₃ z ↔ z = x₃ ∨ z = w := by
      obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdu3 h3u3.symm
      have : t = w := by rcases (hiff w).mp hwu3.symm with h | h; exact (hw3 h).elim; exact h.symm
      subst this; exact hiff
    have hNu5 : ∀ z, G.Adj u₅ z ↔ z = x₅ ∨ z = w := by
      obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdu5 h5u5.symm
      have : t = w := by rcases (hiff w).mp hwu5.symm with h | h; exact (hw5 h).elim; exact h.symm
      subst this; exact hiff
    by_cases hdw_eq3 : G.degree w = 3
    · -- Closed 10-vertex component S = {x₀..x₅, u₁, u₃, u₅, w}, D = {x₁, u₁, x₃, x₄, x₅}
      have hNw : ∀ z, G.Adj w z ↔ z = u₁ ∨ z = u₃ ∨ z = u₅ := by
        obtain ⟨t, ht1, ht2, _, hiff⟩ := exists_third_neighbor_of_deg3 hdw_eq3 hwu1 hwu3 hu13
        have : t = u₅ := by
          rcases (hiff u₅).mp hwu5 with h | h | h
          · exact (hu15 h.symm).elim
          · exact (hu35 h.symm).elim
          · exact h.symm
        subst this; exact hiff
      let S : Finset (Fin n) := {x₀, x₁, x₂, x₃, x₄, x₅, u₁, u₃, u₅, w}
      let D : Finset (Fin n) := {x₁, u₁, x₃, x₄, x₅}
      have hS10 : S.card = 10 := by
        dsimp only [S]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hwu5_ne.symm]
        · simp [hu35, hwu3_ne.symm]
        · simp [hu13, hu15, hwu1_ne.symm]
        · simp [hu1_5.symm, hu3_5.symm, hu5_5.symm, hw5.symm]
        · simp [h45.ne, hu1_4.symm, hu3_4.symm, hu5_4.symm, hw4.symm]
        · simp [h34.ne, hx35, hu1_3.symm, hu3_3.symm, hu5_3.symm, hw3.symm]
        · simp [h23.ne, hx24, hx25, hu1_2.symm, hu3_2.symm, hu5_2.symm, hw2.symm]
        · simp [h12.ne, hx13, hx14, hx15, hu1_1.symm, hu3_1.symm, hu5_1.symm, hw1.symm]
        · simp [h01.ne, hx02, hx03, hx04, h50.ne.symm, hu1_0.symm, hu3_0.symm, hu5_0.symm, hw0.symm]
      have hD5 : D.card ≤ 5 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)) 1)
      refine close_of_closed_tds hconn (S := S) (D := D) ⟨x₀, by simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or]⟩ ?_ ?_ (by omega)
      · intro u hu v huv
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases (hN0 v).mp huv with rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · rcases (hN1 v).mp huv with rfl | rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · rcases (hN2 v).mp huv with rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · rcases (hN3 v).mp huv with rfl | rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · rcases (hN4 v).mp huv with rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · rcases (hN5 v).mp huv with rfl | rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · rcases (hNu1 v).mp huv with rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · rcases (hNu3 v).mp huv with rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · rcases (hNu5 v).mp huv with rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · rcases (hNw v).mp huv with rfl | rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · intro v hv
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨x₁, by simp [D], h01.symm⟩
        · exact ⟨u₁, by simp [D], h1u1.symm⟩
        · exact ⟨x₁, by simp [D], h12⟩
        · exact ⟨x₄, by simp [D], h34.symm⟩
        · exact ⟨x₃, by simp [D], h34⟩
        · exact ⟨x₄, by simp [D], h45⟩
        · exact ⟨x₁, by simp [D], h1u1⟩
        · exact ⟨x₃, by simp [D], h3u3⟩
        · exact ⟨x₅, by simp [D], h5u5⟩
        · exact ⟨u₁, by simp [D], hwu1.symm⟩
    · -- 4 ≤ d(w): Triangle P₂ swap with Q = {x₂, x₃, x₄, x₅, u₃, u₅}, a = x₀, b = x₁, c = u₁
      have hdw4 : 4 ≤ G.degree w := by omega
      let Q : Finset (Fin n) := {x₂, x₃, x₄, x₅, u₃, u₅}
      let D₀ : Finset (Fin n) := {x₃, x₄, x₅}
      have hQ6 : Q.card = 6 := by
        dsimp only [Q]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_pair hu35]
        · simp [hu3_5.symm, hu5_5.symm]
        · simp [h45.ne, hu3_4.symm, hu5_4.symm]
        · simp [h34.ne, hx35, hu3_3.symm, hu5_3.symm]
        · simp [h23.ne, hx24, hx25, hu3_2.symm, hu5_2.symm]
      have hD0_3 : D₀.card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      have hx0Q : x₀ ∉ Q := by simp [Q, hx02, hx03, hx04, h50.ne.symm, hu3_0.symm, hu5_0.symm]
      have hx1Q : x₁ ∉ Q := by simp [Q, h12.ne, hx13, hx14, hx15, hu3_1.symm, hu5_1.symm]
      have hu1Q : u₁ ∉ Q := by simp [Q, hu1_2, hu1_3, hu1_4, hu1_5, hu13, hu15]
      have hwQ : w ∉ Q := by simp [Q, hw2, hw3, hw4, hw5, hwu3_ne, hwu5_ne]
      have hnx0u1 : ¬G.Adj x₀ u₁ := fun h => htri h01 h1u1 h.symm
      have hN_Q : ∀ v, v ∉ Q → ∀ q ∈ Q, G.Adj v q →
          (v = x₀ ∧ q = x₅) ∨ (v = x₁ ∧ q = x₂) ∨ (v = w ∧ (q = u₃ ∨ q = u₅)) := by
        intro v hvQ q hq hvq
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · rcases (hN2 v).mp hvq.symm with rfl | rfl
          · exact (hvQ (by simp [Q])).elim
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · rcases (hN3 v).mp hvq.symm with rfl | rfl | rfl <;> exact (hvQ (by simp [Q])).elim
        · rcases (hN4 v).mp hvq.symm with rfl | rfl <;> exact (hvQ (by simp [Q])).elim
        · rcases (hN5 v).mp hvq.symm with rfl | rfl | rfl
          · exact (hvQ (by simp [Q])).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact (hvQ (by simp [Q])).elim
        · rcases (hNu3 v).mp hvq.symm with rfl | rfl
          · exact (hvQ (by simp [Q])).elim
          · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
        · rcases (hNu5 v).mp hvq.symm with rfl | rfl
          · exact (hvQ (by simp [Q])).elim
          · exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
      let G' := induceAddEdges G Q {s(x₀, u₁)}
      have hN_x0' : ∀ z : {v : Fin n // v ∉ Q}, G'.Adj ⟨x₀, hx0Q⟩ z ↔ z.1 = x₁ ∨ z.1 = u₁ := by
        intro z
        constructor
        · rintro (hG | ⟨_, hE⟩)
          · rcases (hN0 z.1).mp hG with h | h
            · exact Or.inl h
            · exact (z.2 (h ▸ by simp [Q])).elim
          · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
            rcases hE with ⟨_, h⟩ | ⟨h, _⟩
            · exact Or.inr h
            · exact (hu1_0 h.symm).elim
        · rintro (h | h)
          · exact Or.inl (h ▸ h01)
          · exact Or.inr ⟨fun heq => hu1_0 (h ▸ congrArg Subtype.val heq).symm,
              Finset.mem_singleton.mpr (by rw [h])⟩
      have hdeg_x0' : G'.degree ⟨x₀, hx0Q⟩ = 2 := by
        rw [induceAddEdges_deg_pair_left G Q hx0Q hu1Q hu1_0.symm hnx0u1]
        have hsd : G.neighborFinset x₀ \ Q = {x₁} := by
          ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, hN0, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hzQ⟩; rfl; exact (hzQ (by simp [Q])).elim
          · rintro rfl; exact ⟨Or.inl rfl, hx1Q⟩
        rw [hsd, Finset.card_singleton]
      have hdeg_u1' : G'.degree ⟨u₁, hu1Q⟩ = 3 := by
        rw [induceAddEdges_deg_pair_right G Q hx0Q hu1Q hu1_0.symm hnx0u1]
        have hsd : G.neighborFinset u₁ \ Q = G.neighborFinset u₁ := by
          ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
          intro hz hzQ
          rcases hN_Q u₁ hu1Q z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact hu1_0 h
          · exact hu1_1 h
          · exact hwu1_ne.symm h
        rw [hsd, SimpleGraph.card_neighborFinset_eq_degree, hdu1]
      have hdeg_x1' : G'.degree ⟨x₁, hx1Q⟩ = 2 := by
        rw [induceAddEdges_deg_pair_other G Q ⟨x₁, hx1Q⟩ h01.ne.symm hu1_1.symm]
        have hsd : G.neighborFinset x₁ \ Q = {x₀, u₁} := by
          ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, hN1,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hzQ⟩
            · exact Or.inl rfl
            · exact (hzQ (by simp [Q])).elim
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hx0Q⟩
            · exact ⟨Or.inr (Or.inr rfl), hu1Q⟩
        rw [hsd, Finset.card_pair hu1_0.symm]
      have hdeg_w' : G'.degree ⟨w, hwQ⟩ = G.degree w - 2 := by
        rw [induceAddEdges_deg_pair_other G Q ⟨w, hwQ⟩ hw0 hwu1_ne]
        have hsd : G.neighborFinset w \ Q = G.neighborFinset w \ {u₃, u₅} := by
          ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, hzQ⟩; exact ⟨hz, by rintro (rfl | rfl) <;> exact hzQ (by simp [Q])⟩
          · rintro ⟨hz, hnot⟩; refine ⟨hz, fun hzQ => ?_⟩
            rcases hN_Q w hwQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
            · exact hw0 h
            · exact hw1 h
            · exact hnot h
        have hsub : ({u₃, u₅} : Finset (Fin n)) ⊆ G.neighborFinset w := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl; exact hwu3; exact hwu5
        rw [hsd, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
          SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hu35]
      have hdeg_other' : ∀ (v : Fin n) (hvQ : v ∉ Q), v ≠ x₀ → v ≠ x₁ → v ≠ u₁ → v ≠ w →
          G'.degree ⟨v, hvQ⟩ = G.degree v := by
        intro v hvQ hv0 hv1 hvu1 hvw
        rw [induceAddEdges_deg_pair_other G Q ⟨v, hvQ⟩ hv0 hvu1]
        have hsd : G.neighborFinset v \ Q = G.neighborFinset v := by
          ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
          intro hz hzQ
          rcases hN_Q v hvQ z hzQ hz with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact hv0 h
          · exact hv1 h
          · exact hvw h
        rw [hsd, SimpleGraph.card_neighborFinset_eq_degree]
      have hLW' : IsLamWei G' := by
        apply isLamWei_of_two_P2_deg2 ⟨x₀, hx0Q⟩ ⟨x₁, hx1Q⟩ ⟨w, hwQ⟩
        · intro v
          by_cases h0 : v.1 = x₀; · have : v = ⟨x₀, hx0Q⟩ := Subtype.ext h0; rw [this, hdeg_x0']
          by_cases h1 : v.1 = x₁; · have : v = ⟨x₁, hx1Q⟩ := Subtype.ext h1; rw [this, hdeg_x1']
          by_cases hu : v.1 = u₁; · have : v = ⟨u₁, hu1Q⟩ := Subtype.ext hu; rw [this, hdeg_u1']; omega
          by_cases hvw : v.1 = w; · have : v = ⟨w, hwQ⟩ := Subtype.ext hvw; rw [this, hdeg_w']; omega
          rw [hdeg_other' v.1 v.2 h0 h1 hu hvw]; exact hLW.1 v.1
        · intro z hz hdz
          rcases (hN_x0' z).mp hz with h | h
          · exact Subtype.ext h
          · have : z = ⟨u₁, hu1Q⟩ := Subtype.ext h; rw [this, hdeg_u1'] at hdz; omega
        · intro z hz hdz
          rcases hz with hG | ⟨_, hE⟩
          · rcases (hN1 z.1).mp hG with h | h | h
            · exact Subtype.ext h
            · exact (z.2 (h ▸ by simp [Q])).elim
            · have : z = ⟨u₁, hu1Q⟩ := Subtype.ext h; rw [this, hdeg_u1'] at hdz; omega
          · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
            rcases hE with ⟨h, _⟩ | ⟨h, _⟩; exact (h01.ne.symm h).elim; exact (hu1_1.symm h).elim
        · intro hdw_2 u z hu hz hdu hdz
          have hG'_wu1 : G'.Adj ⟨w, hwQ⟩ ⟨u₁, hu1Q⟩ := Or.inl hwu1
          obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdw_2 hG'_wu1
          have hu_t : u = t := by rcases (hiff u).mp hu with rfl | rfl; rw [hdeg_u1'] at hdu; omega; rfl
          have hz_t : z = t := by rcases (hiff z).mp hz with rfl | rfl; rw [hdeg_u1'] at hdz; omega; rfl
          exact hu_t.trans hz_t.symm
        · intro u v hu0 hu1 huw hv0 hv1 hvw huv hdu hdv
          have hu_0 : u.1 ≠ x₀ := fun h => hu0 (Subtype.ext h)
          have hu_1 : u.1 ≠ x₁ := fun h => hu1 (Subtype.ext h)
          have hu_w : u.1 ≠ w := fun h => huw (Subtype.ext h)
          have hv_0 : v.1 ≠ x₀ := fun h => hv0 (Subtype.ext h)
          have hv_1 : v.1 ≠ x₁ := fun h => hv1 (Subtype.ext h)
          have hv_w : v.1 ≠ w := fun h => hvw (Subtype.ext h)
          have hu_u1 : u.1 ≠ u₁ := fun h => by have : u = ⟨u₁, hu1Q⟩ := Subtype.ext h; rw [this, hdeg_u1'] at hdu; omega
          have hv_u1 : v.1 ≠ u₁ := fun h => by have : v = ⟨u₁, hu1Q⟩ := Subtype.ext h; rw [this, hdeg_u1'] at hdv; omega
          rw [hdeg_other' u.1 u.2 hu_0 hu_1 hu_u1 hu_w] at hdu
          rw [hdeg_other' v.1 v.2 hv_0 hv_1 hv_u1 hv_w] at hdv
          rcases huv with hG | ⟨_, hE⟩
          · exact hind u.1 v.1 hG hdu hdv
          · rw [Finset.mem_singleton, Sym2.eq_iff] at hE
            rcases hE with ⟨h, _⟩ | ⟨h, _⟩; exact hu_0 h; exact hu_u1 h
      exact close_by_triangle_p2_swap ih hx0Q hx1Q hu1Q hu1_0.symm ⟨x₂, by simp [Q]⟩
        (by omega) hD0_3 h01 h1u1
        (fun q hq => by
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨x₃, by simp [D₀], h23.symm⟩
          · exact ⟨x₄, by simp [D₀], h34.symm⟩
          · exact ⟨x₃, by simp [D₀], h34⟩
          · exact ⟨x₄, by simp [D₀], h45⟩
          · exact ⟨x₃, by simp [D₀], h3u3⟩
          · exact ⟨x₅, by simp [D₀], h5u5⟩)
        ⟨x₅, by simp [D₀], h50⟩ hN_x0' hLW'
  · -- Subcase 1.2b(ii): w₃, w₁, w₅ are pairwise distinct!
    push Not at hstar
    have hw31 : w₃ ≠ w₁ := fun h => hstar w₃ hu1w3.symm hu3w3.symm (h ▸ hu5w1.symm)
    have hw35 : w₃ ≠ w₅ := fun h => hstar w₃ hu1w3.symm hu3w3.symm (h ▸ hu5w5.symm)
    have hw15 : w₁ ≠ w₅ := fun h => hstar w₁ (h ▸ hu1w5.symm) hu3w1.symm hu5w1.symm
    obtain ⟨hw3_0, hw3_1, hw3_2, hw3_3, hw3_4, hw3_5, hw3_u1, hw3_u3, hw3_u5⟩ :=
      hw_out w₃ (Or.inl ⟨hu1w3, hu3w3⟩)
    obtain ⟨hw1_0, hw1_1, hw1_2, hw1_3, hw1_4, hw1_5, hw1_u1, hw1_u3, hw1_u5⟩ :=
      hw_out w₁ (Or.inr (Or.inl ⟨hu3w1, hu5w1⟩))
    obtain ⟨hw5_0, hw5_1, hw5_2, hw5_3, hw5_4, hw5_5, hw5_u1, hw5_u3, hw5_u5⟩ :=
      hw_out w₅ (Or.inr (Or.inr ⟨hu5w5, hu1w5⟩))
    have hdu1_3 : 3 ≤ G.degree u₁ := by
      have hsub : ({x₁, w₃, w₅} : Finset (Fin n)) ⊆ G.neighborFinset u₁ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl | rfl; exact h1u1.symm; exact hu1w3; exact hu1w5
      have hc3 : ({x₁, w₃, w₅} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hw3_1.symm, hw5_1.symm]), Finset.card_pair hw35]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact hc3 ▸ Finset.card_le_card hsub
    have hdu3_3 : 3 ≤ G.degree u₃ := by
      have hsub : ({x₃, w₃, w₁} : Finset (Fin n)) ⊆ G.neighborFinset u₃ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl | rfl; exact h3u3.symm; exact hu3w3; exact hu3w1
      have hc3 : ({x₃, w₃, w₁} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hw3_3.symm, hw1_3.symm]), Finset.card_pair hw31]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact hc3 ▸ Finset.card_le_card hsub
    have hdu5_3 : 3 ≤ G.degree u₅ := by
      have hsub : ({x₅, w₁, w₅} : Finset (Fin n)) ⊆ G.neighborFinset u₅ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl | rfl; exact h5u5.symm; exact hu5w1; exact hu5w5
      have hc3 : ({x₅, w₁, w₅} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hw1_5.symm, hw5_5.symm]), Finset.card_pair hw15]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact hc3 ▸ Finset.card_le_card hsub
    -- Show d(w₃) = d(w₁) = d(w₅) = 2 by claim1_no_common_S2
    have hdw3_2 : G.degree w₃ = 2 := by
      by_contra h
      have h3 : 3 ≤ G.degree w₃ := by have := hLW.1 w₃; omega
      rcases claim1_no_common_S2 hLW hmin hind hu1w3.symm h3 hdu1_3 (fun z hwz hu1z _ => htri hu1w3.symm hu1z hwz.symm) with
        ⟨_, hall_w⟩ | ⟨_, hall_u⟩
      · have := hall_w u₃ hu3w3.symm hu13.symm; omega
      · have := hall_u x₁ h1u1.symm hw3_1.symm; omega
    have hdw1_2 : G.degree w₁ = 2 := by
      by_contra h
      have h3 : 3 ≤ G.degree w₁ := by have := hLW.1 w₁; omega
      rcases claim1_no_common_S2 hLW hmin hind hu3w1.symm h3 hdu3_3 (fun z hwz hu3z _ => htri hu3w1.symm hu3z hwz.symm) with
        ⟨_, hall_w⟩ | ⟨_, hall_u⟩
      · have := hall_w u₅ hu5w1.symm hu35.symm; omega
      · have := hall_u x₃ h3u3.symm hw1_3.symm; omega
    have hdw5_2 : G.degree w₅ = 2 := by
      by_contra h
      have h3 : 3 ≤ G.degree w₅ := by have := hLW.1 w₅; omega
      rcases claim1_no_common_S2 hLW hmin hind hu5w5.symm h3 hdu5_3 (fun z hwz hu5z _ => htri hu5w5.symm hu5z hwz.symm) with
        ⟨_, hall_w⟩ | ⟨_, hall_u⟩
      · have := hall_w u₁ hu1w5.symm hu15; omega
      · have := hall_u x₅ h5u5.symm hw5_5.symm; omega
    have hNw3 : ∀ z, G.Adj w₃ z ↔ z = u₁ ∨ z = u₃ := by
      obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdw3_2 hu1w3.symm
      have : t = u₃ := by rcases (hiff u₃).mp hu3w3.symm with h | h; exact (hu13 h.symm).elim; exact h.symm
      subst this; exact hiff
    have hNw5 : ∀ z, G.Adj w₅ z ↔ z = u₁ ∨ z = u₅ := by
      obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdw5_2 hu1w5.symm
      have : t = u₅ := by rcases (hiff u₅).mp hu5w5.symm with h | h; exact (hu15 h.symm).elim; exact h.symm
      subst this; exact hiff
    have hNw1 : ∀ z, G.Adj w₁ z ↔ z = u₅ ∨ z = u₃ := by
      obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdw1_2 hu5w1.symm
      have : t = u₃ := by rcases (hiff u₃).mp hu3w1.symm with h | h; exact (hu35 h).elim; exact h.symm
      subst this; exact hiff
    -- Claim 3 on (w₃, w₅, u₁, u₃, u₅) gives d(u₃) = 3 ∧ d(u₅) = 3
    rcases claim3 hL6 ih hLW hind hw35 hu35 hdw3_2 hdw5_2 hNw3 hNw5 with
      hle | ⟨_, hall_u3⟩ | ⟨_, hall_u5⟩ | ⟨hdu3_eq3, hdu5_eq3, _⟩ | ⟨_, _, hadj, _⟩
    · exact hle
    · have := hall_u3 x₃ h3u3.symm hw3_3.symm; omega
    · have := hall_u5 x₅ h5u5.symm hw5_5.symm; omega
    · -- Claim 3 on (w₁, w₅, u₅, u₃, u₁) gives d(u₁) = 3
      have hNw5' : ∀ z, G.Adj w₅ z ↔ z = u₅ ∨ z = u₁ := fun z => by rw [hNw5, or_comm]
      rcases claim3 hL6 ih hLW hind hw15 hu13.symm hdw1_2 hdw5_2 hNw1 hNw5' with
        hle | ⟨_, hall_u3⟩ | ⟨_, hall_u1⟩ | ⟨_, hdu1_eq3, _⟩ | ⟨_, _, hadj, _⟩
      · exact hle
      · have := hall_u3 x₃ h3u3.symm hw1_3.symm; omega
      · have := hall_u1 x₁ h1u1.symm hw5_1.symm; omega
      · -- Closed 12-vertex component!
        have hNu1 : ∀ z, G.Adj u₁ z ↔ z = x₁ ∨ z = w₃ ∨ z = w₅ := by
          obtain ⟨t, _, _, _, hiff⟩ := exists_third_neighbor_of_deg3 hdu1_eq3 h1u1.symm hu1w3 hw3_1.symm
          have : t = w₅ := by
            rcases (hiff w₅).mp hu1w5 with h | h | h
            · exact (hw5_1 h).elim
            · exact (hw35 h.symm).elim
            · exact h.symm
          subst this; exact hiff
        have hNu3 : ∀ z, G.Adj u₃ z ↔ z = x₃ ∨ z = w₃ ∨ z = w₁ := by
          obtain ⟨t, _, _, _, hiff⟩ := exists_third_neighbor_of_deg3 hdu3_eq3 h3u3.symm hu3w3 hw3_3.symm
          have : t = w₁ := by
            rcases (hiff w₁).mp hu3w1 with h | h | h
            · exact (hw1_3 h).elim
            · exact (hw31 h.symm).elim
            · exact h.symm
          subst this; exact hiff
        have hNu5 : ∀ z, G.Adj u₅ z ↔ z = x₅ ∨ z = w₁ ∨ z = w₅ := by
          obtain ⟨t, _, _, _, hiff⟩ := exists_third_neighbor_of_deg3 hdu5_eq3 h5u5.symm hu5w1 hw1_5.symm
          have : t = w₅ := by
            rcases (hiff w₅).mp hu5w5 with h | h | h
            · exact (hw5_5 h).elim
            · exact (hw15 h.symm).elim
            · exact h.symm
          subst this; exact hiff
        let S : Finset (Fin n) := {x₀, x₁, x₂, x₃, x₄, x₅, u₁, u₃, u₅, w₃, w₁, w₅}
        let D : Finset (Fin n) := {x₁, u₁, x₃, u₃, x₅, u₅}
        have hS12 : S.card = 12 := by
          dsimp only [S]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_pair hw15]
          · simp [hw31, hw35]
          · simp [hw3_u5.symm, hw1_u5.symm, hw5_u5.symm]
          · simp [hu35, hw3_u3.symm, hw1_u3.symm, hw5_u3.symm]
          · simp [hu13, hu15, hw3_u1.symm, hw1_u1.symm, hw5_u1.symm]
          · simp [hu1_5.symm, hu3_5.symm, hu5_5.symm, hw3_5.symm, hw1_5.symm, hw5_5.symm]
          · simp [h45.ne, hu1_4.symm, hu3_4.symm, hu5_4.symm, hw3_4.symm, hw1_4.symm, hw5_4.symm]
          · simp [h34.ne, hx35, hu1_3.symm, hu3_3.symm, hu5_3.symm, hw3_3.symm, hw1_3.symm, hw5_3.symm]
          · simp [h23.ne, hx24, hx25, hu1_2.symm, hu3_2.symm, hu5_2.symm, hw3_2.symm, hw1_2.symm, hw5_2.symm]
          · simp [h12.ne, hx13, hx14, hx15, hu1_1.symm, hu3_1.symm, hu5_1.symm, hw3_1.symm, hw1_1.symm, hw5_1.symm]
          · simp [h01.ne, hx02, hx03, hx04, h50.ne.symm, hu1_0.symm, hu3_0.symm, hu5_0.symm, hw3_0.symm, hw1_0.symm, hw5_0.symm]
        have hD6 : D.card ≤ 6 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1)) 1)) 1)
        refine close_of_closed_tds hconn (S := S) (D := D) ⟨x₀, by simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or]⟩ ?_ ?_ (by omega)
        · intro u hu v huv
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rcases (hN0 v).mp huv with rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · rcases (hN1 v).mp huv with rfl | rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · rcases (hN2 v).mp huv with rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · rcases (hN3 v).mp huv with rfl | rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · rcases (hN4 v).mp huv with rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · rcases (hN5 v).mp huv with rfl | rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · rcases (hNu1 v).mp huv with rfl | rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · rcases (hNu3 v).mp huv with rfl | rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · rcases (hNu5 v).mp huv with rfl | rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · rcases (hNw3 v).mp huv with rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · rcases (hNw1 v).mp huv with rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
          · rcases (hNw5 v).mp huv with rfl | rfl <;> simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · intro v hv
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨x₁, by simp [D], h01.symm⟩
          · exact ⟨u₁, by simp [D], h1u1.symm⟩
          · exact ⟨x₁, by simp [D], h12⟩
          · exact ⟨u₃, by simp [D], h3u3.symm⟩
          · exact ⟨x₃, by simp [D], h34⟩
          · exact ⟨u₅, by simp [D], h5u5.symm⟩
          · exact ⟨x₁, by simp [D], h1u1⟩
          · exact ⟨x₃, by simp [D], h3u3⟩
          · exact ⟨x₅, by simp [D], h5u5⟩
          · exact ⟨u₁, by simp [D], hu1w3⟩
          · exact ⟨u₃, by simp [D], hu3w1⟩
          · exact ⟨u₁, by simp [D], hu1w5⟩
      · exact (hnu1u3 hadj.symm).elim
    · exact (hnu3u5 hadj).elim

/-- **Claim 7** (`t = 6`, girth 6): any connected edge-minimal Lam–Wei graph with independent `S₂`
whose optimal shortest cycle has length 6 satisfies `2 * totalDominationNumber G ≤ n`. -/
lemma claim7 (hL6 : LWLemma6) {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G) (hconn : G.Connected)
    {c : Fin 6 → Fin n} (hc : IsSimpleCycle G 6 c)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 6 ≤ t')
    (hmax : ∀ c' : Fin 6 → Fin n, IsSimpleCycle G 6 c' →
      (Finset.univ.filter (fun i : Fin 6 => G.degree (c' i) = 2)).card ≤
      (Finset.univ.filter (fun i : Fin 6 => G.degree (c i) = 2)).card) :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ {a b d : Fin n}, G.Adj a b → G.Adj b d → G.Adj d a → False :=
    fun hab hbd hda => no_triangle_of_girth_ge4 (by omega) hshort hab hbd hda
  have h4c : ∀ {a b d e : Fin n}, G.Adj a b → G.Adj b d → G.Adj d e → G.Adj e a → a ≠ d → b ≠ e → False :=
    fun hab hbd hde hea had hbe => no_fourCycle_of_girth_ge5 (by omega) hshort hab hbd hde hea had hbe
  -- Rotate so c1 0 ∈ S₂
  obtain ⟨i₀, hi₀⟩ := claim2_meets_S2 hLW hmin hind hc hshort
  have hrot := cycle_rotate hc i₀
  let c1 : Fin 6 → Fin n := fun i => c (cycShift (by omega) i i₀.1)
  have hc1 : IsSimpleCycle G 6 c1 := hrot.1
  have hmax1 : ∀ c' : Fin 6 → Fin n, IsSimpleCycle G 6 c' →
      (Finset.univ.filter (fun i : Fin 6 => G.degree (c' i) = 2)).card ≤
      (Finset.univ.filter (fun i : Fin 6 => G.degree (c1 i) = 2)).card := by
    intro c' hc'; rw [hrot.2]; exact hmax c' hc'
  have hd_c1_0 : G.degree (c1 0) = 2 := by
    have h0 : cycShift (by omega : 0 < 6) 0 i₀.1 = i₀ := Fin.ext (by simp [cycShift, Nat.mod_eq_of_lt i₀.2])
    rw [show c1 0 = c i₀ from congrArg c h0]; exact hi₀
  have h01_1 : G.Adj (c1 0) (c1 1) := hc1.2.2 0
  have h12_1 : G.Adj (c1 1) (c1 2) := hc1.2.2 1
  have h23_1 : G.Adj (c1 2) (c1 3) := hc1.2.2 2
  have h34_1 : G.Adj (c1 3) (c1 4) := hc1.2.2 3
  have h45_1 : G.Adj (c1 4) (c1 5) := hc1.2.2 4
  have h50_1 : G.Adj (c1 5) (c1 0) := hc1.2.2 5
  have hd_c1_1 : 3 ≤ G.degree (c1 1) := by have := hLW.1 (c1 1); have := hind _ _ h01_1 hd_c1_0; omega
  have hd_c1_5 : 3 ≤ G.degree (c1 5) := by have := hLW.1 (c1 5); have := hind _ _ h50_1.symm hd_c1_0; omega
  -- Helper to extract Nodup for any 6-cycle
  have mk_nd : ∀ (f : Fin 6 → Fin n), IsSimpleCycle G 6 f →
      ([f 0, f 1, f 2, f 3, f 4, f 5] : List (Fin n)).Nodup := by
    intro f hf
    simp [List.nodup_cons, hf.2.1.eq_iff]
  -- Case split on whether c1 2 ∈ S₂ or c1 4 ∈ S₂
  by_cases h24 : G.degree (c1 2) = 2 ∨ G.degree (c1 4) = 2
  · -- Orient c2 so c2 0 ∈ S₂ and c2 2 ∈ S₂
    have hex_c2 : ∃ c2 : Fin 6 → Fin n, IsSimpleCycle G 6 c2 ∧
        G.degree (c2 0) = 2 ∧ G.degree (c2 2) = 2 := by
      rcases h24 with h2 | h4
      · exact ⟨c1, hc1, hd_c1_0, h2⟩
      · have hrev := cycle_reverse hc1
        let rev6 : Fin 6 → Fin 6 := fun i => ⟨(6 - i.1) % 6, Nat.mod_lt _ (by omega)⟩
        let c2 : Fin 6 → Fin n := fun i => c1 (rev6 i)
        refine ⟨c2, hrev.1, ?_, ?_⟩
        · exact hd_c1_0
        · exact h4
    obtain ⟨c2, hc2, hd0_raw, hd2_raw⟩ := hex_c2
    let x₀ := c2 0; let x₁ := c2 1; let x₂ := c2 2; let x₃ := c2 3; let x₄ := c2 4; let x₅ := c2 5
    have h01 : G.Adj x₀ x₁ := hc2.2.2 0
    have h12 : G.Adj x₁ x₂ := hc2.2.2 1
    have h23 : G.Adj x₂ x₃ := hc2.2.2 2
    have h34 : G.Adj x₃ x₄ := hc2.2.2 3
    have h45 : G.Adj x₄ x₅ := hc2.2.2 4
    have h50 : G.Adj x₅ x₀ := hc2.2.2 5
    have hnd6 : ([x₀, x₁, x₂, x₃, x₄, x₅] : List (Fin n)).Nodup := mk_nd c2 hc2
    have hd0 : G.degree x₀ = 2 := hd0_raw
    have hd2 : G.degree x₂ = 2 := hd2_raw
    have hd1 : 3 ≤ G.degree x₁ := by have := hLW.1 x₁; have := hind _ _ h01 hd0; omega
    have hd3 : 3 ≤ G.degree x₃ := by have := hLW.1 x₃; have := hind _ _ h23 hd2; omega
    have hd5 : 3 ≤ G.degree x₅ := by have := hLW.1 x₅; have := hind _ _ h50.symm hd0; omega
    by_cases hd4 : G.degree x₄ = 2
    · -- Case 1: x₀, x₂, x₄ ∈ S₂
      by_cases h1_4 : 4 ≤ G.degree x₁
      · exact claim7_case1_ge4 hL6 ih hLW hind hshort h01 h12 h23 h34 h45 h50 hnd6 hd0 hd2 hd4 h1_4
      by_cases h3_4 : 4 ≤ G.degree x₃
      · have hnd_r : ([x₂, x₃, x₄, x₅, x₀, x₁] : List (Fin n)).Nodup := by
          have := mk_nd (fun i => c2 (cycShift (by omega) i 2)) (cycle_rotate hc2 2).1
          exact this
        exact claim7_case1_ge4 hL6 ih hLW hind hshort h23 h34 h45 h50 h01 h12 hnd_r hd2 hd4 hd0 h3_4
      by_cases h5_4 : 4 ≤ G.degree x₅
      · have hnd_r : ([x₄, x₅, x₀, x₁, x₂, x₃] : List (Fin n)).Nodup := by
          have := mk_nd (fun i => c2 (cycShift (by omega) i 4)) (cycle_rotate hc2 4).1
          exact this
        exact claim7_case1_ge4 hL6 ih hLW hind hshort h45 h50 h01 h12 h23 h34 hnd_r hd4 hd0 hd2 h5_4
      · exact claim7_case1_all3 hL6 ih hLW hmin hind hconn hshort h01 h12 h23 h34 h45 h50 hnd6
          hd0 hd2 hd4 (by omega) (by omega) (by omega)
    · -- Distance-2 pair with d(x₄) ≥ 3: claim3 on (x₀, x₂, x₁, x₅, x₃) closes immediately!
      have hd4_3 : 3 ≤ G.degree x₄ := by have := hLW.1 x₄; omega
      have hx02 : x₀ ≠ x₂ := fun h => by have := hc2.2.1 h; omega
      have hx15 : x₁ ≠ x₅ := fun h => by have := hc2.2.1 h; omega
      have hx13 : x₁ ≠ x₃ := fun h => by have := hc2.2.1 h; omega
      have hx35 : x₃ ≠ x₅ := fun h => by have := hc2.2.1 h; omega
      have hx04 : x₀ ≠ x₄ := fun h => by have := hc2.2.1 h; omega
      have hx24 : x₂ ≠ x₄ := fun h => by have := hc2.2.1 h; omega
      have hN0 : ∀ z, G.Adj x₀ z ↔ z = x₁ ∨ z = x₅ := by
        obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
        have : t = x₅ := by rcases (hiff x₅).mp h50.symm with h | h; exact (hx15 h.symm).elim; exact h.symm
        subst this; exact hiff
      have hN2 : ∀ z, G.Adj x₂ z ↔ z = x₁ ∨ z = x₃ := by
        obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd2 h12.symm
        have : t = x₃ := by rcases (hiff x₃).mp h23 with h | h; exact (hx13 h.symm).elim; exact h.symm
        subst this; exact hiff
      rcases claim3 hL6 ih hLW hind hx02 hx35.symm hd0 hd2 hN0 hN2 with
        hle | ⟨_, hall5⟩ | ⟨_, hall3⟩ | ⟨_, _, z, h5z, h3z, hdz⟩ | ⟨_, _, h53, _⟩
      · exact hle
      · have := hall5 x₄ h45.symm hx04.symm; omega
      · have := hall3 x₄ h34 hx24.symm; omega
      · have hz4 : z ≠ x₄ := ne_of_deg_ne G (by omega)
        exact (h4c h34 h45 h5z h3z.symm hx35 hz4.symm).elim
      · exact (htri h34 h45 h53).elim
  · -- Case 2: d(c1 2) ≥ 3 and d(c1 4) ≥ 3, so by claim2_four_consec, d(c1 3) = 2!
    push Not at h24
    have hd_c1_2 : 3 ≤ G.degree (c1 2) := by have := hLW.1 (c1 2); omega
    have hd_c1_4 : 3 ≤ G.degree (c1 4) := by have := hLW.1 (c1 4); omega
    have hfour := claim2_four_consec hLW hmin hind hc1 hshort (by omega) ⟨1, by omega⟩
    have hd_c1_3 : G.degree (c1 3) = 2 := by
      rcases hfour with h | h | h | h
      · change G.degree (c1 1) = 2 at h; omega
      · change G.degree (c1 2) = 2 at h; omega
      · change G.degree (c1 3) = 2 at h; exact h
      · change G.degree (c1 4) = 2 at h; omega
    have hS2_c1 : (Finset.univ.filter (fun i : Fin 6 => G.degree (c1 i) = 2)).card = 2 := by
      have heq : Finset.univ.filter (fun i : Fin 6 => G.degree (c1 i) = 2) = {0, 3} := by
        ext i; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        fin_cases i <;> simp [hd_c1_0, hd_c1_3] <;> omega
      rw [heq]; decide
    have hno3 : ∀ c' : Fin 6 → Fin n, IsSimpleCycle G 6 c' →
        (Finset.univ.filter (fun i : Fin 6 => G.degree (c' i) = 2)).card ≤ 2 := by
      intro c' hc'; exact (hmax1 c' hc').trans_eq hS2_c1
    let x₀ := c1 0; let x₁ := c1 1; let x₂ := c1 2; let x₃ := c1 3; let x₄ := c1 4; let x₅ := c1 5
    have h01 : G.Adj x₀ x₁ := h01_1
    have h12 : G.Adj x₁ x₂ := h12_1
    have h23 : G.Adj x₂ x₃ := h23_1
    have h34 : G.Adj x₃ x₄ := h34_1
    have h45 : G.Adj x₄ x₅ := h45_1
    have h50 : G.Adj x₅ x₀ := h50_1
    have hnd6 : ([x₀, x₁, x₂, x₃, x₄, x₅] : List (Fin n)).Nodup := mk_nd c1 hc1
    have hd0 : G.degree x₀ = 2 := hd_c1_0
    have hd3 : G.degree x₃ = 2 := hd_c1_3
    have hd1 : 3 ≤ G.degree x₁ := hd_c1_1
    have hd2 : 3 ≤ G.degree x₂ := hd_c1_2
    have hd4 : 3 ≤ G.degree x₄ := hd_c1_4
    have hd5 : 3 ≤ G.degree x₅ := hd_c1_5
    by_cases h1 : 4 ≤ G.degree x₁ ∨ ∃ u, G.Adj x₁ u ∧ u ≠ x₀ ∧ u ≠ x₂ ∧ 3 ≤ G.degree u
    · exact claim7_case2a hL6 ih hLW hmin hind hshort hno3 h01 h12 h23 h34 h45 h50 hnd6
        hd0 hd3 hd1 hd2 hd4 hd5 h1
    by_cases h2 : 4 ≤ G.degree x₂ ∨ ∃ u, G.Adj x₂ u ∧ u ≠ x₃ ∧ u ≠ x₁ ∧ 3 ≤ G.degree u
    · have hnd_r : ([x₃, x₂, x₁, x₀, x₅, x₄] : List (Fin n)).Nodup := by
        simp [x₀, x₁, x₂, x₃, x₄, x₅, List.nodup_cons, hc1.2.1.eq_iff]
      exact claim7_case2a hL6 ih hLW hmin hind hshort hno3 h23.symm h12.symm h01.symm h50.symm h45.symm h34.symm
        hnd_r hd3 hd0 hd2 hd1 hd5 hd4 h2
    by_cases h4 : 4 ≤ G.degree x₄ ∨ ∃ u, G.Adj x₄ u ∧ u ≠ x₃ ∧ u ≠ x₅ ∧ 3 ≤ G.degree u
    · have hnd_r : ([x₃, x₄, x₅, x₀, x₁, x₂] : List (Fin n)).Nodup := by
        simp [x₀, x₁, x₂, x₃, x₄, x₅, List.nodup_cons, hc1.2.1.eq_iff]
      exact claim7_case2a hL6 ih hLW hmin hind hshort hno3 h34 h45 h50 h01 h12 h23 hnd_r
        hd3 hd0 hd4 hd5 hd1 hd2 h4
    by_cases h5 : 4 ≤ G.degree x₅ ∨ ∃ u, G.Adj x₅ u ∧ u ≠ x₀ ∧ u ≠ x₄ ∧ 3 ≤ G.degree u
    · have hnd_r : ([x₀, x₅, x₄, x₃, x₂, x₁] : List (Fin n)).Nodup := by
        simp [x₀, x₁, x₂, x₃, x₄, x₅, List.nodup_cons, hc1.2.1.eq_iff]
      exact claim7_case2a hL6 ih hLW hmin hind hshort hno3 h50.symm h45.symm h34.symm h23.symm h12.symm h01.symm
        hnd_r hd0 hd3 hd5 hd4 hd2 hd1 h5
    · push Not at h1 h2 h4 h5
      exact claim7_case2b ih hLW hind hshort hno3 h01 h12 h23 h34 h45 h50 hnd6
        hd0 hd3 (by omega) (by omega) (by omega) (by omega)
        (fun u hu h0 h2' => by have := hLW.1 u; have := h1.2 u hu h0 h2'; omega)
        (fun u hu h1' h3' => by have := hLW.1 u; have := h2.2 u hu h3' h1'; omega)
        (fun u hu h3' h5' => by have := hLW.1 u; have := h4.2 u hu h3' h5'; omega)
        (fun u hu h4' h0' => by have := hLW.1 u; have := h5.2 u hu h0' h4'; omega)

