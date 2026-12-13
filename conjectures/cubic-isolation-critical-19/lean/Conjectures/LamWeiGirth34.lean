import Conjectures.LamWeiBase

set_option autoImplicit false

open SimpleGraph

/-!
# Lam–Wei (2007) Theorem 3 — Claims 4 and 5 (Girths `t = 3` and `t = 4`)
-/

/-! ## 6. Claim 4 (`t = 3`: Triangles) -/

/-- Helper for Claim 4B.2: triangle `x₀-x₁-x₂` with `d(x₀)=2`, `d(x₁)=d(x₂)=3`,
`y₁ ≠ y₂`, and `d(y₁) = 2`. -/
private lemma claim4B_one_deg2 {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G)
    {x₀ x₁ x₂ y₁ y₂ : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h20 : G.Adj x₂ x₀)
    (hd0 : G.degree x₀ = 2) (hd1 : G.degree x₁ = 3) (hd2 : G.degree x₂ = 3)
    (hN1 : ∀ u, G.Adj x₁ u ↔ u = x₀ ∨ u = x₂ ∨ u = y₁)
    (hN2 : ∀ u, G.Adj x₂ u ↔ u = x₀ ∨ u = x₁ ∨ u = y₂)
    (hy1_ne0 : y₁ ≠ x₀) (hy1_ne2 : y₁ ≠ x₂)
    (hy2_ne0 : y₂ ≠ x₀) (hy2_ne1 : y₂ ≠ x₁)
    (hy12 : y₁ ≠ y₂) (hdy1 : G.degree y₁ = 2) :
    2 * totalDominationNumber G ≤ n := by
  have hN0 : ∀ u, G.Adj x₀ u ↔ u = x₁ ∨ u = x₂ := by
    obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
    have hwx2 : w = x₂ := by
      rcases (hiff x₂).mp h20.symm with rfl | rfl
      · exact (h12.ne rfl).elim
      · rfl
    subst hwx2; exact hiff
  have h1y1 : G.Adj x₁ y₁ := (hN1 y₁).mpr (Or.inr (Or.inr rfl))
  have h2y2 : G.Adj x₂ y₂ := (hN2 y₂).mpr (Or.inr (Or.inr rfl))
  obtain ⟨z₁, hz1_ne1, hy1z1, hNy1⟩ := exists_other_neighbor_of_deg2 hdy1 h1y1.symm
  have hdz1 : 3 ≤ G.degree z₁ := by have := hLW.1 z₁; have := hind y₁ z₁ hy1z1 hdy1; omega
  have hz1_ne0 : z₁ ≠ x₀ := fun h => by subst h; omega
  have hz1_ne2 : z₁ ≠ x₂ := fun h => by
    subst h
    rcases (hN2 y₁).mp hy1z1.symm with h | h | h
    · exact hy1_ne0 h
    · exact h1y1.ne.symm h
    · exact hy12 h
  have hz1_ney1 : z₁ ≠ y₁ := hy1z1.ne.symm
  by_cases hy2z1 : y₂ = z₁
  · subst hy2z1
    by_cases hdy2_3 : G.degree y₂ = 3
    · obtain ⟨w, hw_ne2, hw_ney1, hy2w, hNy2⟩ :=
        exists_third_neighbor_of_deg3 hdy2_3 h2y2.symm hy1z1.symm hy1_ne2.symm
      have hw_ne0 : w ≠ x₀ := fun h => by
        subst h; rcases (hN0 y₂).mp hy2w.symm with rfl | rfl
        · exact hy2_ne1 rfl
        · exact h2y2.ne.symm rfl
      have hw_ne1 : w ≠ x₁ := fun h => by
        subst h; rcases (hN1 y₂).mp hy2w.symm with rfl | rfl | rfl
        · exact hy2_ne0 rfl
        · exact h2y2.ne.symm rfl
        · exact hy12.symm rfl
      let Q : Finset (Fin n) := {x₀, x₁, x₂, y₁, y₂}
      have hQ5 : Q.card = 5 := by
        simp only [Q]
        rw [Finset.card_insert_of_notMem (by simp [h01.ne, h20.ne.symm, hy1_ne0.symm, hy2_ne0.symm]),
            Finset.card_insert_of_notMem (by simp [h12.ne, h1y1.ne, hy2_ne1.symm]),
            Finset.card_insert_of_notMem (by simp [hy1_ne2.symm, h2y2.ne]),
            Finset.card_pair hy12]
      have hwQ : w ∉ Q := by simp [Q, hw_ne0, hw_ne1, hw_ne2, hw_ney1, hy2w.ne.symm]
      have hQ_to_w : ∀ v : Fin n, v ∉ Q → (∃ q ∈ Q, G.Adj v q) → v = w := by
        intro v hvQ ⟨q, hqQ, hvq⟩
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hqQ
        rcases hqQ with rfl | rfl | rfl | rfl | rfl
        · rcases (hN0 v).mp hvq.symm with rfl | rfl <;> simp [Q] at hvQ
        · rcases (hN1 v).mp hvq.symm with rfl | rfl | rfl <;> simp [Q] at hvQ
        · rcases (hN2 v).mp hvq.symm with rfl | rfl | rfl <;> simp [Q] at hvQ
        · rcases (hNy1 v).mp hvq.symm with rfl | rfl <;> simp [Q] at hvQ
        · rcases (hNy2 v).mp hvq.symm with rfl | rfl | rfl
          · simp [Q] at hvQ
          · simp [Q] at hvQ
          · rfl
      have hdeg_w : (G.neighborFinset w \ Q).card + 1 = G.degree w := by
        have h1 : (G.neighborFinset w \ Q).card = G.degree w - 1 := by
          simpa using card_neighborFinset_sdiff_eq G w Q {y₂} (fun u => by
            constructor
            · rintro ⟨hwu, huQ⟩
              simp only [Q, Finset.mem_insert, Finset.mem_singleton] at huQ
              rcases huQ with rfl | rfl | rfl | rfl | rfl
              · rcases (hN0 w).mp hwu.symm with h | h
                · exact (hw_ne1 h).elim
                · exact (hw_ne2 h).elim
              · rcases (hN1 w).mp hwu.symm with h | h | h
                · exact (hw_ne0 h).elim
                · exact (hw_ne2 h).elim
                · exact (hw_ney1 h).elim
              · rcases (hN2 w).mp hwu.symm with h | h | h
                · exact (hw_ne0 h).elim
                · exact (hw_ne1 h).elim
                · exact (hy2w.ne.symm h).elim
              · rcases (hNy1 w).mp hwu.symm with h | h
                · exact (hw_ne1 h).elim
                · exact (hy2w.ne.symm h).elim
              · simp
            · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hy2w.symm, by simp [Q]⟩)
        have := hLW.1 w; omega
      refine close_by_induce_attachX ih hLW.1 hind (Q := Q) (A_raw := {w}) (S_raw := {w}) (k := 2)
        ⟨w, by simp⟩ (by simp [hwQ]) (by omega) (by omega) ?_
        (fun v hvQ h => by simp [hQ_to_w v hvQ h]) (by simp) ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_singleton.mp ha]
        refine ⟨{x₂, y₂}, Finset.card_le_two, fun q hq => ?_, fun a' ha' => ?_⟩
        · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl
          · exact Or.inr ⟨x₂, by simp, h20⟩
          · exact Or.inr ⟨x₂, by simp, h12.symm⟩
          · exact Or.inr ⟨y₂, by simp, h2y2.symm⟩
          · exact Or.inr ⟨y₂, by simp, hy1z1.symm⟩
          · exact Or.inr ⟨x₂, by simp, h2y2⟩
        · rw [Finset.mem_singleton.mp ha']; exact ⟨y₂, by simp, hy2w⟩
      · intro v _ hvS; rw [Finset.mem_singleton.mp hvS]; simp [hdeg_w, hLW.1 w]
      · intro v _ hvS hv u _ huQ _ hvu _ hu2 _
        rw [Finset.mem_singleton.mp hvS] at hv hvu
        simp only [Finset.mem_singleton, ↓reduceIte, hdeg_w] at hv
        have hu_ne : u ≠ w := hvu.ne.symm
        have hu_deg : (G.neighborFinset u \ Q).card + (if u ∈ ({w} : Finset (Fin n)) then 1 else 0) = G.degree u := by
          rw [if_neg (by simp [hu_ne]), Nat.add_zero]
          have : G.neighborFinset u \ Q = G.neighborFinset u := by
            ext t; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
            intro hut htQ; exact hu_ne (hQ_to_w u huQ ⟨t, htQ, hut⟩)
          rw [this, SimpleGraph.card_neighborFinset_eq_degree]
        rw [hu_deg] at hu2
        exact (hind w u hvu hv hu2).elim
      · intro _ _ _ _ u w' _ huS _ hw'S _ _ _ _
        rw [Finset.mem_singleton.mp huS, Finset.mem_singleton.mp hw'S]
    · have hdy2_4 : 4 ≤ G.degree y₂ := by omega
      by_cases hall : G.degree y₂ = 4 ∧ ∀ u, G.Adj y₂ u → u ≠ x₂ → u ≠ y₁ → G.degree u = 2
      · obtain ⟨u, v, _, hu_ne2, hu_ney1, hv_ne2, hv_ney1, hy2u, hy2v, hNy2⟩ :=
          exists_two_outside_of_deg4 hall.1 h2y2.symm hy1z1.symm hy1_ne2.symm
        have hdu2 : G.degree u = 2 := hall.2 u hy2u hu_ne2 hu_ney1
        have hdv2 : G.degree v = 2 := hall.2 v hy2v hv_ne2 hv_ney1
        let Q : Finset (Fin n) := {x₀, x₁, x₂, y₁, y₂}
        have hQ5 : Q.card = 5 := by
          simp only [Q]
          rw [Finset.card_insert_of_notMem (by simp [h01.ne, h20.ne.symm, hy1_ne0.symm, hy2_ne0.symm]),
              Finset.card_insert_of_notMem (by simp [h12.ne, h1y1.ne, hy2_ne1.symm]),
              Finset.card_insert_of_notMem (by simp [hy1_ne2.symm, h2y2.ne]),
              Finset.card_pair hy12]
        have hu_ne0 : u ≠ x₀ := fun h => by
          subst h; rcases (hN0 y₂).mp hy2u.symm with rfl | rfl
          · exact hy2_ne1 rfl
          · exact h2y2.ne.symm rfl
        have hv_ne0 : v ≠ x₀ := fun h => by
          subst h; rcases (hN0 y₂).mp hy2v.symm with rfl | rfl
          · exact hy2_ne1 rfl
          · exact h2y2.ne.symm rfl
        have hu_ne1 : u ≠ x₁ := fun h => by subst h; omega
        have hv_ne1 : v ≠ x₁ := fun h => by subst h; omega
        have huQ : u ∉ Q := by simp [Q, hu_ne0, hu_ne1, hu_ne2, hu_ney1, hy2u.ne.symm]
        have hvQ : v ∉ Q := by simp [Q, hv_ne0, hv_ne1, hv_ne2, hv_ney1, hy2v.ne.symm]
        have hQ_to_uv : ∀ t : Fin n, t ∉ Q → (∃ q ∈ Q, G.Adj t q) → t ∈ ({u, v} : Finset (Fin n)) := by
          intro t htQ ⟨q, hqQ, htq⟩
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hqQ
          rcases hqQ with rfl | rfl | rfl | rfl | rfl
          · rcases (hN0 t).mp htq.symm with rfl | rfl <;> simp [Q] at htQ
          · rcases (hN1 t).mp htq.symm with rfl | rfl | rfl <;> simp [Q] at htQ
          · rcases (hN2 t).mp htq.symm with rfl | rfl | rfl <;> simp [Q] at htQ
          · rcases (hNy1 t).mp htq.symm with rfl | rfl <;> simp [Q] at htQ
          · rcases (hNy2 t).mp htq.symm with rfl | rfl | rfl | rfl
            · simp [Q] at htQ
            · simp [Q] at htQ
            · simp
            · simp
        have hdeg_uv : ∀ t ∈ ({u, v} : Finset (Fin n)), (G.neighborFinset t \ Q).card + 1 = G.degree t := by
          intro t ht
          have htQ : t ∉ Q := by
            rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact huQ
            · rw [Finset.mem_singleton.mp ht']; exact hvQ
          have hty2 : G.Adj y₂ t := by
            rcases Finset.mem_insert.mp ht with rfl | ht'
            · exact hy2u
            · rw [Finset.mem_singleton.mp ht']; exact hy2v
          have h1 : (G.neighborFinset t \ Q).card = G.degree t - 1 := by
            simpa using card_neighborFinset_sdiff_eq G t Q {y₂} (fun w => by
              constructor
              · rintro ⟨htw, hwQ⟩
                simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hwQ
                rcases hwQ with rfl | rfl | rfl | rfl | rfl
                · rcases (hN0 t).mp htw.symm with rfl | rfl <;> simp [Q] at htQ
                · rcases (hN1 t).mp htw.symm with rfl | rfl | rfl <;> simp [Q] at htQ
                · rcases (hN2 t).mp htw.symm with rfl | rfl | rfl <;> simp [Q] at htQ
                · rcases (hNy1 t).mp htw.symm with rfl | rfl <;> simp [Q] at htQ
                · simp
              · intro hw; rw [Finset.mem_singleton.mp hw]; exact ⟨hty2.symm, by simp [Q]⟩)
          have := hLW.1 t; omega
        have hdeg_all : ∀ t : Fin n, t ∉ Q →
            (G.neighborFinset t \ Q).card + (if t ∈ ({u, v} : Finset (Fin n)) then 1 else 0) = G.degree t := by
          intro t htQ
          by_cases ht : t ∈ ({u, v} : Finset (Fin n))
          · rw [if_pos ht]; exact hdeg_uv t ht
          · rw [if_neg ht, Nat.add_zero]
            have : G.neighborFinset t \ Q = G.neighborFinset t := by
              ext w; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
              intro htw hwQ; exact ht (hQ_to_uv t htQ ⟨w, hwQ, htw⟩)
            rw [this, SimpleGraph.card_neighborFinset_eq_degree]
        refine close_by_induce_attachX ih hLW.1 hind (Q := Q) (A_raw := {u, v}) (S_raw := {u, v}) (k := 2)
          ⟨u, by simp⟩
          (by rw [Finset.disjoint_left]; intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'; exact huQ; rw [Finset.mem_singleton.mp ht']; exact hvQ)
          (by omega) (by omega) ?_ hQ_to_uv (fun a ha => ha) ?_ ?_ ?_
        · intro _ _
          refine ⟨{x₂, y₂}, Finset.card_le_two, fun q hq => ?_, fun a' ha' => ?_⟩
          · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl
            · exact Or.inr ⟨x₂, by simp, h20⟩
            · exact Or.inr ⟨x₂, by simp, h12.symm⟩
            · exact Or.inr ⟨y₂, by simp, h2y2.symm⟩
            · exact Or.inr ⟨y₂, by simp, hy1z1.symm⟩
            · exact Or.inr ⟨x₂, by simp, h2y2⟩
          · rcases Finset.mem_insert.mp ha' with rfl | ha''
            · exact ⟨y₂, by simp, hy2u⟩
            · rw [Finset.mem_singleton.mp ha'']; exact ⟨y₂, by simp, hy2v⟩
        · intro t htQ _; rw [hdeg_all t htQ]; exact hLW.1 t
        · intro t htQ _ ht2 a _ haQ _ hta _ ha2 _
          rw [hdeg_all t htQ] at ht2; rw [hdeg_all a haQ] at ha2
          exact (hind t a hta ht2 ha2).elim
        · intro t _ _ ht2 a _ haQ _ _ _ hta _ ha2 _
          rw [hdeg_all a haQ] at ha2
          exact (hind t a hta ht2 ha2).elim
      · let Q : Finset (Fin n) := {x₀, x₁, x₂, y₁}
        have hQ4 : Q.card = 4 := by
          simp only [Q]
          rw [Finset.card_insert_of_notMem (by simp [h01.ne, h20.ne.symm, hy1_ne0.symm]),
              Finset.card_insert_of_notMem (by simp [h12.ne, h1y1.ne]),
              Finset.card_pair hy1_ne2.symm]
        have hy2Q : y₂ ∉ Q := by simp [Q, hy2_ne0, hy2_ne1, h2y2.ne.symm, hy12.symm]
        have hQ_to_y2 : ∀ t : Fin n, t ∉ Q → (∃ q ∈ Q, G.Adj t q) → t = y₂ := by
          intro t htQ ⟨q, hqQ, htq⟩
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hqQ
          rcases hqQ with rfl | rfl | rfl | rfl
          · rcases (hN0 t).mp htq.symm with rfl | rfl <;> simp [Q] at htQ
          · rcases (hN1 t).mp htq.symm with rfl | rfl | rfl <;> simp [Q] at htQ
          · rcases (hN2 t).mp htq.symm with rfl | rfl | rfl
            · simp [Q] at htQ
            · simp [Q] at htQ
            · rfl
          · rcases (hNy1 t).mp htq.symm with rfl | rfl
            · simp [Q] at htQ
            · rfl
        have hdeg_y2' : (induceAddEdges G Q ∅).degree ⟨y₂, hy2Q⟩ = G.degree y₂ - 2 := by
          change (induceGraph G Q).degree ⟨y₂, hy2Q⟩ = G.degree y₂ - 2
          rw [induceGraph_degree]
          have h2 := card_neighborFinset_sdiff_eq G y₂ Q {x₂, y₁} (fun u => by
            constructor
            · rintro ⟨hy2u, huQ⟩
              simp only [Q, Finset.mem_insert, Finset.mem_singleton] at huQ
              rcases huQ with rfl | rfl | rfl | rfl
              · rcases (hN0 y₂).mp hy2u.symm with rfl | rfl
                · exact (hy2_ne1 rfl).elim
                · exact (h2y2.ne.symm rfl).elim
              · rcases (hN1 y₂).mp hy2u.symm with rfl | rfl | rfl
                · exact (hy2_ne0 rfl).elim
                · exact (h2y2.ne.symm rfl).elim
                · exact (hy12.symm rfl).elim
              · simp
              · simp
            · intro hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact ⟨h2y2.symm, by simp [Q]⟩
              · exact ⟨hy1z1.symm, by simp [Q]⟩)
          rw [h2, Finset.card_pair hy1_ne2.symm]
        have hdeg_other : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ y₂ → (induceAddEdges G Q ∅).degree v = G.degree v.1 := by
          intro v hv
          exact induceAddEdges_degree_eq G Q ∅ v
            (fun q hq hadj => hv (hQ_to_y2 v.1 v.2 ⟨q, hq, hadj⟩)) (by simp)
        refine close_by_domBlock ih (Q := Q) (D₀ := {x₁, x₂}) (k := 2) ∅ ⟨x₀, by simp [Q]⟩ (by omega)
          Finset.card_le_two ?_ (by simp) ?_
        · intro q hq
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact ⟨x₁, by simp, h01.symm⟩
          · exact ⟨x₂, by simp, h12.symm⟩
          · exact ⟨x₁, by simp, h12⟩
          · exact ⟨x₁, by simp, h1y1⟩
        · refine isLamWei_induceAddEdges hLW.1 hind Q ∅ {y₂}
            (fun v hvQ h => by simp [hQ_to_y2 v hvQ h]) (by simp) ?_ ?_ ?_
          · intro v hvS
            have : v = ⟨y₂, hy2Q⟩ := Subtype.ext (Finset.mem_singleton.mp hvS)
            rw [this, hdeg_y2']; omega
          · intro v hvS hv2 u w hvu hvw hu2 hw2
            have hv_eq : v = ⟨y₂, hy2Q⟩ := Subtype.ext (Finset.mem_singleton.mp hvS)
            subst hv_eq
            rw [hdeg_y2'] at hv2
            have hdy2_eq4 : G.degree y₂ = 4 := by omega
            have hnot_all : ¬∀ t, G.Adj y₂ t → t ≠ x₂ → t ≠ y₁ → G.degree t = 2 := fun h => hall ⟨hdy2_eq4, h⟩
            push Not at hnot_all
            obtain ⟨t, hy2t, ht_ne2, ht_ney1, hdt_ne2⟩ := hnot_all
            have hu_ne : u.1 ≠ y₂ := by rcases hvu with hG | ⟨_, hE⟩; exact hG.ne.symm; simp at hE
            have hw_ne : w.1 ≠ y₂ := by rcases hvw with hG | ⟨_, hE⟩; exact hG.ne.symm; simp at hE
            have hvuG : G.Adj y₂ u.1 := by rcases hvu with hG | ⟨_, hE⟩; exact hG; simp at hE
            have hvwG : G.Adj y₂ w.1 := by rcases hvw with hG | ⟨_, hE⟩; exact hG; simp at hE
            rw [hdeg_other u hu_ne] at hu2; rw [hdeg_other w hw_ne] at hw2
            obtain ⟨a, b, _, _, _, _, _, _, _, hNy2⟩ :=
              exists_two_outside_of_deg4 hdy2_eq4 h2y2.symm hy1z1.symm hy1_ne2.symm
            have huQ : u.1 ≠ x₂ ∧ u.1 ≠ y₁ := ⟨fun h => u.2 (by simp [Q, h]), fun h => u.2 (by simp [Q, h])⟩
            have hwQ : w.1 ≠ x₂ ∧ w.1 ≠ y₁ := ⟨fun h => w.2 (by simp [Q, h]), fun h => w.2 (by simp [Q, h])⟩
            have ht_ab : t = a ∨ t = b := by
              rcases (hNy2 t).mp hy2t with rfl | rfl | rfl | rfl
              · exact (ht_ne2 rfl).elim
              · exact (ht_ney1 rfl).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
            have hu_ab : u.1 = a ∨ u.1 = b := by
              rcases (hNy2 u.1).mp hvuG with h | h | h | h
              · exact (huQ.1 h).elim
              · exact (huQ.2 h).elim
              · exact Or.inl h
              · exact Or.inr h
            have hw_ab : w.1 = a ∨ w.1 = b := by
              rcases (hNy2 w.1).mp hvwG with h | h | h | h
              · exact (hwQ.1 h).elim
              · exact (hwQ.2 h).elim
              · exact Or.inl h
              · exact Or.inr h
            apply Subtype.ext
            rcases ht_ab with rfl | rfl
            · rcases hu_ab with h1 | h1 <;> rcases hw_ab with h2 | h2
              · exact (hdt_ne2 (h1 ▸ hu2)).elim
              · exact (hdt_ne2 (h1 ▸ hu2)).elim
              · exact (hdt_ne2 (h2 ▸ hw2)).elim
              · exact h1.trans h2.symm
            · rcases hu_ab with h1 | h1 <;> rcases hw_ab with h2 | h2
              · exact h1.trans h2.symm
              · exact (hdt_ne2 (h2 ▸ hw2)).elim
              · exact (hdt_ne2 (h1 ▸ hu2)).elim
              · exact (hdt_ne2 (h1 ▸ hu2)).elim
          · intro _ _ _ u huS w hwS _ _ _ _
            exact Subtype.ext ((Finset.mem_singleton.mp huS).trans (Finset.mem_singleton.mp hwS).symm)
  · by_cases hadj : G.Adj y₂ z₁
    · have hdy2 : G.degree y₂ = 2 := by
        by_contra hne2
        have hdy2_3 : 3 ≤ G.degree y₂ := by have := hLW.1 y₂; omega
        rcases claim1 hLW hmin hind h2y2 (by omega) hdy2_3 with ⟨_, hA⟩ | ⟨_, hB⟩ | ⟨_, _, w, h2w, hy2w, hw2⟩
        · have := hA x₁ h12.symm hy2_ne1.symm; omega
        · have := hB z₁ hadj hz1_ne2; omega
        · rcases (hN2 w).mp h2w with rfl | rfl | rfl
          · rcases (hN0 y₂).mp hy2w.symm with rfl | rfl
            · exact hy2_ne1 rfl
            · exact h2y2.ne.symm rfl
          · omega
          · exact hy2w.ne rfl
      have hNy2 : ∀ u, G.Adj y₂ u ↔ u = x₂ ∨ u = z₁ := by
        obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdy2 h2y2.symm
        have hwz1 : w = z₁ := by
          rcases (hiff z₁).mp hadj with rfl | rfl
          · exact (hz1_ne2 rfl).elim
          · rfl
        subst hwz1; exact hiff
      let Q : Finset (Fin n) := {x₀, x₁, x₂, y₁, y₂}
      have hQ5 : Q.card = 5 := by
        simp only [Q]
        rw [Finset.card_insert_of_notMem (by simp [h01.ne, h20.ne.symm, hy1_ne0.symm, hy2_ne0.symm]),
            Finset.card_insert_of_notMem (by simp [h12.ne, h1y1.ne, hy2_ne1.symm]),
            Finset.card_insert_of_notMem (by simp [hy1_ne2.symm, h2y2.ne]),
            Finset.card_pair hy12]
      have hz1Q : z₁ ∉ Q := by simp [Q, hz1_ne0, hz1_ne1, hz1_ne2, hz1_ney1, Ne.symm hy2z1]
      have hQ_to_z1 : ∀ t : Fin n, t ∉ Q → (∃ q ∈ Q, G.Adj t q) → t = z₁ := by
        intro t htQ ⟨q, hqQ, htq⟩
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hqQ
        rcases hqQ with rfl | rfl | rfl | rfl | rfl
        · rcases (hN0 t).mp htq.symm with rfl | rfl <;> simp [Q] at htQ
        · rcases (hN1 t).mp htq.symm with rfl | rfl | rfl <;> simp [Q] at htQ
        · rcases (hN2 t).mp htq.symm with rfl | rfl | rfl <;> simp [Q] at htQ
        · rcases (hNy1 t).mp htq.symm with rfl | rfl
          · simp [Q] at htQ
          · rfl
        · rcases (hNy2 t).mp htq.symm with rfl | rfl
          · simp [Q] at htQ
          · rfl
      have hdeg_z1_sub : (G.neighborFinset z₁ \ Q).card = G.degree z₁ - 2 := by
        have h := card_neighborFinset_sdiff_eq G z₁ Q {y₁, y₂} (fun u => by
          constructor
          · rintro ⟨hz1u, huQ⟩
            simp only [Q, Finset.mem_insert, Finset.mem_singleton] at huQ
            rcases huQ with rfl | rfl | rfl | rfl | rfl
            · rcases (hN0 z₁).mp hz1u.symm with rfl | rfl
              · exact (hz1_ne1 rfl).elim
              · exact (hz1_ne2 rfl).elim
            · rcases (hN1 z₁).mp hz1u.symm with rfl | rfl | rfl
              · exact (hz1_ne0 rfl).elim
              · exact (hz1_ne2 rfl).elim
              · exact (hz1_ney1 rfl).elim
            · rcases (hN2 z₁).mp hz1u.symm with rfl | rfl | rfl
              · exact (hz1_ne0 rfl).elim
              · exact (hz1_ne1 rfl).elim
              · exact (hy2z1 rfl).elim
            · simp
            · simp
          · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact ⟨hy1z1.symm, by simp [Q]⟩
            · exact ⟨hadj.symm, by simp [Q]⟩)
        rw [h, Finset.card_pair hy12]
      refine close_by_induce_attachX ih hLW.1 hind (Q := Q) (A_raw := {z₁}) (S_raw := {z₁}) (k := 2)
        ⟨z₁, by simp⟩ (by simp [hz1Q]) (by omega) (by omega) ?_
        (fun t htQ h => by simp [hQ_to_z1 t htQ h]) (by simp) ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_singleton.mp ha]
        refine ⟨{x₁, y₁}, Finset.card_le_two, fun q hq => ?_, fun a' ha' => ?_⟩
        · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl
          · exact Or.inr ⟨x₁, by simp, h01.symm⟩
          · exact Or.inr ⟨y₁, by simp, h1y1.symm⟩
          · exact Or.inr ⟨x₁, by simp, h12⟩
          · exact Or.inr ⟨x₁, by simp, h1y1⟩
          · exact Or.inl hadj.symm
        · rw [Finset.mem_singleton.mp ha']; exact ⟨y₁, by simp, hy1z1⟩
      · intro v _ hvS; rw [Finset.mem_singleton.mp hvS]; simp [hdeg_z1_sub]; omega
      · intro v _ hvS hv u w huQ hwQ hvu hvw _ _
        rw [Finset.mem_singleton.mp hvS] at hv hvu hvw
        simp only [Finset.mem_singleton, ↓reduceIte, hdeg_z1_sub] at hv
        have hcard1 : (G.neighborFinset z₁ \ Q).card = 1 := by omega
        have hu_mem : u ∈ G.neighborFinset z₁ \ Q :=
          Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hvu, huQ⟩
        have hw_mem : w ∈ G.neighborFinset z₁ \ Q :=
          Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hvw, hwQ⟩
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
        rw [hx, Finset.mem_singleton] at hu_mem hw_mem
        exact hu_mem.trans hw_mem.symm
      · intro _ _ _ _ u w _ huS _ hwS _ _ _ _
        rw [Finset.mem_singleton.mp huS, Finset.mem_singleton.mp hwS]
    · let P : Finset (Fin n) := {x₂, x₀, x₁, y₁}
      have hP4 : P.card = 4 := by
        simp only [P]
        rw [Finset.card_insert_of_notMem (by simp [h20.ne, h12.ne.symm, hy1_ne2.symm]),
            Finset.card_insert_of_notMem (by simp [h01.ne, hy1_ne0.symm]),
            Finset.card_pair h1y1.ne]
      have hy2P : y₂ ∉ P := by simp [P, h2y2.ne.symm, hy2_ne0, hy2_ne1, hy12.symm]
      have hz1P : z₁ ∉ P := by simp [P, hz1_ne2, hz1_ne0, hz1_ne1, hz1_ney1]
      let E : Finset (Sym2 (Fin n)) := {s(y₂, z₁)}
      let G' := induceAddEdges G P E
      have hP_to_S : ∀ t : Fin n, t ∉ P → (∃ q ∈ P, G.Adj t q) → t ∈ ({y₂, z₁} : Finset (Fin n)) := by
        intro t htP ⟨q, hqP, htq⟩
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hqP
        rcases hqP with rfl | rfl | rfl | rfl
        · rcases (hN2 t).mp htq.symm with rfl | rfl | rfl
          · simp [P] at htP
          · simp [P] at htP
          · simp
        · rcases (hN0 t).mp htq.symm with rfl | rfl <;> simp [P] at htP
        · rcases (hN1 t).mp htq.symm with rfl | rfl | rfl <;> simp [P] at htP
        · rcases (hNy1 t).mp htq.symm with rfl | rfl
          · simp [P] at htP
          · simp
      have hdeg_y2' : G'.degree ⟨y₂, hy2P⟩ = G.degree y₂ := by
        have h := induceAddEdges_degree_sub_add G P E ⟨y₂, hy2P⟩ {x₂} {z₁}
          (fun u => by
            constructor
            · rintro ⟨hy2u, huP⟩
              simp only [P, Finset.mem_insert, Finset.mem_singleton] at huP
              rcases huP with rfl | rfl | rfl | rfl
              · simp
              · rcases (hN0 y₂).mp hy2u.symm with rfl | rfl
                · exact (hy2_ne1 rfl).elim
                · exact (h2y2.ne.symm rfl).elim
              · rcases (hN1 y₂).mp hy2u.symm with rfl | rfl | rfl
                · exact (hy2_ne0 rfl).elim
                · exact (h2y2.ne.symm rfl).elim
                · exact (hy12.symm rfl).elim
              · rcases (hNy1 y₂).mp hy2u.symm with rfl | rfl
                · exact (hy2_ne1 rfl).elim
                · exact (hy2z1 rfl).elim
            · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨h2y2.symm, by simp [P]⟩)
          (fun u => by
            simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
            constructor
            · rintro ⟨_, _, ⟨_, rfl⟩ | ⟨h1, _⟩⟩
              · rfl
              · exact (hy2z1 h1).elim
            · rintro rfl; exact ⟨hz1P, Ne.symm hy2z1, Or.inl ⟨trivial, rfl⟩⟩)
          (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hadj)
        change G'.degree ⟨y₂, hy2P⟩ = _ at h
        simp only [Finset.card_singleton] at h
        have := hLW.1 y₂; omega
      have hdeg_z1' : G'.degree ⟨z₁, hz1P⟩ = G.degree z₁ := by
        have h := induceAddEdges_degree_sub_add G P E ⟨z₁, hz1P⟩ {y₁} {y₂}
          (fun u => by
            constructor
            · rintro ⟨hz1u, huP⟩
              simp only [P, Finset.mem_insert, Finset.mem_singleton] at huP
              rcases huP with rfl | rfl | rfl | rfl
              · rcases (hN2 z₁).mp hz1u.symm with rfl | rfl | rfl
                · exact (hz1_ne0 rfl).elim
                · exact (hz1_ne1 rfl).elim
                · exact (hy2z1 rfl).elim
              · rcases (hN0 z₁).mp hz1u.symm with rfl | rfl
                · exact (hz1_ne1 rfl).elim
                · exact (hz1_ne2 rfl).elim
              · rcases (hN1 z₁).mp hz1u.symm with rfl | rfl | rfl
                · exact (hz1_ne0 rfl).elim
                · exact (hz1_ne2 rfl).elim
                · exact (hz1_ney1 rfl).elim
              · simp
            · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hy1z1.symm, by simp [P]⟩)
          (fun u => by
            simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
            constructor
            · rintro ⟨_, _, ⟨h1, _⟩ | ⟨_, rfl⟩⟩
              · exact (hy2z1 h1.symm).elim
              · rfl
            · rintro rfl; exact ⟨hy2P, hy2z1, Or.inr ⟨trivial, rfl⟩⟩)
          (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact fun h => hadj h.symm)
        change G'.degree ⟨z₁, hz1P⟩ = _ at h
        simp only [Finset.card_singleton] at h
        omega
      have hdeg_all : ∀ v : {x : Fin n // x ∉ P}, G'.degree v = G.degree v.1 := by
        intro v
        by_cases h1 : v.1 = y₂
        · have : v = ⟨y₂, hy2P⟩ := Subtype.ext h1; rw [this, hdeg_y2']
        · by_cases h2 : v.1 = z₁
          · have : v = ⟨z₁, hz1P⟩ := Subtype.ext h2; rw [this, hdeg_z1']
          · exact induceAddEdges_degree_eq G P E v
              (fun q hq hadj' => by
                have := hP_to_S v.1 v.2 ⟨q, hq, hadj'⟩
                simp [h1, h2] at this)
              (fun e he hv => by
                rw [Finset.mem_singleton.mp he] at hv
                rcases Sym2.mem_iff.mp hv with rfl | rfl
                · exact h1 rfl
                · exact h2 rfl)
      have hLW' : IsLamWei G' := by
        refine ⟨fun v => by rw [hdeg_all]; exact hLW.1 v.1, fun v hv u _ hvu _ hu _ => ?_⟩
        rw [hdeg_all] at hv hu
        rcases hvu with hG | ⟨_, hE⟩
        · exact (hind v.1 u.1 hG hv hu).elim
        · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
          rcases hE with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [h2] at hu; omega
          · rw [h1] at hv; omega
      exact close_by_fourPath ih h20 h01 h1y1 hP4 E (fun a b _ hE => by
        simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
        rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨ha ▸ h2y2, hb ▸ hy1z1⟩
        · exact Or.inr ⟨ha ▸ hy1z1, hb ▸ h2y2⟩) hLW'

/-- Helper for Claim 4A.2c: `u₁` adj `x₂`, `u₂` not adj `x₂`. -/
private lemma claim4A_one_adj {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G) (hconn : G.Connected)
    {x₀ x₁ x₂ y₁ z u₁ u₂ : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h20 : G.Adj x₂ x₀)
    (h1y1 : G.Adj x₁ y₁) (hy1z : G.Adj y₁ z) (hzu1 : G.Adj z u₁) (hzu2 : G.Adj z u₂)
    (hd0 : G.degree x₀ = 2) (hd2_4 : 4 ≤ G.degree x₂)
    (hdy1 : G.degree y₁ = 2) (hdu1 : G.degree u₁ = 2) (hdu2 : G.degree u₂ = 2)
    (hN0 : ∀ t, G.Adj x₀ t ↔ t = x₁ ∨ t = x₂)
    (hN1 : ∀ t, G.Adj x₁ t ↔ t = x₀ ∨ t = x₂ ∨ t = y₁)
    (hNy1 : ∀ t, G.Adj y₁ t ↔ t = x₁ ∨ t = z)
    (hNz : ∀ t, G.Adj z t ↔ t = y₁ ∨ t = u₁ ∨ t = u₂)
    (hy1_ne0 : y₁ ≠ x₀) (hy1_ne2 : y₁ ≠ x₂) (hz_ne0 : z ≠ x₀) (hz_ne1 : z ≠ x₁)
    (hzx2 : z ≠ x₂) (hz_nadj_x2 : ¬G.Adj z x₂)
    (hu12 : u₁ ≠ u₂) (hu1_ne0 : u₁ ≠ x₀) (hu2_ne0 : u₂ ≠ x₀)
    (hu1_ne1 : u₁ ≠ x₁) (hu2_ne1 : u₂ ≠ x₁)
    (hu1_ne2 : u₁ ≠ x₂) (hu2_ne2 : u₂ ≠ x₂)
    (hu1_ney1 : u₁ ≠ y₁) (hu2_ney1 : u₂ ≠ y₁)
    (h1a : G.Adj u₁ x₂) (h2a : ¬G.Adj u₂ x₂) :
    2 * totalDominationNumber G ≤ n := by
  have hu1_nez : u₁ ≠ z := hzu1.ne.symm
  have hu2_nez : u₂ ≠ z := hzu2.ne.symm
  have hNu1 : ∀ t, G.Adj u₁ t ↔ t = z ∨ t = x₂ := by
    obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdu1 hzu1.symm
    have : w = x₂ := by rcases (hiff x₂).mp h1a with rfl | rfl; exact (hzx2 rfl).elim; rfl
    subst this; exact hiff
  obtain ⟨w₂, hw2_nez, hu2w2, hNu2⟩ := exists_other_neighbor_of_deg2 hdu2 hzu2.symm
  have hdw2_ge3 : 3 ≤ G.degree w₂ := by have := hLW.1 w₂; have := hind u₂ w₂ hu2w2 hdu2; omega
  have hw2_ne0 : w₂ ≠ x₀ := fun h => by subst h; omega
  have hw2_ne1 : w₂ ≠ x₁ := fun h => by
    subst h; rcases (hN1 u₂).mp hu2w2.symm with rfl | rfl | rfl
    · exact hu2_ne0 rfl
    · exact hu2_ne2 rfl
    · exact hu2_ney1 rfl
  have hw2_ney1 : w₂ ≠ y₁ := fun h => by subst h; omega
  have hw2_neu1 : w₂ ≠ u₁ := fun h => by subst h; omega
  have hw2_neu2 : w₂ ≠ u₂ := hu2w2.ne.symm
  have hw2_nex2 : w₂ ≠ x₂ := fun h => by subst h; exact h2a hu2w2
  let Q₆ : Finset (Fin n) := {x₀, x₁, y₁, z, u₁, u₂}
  have hQ6 : Q₆.card = 6 := by
    simp only [Q₆]
    rw [Finset.card_insert_of_notMem (by simp [h01.ne, hy1_ne0.symm, hz_ne0.symm, hu1_ne0.symm, hu2_ne0.symm]),
        Finset.card_insert_of_notMem (by simp [h1y1.ne, hz_ne1.symm, hu1_ne1.symm, hu2_ne1.symm]),
        Finset.card_insert_of_notMem (by simp [hy1z.ne, hu1_ney1.symm, hu2_ney1.symm]),
        Finset.card_insert_of_notMem (by simp [hu1_nez.symm, hu2_nez.symm]),
        Finset.card_pair hu12]
  have hx2Q6 : x₂ ∉ Q₆ := by simp [Q₆, h20.ne, h12.ne.symm, hy1_ne2.symm, hzx2.symm, hu1_ne2.symm, hu2_ne2.symm]
  have hw2Q6 : w₂ ∉ Q₆ := by simp [Q₆, hw2_ne0, hw2_ne1, hw2_ney1, hw2_nez, hw2_neu1, hw2_neu2]
  have hQ6_to_S : ∀ t : Fin n, t ∉ Q₆ → (∃ q ∈ Q₆, G.Adj t q) → t = x₂ ∨ t = w₂ := by
    intro t htQ ⟨q, hqQ, htq⟩
    simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hqQ
    rcases hqQ with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (hN0 t).mp htq.symm with rfl | rfl; simp [Q₆] at htQ; exact Or.inl rfl
    · rcases (hN1 t).mp htq.symm with rfl | rfl | rfl
      · simp [Q₆] at htQ
      · exact Or.inl rfl
      · simp [Q₆] at htQ
    · rcases (hNy1 t).mp htq.symm with rfl | rfl <;> simp [Q₆] at htQ
    · rcases (hNz t).mp htq.symm with rfl | rfl | rfl <;> simp [Q₆] at htQ
    · rcases (hNu1 t).mp htq.symm with rfl | rfl; simp [Q₆] at htQ; exact Or.inl rfl
    · rcases (hNu2 t).mp htq.symm with rfl | rfl; simp [Q₆] at htQ; exact Or.inr rfl
  have hR_x2 : ∀ t, (G.Adj x₂ t ∧ t ∈ Q₆) ↔ t ∈ ({x₀, x₁, u₁} : Finset (Fin n)) := by
    intro t; constructor
    · rintro ⟨hx2t, htQ⟩
      simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at htQ
      rcases htQ with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · rcases (hNy1 x₂).mp hx2t.symm with rfl | rfl
        · exact (h12.ne.symm rfl).elim
        · exact (hzx2 rfl).elim
      · exact (hz_nadj_x2 hx2t.symm).elim
      · simp
      · exact (h2a hx2t.symm).elim
    · intro ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨h20, by simp [Q₆]⟩
      · exact ⟨h12.symm, by simp [Q₆]⟩
      · exact ⟨h1a.symm, by simp [Q₆]⟩
  have hR_w2 : ∀ t, (G.Adj w₂ t ∧ t ∈ Q₆) ↔ t ∈ ({u₂} : Finset (Fin n)) := by
    intro t; constructor
    · rintro ⟨hw2t, htQ⟩
      simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at htQ
      rcases htQ with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases (hN0 w₂).mp hw2t.symm with h | h
        · exact (hw2_ne1 h).elim
        · exact (hw2_nex2 h).elim
      · rcases (hN1 w₂).mp hw2t.symm with h | h | h
        · exact (hw2_ne0 h).elim
        · exact (hw2_nex2 h).elim
        · exact (hw2_ney1 h).elim
      · rcases (hNy1 w₂).mp hw2t.symm with h | h
        · exact (hw2_ne1 h).elim
        · exact (hw2_nez h).elim
      · rcases (hNz w₂).mp hw2t.symm with h | h | h
        · exact (hw2_ney1 h).elim
        · exact (hw2_neu1 h).elim
        · exact (hw2_neu2 h).elim
      · rcases (hNu1 w₂).mp hw2t.symm with h | h
        · exact (hw2_nez h).elim
        · exact (hw2_nex2 h).elim
      · simp
    · intro ht; rw [Finset.mem_singleton.mp ht]; exact ⟨hu2w2.symm, by simp [Q₆]⟩
  have h3card_x2 : ({x₀, x₁, u₁} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01.ne, hu1_ne0.symm]), Finset.card_pair hu1_ne1.symm]
  by_cases hx2w2 : G.Adj x₂ w₂
  · obtain ⟨hdw2_3, hw2_all2⟩ := claim1_of_deg_ge4 hLW hmin hind hx2w2 hd2_4 hdw2_ge3
    obtain ⟨u₃, hu3_nex2, hu3_neu2, hw2u3, hNw2⟩ :=
      exists_third_neighbor_of_deg3 hdw2_3 hx2w2.symm hu2w2.symm hu2_ne2.symm
    have hdu3 : G.degree u₃ = 2 := hw2_all2 u₃ hw2u3 hu3_nex2
    have hu3_ne0 : u₃ ≠ x₀ := fun h => by
      subst h; rcases (hN0 w₂).mp hw2u3.symm with rfl | rfl
      · exact hw2_ne1 rfl
      · exact hw2_nex2 rfl
    have hu3_ne1 : u₃ ≠ x₁ := fun h => by
      subst h; rcases (hN1 w₂).mp hw2u3.symm with rfl | rfl | rfl
      · exact hw2_ne0 rfl
      · exact hw2_nex2 rfl
      · exact hw2_ney1 rfl
    have hu3_ney1 : u₃ ≠ y₁ := fun h => by
      subst h; rcases (hNy1 w₂).mp hw2u3.symm with rfl | rfl
      · exact hw2_ne1 rfl
      · exact hw2_nez rfl
    have hu3_nez : u₃ ≠ z := fun h => by
      subst h; rcases (hNz w₂).mp hw2u3.symm with rfl | rfl | rfl
      · exact hw2_ney1 rfl
      · exact hw2_neu1 rfl
      · exact hw2_neu2 rfl
    have hu3_neu1 : u₃ ≠ u₁ := fun h => by
      subst h; rcases (hNu1 w₂).mp hw2u3.symm with rfl | rfl
      · exact hw2_nez rfl
      · exact hw2_nex2 rfl
    have hu3_new2 : u₃ ≠ w₂ := hw2u3.ne.symm
    have hu3Q6 : u₃ ∉ Q₆ := by simp [Q₆, hu3_ne0, hu3_ne1, hu3_ney1, hu3_nez, hu3_neu1, hu3_neu2]
    by_cases hdx2_6 : 6 ≤ G.degree x₂
    · let G' := induceAddEdges G Q₆ ∅
      have hdeg_x2' : G'.degree ⟨x₂, hx2Q6⟩ = G.degree x₂ - 3 := by
        change (induceGraph G Q₆).degree ⟨x₂, hx2Q6⟩ = _
        rw [induceGraph_degree, card_neighborFinset_sdiff_eq G x₂ Q₆ {x₀, x₁, u₁} hR_x2, h3card_x2]
      have hdeg_w2' : G'.degree ⟨w₂, hw2Q6⟩ = 2 := by
        change (induceGraph G Q₆).degree ⟨w₂, hw2Q6⟩ = _
        rw [induceGraph_degree, card_neighborFinset_sdiff_eq G w₂ Q₆ {u₂} hR_w2, Finset.card_singleton]
        omega
      have hDle : ({x₁, y₁, z} : Finset (Fin n)).card ≤ 3 :=
        le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)
      refine close_by_domBlock ih (Q := Q₆) (D₀ := {x₁, y₁, z}) (k := 3) ∅
        ⟨x₀, by simp [Q₆]⟩ (by omega) hDle ?_ (by simp) ?_
      · intro q hq
        simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨x₁, by simp, h01.symm⟩
        · exact ⟨y₁, by simp, h1y1.symm⟩
        · exact ⟨x₁, by simp, h1y1⟩
        · exact ⟨y₁, by simp, hy1z⟩
        · exact ⟨z, by simp, hzu1⟩
        · exact ⟨z, by simp, hzu2⟩
      · refine isLamWei_induceAddEdges hLW.1 hind Q₆ ∅ {x₂, w₂}
          (fun t htQ h => by rcases hQ6_to_S t htQ h with rfl | rfl <;> simp) (by simp) ?_ ?_ ?_
        · intro v hvS
          rcases Finset.mem_insert.mp hvS with hv1 | hv2
          · have : v = ⟨x₂, hx2Q6⟩ := Subtype.ext hv1; rw [this, hdeg_x2']; omega
          · have : v = ⟨w₂, hw2Q6⟩ := Subtype.ext (Finset.mem_singleton.mp hv2); rw [this, hdeg_w2']
        · intro v hvS hv2 u w hvu hvw hu2 hw2
          rcases Finset.mem_insert.mp hvS with hv1 | hv2'
          · have : v = ⟨x₂, hx2Q6⟩ := Subtype.ext hv1; rw [this, hdeg_x2'] at hv2; omega
          · have hveq : v = ⟨w₂, hw2Q6⟩ := Subtype.ext (Finset.mem_singleton.mp hv2')
            subst hveq
            have hvuG : G.Adj w₂ u.1 := by rcases hvu with hG | ⟨_, hE⟩; exact hG; simp at hE
            have hvwG : G.Adj w₂ w.1 := by rcases hvw with hG | ⟨_, hE⟩; exact hG; simp at hE
            have hu_eq : u.1 = u₃ := by
              rcases (hNw2 u.1).mp hvuG with h | h | h
              · have : u = ⟨x₂, hx2Q6⟩ := Subtype.ext h; rw [this, hdeg_x2'] at hu2; omega
              · exact (u.2 (by simp [Q₆, h])).elim
              · exact h
            have hw_eq : w.1 = u₃ := by
              rcases (hNw2 w.1).mp hvwG with h | h | h
              · have : w = ⟨x₂, hx2Q6⟩ := Subtype.ext h; rw [this, hdeg_x2'] at hw2; omega
              · exact (w.2 (by simp [Q₆, h])).elim
              · exact h
            exact Subtype.ext (hu_eq.trans hw_eq.symm)
        · intro _ _ _ u huS w hwS _ _ hu2 hw2
          have hu_w2 : u.1 = w₂ := by
            rcases Finset.mem_insert.mp huS with h1 | h2
            · have : u = ⟨x₂, hx2Q6⟩ := Subtype.ext h1; rw [this, hdeg_x2'] at hu2; omega
            · exact Finset.mem_singleton.mp h2
          have hw_w2 : w.1 = w₂ := by
            rcases Finset.mem_insert.mp hwS with h1 | h2
            · have : w = ⟨x₂, hx2Q6⟩ := Subtype.ext h1; rw [this, hdeg_x2'] at hw2; omega
            · exact Finset.mem_singleton.mp h2
          exact Subtype.ext (hu_w2.trans hw_w2.symm)
    · let Q₈ : Finset (Fin n) := insert x₂ (insert w₂ Q₆)
      have hQ8 : Q₈.card = 8 := by
        simp only [Q₈]
        rw [Finset.card_insert_of_notMem (by simp [hx2Q6, hw2_nex2.symm]),
            Finset.card_insert_of_notMem hw2Q6, hQ6]
      have hu3Q8 : u₃ ∉ Q₈ := by simp [Q₈, hu3Q6, hu3_new2, hu3_nex2]
      have hsub_x2 : ({x₀, x₁, u₁, w₂} : Finset (Fin n)) ⊆ G.neighborFinset x₂ := by
        intro t ht; rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact h20
        · exact h12.symm
        · exact h1a.symm
        · exact hx2w2
      have h4card : ({x₀, x₁, u₁, w₂} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h01.ne, hu1_ne0.symm, hw2_ne0.symm]),
            Finset.card_insert_of_notMem (by simp [hu1_ne1.symm, hw2_ne1.symm]),
            Finset.card_pair hw2_neu1.symm]
      have hD4_le : ({x₁, y₁, w₂, x₂} : Finset (Fin n)).card ≤ 4 :=
        le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
          (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)
      have hD4_domQ8 : ∀ q ∈ Q₈, ∃ d ∈ ({x₁, y₁, w₂, x₂} : Finset (Fin n)), G.Adj d q := by
        intro q hq
        simp only [Q₈, Q₆, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨w₂, by simp, hx2w2.symm⟩
        · exact ⟨x₂, by simp, hx2w2⟩
        · exact ⟨x₁, by simp, h01.symm⟩
        · exact ⟨x₂, by simp, h12.symm⟩
        · exact ⟨x₁, by simp, h1y1⟩
        · exact ⟨y₁, by simp, hy1z⟩
        · exact ⟨x₂, by simp, h1a.symm⟩
        · exact ⟨w₂, by simp, hu2w2.symm⟩
      by_cases hdx2_4 : G.degree x₂ = 4
      · have hNx2 : G.neighborFinset x₂ = {x₀, x₁, u₁, w₂} :=
          (Finset.eq_of_subset_of_card_le hsub_x2 (by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hdx2_4, h4card])).symm
        have hQ8_to_u3 : ∀ t : Fin n, t ∉ Q₈ → (∃ q ∈ Q₈, G.Adj t q) → t = u₃ := by
          intro t htQ ⟨q, hqQ, htq⟩
          simp only [Q₈, Finset.mem_insert] at hqQ
          rcases hqQ with hq | hq | hq6
          · rw [hq] at htq
            have ht_in : t ∈ ({x₀, x₁, u₁, w₂} : Finset (Fin n)) :=
              hNx2 ▸ (SimpleGraph.mem_neighborFinset G x₂ t).mpr htq.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
            rcases ht_in with rfl | rfl | rfl | rfl <;> simp [Q₈, Q₆] at htQ
          · rw [hq] at htq
            rcases (hNw2 t).mp htq.symm with rfl | rfl | rfl
            · simp [Q₈] at htQ
            · simp [Q₈, Q₆] at htQ
            · rfl
          · have htQ6 : t ∉ Q₆ := fun h => htQ (by simp [Q₈, h])
            rcases hQ6_to_S t htQ6 ⟨q, hq6, htq⟩ with rfl | rfl <;> simp [Q₈] at htQ
        have hdeg_u3 : (G.neighborFinset u₃ \ Q₈).card + 1 = G.degree u₃ := by
          have h := card_neighborFinset_sdiff_eq G u₃ Q₈ {w₂} (fun t => by
            constructor
            · rintro ⟨hu3t, htQ⟩
              simp only [Q₈, Finset.mem_insert] at htQ
              rcases htQ with ht | ht | ht6
              · rw [ht] at hu3t
                have : u₃ ∈ ({x₀, x₁, u₁, w₂} : Finset (Fin n)) :=
                  hNx2 ▸ (SimpleGraph.mem_neighborFinset G x₂ u₃).mpr hu3t.symm
                simp [hu3_ne0, hu3_ne1, hu3_neu1, hu3_new2] at this
              · rw [ht]; simp
              · rcases hQ6_to_S u₃ hu3Q6 ⟨t, ht6, hu3t⟩ with h | h
                · exact (hu3_nex2 h).elim
                · exact (hu3_new2 h).elim
            · intro ht; rw [Finset.mem_singleton.mp ht]; exact ⟨hw2u3.symm, by simp [Q₈]⟩)
          rw [h, Finset.card_singleton]; omega
        have hdeg_all : ∀ t : Fin n, t ∉ Q₈ →
            (G.neighborFinset t \ Q₈).card + (if t ∈ ({u₃} : Finset (Fin n)) then 1 else 0) = G.degree t := by
          intro t htQ
          by_cases ht : t = u₃
          · subst ht; simp [hdeg_u3]
          · rw [if_neg (by simp [ht]), Nat.add_zero]
            have : G.neighborFinset t \ Q₈ = G.neighborFinset t := by
              ext w; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
              intro htw hwQ; exact ht (hQ8_to_u3 t htQ ⟨w, hwQ, htw⟩)
            rw [this, SimpleGraph.card_neighborFinset_eq_degree]
        refine close_by_induce_attachZ ih hLW.1 hind (Q := Q₈) (A_raw := {u₃})
          (D₀ := {x₁, y₁, w₂, x₂}) (S_raw := {u₃}) (k := 4)
          ⟨u₃, by simp⟩ (by simp [hu3Q8]) (by omega) (by omega) hD4_le hD4_domQ8
          (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact ⟨w₂, by simp, hw2u3⟩)
          (fun t htQ h => by simp [hQ8_to_u3 t htQ h]) (by simp)
          (fun t htQ _ => by rw [hdeg_all t htQ]; exact hLW.1 t)
          (fun t htQ _ ht2 a _ haQ _ hta _ ha2 _ => by
            rw [hdeg_all t htQ] at ht2; rw [hdeg_all a haQ] at ha2
            exact (hind t a hta ht2 ha2).elim)
          (fun t _ _ ht2 a _ haQ _ _ _ hta _ ha2 _ => by
            rw [hdeg_all a haQ] at ha2; exact (hind t a hta ht2 ha2).elim)
      · have hdx2_5 : G.degree x₂ = 5 := by omega
        have hcard_sdiff : (G.neighborFinset x₂ \ {x₀, x₁, u₁, w₂}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub_x2, SimpleGraph.card_neighborFinset_eq_degree,
            hdx2_5, h4card]
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
        have ha_mem : a ∈ G.neighborFinset x₂ \ {x₀, x₁, u₁, w₂} := by rw [ha_eq]; simp
        have hx2a : G.Adj x₂ a := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp ha_mem).1
        have ha_notin4 : a ∉ ({x₀, x₁, u₁, w₂} : Finset (Fin n)) := (Finset.mem_sdiff.mp ha_mem).2
        have hNx2 : ∀ t, G.Adj x₂ t ↔ t = x₀ ∨ t = x₁ ∨ t = u₁ ∨ t = w₂ ∨ t = a := by
          intro t; constructor
          · intro ht
            by_cases h4 : t ∈ ({x₀, x₁, u₁, w₂} : Finset (Fin n))
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h4
              rcases h4 with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · have : t ∈ G.neighborFinset x₂ \ {x₀, x₁, u₁, w₂} :=
                Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ht, h4⟩
              rw [ha_eq, Finset.mem_singleton] at this
              exact Or.inr (Or.inr (Or.inr (Or.inr this)))
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · exact h20
            · exact h12.symm
            · exact h1a.symm
            · exact hx2w2
            · exact hx2a
        have haQ8 : a ∉ Q₈ := by
          intro haQ
          simp only [Q₈, Q₆, Finset.mem_insert, Finset.mem_singleton] at haQ
          rcases haQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hx2a.ne rfl
          · exact ha_notin4 (by simp)
          · exact ha_notin4 (by simp)
          · exact ha_notin4 (by simp)
          · rcases (hNy1 x₂).mp hx2a.symm with rfl | rfl
            · exact h12.ne.symm rfl
            · exact hzx2 rfl
          · exact hz_nadj_x2 hx2a.symm
          · exact ha_notin4 (by simp)
          · exact h2a hx2a.symm
        by_cases hau3 : a = u₃
        · subst a
          have hNu3 : ∀ t, G.Adj u₃ t ↔ t = w₂ ∨ t = x₂ := by
            obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdu3 hw2u3.symm
            have : w = x₂ := by rcases (hiff x₂).mp hx2a.symm with rfl | rfl; exact (hw2_nex2 rfl).elim; rfl
            subst this; exact hiff
          have hDle : ({x₀, y₁, z, x₂} : Finset (Fin n)).card ≤ 4 :=
            le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
              (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)
          refine close_of_closed_tds hconn (S := insert u₃ Q₈) (D := {x₀, y₁, z, x₂})
            ⟨u₃, by simp⟩ ?_ ?_ ?_
          · intro p hp q hpq
            rcases Finset.mem_insert.mp hp with rfl | hp8
            · rcases (hNu3 q).mp hpq with rfl | rfl <;> simp [Q₈]
            · simp only [Q₈, Finset.mem_insert] at hp8
              rcases hp8 with rfl | rfl | hp6
              · rcases (hNx2 q).mp hpq with rfl | rfl | rfl | rfl | rfl <;> simp [Q₈, Q₆]
              · rcases (hNw2 q).mp hpq with rfl | rfl | rfl <;> simp [Q₈, Q₆]
              · by_cases hq6 : q ∈ Q₆
                · simp [Q₈, hq6]
                · rcases hQ6_to_S q hq6 ⟨p, hp6, hpq.symm⟩ with rfl | rfl <;> simp [Q₈]
          · intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv8
            · exact ⟨x₂, by simp, hx2a⟩
            · simp only [Q₈, Q₆, Finset.mem_insert, Finset.mem_singleton] at hv8
              rcases hv8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨x₀, by simp, h20.symm⟩
              · exact ⟨x₂, by simp, hx2w2⟩
              · exact ⟨x₂, by simp, h20⟩
              · exact ⟨x₀, by simp, h01⟩
              · exact ⟨z, by simp, hy1z.symm⟩
              · exact ⟨y₁, by simp, hy1z⟩
              · exact ⟨z, by simp, hzu1⟩
              · exact ⟨z, by simp, hzu2⟩
          · rw [Finset.card_insert_of_notMem hu3Q8, hQ8]; omega
        · have hQ8_to_S : ∀ t : Fin n, t ∉ Q₈ → (∃ q ∈ Q₈, G.Adj t q) → t ∈ ({a, u₃} : Finset (Fin n)) := by
            intro t htQ ⟨q, hqQ, htq⟩
            simp only [Q₈, Finset.mem_insert] at hqQ
            rcases hqQ with rfl | rfl | hq6
            · rcases (hNx2 t).mp htq.symm with rfl | rfl | rfl | rfl | rfl
              · simp [Q₈, Q₆] at htQ
              · simp [Q₈, Q₆] at htQ
              · simp [Q₈, Q₆] at htQ
              · simp [Q₈] at htQ
              · simp
            · rcases (hNw2 t).mp htq.symm with rfl | rfl | rfl
              · simp [Q₈] at htQ
              · simp [Q₈, Q₆] at htQ
              · simp
            · have ht6 : t ∉ Q₆ := fun h => htQ (by simp [Q₈, h])
              rcases hQ6_to_S t ht6 ⟨q, hq6, htq⟩ with rfl | rfl <;> simp [Q₈] at htQ
          have hdeg_a : (G.neighborFinset a \ Q₈).card + 1 = G.degree a := by
            have h := card_neighborFinset_sdiff_eq G a Q₈ {x₂} (fun t => by
              constructor
              · rintro ⟨hat, htQ⟩
                simp only [Q₈, Finset.mem_insert] at htQ
                rcases htQ with rfl | rfl | ht6
                · simp
                · rcases (hNw2 a).mp hat.symm with h | h | h
                  · exact (haQ8 (by simp [Q₈, h])).elim
                  · exact (haQ8 (by simp [Q₈, Q₆, h])).elim
                  · exact (hau3 h).elim
                · have ha6 : a ∉ Q₆ := fun h => haQ8 (by simp [Q₈, h])
                  rcases hQ6_to_S a ha6 ⟨t, ht6, hat⟩ with h | h
                  · exact (haQ8 (by simp [Q₈, h])).elim
                  · exact (haQ8 (by simp [Q₈, h])).elim
              · intro ht; rw [Finset.mem_singleton.mp ht]; exact ⟨hx2a.symm, by simp [Q₈]⟩)
            rw [h, Finset.card_singleton]; have := hLW.1 a; omega
          have hdeg_u3 : (G.neighborFinset u₃ \ Q₈).card + 1 = G.degree u₃ := by
            have h := card_neighborFinset_sdiff_eq G u₃ Q₈ {w₂} (fun t => by
              constructor
              · rintro ⟨hu3t, htQ⟩
                simp only [Q₈, Finset.mem_insert] at htQ
                rcases htQ with rfl | rfl | ht6
                · rcases (hNx2 u₃).mp hu3t.symm with h | h | h | h | h
                  · exact (hu3_ne0 h).elim
                  · exact (hu3_ne1 h).elim
                  · exact (hu3_neu1 h).elim
                  · exact (hu3_new2 h).elim
                  · exact (hau3 h.symm).elim
                · simp
                · rcases hQ6_to_S u₃ hu3Q6 ⟨t, ht6, hu3t⟩ with h | h
                  · exact (hu3_nex2 h).elim
                  · exact (hu3_new2 h).elim
              · intro ht; rw [Finset.mem_singleton.mp ht]; exact ⟨hw2u3.symm, by simp [Q₈]⟩)
            rw [h, Finset.card_singleton]; omega
          have hdeg_all : ∀ t : Fin n, t ∉ Q₈ →
              (G.neighborFinset t \ Q₈).card + (if t ∈ ({a, u₃} : Finset (Fin n)) then 1 else 0) = G.degree t := by
            intro t htQ
            by_cases ht : t ∈ ({a, u₃} : Finset (Fin n))
            · rw [if_pos ht]
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact hdeg_a
              · rw [Finset.mem_singleton.mp ht']; exact hdeg_u3
            · rw [if_neg ht, Nat.add_zero]
              have : G.neighborFinset t \ Q₈ = G.neighborFinset t := by
                ext w; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
                intro htw hwQ; exact ht (hQ8_to_S t htQ ⟨w, hwQ, htw⟩)
              rw [this, SimpleGraph.card_neighborFinset_eq_degree]
          refine close_by_induce_attachZ ih hLW.1 hind (Q := Q₈) (A_raw := {a, u₃})
            (D₀ := {x₁, y₁, w₂, x₂}) (S_raw := {a, u₃}) (k := 4)
            ⟨a, by simp⟩
            (by rw [Finset.disjoint_left]; intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'; exact haQ8; rw [Finset.mem_singleton.mp ht']; exact hu3Q8)
            (by omega) (by omega) hD4_le hD4_domQ8
            (fun t ht => by
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact ⟨x₂, by simp, hx2a⟩
              · rw [Finset.mem_singleton.mp ht']; exact ⟨w₂, by simp, hw2u3⟩)
            hQ8_to_S (fun t ht => ht)
            (fun t htQ _ => by rw [hdeg_all t htQ]; exact hLW.1 t)
            (fun t htQ _ ht2 p _ hpQ _ htp _ hp2 _ => by
              rw [hdeg_all t htQ] at ht2; rw [hdeg_all p hpQ] at hp2
              exact (hind t p htp ht2 hp2).elim)
            (fun t _ _ ht2 p _ hpQ _ _ _ htp _ hp2 _ => by
              rw [hdeg_all p hpQ] at hp2; exact (hind t p htp ht2 hp2).elim)
  · let E : Finset (Sym2 (Fin n)) := {s(x₂, w₂)}
    let G' := induceAddEdges G Q₆ E
    have hdeg_x2' : G'.degree ⟨x₂, hx2Q6⟩ = G.degree x₂ - 2 := by
      have h := induceAddEdges_degree_sub_add G Q₆ E ⟨x₂, hx2Q6⟩ {x₀, x₁, u₁} {w₂} hR_x2
        (fun t => by
          simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
          constructor
          · rintro ⟨_, _, ⟨_, rfl⟩ | ⟨h1, _⟩⟩; rfl; exact (hw2_nex2.symm h1).elim
          · rintro rfl; exact ⟨hw2Q6, hw2_nex2, Or.inl ⟨trivial, rfl⟩⟩)
        (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact hx2w2)
      change G'.degree ⟨x₂, hx2Q6⟩ = _ at h; dsimp only at h
      rw [h, h3card_x2, Finset.card_singleton]; omega
    have hdeg_w2' : G'.degree ⟨w₂, hw2Q6⟩ = G.degree w₂ := by
      have h := induceAddEdges_degree_sub_add G Q₆ E ⟨w₂, hw2Q6⟩ {u₂} {x₂} hR_w2
        (fun t => by
          simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
          constructor
          · rintro ⟨_, _, ⟨h1, _⟩ | ⟨_, rfl⟩⟩; exact (hw2_nex2 h1).elim; rfl
          · rintro rfl; exact ⟨hx2Q6, hw2_nex2.symm, Or.inr ⟨trivial, rfl⟩⟩)
        (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact fun h => hx2w2 h.symm)
      change G'.degree ⟨w₂, hw2Q6⟩ = _ at h; dsimp only at h
      rw [h, Finset.card_singleton, Finset.card_singleton]; omega
    have hLW' : IsLamWei G' := by
      refine isLamWei_induceAddEdges hLW.1 hind Q₆ E {x₂, w₂}
        (fun t htQ h => by rcases hQ6_to_S t htQ h with rfl | rfl <;> simp)
        (fun e he t ht _ => by
          rw [Finset.mem_singleton.mp he] at ht
          rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp) ?_ ?_ ?_
      · intro v hvS
        rcases Finset.mem_insert.mp hvS with h1 | h2
        · have : v = ⟨x₂, hx2Q6⟩ := Subtype.ext h1; rw [this, hdeg_x2']; omega
        · have : v = ⟨w₂, hw2Q6⟩ := Subtype.ext (Finset.mem_singleton.mp h2); rw [this, hdeg_w2']; omega
      · intro v hvS hv2 u w hvu hvw hu2 hw2
        rcases Finset.mem_insert.mp hvS with h1 | h2
        · have hveq : v = ⟨x₂, hx2Q6⟩ := Subtype.ext h1
          subst hveq
          have hx2w2' : G'.Adj ⟨x₂, hx2Q6⟩ ⟨w₂, hw2Q6⟩ :=
            Or.inr ⟨fun h => hw2_nex2.symm (congrArg Subtype.val h), by simp [E]⟩
          obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hv2 hx2w2'
          have hu_eq : u = t := by
            rcases (hiff u).mp hvu with rfl | rfl
            · rw [hdeg_w2'] at hu2; omega
            · rfl
          have hw_eq : w = t := by
            rcases (hiff w).mp hvw with rfl | rfl
            · rw [hdeg_w2'] at hw2; omega
            · rfl
          exact hu_eq.trans hw_eq.symm
        · have : v = ⟨w₂, hw2Q6⟩ := Subtype.ext (Finset.mem_singleton.mp h2)
          rw [this, hdeg_w2'] at hv2; omega
      · intro _ _ _ u huS w hwS _ _ hu2 hw2
        have hu_x2 : u.1 = x₂ := by
          rcases Finset.mem_insert.mp huS with h1 | h2
          · exact h1
          · have : u = ⟨w₂, hw2Q6⟩ := Subtype.ext (Finset.mem_singleton.mp h2)
            rw [this, hdeg_w2'] at hu2; omega
        have hw_x2 : w.1 = x₂ := by
          rcases Finset.mem_insert.mp hwS with h1 | h2
          · exact h1
          · have : w = ⟨w₂, hw2Q6⟩ := Subtype.ext (Finset.mem_singleton.mp h2)
            rw [this, hdeg_w2'] at hw2; omega
        exact Subtype.ext (hu_x2.trans hw_x2.symm)
    refine close_by_block ih G' ⟨x₀, by simp [Q₆]⟩ hLW' (k := 3) (by omega) ?_
    refine totalDominationNumber_le_of_blockReduction (hasNoIsolated_of_two_le_degree hLW'.1)
      (fun D' hD' => ?_)
    by_cases hx2D : ⟨x₂, hx2Q6⟩ ∈ D'
    · refine ⟨{x₁, z, u₂}, le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1), ?_⟩
      intro v
      by_cases hvQ : v ∈ Q₆
      · simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hvQ
        rcases hvQ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨x₁, Finset.mem_union_right _ (by simp), h01.symm⟩
        · exact ⟨x₂, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨x₂, hx2Q6⟩, hx2D, rfl⟩), h12.symm⟩
        · exact ⟨x₁, Finset.mem_union_right _ (by simp), h1y1⟩
        · exact ⟨u₂, Finset.mem_union_right _ (by simp), hzu2.symm⟩
        · exact ⟨z, Finset.mem_union_right _ (by simp), hzu1⟩
        · exact ⟨z, Finset.mem_union_right _ (by simp), hzu2⟩
      · by_cases hvx2 : v = x₂
        · subst hvx2; exact ⟨x₁, Finset.mem_union_right _ (by simp), h12⟩
        · by_cases hvw2 : v = w₂
          · subst hvw2; exact ⟨u₂, Finset.mem_union_right _ (by simp), hu2w2⟩
          · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
            rcases hd'v with hG | ⟨_, hE⟩
            · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
            · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
              rcases hE with ⟨_, h⟩ | ⟨_, h⟩
              · exact (hvw2 h).elim
              · exact (hvx2 h).elim
    · refine ⟨{x₁, y₁, z}, le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1), ?_⟩
      intro v
      by_cases hvQ : v ∈ Q₆
      · simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hvQ
        rcases hvQ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨x₁, Finset.mem_union_right _ (by simp), h01.symm⟩
        · exact ⟨y₁, Finset.mem_union_right _ (by simp), h1y1.symm⟩
        · exact ⟨x₁, Finset.mem_union_right _ (by simp), h1y1⟩
        · exact ⟨y₁, Finset.mem_union_right _ (by simp), hy1z⟩
        · exact ⟨z, Finset.mem_union_right _ (by simp), hzu1⟩
        · exact ⟨z, Finset.mem_union_right _ (by simp), hzu2⟩
      · by_cases hvx2 : v = x₂
        · subst hvx2; exact ⟨x₁, Finset.mem_union_right _ (by simp), h12⟩
        · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
          rcases hd'v with hG | ⟨_, hE⟩
          · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
          · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
            rcases hE with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (hx2D ((Subtype.ext h1 : d' = ⟨x₂, hx2Q6⟩) ▸ hd')).elim
            · exact (hvx2 h2).elim

/-- Claim 4 subcase: `d(x₀) = 2`, `d(x₁) = 3`, `d(x₂) ≥ 4`. -/
private lemma claim4_deg2_ge4 (hL6 : LWLemma6) {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G) (hconn : G.Connected)
    {x₀ x₁ x₂ y₁ : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h20 : G.Adj x₂ x₀)
    (hd0 : G.degree x₀ = 2) (hd1 : G.degree x₁ = 3) (hd2_4 : 4 ≤ G.degree x₂)
    (hN0 : ∀ u, G.Adj x₀ u ↔ u = x₁ ∨ u = x₂)
    (hy1_ne0 : y₁ ≠ x₀) (hy1_ne2 : y₁ ≠ x₂) (h1y1 : G.Adj x₁ y₁)
    (hN1 : ∀ u, G.Adj x₁ u ↔ u = x₀ ∨ u = x₂ ∨ u = y₁) :
    2 * totalDominationNumber G ≤ n := by
  have hdy1 : G.degree y₁ = 2 := by
    rcases claim1_of_deg_ge4 hLW hmin hind h12.symm hd2_4 (by omega) with ⟨_, hall⟩
    exact hall y₁ h1y1 hy1_ne2
  obtain ⟨z, hz_ne1, hy1z, hNy1⟩ := exists_other_neighbor_of_deg2 hdy1 h1y1.symm
  have hdz_ge3 : 3 ≤ G.degree z := by have := hLW.1 z; have := hind y₁ z hy1z hdy1; omega
  have hz_ne0 : z ≠ x₀ := fun h => by subst h; omega
  by_cases hzx2 : z = x₂
  · subst z
    let G₁ : SimpleGraph (Fin n) := G.deleteEdges {s(x₀, x₂), s(y₁, x₂)}
    let G' : SimpleGraph (Fin n) := claim3Graph G x₀ y₁ x₂ x₂
    have hN0_G1 : ∀ u, G₁.Adj x₀ u ↔ u = x₁ := by
      intro u
      simp only [G₁, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, hN0]
      constructor
      · rintro ⟨rfl | rfl, hnot⟩
        · rfl
        · exact (hnot (Or.inl (Or.inl ⟨trivial, rfl⟩))).elim
      · rintro rfl
        refine ⟨Or.inl rfl, fun h => ?_⟩
        rcases h with (⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
        · exact h12.ne h
        · exact h20.ne.symm h
        · exact hy1_ne0.symm h
        · exact h20.ne.symm h
    have hNy1_G1 : ∀ u, G₁.Adj y₁ u ↔ u = x₁ := by
      intro u
      simp only [G₁, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, hNy1]
      constructor
      · rintro ⟨rfl | rfl, hnot⟩
        · rfl
        · exact (hnot (Or.inr (Or.inl ⟨trivial, rfl⟩))).elim
      · rintro rfl
        refine ⟨Or.inl rfl, fun h => ?_⟩
        rcases h with (⟨h, _⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)
        · exact hy1_ne0 h
        · exact hy1_ne2 h
        · exact h12.ne h
        · exact hy1_ne2 h
    have hG'_adj : ∀ a b, G'.Adj a b ↔ G₁.Adj a b ∨ (a = x₀ ∧ b = y₁) ∨ (a = y₁ ∧ b = x₀) := by
      intro a b
      simp only [G', claim3Graph, G₁, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
        Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
      constructor
      · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hy1_ne0.symm⟩
        · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hy1_ne0⟩
    have hdeg_x0' : G'.degree x₀ = 2 := by
      have h := degree_eq_card_of_adj_iff (G := G') (v := x₀) (S := {x₁, y₁}) (fun u => by
        rw [hG'_adj, hN0_G1, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨_, rfl⟩ | ⟨h, _⟩)
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hy1_ne0.symm h).elim
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩))
      rw [h, Finset.card_pair h1y1.ne]
    have hdeg_y1' : G'.degree y₁ = 2 := by
      have h := degree_eq_card_of_adj_iff (G := G') (v := y₁) (S := {x₁, x₀}) (fun u => by
        rw [hG'_adj, hNy1_G1, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨h, _⟩ | ⟨_, rfl⟩)
          · exact Or.inl rfl
          · exact (hy1_ne0 h).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩))
      rw [h, Finset.card_pair h01.ne.symm]
    have hdeg_x2' : G'.degree x₂ = G.degree x₂ - 2 := by
      have hsub : G'.neighborFinset x₂ = G.neighborFinset x₂ \ {x₀, y₁} := by
        ext u
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
          Finset.mem_insert, Finset.mem_singleton, hG'_adj]
        simp only [G₁, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
          Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
        constructor
        · rintro (⟨hadj, hnot⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · refine ⟨hadj, fun hu => hnot ?_⟩
            rcases hu with rfl | rfl
            · exact Or.inl (Or.inr ⟨trivial, rfl⟩)
            · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
          · exact (h20.ne h).elim
          · exact (hy1_ne2.symm h).elim
        · rintro ⟨hadj, hnot⟩
          refine Or.inl ⟨hadj, fun h => ?_⟩
          rcases h with (⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨_, h⟩)
          · exact h20.ne h
          · exact hnot (Or.inl h)
          · exact hy1_ne2.symm h
          · exact hnot (Or.inr h)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub]
      have hss : ({x₀, y₁} : Finset (Fin n)) ⊆ G.neighborFinset x₂ := by
        intro u hu; rw [SimpleGraph.mem_neighborFinset]
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact h20
        · rw [Finset.mem_singleton.mp hu']; exact hy1z.symm
      rw [Finset.card_sdiff_of_subset hss, SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pair hy1_ne0.symm]
    have hdeg_other : ∀ v : Fin n, v ≠ x₀ → v ≠ y₁ → v ≠ x₂ → G'.degree v = G.degree v := by
      intro v hv0 hvy1 hv2
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext u
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hG'_adj]
      simp only [G₁, SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact h
        · exact (hv0 h).elim
        · exact (hvy1 h).elim
      · intro h
        refine Or.inl ⟨h, fun hc => ?_⟩
        rcases hc with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hv0 h1
        · exact hv2 h1
        · exact hvy1 h1
        · exact hv2 h1
    have hdeg_x1' : G'.degree x₁ = 3 := by
      rw [hdeg_other x₁ h01.ne.symm h1y1.ne h12.ne, hd1]
    have hLW' : IsLamWei G' := by
      refine ⟨fun v => ?_, fun v hv u w hvu hvw hu hw => ?_⟩
      · by_cases h0 : v = x₀
        · subst h0; omega
        · by_cases h1 : v = y₁
          · subst h1; omega
          · by_cases h2 : v = x₂
            · subst h2; omega
            · rw [hdeg_other v h0 h1 h2]; exact hLW.1 v
      · by_cases hv0 : v = x₀
        · subst v
          have hux : u = y₁ := by
            rcases (hG'_adj x₀ u).mp hvu with h | ⟨_, rfl⟩ | ⟨h, _⟩
            · rw [(hN0_G1 u).mp h, hdeg_x1'] at hu; omega
            · rfl
            · exact (hy1_ne0.symm h).elim
          have hwx : w = y₁ := by
            rcases (hG'_adj x₀ w).mp hvw with h | ⟨_, rfl⟩ | ⟨h, _⟩
            · rw [(hN0_G1 w).mp h, hdeg_x1'] at hw; omega
            · rfl
            · exact (hy1_ne0.symm h).elim
          exact hux.trans hwx.symm
        · by_cases hvy1 : v = y₁
          · subst v
            have hux : u = x₀ := by
              rcases (hG'_adj y₁ u).mp hvu with h | ⟨h, _⟩ | ⟨_, rfl⟩
              · rw [(hNy1_G1 u).mp h, hdeg_x1'] at hu; omega
              · exact (hy1_ne0 h).elim
              · rfl
            have hwx : w = x₀ := by
              rcases (hG'_adj y₁ w).mp hvw with h | ⟨h, _⟩ | ⟨_, rfl⟩
              · rw [(hNy1_G1 w).mp h, hdeg_x1'] at hw; omega
              · exact (hy1_ne0 h).elim
              · rfl
            exact hux.trans hwx.symm
          · by_cases hv2 : v = x₂
            · subst v
              have h21' : G'.Adj x₂ x₁ := (hG'_adj x₂ x₁).mpr (Or.inl (SimpleGraph.deleteEdges_adj.mpr ⟨h12.symm, by
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
                  Prod.mk.injEq, Prod.swap_prod_mk]
                rintro ((⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨_, h⟩))
                · exact h20.ne h
                · exact h01.ne.symm h
                · exact hy1_ne2.symm h
                · exact h1y1.ne h⟩))
              obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hv h21'
              have hut : u = t := by
                rcases (hiff u).mp hvu with rfl | rfl
                · omega
                · rfl
              have hwt : w = t := by
                rcases (hiff w).mp hvw with rfl | rfl
                · omega
                · rfl
              exact hut.trans hwt.symm
            · rw [hdeg_other v hv0 hvy1 hv2] at hv
              have hvuG : G.Adj v u := by
                rcases (hG'_adj v u).mp hvu with h | ⟨h, _⟩ | ⟨h, _⟩
                · exact h.1
                · exact (hv0 h).elim
                · exact (hvy1 h).elim
              have hvwG : G.Adj v w := by
                rcases (hG'_adj v w).mp hvw with h | ⟨h, _⟩ | ⟨h, _⟩
                · exact h.1
                · exact (hv0 h).elim
                · exact (hvy1 h).elim
              have hu2 : u = x₂ := by
                by_contra hu2
                have hu0 : u ≠ x₀ := fun h => by subst u; exact hind v x₀ hvuG hv hd0
                have huy1 : u ≠ y₁ := fun h => by subst u; exact hind v y₁ hvuG hv hdy1
                rw [hdeg_other u hu0 huy1 hu2] at hu
                exact hind v u hvuG hv hu
              have hw2 : w = x₂ := by
                by_contra hw2
                have hw0 : w ≠ x₀ := fun h => by subst w; exact hind v x₀ hvwG hv hd0
                have hwy1 : w ≠ y₁ := fun h => by subst w; exact hind v y₁ hvwG hv hdy1
                rw [hdeg_other w hw0 hwy1 hw2] at hw
                exact hind v w hvwG hv hw
              exact hu2.trans hw2.symm
    have hG1_le_G : G₁ ≤ G := SimpleGraph.deleteEdges_le _
    have hiso1 : HasNoIsolated G₁ := by
      intro v
      by_cases h0 : v = x₀
      · subst h0; exact ⟨x₁, (hN0_G1 x₁).mpr rfl⟩
      · by_cases h1 : v = y₁
        · subst h1; exact ⟨x₁, (hNy1_G1 x₁).mpr rfl⟩
        · obtain ⟨u, hu⟩ := hasNoIsolated_of_two_le_degree hLW'.1 v
          rcases (hG'_adj v u).mp hu with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact ⟨u, h⟩
          · exact (h0 h).elim
          · exact (h1 h).elim
    have htd1 : totalDominationNumber G ≤ totalDominationNumber G₁ :=
      totalDominationNumber_anti hG1_le_G hiso1
    have htd2 : totalDominationNumber G₁ ≤ totalDominationNumber G' :=
      lamWei_lemma2_iv hy1_ne0.symm hN0_G1 hNy1_G1 hG'_adj
        (hasNoIsolated_of_two_le_degree hLW'.1)
    have hP2 := theorem_of_has_P2 hL6 ih G' hLW' ⟨x₀, y₁, (hG'_adj x₀ y₁).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hdeg_x0', hdeg_y1'⟩
    omega
  · rcases claim3 hL6 ih hLW hind hy1_ne0.symm (Ne.symm hzx2) hd0 hdy1 hN0 hNy1 with
      hdone | ⟨hdx2_3, _⟩ | ⟨hdz3, hz_all2⟩ | ⟨hdx2_3, _, _⟩ | ⟨hdx2_3, _, _, _⟩
    · exact hdone
    · omega
    · have hz_nadj_x2 : ¬G.Adj z x₂ := fun h => by have := hz_all2 x₂ h hy1_ne2.symm; omega
      obtain ⟨u₁, u₂, hu12, hu1_ney1, hu2_ney1, hzu1, hzu2, hNz⟩ :=
        exists_two_other_of_deg3 hdz3 hy1z.symm
      have hdu1 : G.degree u₁ = 2 := hz_all2 u₁ hzu1 hu1_ney1
      have hdu2 : G.degree u₂ = 2 := hz_all2 u₂ hzu2 hu2_ney1
      have hu1_ne0 : u₁ ≠ x₀ := fun h => by
        subst h; rcases (hN0 z).mp hzu1.symm with rfl | rfl
        · exact hz_ne1 rfl
        · exact hzx2 rfl
      have hu2_ne0 : u₂ ≠ x₀ := fun h => by
        subst h; rcases (hN0 z).mp hzu2.symm with rfl | rfl
        · exact hz_ne1 rfl
        · exact hzx2 rfl
      have hu1_ne1 : u₁ ≠ x₁ := fun h => by subst h; omega
      have hu2_ne1 : u₂ ≠ x₁ := fun h => by subst h; omega
      have hu1_ne2 : u₁ ≠ x₂ := fun h => by subst h; omega
      have hu2_ne2 : u₂ ≠ x₂ := fun h => by subst h; omega
      have hu1_nez : u₁ ≠ z := hzu1.ne.symm
      have hu2_nez : u₂ ≠ z := hzu2.ne.symm
      by_cases h1a : G.Adj u₁ x₂ <;> by_cases h2a : G.Adj u₂ x₂
      · have hNu1 : ∀ t, G.Adj u₁ t ↔ t = z ∨ t = x₂ := by
          obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdu1 hzu1.symm
          have : w = x₂ := by rcases (hiff x₂).mp h1a with rfl | rfl; exact (hzx2 rfl).elim; rfl
          subst this; exact hiff
        have hNu2 : ∀ t, G.Adj u₂ t ↔ t = z ∨ t = x₂ := by
          obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdu2 hzu2.symm
          have : w = x₂ := by rcases (hiff x₂).mp h2a with rfl | rfl; exact (hzx2 rfl).elim; rfl
          subst this; exact hiff
        let Q : Finset (Fin n) := {x₀, x₁, y₁, z, u₁, u₂}
        have hQ6 : Q.card = 6 := by
          simp only [Q]
          rw [Finset.card_insert_of_notMem (by simp [h01.ne, hy1_ne0.symm, hz_ne0.symm, hu1_ne0.symm, hu2_ne0.symm]),
              Finset.card_insert_of_notMem (by simp [h1y1.ne, hz_ne1.symm, hu1_ne1.symm, hu2_ne1.symm]),
              Finset.card_insert_of_notMem (by simp [hy1z.ne, hu1_ney1.symm, hu2_ney1.symm]),
              Finset.card_insert_of_notMem (by simp [hu1_nez.symm, hu2_nez.symm]),
              Finset.card_pair hu12]
        have hx2Q : x₂ ∉ Q := by simp [Q, h20.ne, h12.ne.symm, hy1_ne2.symm, Ne.symm hzx2, hu1_ne2.symm, hu2_ne2.symm]
        have hQ_to_x2 : ∀ t : Fin n, t ∉ Q → (∃ q ∈ Q, G.Adj t q) → t = x₂ := by
          intro t htQ ⟨q, hqQ, htq⟩
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hqQ
          rcases hqQ with rfl | rfl | rfl | rfl | rfl | rfl
          · rcases (hN0 t).mp htq.symm with rfl | rfl; simp [Q] at htQ; rfl
          · rcases (hN1 t).mp htq.symm with rfl | rfl | rfl
            · simp [Q] at htQ
            · rfl
            · simp [Q] at htQ
          · rcases (hNy1 t).mp htq.symm with rfl | rfl <;> simp [Q] at htQ
          · rcases (hNz t).mp htq.symm with rfl | rfl | rfl <;> simp [Q] at htQ
          · rcases (hNu1 t).mp htq.symm with rfl | rfl; simp [Q] at htQ; rfl
          · rcases (hNu2 t).mp htq.symm with rfl | rfl; simp [Q] at htQ; rfl
        have hsub_x2 : ({x₀, x₁, u₁, u₂} : Finset (Fin n)) ⊆ G.neighborFinset x₂ := by
          intro t ht; rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact h20
          · exact h12.symm
          · exact h1a.symm
          · exact h2a.symm
        have h4card : ({x₀, x₁, u₁, u₂} : Finset (Fin n)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [h01.ne, hu1_ne0.symm, hu2_ne0.symm]),
              Finset.card_insert_of_notMem (by simp [hu1_ne1.symm, hu2_ne1.symm]),
              Finset.card_pair hu12]
        by_cases hdx2_4 : G.degree x₂ = 4
        · have hNx2 : G.neighborFinset x₂ = {x₀, x₁, u₁, u₂} :=
            (Finset.eq_of_subset_of_card_le hsub_x2 (by
              rw [SimpleGraph.card_neighborFinset_eq_degree, hdx2_4, h4card])).symm
          refine close_of_closed_tds hconn (S := insert x₂ Q) (D := {x₁, y₁, z})
            ⟨x₂, by simp⟩ ?_ ?_ ?_
          · intro a ha b hab
            rcases Finset.mem_insert.mp ha with ha' | haQ
            · rw [ha'] at hab
              have hb : b ∈ ({x₀, x₁, u₁, u₂} : Finset (Fin n)) :=
                hNx2 ▸ (SimpleGraph.mem_neighborFinset G x₂ b).mpr hab
              simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl | rfl | rfl <;> simp [Q]
            · by_cases hbQ : b ∈ Q
              · exact Finset.mem_insert_of_mem hbQ
              · rw [hQ_to_x2 b hbQ ⟨a, haQ, hab.symm⟩]; exact Finset.mem_insert_self x₂ Q
          · intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hvQ
            · exact ⟨x₁, by simp, h12⟩
            · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hvQ
              rcases hvQ with rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨x₁, by simp, h01.symm⟩
              · exact ⟨y₁, by simp, h1y1.symm⟩
              · exact ⟨x₁, by simp, h1y1⟩
              · exact ⟨y₁, by simp, hy1z⟩
              · exact ⟨z, by simp, hzu1⟩
              · exact ⟨z, by simp, hzu2⟩
          · have hDle : ({x₁, y₁, z} : Finset (Fin n)).card ≤ 3 :=
              le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)
            rw [Finset.card_insert_of_notMem hx2Q, hQ6]; omega
        · have hdeg_x2_sub : (G.neighborFinset x₂ \ Q).card = G.degree x₂ - 4 := by
            have h := card_neighborFinset_sdiff_eq G x₂ Q {x₀, x₁, u₁, u₂} (fun t => by
              constructor
              · rintro ⟨hx2t, htQ⟩
                simp only [Q, Finset.mem_insert, Finset.mem_singleton] at htQ
                rcases htQ with rfl | rfl | rfl | rfl | rfl | rfl
                · simp
                · simp
                · rcases (hNy1 x₂).mp hx2t.symm with rfl | rfl
                  · exact (h12.ne.symm rfl).elim
                  · exact (hzx2 rfl).elim
                · exact (hz_nadj_x2 hx2t.symm).elim
                · simp
                · simp
              · intro ht
                refine ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp (hsub_x2 ht), ?_⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl | rfl | rfl <;> simp [Q])
            rw [h, h4card]
          have hDle : ({x₁, y₁, z} : Finset (Fin n)).card ≤ 3 :=
            le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)
          refine close_by_induce_attachZ ih hLW.1 hind (Q := Q) (A_raw := {x₂})
            (D₀ := {x₁, y₁, z}) (S_raw := {x₂}) (k := 3)
            ⟨x₂, by simp⟩ (by simp [hx2Q]) (by omega) (by omega) hDle ?_ ?_
            (fun t htQ h => by simp [hQ_to_x2 t htQ h]) (by simp) ?_ ?_ ?_
          · intro q hq
            simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨x₁, by simp, h01.symm⟩
            · exact ⟨y₁, by simp, h1y1.symm⟩
            · exact ⟨x₁, by simp, h1y1⟩
            · exact ⟨y₁, by simp, hy1z⟩
            · exact ⟨z, by simp, hzu1⟩
            · exact ⟨z, by simp, hzu2⟩
          · intro a ha; rw [Finset.mem_singleton.mp ha]; exact ⟨x₁, by simp, h12⟩
          · intro v _ hvS; rw [Finset.mem_singleton.mp hvS]; simp [hdeg_x2_sub]; omega
          · intro v _ hvS hv u w huQ hwQ hvu hvw _ _
            rw [Finset.mem_singleton.mp hvS] at hv hvu hvw
            simp only [Finset.mem_singleton, ↓reduceIte, hdeg_x2_sub] at hv
            have hcard1 : (G.neighborFinset x₂ \ Q).card = 1 := by omega
            have hu_m : u ∈ G.neighborFinset x₂ \ Q :=
              Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hvu, huQ⟩
            have hw_m : w ∈ G.neighborFinset x₂ \ Q :=
              Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hvw, hwQ⟩
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
            rw [hx, Finset.mem_singleton] at hu_m hw_m; exact hu_m.trans hw_m.symm
          · intro _ _ _ _ u w _ huS _ hwS _ _ _ _
            rw [Finset.mem_singleton.mp huS, Finset.mem_singleton.mp hwS]
      · exact claim4A_one_adj ih hLW hmin hind hconn h01 h12 h20 h1y1 hy1z hzu1 hzu2
          hd0 hd2_4 hdy1 hdu1 hdu2 hN0 hN1 hNy1 hNz hy1_ne0 hy1_ne2 hz_ne0 hz_ne1 hzx2
          hz_nadj_x2 hu12 hu1_ne0 hu2_ne0 hu1_ne1 hu2_ne1 hu1_ne2 hu2_ne2 hu1_ney1 hu2_ney1 h1a h2a
      · exact claim4A_one_adj ih hLW hmin hind hconn h01 h12 h20 h1y1 hy1z hzu2 hzu1
          hd0 hd2_4 hdy1 hdu2 hdu1 hN0 hN1 hNy1 (fun t => (hNz t).trans ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h), fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩) hy1_ne0 hy1_ne2
          hz_ne0 hz_ne1 hzx2 hz_nadj_x2 hu12.symm hu2_ne0 hu1_ne0 hu2_ne1 hu1_ne1 hu2_ne2 hu1_ne2
          hu2_ney1 hu1_ney1 h2a h1a
      · let P : Finset (Fin n) := {z, y₁, x₁, x₀}
        have hP4 : P.card = 4 := by
          simp only [P]
          rw [Finset.card_insert_of_notMem (by simp [hy1z.ne.symm, hz_ne1, hz_ne0]),
              Finset.card_insert_of_notMem (by simp [h1y1.ne.symm, hy1_ne0]),
              Finset.card_pair h01.ne.symm]
        have hu1P : u₁ ∉ P := by simp [P, hu1_nez, hu1_ney1, hu1_ne1, hu1_ne0]
        have hu2P : u₂ ∉ P := by simp [P, hu2_nez, hu2_ney1, hu2_ne1, hu2_ne0]
        have hx2P : x₂ ∉ P := by simp [P, Ne.symm hzx2, hy1_ne2.symm, h12.ne.symm, h20.ne]
        let E : Finset (Sym2 (Fin n)) := {s(u₁, x₂), s(u₂, x₂)}
        let G' := induceAddEdges G P E
        have hP_to_S : ∀ t : Fin n, t ∉ P → (∃ q ∈ P, G.Adj t q) → t ∈ ({u₁, u₂, x₂} : Finset (Fin n)) := by
          intro t htP ⟨q, hqP, htq⟩
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hqP
          rcases hqP with rfl | rfl | rfl | rfl
          · rcases (hNz t).mp htq.symm with rfl | rfl | rfl
            · simp [P] at htP
            · simp
            · simp
          · rcases (hNy1 t).mp htq.symm with rfl | rfl <;> simp [P] at htP
          · rcases (hN1 t).mp htq.symm with rfl | rfl | rfl
            · simp [P] at htP
            · simp
            · simp [P] at htP
          · rcases (hN0 t).mp htq.symm with rfl | rfl
            · simp [P] at htP
            · simp
        have hdeg_u1' : G'.degree ⟨u₁, hu1P⟩ = 2 := by
          have h := induceAddEdges_degree_sub_add G P E ⟨u₁, hu1P⟩ {z} {x₂}
            (fun t => by
              constructor
              · rintro ⟨hu1t, htP⟩
                simp only [P, Finset.mem_insert, Finset.mem_singleton] at htP
                rcases htP with rfl | rfl | rfl | rfl
                · simp
                · rcases (hNy1 u₁).mp hu1t.symm with rfl | rfl
                  · exact (hu1_ne1 rfl).elim
                  · exact (hu1_nez rfl).elim
                · rcases (hN1 u₁).mp hu1t.symm with rfl | rfl | rfl
                  · exact (hu1_ne0 rfl).elim
                  · exact (hu1_ne2 rfl).elim
                  · exact (hu1_ney1 rfl).elim
                · rcases (hN0 u₁).mp hu1t.symm with rfl | rfl
                  · exact (hu1_ne1 rfl).elim
                  · exact (hu1_ne2 rfl).elim
              · intro ht; rw [Finset.mem_singleton.mp ht]; exact ⟨hzu1.symm, by simp [P]⟩)
            (fun t => by
              simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
              constructor
              · rintro ⟨_, _, (⟨_, rfl⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)⟩
                · rfl
                · exact (hu1_ne2 h1).elim
                · exact (hu12 h1).elim
                · exact (hu1_ne2 h1).elim
              · rintro rfl; exact ⟨hx2P, hu1_ne2.symm, Or.inl (Or.inl ⟨trivial, rfl⟩)⟩)
            (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact h1a)
          rw [h, hdu1, Finset.card_singleton, Finset.card_singleton]
        have hdeg_u2' : G'.degree ⟨u₂, hu2P⟩ = 2 := by
          have h := induceAddEdges_degree_sub_add G P E ⟨u₂, hu2P⟩ {z} {x₂}
            (fun t => by
              constructor
              · rintro ⟨hu2t, htP⟩
                simp only [P, Finset.mem_insert, Finset.mem_singleton] at htP
                rcases htP with rfl | rfl | rfl | rfl
                · simp
                · rcases (hNy1 u₂).mp hu2t.symm with rfl | rfl
                  · exact (hu2_ne1 rfl).elim
                  · exact (hu2_nez rfl).elim
                · rcases (hN1 u₂).mp hu2t.symm with rfl | rfl | rfl
                  · exact (hu2_ne0 rfl).elim
                  · exact (hu2_ne2 rfl).elim
                  · exact (hu2_ney1 rfl).elim
                · rcases (hN0 u₂).mp hu2t.symm with rfl | rfl
                  · exact (hu2_ne1 rfl).elim
                  · exact (hu2_ne2 rfl).elim
              · intro ht; rw [Finset.mem_singleton.mp ht]; exact ⟨hzu2.symm, by simp [P]⟩)
            (fun t => by
              simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
              constructor
              · rintro ⟨_, _, (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, rfl⟩ | ⟨h1, _⟩)⟩
                · exact (hu12.symm h1).elim
                · exact (hu2_ne2 h1).elim
                · rfl
                · exact (hu2_ne2 h1).elim
              · rintro rfl; exact ⟨hx2P, hu2_ne2.symm, Or.inr (Or.inl ⟨trivial, rfl⟩)⟩)
            (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact h2a)
          rw [h, hdu2, Finset.card_singleton, Finset.card_singleton]
        have hdeg_x2' : G'.degree ⟨x₂, hx2P⟩ = G.degree x₂ := by
          have h := induceAddEdges_degree_sub_add G P E ⟨x₂, hx2P⟩ {x₁, x₀} {u₁, u₂}
            (fun t => by
              constructor
              · rintro ⟨hx2t, htP⟩
                simp only [P, Finset.mem_insert, Finset.mem_singleton] at htP
                rcases htP with rfl | rfl | rfl | rfl
                · exact (hz_nadj_x2 hx2t.symm).elim
                · rcases (hNy1 x₂).mp hx2t.symm with rfl | rfl
                  · exact (h12.ne.symm rfl).elim
                  · exact (hzx2 rfl).elim
                · simp
                · simp
              · intro ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact ⟨h12.symm, by simp [P]⟩
                · exact ⟨h20, by simp [P]⟩)
            (fun t => by
              simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
              constructor
              · rintro ⟨_, _, (⟨h1, _⟩ | ⟨_, rfl⟩) | (⟨h1, _⟩ | ⟨_, rfl⟩)⟩
                · exact (hu1_ne2.symm h1).elim
                · exact Or.inl rfl
                · exact (hu2_ne2.symm h1).elim
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨hu1P, hu1_ne2, Or.inl (Or.inr ⟨trivial, rfl⟩)⟩
                · exact ⟨hu2P, hu2_ne2, Or.inr (Or.inr ⟨trivial, rfl⟩)⟩)
            (fun t ht => by
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact fun h => h1a h.symm
              · rw [Finset.mem_singleton.mp ht']; exact fun h => h2a h.symm)
          change G'.degree ⟨x₂, hx2P⟩ = _ at h; dsimp only at h; rw [h, Finset.card_pair h01.ne.symm, Finset.card_pair hu12]; omega
        have hdeg_all : ∀ v : {x : Fin n // x ∉ P}, G'.degree v = G.degree v.1 := by
          intro v
          by_cases h1 : v.1 = u₁
          · have : v = ⟨u₁, hu1P⟩ := Subtype.ext h1; rw [this, hdeg_u1', hdu1]
          · by_cases h2 : v.1 = u₂
            · have : v = ⟨u₂, hu2P⟩ := Subtype.ext h2; rw [this, hdeg_u2', hdu2]
            · by_cases h3 : v.1 = x₂
              · have : v = ⟨x₂, hx2P⟩ := Subtype.ext h3; rw [this, hdeg_x2']
              · exact induceAddEdges_degree_eq G P E v
                  (fun q hq hadj => by
                    have := hP_to_S v.1 v.2 ⟨q, hq, hadj⟩
                    simp [h1, h2, h3] at this)
                  (fun e he hv => by
                    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
                    rcases he with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
                    · exact h1 rfl
                    · exact h3 rfl
                    · exact h2 rfl
                    · exact h3 rfl)
        have hLW' : IsLamWei G' := by
          refine ⟨fun v => by rw [hdeg_all]; exact hLW.1 v.1, fun v hv u _ hvu _ hu _ => ?_⟩
          rw [hdeg_all] at hv hu
          rcases hvu with hG | ⟨_, hE⟩
          · exact (hind v.1 u.1 hG hv hu).elim
          · simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
            rcases hE with (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)
            · rw [h] at hu; omega
            · rw [h] at hv; omega
            · rw [h] at hu; omega
            · rw [h] at hv; omega
        exact close_by_fourPath ih hy1z.symm h1y1.symm h01.symm hP4 E (fun a b _ hE => by
          simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
          rcases hE with (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩)
          · exact Or.inl ⟨ha ▸ hzu1, hb ▸ h20.symm⟩
          · exact Or.inr ⟨ha ▸ h20.symm, hb ▸ hzu1⟩
          · exact Or.inl ⟨ha ▸ hzu2, hb ▸ h20.symm⟩
          · exact Or.inr ⟨ha ▸ h20.symm, hb ▸ hzu2⟩) hLW'
    · omega
    · omega

/-- Claim 4 subcase: `d(x₀) = 2`, `d(x₁) = d(x₂) = 3`, `y₁ ≠ y₂`, `d(y₁) ≥ 3`, `d(y₂) ≥ 3`. -/
private lemma claim4_both_ge3 {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G) (hconn : G.Connected)
    {x₀ x₁ x₂ y₁ y₂ : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h20 : G.Adj x₂ x₀)
    (hd0 : G.degree x₀ = 2) (hd1 : G.degree x₁ = 3) (hd2 : G.degree x₂ = 3)
    (hN0 : ∀ u, G.Adj x₀ u ↔ u = x₁ ∨ u = x₂)
    (hy1_ne0 : y₁ ≠ x₀) (hy1_ne2 : y₁ ≠ x₂) (h1y1 : G.Adj x₁ y₁)
    (hN1 : ∀ u, G.Adj x₁ u ↔ u = x₀ ∨ u = x₂ ∨ u = y₁)
    (hy2_ne0 : y₂ ≠ x₀) (hy2_ne1 : y₂ ≠ x₁) (h2y2 : G.Adj x₂ y₂)
    (hN2 : ∀ u, G.Adj x₂ u ↔ u = x₀ ∨ u = x₁ ∨ u = y₂)
    (hy12 : y₁ ≠ y₂) (hdy1 : G.degree y₁ ≠ 2) (hdy2 : G.degree y₂ ≠ 2) :
    2 * totalDominationNumber G ≤ n := by
  have hdy1_ge3 : 3 ≤ G.degree y₁ := by have := hLW.1 y₁; omega
  have hdy2_ge3 : 3 ≤ G.degree y₂ := by have := hLW.1 y₂; omega
  have hy1_spec : G.degree y₁ = 3 ∧ ∀ u, G.Adj y₁ u → u ≠ x₁ → G.degree u = 2 := by
    rcases claim1 hLW hmin hind h1y1 (by omega) hdy1_ge3 with ⟨_, hA⟩ | hB | ⟨_, _, w, h1w, hy1w, _⟩
    · have := hA x₂ h12 hy1_ne2.symm; omega
    · exact hB
    · rcases (hN1 w).mp h1w with rfl | rfl | rfl
      · rcases (hN0 y₁).mp hy1w.symm with rfl | rfl
        · exact (h1y1.ne rfl).elim
        · exact (hy1_ne2 rfl).elim
      · omega
      · exact (hy1w.ne rfl).elim
  have hy2_spec : G.degree y₂ = 3 ∧ ∀ u, G.Adj y₂ u → u ≠ x₂ → G.degree u = 2 := by
    rcases claim1 hLW hmin hind h2y2 (by omega) hdy2_ge3 with ⟨_, hA⟩ | hB | ⟨_, _, w, h2w, hy2w, _⟩
    · have := hA x₁ h12.symm hy2_ne1.symm; omega
    · exact hB
    · rcases (hN2 w).mp h2w with rfl | rfl | rfl
      · rcases (hN0 y₂).mp hy2w.symm with rfl | rfl
        · exact (hy2_ne1 rfl).elim
        · exact (h2y2.ne rfl).elim
      · omega
      · exact (hy2w.ne rfl).elim
  have hy12_nadj : ¬G.Adj y₁ y₂ := fun h => by have := hy1_spec.2 y₂ h hy2_ne1; omega
  obtain ⟨u₁, v₁, huv1, hu1_ne1, hv1_ne1, hy1u1, hy1v1, hNy1⟩ :=
    exists_two_other_of_deg3 hy1_spec.1 h1y1.symm
  obtain ⟨u₂, v₂, huv2, hu2_ne2, hv2_ne2, hy2u2, hy2v2, hNy2⟩ :=
    exists_two_other_of_deg3 hy2_spec.1 h2y2.symm
  have hdu1 : G.degree u₁ = 2 := hy1_spec.2 u₁ hy1u1 hu1_ne1
  have hdv1 : G.degree v₁ = 2 := hy1_spec.2 v₁ hy1v1 hv1_ne1
  have hdu2 : G.degree u₂ = 2 := hy2_spec.2 u₂ hy2u2 hu2_ne2
  have hdv2 : G.degree v₂ = 2 := hy2_spec.2 v₂ hy2v2 hv2_ne2
  have hu1_ne0 : u₁ ≠ x₀ := fun h => by
    subst h; rcases (hN0 y₁).mp hy1u1.symm with rfl | rfl
    · exact h1y1.ne rfl
    · exact hy1_ne2 rfl
  have hv1_ne0 : v₁ ≠ x₀ := fun h => by
    subst h; rcases (hN0 y₁).mp hy1v1.symm with rfl | rfl
    · exact h1y1.ne rfl
    · exact hy1_ne2 rfl
  have hu1_ne2 : u₁ ≠ x₂ := fun h => by subst h; omega
  have hv1_ne2 : v₁ ≠ x₂ := fun h => by subst h; omega
  have hu1_ney1 : u₁ ≠ y₁ := hy1u1.ne.symm
  have hv1_ney1 : v₁ ≠ y₁ := hy1v1.ne.symm
  have hu1_ney2 : u₁ ≠ y₂ := fun h => by subst h; omega
  have hv1_ney2 : v₁ ≠ y₂ := fun h => by subst h; omega
  have hoverlap1 : ∀ (a b c : Fin n),
      a ≠ b → a ≠ c → b ≠ c →
      G.degree a = 2 → G.degree b = 2 → G.degree c = 2 →
      (∀ t, G.Adj y₁ t ↔ t = x₁ ∨ t = a ∨ t = b) →
      (∀ t, G.Adj y₂ t ↔ t = x₂ ∨ t = a ∨ t = c) →
      2 * totalDominationNumber G ≤ n := by
    intro a b c hab hac hbc hda hdb hdc hNy1' hNy2'
    have hy1a : G.Adj y₁ a := (hNy1' a).mpr (Or.inr (Or.inl rfl))
    have hy1b : G.Adj y₁ b := (hNy1' b).mpr (Or.inr (Or.inr rfl))
    have hy2a : G.Adj y₂ a := (hNy2' a).mpr (Or.inr (Or.inl rfl))
    have hy2c : G.Adj y₂ c := (hNy2' c).mpr (Or.inr (Or.inr rfl))
    have hNa : ∀ t, G.Adj a t ↔ t = y₁ ∨ t = y₂ := by
      obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hda hy1a.symm
      have : w = y₂ := by rcases (hiff y₂).mp hy2a.symm with rfl | rfl; exact (hy12 rfl).elim; rfl
      subst this; exact hiff
    have ha_ne0 : a ≠ x₀ := fun h => by
      subst h; rcases (hN0 y₁).mp hy1a.symm with rfl | rfl
      · exact h1y1.ne rfl
      · exact hy1_ne2 rfl
    have ha_ne1 : a ≠ x₁ := fun h => by subst h; omega
    have ha_ne2 : a ≠ x₂ := fun h => by subst h; omega
    have hb_ne0 : b ≠ x₀ := fun h => by
      subst h; rcases (hN0 y₁).mp hy1b.symm with rfl | rfl
      · exact h1y1.ne rfl
      · exact hy1_ne2 rfl
    have hc_ne0 : c ≠ x₀ := fun h => by
      subst h; rcases (hN0 y₂).mp hy2c.symm with rfl | rfl
      · exact hy2_ne1 rfl
      · exact h2y2.ne rfl
    let Q₆ : Finset (Fin n) := {x₀, x₁, x₂, y₁, y₂, a}
    have hQ6 : Q₆.card = 6 := by
      simp only [Q₆]
      rw [Finset.card_insert_of_notMem (by simp [h01.ne, h20.ne.symm, hy1_ne0.symm, hy2_ne0.symm, ha_ne0.symm]),
          Finset.card_insert_of_notMem (by simp [h12.ne, h1y1.ne, hy2_ne1.symm, ha_ne1.symm]),
          Finset.card_insert_of_notMem (by simp [hy1_ne2.symm, h2y2.ne, ha_ne2.symm]),
          Finset.card_insert_of_notMem (by simp [hy12, hy1a.ne]),
          Finset.card_pair hy2a.ne]
    have hbQ : b ∉ Q₆ := by
      simp only [Q₆, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hb_ne0, fun h => by subst h; omega, fun h => by subst h; omega,
        hy1b.ne.symm, fun h => by subst h; omega, hab.symm⟩
    have hcQ : c ∉ Q₆ := by
      simp only [Q₆, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hc_ne0, fun h => by subst h; omega, fun h => by subst h; omega,
        fun h => by subst h; omega, hy2c.ne.symm, hac.symm⟩
    have hQ6_to_bc : ∀ t : Fin n, t ∉ Q₆ → (∃ q ∈ Q₆, G.Adj t q) → t = b ∨ t = c := by
      intro t htQ ⟨q, hqQ, htq⟩
      simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hqQ
      rcases hqQ with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases (hN0 t).mp htq.symm with rfl | rfl <;> simp [Q₆] at htQ
      · rcases (hN1 t).mp htq.symm with rfl | rfl | rfl <;> simp [Q₆] at htQ
      · rcases (hN2 t).mp htq.symm with rfl | rfl | rfl <;> simp [Q₆] at htQ
      · rcases (hNy1' t).mp htq.symm with rfl | rfl | rfl
        · simp [Q₆] at htQ
        · simp [Q₆] at htQ
        · exact Or.inl rfl
      · rcases (hNy2' t).mp htq.symm with rfl | rfl | rfl
        · simp [Q₆] at htQ
        · simp [Q₆] at htQ
        · exact Or.inr rfl
      · rcases (hNa t).mp htq.symm with rfl | rfl <;> simp [Q₆] at htQ
    let E : Finset (Sym2 (Fin n)) := {s(b, c)}
    let G' := induceAddEdges G Q₆ E
    have hbc_nadj : ¬G.Adj b c := fun h => hind b c h hdb hdc
    have hdeg_b' : G'.degree ⟨b, hbQ⟩ = 2 := by
      have h := induceAddEdges_degree_sub_add G Q₆ E ⟨b, hbQ⟩ {y₁} {c}
        (fun t => by
          constructor
          · rintro ⟨hbt, htQ⟩
            simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at htQ
            rcases htQ with ht | ht | ht | ht | ht | ht
            · rw [ht] at hbt; exact (hind b x₀ hbt hdb hd0).elim
            · rw [ht] at hbt; rcases (hN1 b).mp hbt.symm with h | h | h
              · exact (hb_ne0 h).elim
              · exact (hbQ (by simp [Q₆, h])).elim
              · exact (hbQ (by simp [Q₆, h])).elim
            · rw [ht] at hbt; rcases (hN2 b).mp hbt.symm with h | h | h
              · exact (hb_ne0 h).elim
              · exact (hbQ (by simp [Q₆, h])).elim
              · exact (hbQ (by simp [Q₆, h])).elim
            · rw [ht]; simp
            · rw [ht] at hbt; rcases (hNy2' b).mp hbt.symm with h | h | h
              · exact (hbQ (by simp [Q₆, h])).elim
              · exact (hab.symm h).elim
              · exact (hbc h).elim
            · rw [ht] at hbt; exact (hind b a hbt hdb hda).elim
          · intro ht; rw [Finset.mem_singleton.mp ht]; exact ⟨hy1b.symm, by simp [Q₆]⟩)
        (fun t => by
          simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
          constructor
          · rintro ⟨_, _, ⟨_, rfl⟩ | ⟨h1, _⟩⟩; rfl; exact (hbc h1).elim
          · rintro rfl; exact ⟨hcQ, hbc.symm, Or.inl ⟨trivial, rfl⟩⟩)
        (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact hbc_nadj)
      rw [h, hdb, Finset.card_singleton, Finset.card_singleton]
    have hdeg_c' : G'.degree ⟨c, hcQ⟩ = 2 := by
      have h := induceAddEdges_degree_sub_add G Q₆ E ⟨c, hcQ⟩ {y₂} {b}
        (fun t => by
          constructor
          · rintro ⟨hct, htQ⟩
            simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at htQ
            rcases htQ with ht | ht | ht | ht | ht | ht
            · rw [ht] at hct; exact (hind c x₀ hct hdc hd0).elim
            · rw [ht] at hct; rcases (hN1 c).mp hct.symm with h | h | h
              · exact (hc_ne0 h).elim
              · exact (hcQ (by simp [Q₆, h])).elim
              · exact (hcQ (by simp [Q₆, h])).elim
            · rw [ht] at hct; rcases (hN2 c).mp hct.symm with h | h | h
              · exact (hc_ne0 h).elim
              · exact (hcQ (by simp [Q₆, h])).elim
              · exact (hcQ (by simp [Q₆, h])).elim
            · rw [ht] at hct; rcases (hNy1' c).mp hct.symm with h | h | h
              · exact (hcQ (by simp [Q₆, h])).elim
              · exact (hac.symm h).elim
              · exact (hbc.symm h).elim
            · rw [ht]; simp
            · rw [ht] at hct; exact (hind c a hct hdc hda).elim
          · intro ht; rw [Finset.mem_singleton.mp ht]; exact ⟨hy2c.symm, by simp [Q₆]⟩)
        (fun t => by
          simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
          constructor
          · rintro ⟨_, _, ⟨h1, _⟩ | ⟨_, rfl⟩⟩; exact (hbc.symm h1).elim; rfl
          · rintro rfl; exact ⟨hbQ, hbc, Or.inr ⟨trivial, rfl⟩⟩)
        (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact fun h => hbc_nadj h.symm)
      rw [h, hdc, Finset.card_singleton, Finset.card_singleton]
    have hdeg_all : ∀ v : {x : Fin n // x ∉ Q₆}, G'.degree v = G.degree v.1 := by
      intro v
      by_cases h1 : v.1 = b
      · have : v = ⟨b, hbQ⟩ := Subtype.ext h1; rw [this, hdeg_b', hdb]
      · by_cases h2 : v.1 = c
        · have : v = ⟨c, hcQ⟩ := Subtype.ext h2; rw [this, hdeg_c', hdc]
        · exact induceAddEdges_degree_eq G Q₆ E v
            (fun q hq hadj => by
              rcases hQ6_to_bc v.1 v.2 ⟨q, hq, hadj⟩ with rfl | rfl
              · exact h1 rfl
              · exact h2 rfl)
            (fun e he hv => by
              rw [Finset.mem_singleton.mp he] at hv
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact h1 rfl
              · exact h2 rfl)
    have hLW' : IsLamWei G' := by
      refine ⟨fun v => by rw [hdeg_all]; exact hLW.1 v.1, fun v hv u w hvu hvw hu hw => ?_⟩
      rw [hdeg_all] at hv hu hw
      have hvu_E : s(v.1, u.1) ∈ E := by
        rcases hvu with hG | ⟨_, hE⟩
        · exact (hind v.1 u.1 hG hv hu).elim
        · exact hE
      have hvw_E : s(v.1, w.1) ∈ E := by
        rcases hvw with hG | ⟨_, hE⟩
        · exact (hind v.1 w.1 hG hv hw).elim
        · exact hE
      simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hvu_E hvw_E
      apply Subtype.ext
      rcases hvu_E with ⟨hv1, hu1⟩ | ⟨hv1, hu1⟩ <;> rcases hvw_E with ⟨hv2, hw2⟩ | ⟨hv2, hw2⟩
      · exact hu1.trans hw2.symm
      · exact (hbc (hv1.symm.trans hv2)).elim
      · exact (hbc (hv2.symm.trans hv1)).elim
      · exact hu1.trans hw2.symm
    refine close_by_block ih G' ⟨x₀, by simp [Q₆]⟩ hLW' (k := 3) (by omega) ?_
    refine totalDominationNumber_le_of_blockReduction (hasNoIsolated_of_two_le_degree hLW'.1)
      (fun D' hD' => ?_)
    by_cases hbD : ⟨b, hbQ⟩ ∈ D'
    · refine ⟨{x₂, y₁, y₂}, le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1), ?_⟩
      intro v
      by_cases hvQ : v ∈ Q₆
      · simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hvQ
        rcases hvQ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨x₂, Finset.mem_union_right _ (by simp), h20⟩
        · exact ⟨x₂, Finset.mem_union_right _ (by simp), h12.symm⟩
        · exact ⟨y₂, Finset.mem_union_right _ (by simp), h2y2.symm⟩
        · exact ⟨b, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨b, hbQ⟩, hbD, rfl⟩), hy1b.symm⟩
        · exact ⟨x₂, Finset.mem_union_right _ (by simp), h2y2⟩
        · exact ⟨y₁, Finset.mem_union_right _ (by simp), hy1a⟩
      · by_cases hvb : v = b
        · subst hvb; exact ⟨y₁, Finset.mem_union_right _ (by simp), hy1b⟩
        · by_cases hvc : v = c
          · subst hvc; exact ⟨y₂, Finset.mem_union_right _ (by simp), hy2c⟩
          · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
            rcases hd'v with hG | ⟨_, hE⟩
            · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
            · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
              rcases hE with ⟨_, h⟩ | ⟨_, h⟩
              · exact (hvc h).elim
              · exact (hvb h).elim
    · by_cases hcD : ⟨c, hcQ⟩ ∈ D'
      · refine ⟨{x₁, y₁, y₂}, le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1), ?_⟩
        intro v
        by_cases hvQ : v ∈ Q₆
        · simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hvQ
          rcases hvQ with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨x₁, Finset.mem_union_right _ (by simp), h01.symm⟩
          · exact ⟨y₁, Finset.mem_union_right _ (by simp), h1y1.symm⟩
          · exact ⟨x₁, Finset.mem_union_right _ (by simp), h12⟩
          · exact ⟨x₁, Finset.mem_union_right _ (by simp), h1y1⟩
          · exact ⟨c, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨c, hcQ⟩, hcD, rfl⟩), hy2c.symm⟩
          · exact ⟨y₁, Finset.mem_union_right _ (by simp), hy1a⟩
        · by_cases hvb : v = b
          · subst hvb; exact ⟨y₁, Finset.mem_union_right _ (by simp), hy1b⟩
          · by_cases hvc : v = c
            · subst hvc; exact ⟨y₂, Finset.mem_union_right _ (by simp), hy2c⟩
            · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
              rcases hd'v with hG | ⟨_, hE⟩
              · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
              · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
                rcases hE with ⟨_, h⟩ | ⟨_, h⟩
                · exact (hvc h).elim
                · exact (hvb h).elim
      · refine ⟨{x₁, x₂, y₁}, le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1), ?_⟩
        intro v
        by_cases hvQ : v ∈ Q₆
        · simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hvQ
          rcases hvQ with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨x₁, Finset.mem_union_right _ (by simp), h01.symm⟩
          · exact ⟨x₂, Finset.mem_union_right _ (by simp), h12.symm⟩
          · exact ⟨x₁, Finset.mem_union_right _ (by simp), h12⟩
          · exact ⟨x₁, Finset.mem_union_right _ (by simp), h1y1⟩
          · exact ⟨x₂, Finset.mem_union_right _ (by simp), h2y2⟩
          · exact ⟨y₁, Finset.mem_union_right _ (by simp), hy1a⟩
        · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
          rcases hd'v with hG | ⟨_, hE⟩
          · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
          · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
            rcases hE with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hbD ((Subtype.ext h1 : d' = ⟨b, hbQ⟩) ▸ hd')).elim
            · exact (hcD ((Subtype.ext h1 : d' = ⟨c, hcQ⟩) ▸ hd')).elim
  have hoverlap2 : (∀ t, G.Adj y₂ t ↔ t = x₂ ∨ t = u₁ ∨ t = v₁) →
      2 * totalDominationNumber G ≤ n := by
    intro hNy2'
    have hy2u1 : G.Adj y₂ u₁ := (hNy2' u₁).mpr (Or.inr (Or.inl rfl))
    have hy2v1 : G.Adj y₂ v₁ := (hNy2' v₁).mpr (Or.inr (Or.inr rfl))
    have hNu1 : ∀ t, G.Adj u₁ t ↔ t = y₁ ∨ t = y₂ := by
      obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdu1 hy1u1.symm
      have : w = y₂ := by rcases (hiff y₂).mp hy2u1.symm with rfl | rfl; exact (hy12 rfl).elim; rfl
      subst this; exact hiff
    have hNv1 : ∀ t, G.Adj v₁ t ↔ t = y₁ ∨ t = y₂ := by
      obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdv1 hy1v1.symm
      have : w = y₂ := by rcases (hiff y₂).mp hy2v1.symm with rfl | rfl; exact (hy12 rfl).elim; rfl
      subst this; exact hiff
    let S : Finset (Fin n) := {x₀, x₁, x₂, y₁, y₂, u₁, v₁}
    have hS7 : S.card = 7 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem (by simp [h01.ne, h20.ne.symm, hy1_ne0.symm, hy2_ne0.symm, hu1_ne0.symm, hv1_ne0.symm]),
          Finset.card_insert_of_notMem (by simp [h12.ne, h1y1.ne, hy2_ne1.symm, hu1_ne1.symm, hv1_ne1.symm]),
          Finset.card_insert_of_notMem (by simp [hy1_ne2.symm, h2y2.ne, hu1_ne2.symm, hv1_ne2.symm]),
          Finset.card_insert_of_notMem (by simp [hy12, hu1_ney1.symm, hv1_ney1.symm]),
          Finset.card_insert_of_notMem (by simp [hu1_ney2.symm, hv1_ney2.symm]),
          Finset.card_pair huv1]
    have hDle : ({x₁, x₂, y₁} : Finset (Fin n)).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)
    refine close_of_closed_tds hconn (S := S) (D := {x₁, x₂, y₁}) ⟨x₀, by simp [S]⟩ ?_ ?_ (by omega)
    · intro p hp q hpq
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases (hN0 q).mp hpq with rfl | rfl <;> simp [S]
      · rcases (hN1 q).mp hpq with rfl | rfl | rfl <;> simp [S]
      · rcases (hN2 q).mp hpq with rfl | rfl | rfl <;> simp [S]
      · rcases (hNy1 q).mp hpq with rfl | rfl | rfl <;> simp [S]
      · rcases (hNy2' q).mp hpq with rfl | rfl | rfl <;> simp [S]
      · rcases (hNu1 q).mp hpq with rfl | rfl <;> simp [S]
      · rcases (hNv1 q).mp hpq with rfl | rfl <;> simp [S]
    · intro v hv
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨x₁, by simp, h01.symm⟩
      · exact ⟨x₂, by simp, h12.symm⟩
      · exact ⟨x₁, by simp, h12⟩
      · exact ⟨x₁, by simp, h1y1⟩
      · exact ⟨x₂, by simp, h2y2⟩
      · exact ⟨y₁, by simp, hy1u1⟩
      · exact ⟨y₁, by simp, hy1v1⟩
  by_cases h11 : u₁ = u₂
  · subst h11
    by_cases h22 : v₁ = v₂
    · subst h22; exact hoverlap2 hNy2
    · exact hoverlap1 u₁ v₁ v₂ huv1 huv2 h22 hdu1 hdv1 hdv2 hNy1 hNy2
  · by_cases h12' : u₁ = v₂
    · subst h12'
      by_cases h21 : v₁ = u₂
      · subst h21; exact hoverlap2 (fun t => (hNy2 t).trans ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h), fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩)
      · exact hoverlap1 u₁ v₁ u₂ huv1 huv2.symm h21 hdu1 hdv1 hdu2 hNy1 (fun t => (hNy2 t).trans ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h), fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩)
    · by_cases h21 : v₁ = u₂
      · subst h21
        exact hoverlap1 v₁ u₁ v₂ huv1.symm huv2 h12' hdv1 hdu1 hdv2
          (fun t => (hNy1 t).trans ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h), fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩) hNy2
      · by_cases h22 : v₁ = v₂
        · subst h22
          exact hoverlap1 v₁ u₁ u₂ huv1.symm huv2.symm h11 hdv1 hdu1 hdu2
            (fun t => (hNy1 t).trans ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h), fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩) (fun t => (hNy2 t).trans ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h), fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩)
        · let P : Finset (Fin n) := {y₁, x₁, x₀, x₂}
          have hP4 : P.card = 4 := by
            simp only [P]
            rw [Finset.card_insert_of_notMem (by simp [h1y1.ne.symm, hy1_ne0, hy1_ne2]),
                Finset.card_insert_of_notMem (by simp [h01.ne.symm, h12.ne]),
                Finset.card_pair h20.ne.symm]
          have hu1P : u₁ ∉ P := by simp [P, hu1_ney1, hu1_ne1, hu1_ne0, hu1_ne2]
          have hv1P : v₁ ∉ P := by simp [P, hv1_ney1, hv1_ne1, hv1_ne0, hv1_ne2]
          have hy2P : y₂ ∉ P := by simp [P, Ne.symm hy12, hy2_ne1, hy2_ne0, h2y2.ne.symm]
          have hu1_nadj_y2 : ¬G.Adj u₁ y₂ := fun h => by
            rcases (hNy2 u₁).mp h.symm with rfl | rfl | rfl
            · exact hu1_ne2 rfl
            · exact h11 rfl
            · exact h12' rfl
          have hv1_nadj_y2 : ¬G.Adj v₁ y₂ := fun h => by
            rcases (hNy2 v₁).mp h.symm with rfl | rfl | rfl
            · exact hv1_ne2 rfl
            · exact h21 rfl
            · exact h22 rfl
          let E : Finset (Sym2 (Fin n)) := {s(u₁, y₂), s(v₁, y₂)}
          let G' := induceAddEdges G P E
          have hP_to_S : ∀ t : Fin n, t ∉ P → (∃ q ∈ P, G.Adj t q) → t ∈ ({u₁, v₁, y₂} : Finset (Fin n)) := by
            intro t htP ⟨q, hqP, htq⟩
            simp only [P, Finset.mem_insert, Finset.mem_singleton] at hqP
            rcases hqP with rfl | rfl | rfl | rfl
            · rcases (hNy1 t).mp htq.symm with rfl | rfl | rfl
              · simp [P] at htP
              · simp
              · simp
            · rcases (hN1 t).mp htq.symm with rfl | rfl | rfl <;> simp [P] at htP
            · rcases (hN0 t).mp htq.symm with rfl | rfl <;> simp [P] at htP
            · rcases (hN2 t).mp htq.symm with rfl | rfl | rfl
              · simp [P] at htP
              · simp [P] at htP
              · simp
          have hdeg_u1' : G'.degree ⟨u₁, hu1P⟩ = 2 := by
            have h := induceAddEdges_degree_sub_add G P E ⟨u₁, hu1P⟩ {y₁} {y₂}
              (fun t => by
                constructor
                · rintro ⟨hu1t, htP⟩
                  simp only [P, Finset.mem_insert, Finset.mem_singleton] at htP
                  rcases htP with ht | ht | ht | ht
                  · rw [ht]; simp
                  · rw [ht] at hu1t; rcases (hN1 u₁).mp hu1t.symm with h | h | h
                    · exact (hu1_ne0 h).elim
                    · exact (hu1_ne2 h).elim
                    · exact (hu1_ney1 h).elim
                  · rw [ht] at hu1t; exact (hind u₁ x₀ hu1t hdu1 hd0).elim
                  · rw [ht] at hu1t; rcases (hN2 u₁).mp hu1t.symm with h | h | h
                    · exact (hu1_ne0 h).elim
                    · exact (hu1_ne1 h).elim
                    · exact (hu1_ney2 h).elim
                · intro ht; rw [Finset.mem_singleton.mp ht]; exact ⟨hy1u1.symm, by simp [P]⟩)
              (fun t => by
                simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
                constructor
                · rintro ⟨_, _, (⟨_, rfl⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)⟩
                  · rfl
                  · exact (hu1_ney2 h1).elim
                  · exact (huv1 h1).elim
                  · exact (hu1_ney2 h1).elim
                · rintro rfl; exact ⟨hy2P, hu1_ney2.symm, Or.inl (Or.inl ⟨trivial, rfl⟩)⟩)
              (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact hu1_nadj_y2)
            rw [h, hdu1, Finset.card_singleton, Finset.card_singleton]
          have hdeg_v1' : G'.degree ⟨v₁, hv1P⟩ = 2 := by
            have h := induceAddEdges_degree_sub_add G P E ⟨v₁, hv1P⟩ {y₁} {y₂}
              (fun t => by
                constructor
                · rintro ⟨hv1t, htP⟩
                  simp only [P, Finset.mem_insert, Finset.mem_singleton] at htP
                  rcases htP with ht | ht | ht | ht
                  · rw [ht]; simp
                  · rw [ht] at hv1t; rcases (hN1 v₁).mp hv1t.symm with h | h | h
                    · exact (hv1_ne0 h).elim
                    · exact (hv1_ne2 h).elim
                    · exact (hv1_ney1 h).elim
                  · rw [ht] at hv1t; exact (hind v₁ x₀ hv1t hdv1 hd0).elim
                  · rw [ht] at hv1t; rcases (hN2 v₁).mp hv1t.symm with h | h | h
                    · exact (hv1_ne0 h).elim
                    · exact (hv1_ne1 h).elim
                    · exact (hv1_ney2 h).elim
                · intro ht; rw [Finset.mem_singleton.mp ht]; exact ⟨hy1v1.symm, by simp [P]⟩)
              (fun t => by
                simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
                constructor
                · rintro ⟨_, _, (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨_, rfl⟩ | ⟨h1, _⟩)⟩
                  · exact (huv1.symm h1).elim
                  · exact (hv1_ney2 h1).elim
                  · rfl
                  · exact (hv1_ney2 h1).elim
                · rintro rfl; exact ⟨hy2P, hv1_ney2.symm, Or.inr (Or.inl ⟨trivial, rfl⟩)⟩)
              (fun t ht => by rw [Finset.mem_singleton.mp ht]; exact hv1_nadj_y2)
            rw [h, hdv1, Finset.card_singleton, Finset.card_singleton]
          have hdeg_y2' : G'.degree ⟨y₂, hy2P⟩ = 4 := by
            have h := induceAddEdges_degree_sub_add G P E ⟨y₂, hy2P⟩ {x₂} {u₁, v₁}
              (fun t => by
                constructor
                · rintro ⟨hy2t, htP⟩
                  simp only [P, Finset.mem_insert, Finset.mem_singleton] at htP
                  rcases htP with rfl | rfl | rfl | rfl
                  · exact (hy12_nadj hy2t.symm).elim
                  · rcases (hN1 y₂).mp hy2t.symm with h | h | h
                    · exact (hy2_ne0 h).elim
                    · exact (h2y2.ne.symm h).elim
                    · exact (hy12.symm h).elim
                  · rcases (hN0 y₂).mp hy2t.symm with h | h
                    · exact (hy2_ne1 h).elim
                    · exact (h2y2.ne.symm h).elim
                  · simp
                · intro ht; rw [Finset.mem_singleton.mp ht]; exact ⟨h2y2.symm, by simp [P]⟩)
              (fun t => by
                simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
                constructor
                · rintro ⟨_, _, (⟨h1, _⟩ | ⟨_, rfl⟩) | (⟨h1, _⟩ | ⟨_, rfl⟩)⟩
                  · exact (hu1_ney2.symm h1).elim
                  · exact Or.inl rfl
                  · exact (hv1_ney2.symm h1).elim
                  · exact Or.inr rfl
                · rintro (rfl | rfl)
                  · exact ⟨hu1P, hu1_ney2, Or.inl (Or.inr ⟨trivial, rfl⟩)⟩
                  · exact ⟨hv1P, hv1_ney2, Or.inr (Or.inr ⟨trivial, rfl⟩)⟩)
              (fun t ht => by
                rcases Finset.mem_insert.mp ht with rfl | ht'
                · exact fun h => hu1_nadj_y2 h.symm
                · rw [Finset.mem_singleton.mp ht']; exact fun h => hv1_nadj_y2 h.symm)
            rw [h, hy2_spec.1, Finset.card_singleton, Finset.card_pair huv1]
          have hdeg_other : ∀ v : {x : Fin n // x ∉ P}, v.1 ≠ y₂ → G'.degree v = G.degree v.1 := by
            intro v hv
            by_cases h1 : v.1 = u₁
            · have : v = ⟨u₁, hu1P⟩ := Subtype.ext h1; rw [this, hdeg_u1', hdu1]
            · by_cases h2 : v.1 = v₁
              · have : v = ⟨v₁, hv1P⟩ := Subtype.ext h2; rw [this, hdeg_v1', hdv1]
              · exact induceAddEdges_degree_eq G P E v
                  (fun q hq hadj => by
                    have := hP_to_S v.1 v.2 ⟨q, hq, hadj⟩
                    simp [h1, h2, hv] at this)
                  (fun e he hv' => by
                    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
                    rcases he with rfl | rfl <;> rcases Sym2.mem_iff.mp hv' with rfl | rfl
                    · exact h1 rfl
                    · exact hv rfl
                    · exact h2 rfl
                    · exact hv rfl)
          have hLW' : IsLamWei G' := by
            refine ⟨fun v => ?_, fun v hv u _ hvu _ hu _ => ?_⟩
            · by_cases h : v.1 = y₂
              · have : v = ⟨y₂, hy2P⟩ := Subtype.ext h; rw [this, hdeg_y2']; omega
              · rw [hdeg_other v h]; exact hLW.1 v.1
            · have hv_ne : v.1 ≠ y₂ := fun h => by
                have : v = ⟨y₂, hy2P⟩ := Subtype.ext h; rw [this, hdeg_y2'] at hv; omega
              have hu_ne : u.1 ≠ y₂ := fun h => by
                have : u = ⟨y₂, hy2P⟩ := Subtype.ext h; rw [this, hdeg_y2'] at hu; omega
              rw [hdeg_other v hv_ne] at hv; rw [hdeg_other u hu_ne] at hu
              rcases hvu with hG | ⟨_, hE⟩
              · exact (hind v.1 u.1 hG hv hu).elim
              · simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
                rcases hE with (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)
                · exact (hu_ne h).elim
                · exact (hv_ne h).elim
                · exact (hu_ne h).elim
                · exact (hv_ne h).elim
          exact close_by_fourPath ih h1y1.symm h01.symm h20.symm hP4 E (fun a b _ hE => by
            simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
            rcases hE with (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩)
            · exact Or.inl ⟨ha ▸ hy1u1, hb ▸ h2y2⟩
            · exact Or.inr ⟨ha ▸ h2y2, hb ▸ hy1u1⟩
            · exact Or.inl ⟨ha ▸ hy1v1, hb ▸ h2y2⟩
            · exact Or.inr ⟨ha ▸ h2y2, hb ▸ hy1v1⟩) hLW'

/-- **Lam–Wei Claim 4:** If `G` contains a triangle (shortest cycle of length 3),
then `2 * totalDominationNumber G ≤ n`. -/
lemma claim4 (hL6 : LWLemma6) {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G) (hconn : G.Connected)
    {c : Fin 3 → Fin n} (hc : IsSimpleCycle G 3 c) :
    2 * totalDominationNumber G ≤ n := by
  have hshort3 : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 3 ≤ t' :=
    fun _ _ hc' => hc'.1
  obtain ⟨k0, hk0⟩ := claim2_meets_S2 hLW hmin hind hc hshort3
  have hrot := cycle_rotate hc k0
  set c1 : Fin 3 → Fin n := fun i => c (cycShift (by omega) i k0.1)
  have hc1 : IsSimpleCycle G 3 c1 := hrot.1
  have hc1_0 : G.degree (c1 0) = 2 := by
    have : c1 0 = c k0 := by
      dsimp [c1, cycShift]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt k0.2]
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hk0 ⊢; rw [this]; exact hk0
  have h01_1 : G.Adj (c1 0) (c1 1) := hc1.2.2 0
  have h12_1 : G.Adj (c1 1) (c1 2) := hc1.2.2 1
  have h20_1 : G.Adj (c1 2) (c1 0) := hc1.2.2 2
  have hd1_ge3 : 3 ≤ G.degree (c1 1) := by have := hLW.1 (c1 1); have := hind _ _ h01_1 hc1_0; omega
  have hd2_ge3 : 3 ≤ G.degree (c1 2) := by have := hLW.1 (c1 2); have := hind _ _ h20_1.symm hc1_0; omega
  have hex_deg3 : G.degree (c1 1) = 3 ∨ G.degree (c1 2) = 3 := by
    rcases claim1 hLW hmin hind h12_1 hd1_ge3 hd2_ge3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  suffices hmain : ∀ x₀ x₁ x₂ : Fin n,
      G.Adj x₀ x₁ → G.Adj x₁ x₂ → G.Adj x₂ x₀ →
      G.degree x₀ = 2 → G.degree x₁ = 3 → 3 ≤ G.degree x₂ →
      2 * totalDominationNumber G ≤ n by
    rcases hex_deg3 with h1 | h2
    · exact hmain (c1 0) (c1 1) (c1 2) h01_1 h12_1 h20_1 hc1_0 h1 hd2_ge3
    · exact hmain (c1 0) (c1 2) (c1 1) h20_1.symm h12_1.symm h01_1.symm hc1_0 h2 hd1_ge3
  intro x₀ x₁ x₂ h01 h12 h20 hd0 hd1 hd2_ge3
  have hN0 : ∀ u, G.Adj x₀ u ↔ u = x₁ ∨ u = x₂ := by
    obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
    have : w = x₂ := by rcases (hiff x₂).mp h20.symm with rfl | rfl; exact (h12.ne rfl).elim; rfl
    subst this; exact hiff
  obtain ⟨y₁, hy1_ne0, hy1_ne2, h1y1, hN1⟩ := exists_third_neighbor_of_deg3 hd1 h01.symm h12 h20.ne.symm
  by_cases hd2_4 : 4 ≤ G.degree x₂
  · exact claim4_deg2_ge4 hL6 ih hLW hmin hind hconn h01 h12 h20 hd0 hd1 hd2_4 hN0 hy1_ne0 hy1_ne2 h1y1 hN1
  · have hd2 : G.degree x₂ = 3 := by omega
    obtain ⟨y₂, hy2_ne0, hy2_ne1, h2y2, hN2⟩ := exists_third_neighbor_of_deg3 hd2 h20 h12.symm h01.ne
    by_cases hy12 : y₁ = y₂
    · subst hy12
      by_cases hdy1 : G.degree y₁ = 2
      · have hNy1 : ∀ t, G.Adj y₁ t ↔ t = x₁ ∨ t = x₂ := by
          obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdy1 h1y1.symm
          have : w = x₂ := by rcases (hiff x₂).mp h2y2.symm with rfl | rfl; exact (h12.ne rfl).elim; rfl
          subst this; exact hiff
        refine close_of_closed_tds hconn (S := {x₀, x₁, x₂, y₁}) (D := {x₁, x₂}) ⟨x₀, by simp⟩ ?_ ?_ ?_
        · intro a ha b hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · rcases (hN0 b).mp hab with rfl | rfl <;> simp
          · rcases (hN1 b).mp hab with rfl | rfl | rfl <;> simp
          · rcases (hN2 b).mp hab with rfl | rfl | rfl <;> simp
          · rcases (hNy1 b).mp hab with rfl | rfl <;> simp
        · intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact ⟨x₁, by simp, h01.symm⟩
          · exact ⟨x₂, by simp, h12.symm⟩
          · exact ⟨x₁, by simp, h12⟩
          · exact ⟨x₁, by simp, h1y1⟩
        · have hS4 : ({x₀, x₁, x₂, y₁} : Finset (Fin n)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [h01.ne, h20.ne.symm, hy1_ne0.symm]),
                Finset.card_insert_of_notMem (by simp [h12.ne, h1y1.ne]),
                Finset.card_pair hy1_ne2.symm]
          have hD2 : ({x₁, x₂} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
          omega
      · let L : List (Fin n) := [y₁, x₁, x₂]
        have hnd : L.Nodup := by simp [L, h1y1.ne.symm, hy1_ne2, h12.ne]
        let f : Fin 3 → Fin n := fun i => L[i.1]'(by simp [L])
        have hf : IsSimpleCycle G 3 f := by
          refine ⟨le_rfl, fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij), ?_⟩
          intro i; fin_cases i
          · exact h1y1.symm
          · exact h12
          · exact h2y2
        obtain ⟨i, hi⟩ := claim2_meets_S2 hLW hmin hind hf hshort3
        fin_cases i
        · exact (hdy1 hi).elim
        · change G.degree x₁ = 2 at hi; omega
        · change G.degree x₂ = 2 at hi; omega
    · by_cases hdy1 : G.degree y₁ = 2
      · exact claim4B_one_deg2 ih hLW hmin hind h01 h12 h20 hd0 hd1 hd2 hN1 hN2
          hy1_ne0 hy1_ne2 hy2_ne0 hy2_ne1 hy12 hdy1
      · by_cases hdy2 : G.degree y₂ = 2
        · exact claim4B_one_deg2 ih hLW hmin hind h20.symm h12.symm h01.symm hd0 hd2 hd1
            hN2 hN1
            hy2_ne0 hy2_ne1 hy1_ne0 hy1_ne2 (Ne.symm hy12) hdy2
        · exact claim4_both_ge3 ih hLW hmin hind hconn h01 h12 h20 hd0 hd1 hd2 hN0 hy1_ne0 hy1_ne2 h1y1 hN1 hy2_ne0 hy2_ne1 h2y2 hN2 hy12 hdy1 hdy2


/-!
### Section 7: Claim 5 (`t = 4`, Triangle-Free)
-/

/-- Claim 5A: 4-cycle `x₀ - x₁ - x₂ - x₃ - x₀` with `x₀, x₂ ∈ S₂` in a triangle-free graph. -/
private lemma claim5A {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hind : IsIndepS2 G) (hconn : G.Connected)
    (htri : ∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬G.Adj c a)
    {x₀ x₁ x₂ x₃ : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h30 : G.Adj x₃ x₀)
    (h02 : x₀ ≠ x₂) (h13 : x₁ ≠ x₃)
    (hd0 : G.degree x₀ = 2) (hd2 : G.degree x₂ = 2) :
    2 * totalDominationNumber G ≤ n := by
  have hd1_ge3 : 3 ≤ G.degree x₁ := by have := hLW.1 x₁; have := hind x₀ x₁ h01 hd0; omega
  have hd3_ge3 : 3 ≤ G.degree x₃ := by have := hLW.1 x₃; have := hind x₀ x₃ h30.symm hd0; omega
  have h13_nadj : ¬G.Adj x₁ x₃ := fun h => htri x₀ x₁ x₃ h01 h h30
  have hN0 : ∀ u, G.Adj x₀ u ↔ u = x₁ ∨ u = x₃ := by
    obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
    have : w = x₃ := by rcases (hiff x₃).mp h30.symm with rfl | rfl; exact (h13 rfl).elim; rfl
    subst this; exact hiff
  have hN2 : ∀ u, G.Adj x₂ u ↔ u = x₁ ∨ u = x₃ := by
    obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd2 h12.symm
    have : w = x₃ := by rcases (hiff x₃).mp h23 with rfl | rfl; exact (h13 rfl).elim; rfl
    subst this; exact hiff
  have htryQ2 : (¬(G.degree x₁ = 3 ∧ G.degree x₃ = 3 ∧
      ((∃ y₁, G.Adj x₁ y₁ ∧ y₁ ≠ x₀ ∧ y₁ ≠ x₂ ∧ G.degree y₁ = 2) ∨
       (∃ y₃, G.Adj x₃ y₃ ∧ y₃ ≠ x₀ ∧ y₃ ≠ x₂ ∧ G.degree y₃ = 2)))) →
      2 * totalDominationNumber G ≤ n := by
    intro hok
    let Q : Finset (Fin n) := {x₀, x₂}
    have hQ2 : Q.card = 2 := Finset.card_pair h02
    have hx1Q : x₁ ∉ Q := by simp [Q, h01.ne.symm, h12.ne]
    have hx3Q : x₃ ∉ Q := by simp [Q, h30.ne, h23.ne.symm]
    let E : Finset (Sym2 (Fin n)) := {s(x₁, x₃)}
    let G' := induceAddEdges G Q E
    have hQ_to_13 : ∀ t : Fin n, t ∉ Q → (∃ q ∈ Q, G.Adj t q) → t = x₁ ∨ t = x₃ := by
      intro t _ ⟨q, hqQ, htq⟩
      rcases Finset.mem_insert.mp hqQ with rfl | hq'
      · exact (hN0 t).mp htq.symm
      · rw [Finset.mem_singleton.mp hq'] at htq; exact (hN2 t).mp htq.symm
    have hdeg_x1' : G'.degree ⟨x₁, hx1Q⟩ = G.degree x₁ - 1 := by
      have h := induceAddEdges_deg_pair_left G Q hx1Q hx3Q h13 h13_nadj
      have hs := card_neighborFinset_sdiff_eq G x₁ Q {x₀, x₂} (fun u => by
        simp only [Q, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (rfl | rfl); exact ⟨h01.symm, Or.inl rfl⟩; exact ⟨h12, Or.inr rfl⟩)
      change G'.degree ⟨x₁, hx1Q⟩ = _ at h
      rw [h, hs, Finset.card_pair h02]; omega
    have hdeg_x3' : G'.degree ⟨x₃, hx3Q⟩ = G.degree x₃ - 1 := by
      have h := induceAddEdges_deg_pair_right G Q hx1Q hx3Q h13 h13_nadj
      have hs := card_neighborFinset_sdiff_eq G x₃ Q {x₀, x₂} (fun u => by
        simp only [Q, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (rfl | rfl); exact ⟨h30, Or.inl rfl⟩; exact ⟨h23.symm, Or.inr rfl⟩)
      change G'.degree ⟨x₃, hx3Q⟩ = _ at h
      rw [h, hs, Finset.card_pair h02]; omega
    have hdeg_other : ∀ v : {x : Fin n // x ∉ Q}, v.1 ≠ x₁ → v.1 ≠ x₃ → G'.degree v = G.degree v.1 := by
      intro v hv1 hv3
      exact induceAddEdges_degree_eq G Q E v
        (fun q hq hadj => by rcases hQ_to_13 v.1 v.2 ⟨q, hq, hadj⟩ with h | h; exact hv1 h; exact hv3 h)
        (fun e he hv => by
          rw [Finset.mem_singleton.mp he] at hv
          rcases Sym2.mem_iff.mp hv with h | h; exact hv1 h; exact hv3 h)
    have hLW' : IsLamWei G' := by
      refine isLamWei_induceAddEdges hLW.1 hind Q E {x₁, x₃}
        (fun t htQ h => by rcases hQ_to_13 t htQ h with rfl | rfl <;> simp)
        (fun e he t ht _ => by
          rw [Finset.mem_singleton.mp he] at ht
          rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp) ?_ ?_ ?_
      · intro v hvS
        rcases Finset.mem_insert.mp hvS with h1 | h3
        · have : v = ⟨x₁, hx1Q⟩ := Subtype.ext h1; rw [this, hdeg_x1']; omega
        · have : v = ⟨x₃, hx3Q⟩ := Subtype.ext (Finset.mem_singleton.mp h3); rw [this, hdeg_x3']; omega
      · intro v hvS hv2 u w hvu hvw hu2 hw2
        have h13' : G'.Adj ⟨x₁, hx1Q⟩ ⟨x₃, hx3Q⟩ :=
          Or.inr ⟨fun h => h13 (congrArg Subtype.val h), by simp [E]⟩
        rcases Finset.mem_insert.mp hvS with h1 | h3
        · have hveq : v = ⟨x₁, hx1Q⟩ := Subtype.ext h1
          subst hveq; rw [hdeg_x1'] at hv2
          have hd1_3 : G.degree x₁ = 3 := by omega
          obtain ⟨t, ht_ne3, hx1t', hiff⟩ := exists_other_neighbor_of_deg2 (by rw [hdeg_x1']; omega) h13'
          have ht_ne1 : t.1 ≠ x₁ := fun h => h13 (by have := hx1t'.ne; exact (this (Subtype.ext h.symm)).elim)
          have ht_ne3' : t.1 ≠ x₃ := fun h => ht_ne3 (Subtype.ext h)
          have hxtG : G.Adj x₁ t.1 := by
            rcases hx1t' with hG | ⟨_, hE⟩
            · exact hG
            · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
              rcases hE with ⟨_, h⟩ | ⟨h, _⟩; exact (ht_ne3' h).elim; exact (h13 h).elim
          by_cases hd3_3 : G.degree x₃ = 3
          · have hdt : G.degree t.1 ≠ 2 := fun ht2 =>
              hok ⟨hd1_3, hd3_3, Or.inl ⟨t.1, hxtG, fun h => t.2 (by simp [Q, h]), fun h => t.2 (by simp [Q, h]), ht2⟩⟩
            have hdt' : G'.degree t ≠ 2 := by rw [hdeg_other t ht_ne1 ht_ne3']; exact hdt
            have hu_eq : u = ⟨x₃, hx3Q⟩ := by
              rcases (hiff u).mp hvu with rfl | rfl; rfl; exact (hdt' hu2).elim
            have hw_eq : w = ⟨x₃, hx3Q⟩ := by
              rcases (hiff w).mp hvw with rfl | rfl; rfl; exact (hdt' hw2).elim
            exact hu_eq.trans hw_eq.symm
          · have hu_eq : u = t := by
              rcases (hiff u).mp hvu with rfl | rfl
              · rw [hdeg_x3'] at hu2; omega
              · rfl
            have hw_eq : w = t := by
              rcases (hiff w).mp hvw with rfl | rfl
              · rw [hdeg_x3'] at hw2; omega
              · rfl
            exact hu_eq.trans hw_eq.symm
        · have hveq : v = ⟨x₃, hx3Q⟩ := Subtype.ext (Finset.mem_singleton.mp h3)
          subst hveq; rw [hdeg_x3'] at hv2
          have hd3_3 : G.degree x₃ = 3 := by omega
          obtain ⟨t, ht_ne1, hx3t', hiff⟩ := exists_other_neighbor_of_deg2 (by rw [hdeg_x3']; omega) h13'.symm
          have ht_ne3 : t.1 ≠ x₃ := fun h => (hx3t'.ne (Subtype.ext h.symm)).elim
          have ht_ne1' : t.1 ≠ x₁ := fun h => ht_ne1 (Subtype.ext h)
          have hxtG : G.Adj x₃ t.1 := by
            rcases hx3t' with hG | ⟨_, hE⟩
            · exact hG
            · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
              rcases hE with ⟨h, _⟩ | ⟨_, h⟩; exact (h13.symm h).elim; exact (ht_ne1' h).elim
          by_cases hd1_3 : G.degree x₁ = 3
          · have hdt : G.degree t.1 ≠ 2 := fun ht2 =>
              hok ⟨hd1_3, hd3_3, Or.inr ⟨t.1, hxtG, fun h => t.2 (by simp [Q, h]), fun h => t.2 (by simp [Q, h]), ht2⟩⟩
            have hdt' : G'.degree t ≠ 2 := by rw [hdeg_other t ht_ne1' ht_ne3]; exact hdt
            have hu_eq : u = ⟨x₁, hx1Q⟩ := by
              rcases (hiff u).mp hvu with rfl | rfl; rfl; exact (hdt' hu2).elim
            have hw_eq : w = ⟨x₁, hx1Q⟩ := by
              rcases (hiff w).mp hvw with rfl | rfl; rfl; exact (hdt' hw2).elim
            exact hu_eq.trans hw_eq.symm
          · have hu_eq : u = t := by
              rcases (hiff u).mp hvu with rfl | rfl
              · rw [hdeg_x1'] at hu2; omega
              · rfl
            have hw_eq : w = t := by
              rcases (hiff w).mp hvw with rfl | rfl
              · rw [hdeg_x1'] at hw2; omega
              · rfl
            exact hu_eq.trans hw_eq.symm
      · intro v hvS hvG u huS w hwS hvu hvw hu2 hw2
        have hvQ : v.1 ≠ x₀ ∧ v.1 ≠ x₂ := ⟨fun h => v.2 (by simp [Q, h]), fun h => v.2 (by simp [Q, h])⟩
        by_cases h13_both : u.1 = w.1
        · exact Subtype.ext h13_both
        · rcases Finset.mem_insert.mp huS with hu1 | hu3 <;>
          rcases Finset.mem_insert.mp hwS with hw1 | hw3
          · exact (h13_both (hu1.trans hw1.symm)).elim
          · have hw3' := Finset.mem_singleton.mp hw3
            have hu_eq : u = ⟨x₁, hx1Q⟩ := Subtype.ext hu1
            have hw_eq : w = ⟨x₃, hx3Q⟩ := Subtype.ext hw3'
            rw [hu_eq, hdeg_x1'] at hu2; rw [hw_eq, hdeg_x3'] at hw2
            rw [hu1] at hvu
            exact (hok ⟨by omega, by omega, Or.inl ⟨v.1, hvu.symm, hvQ.1, hvQ.2, hvG⟩⟩).elim
          · have hu3' := Finset.mem_singleton.mp hu3
            have hu_eq : u = ⟨x₃, hx3Q⟩ := Subtype.ext hu3'
            have hw_eq : w = ⟨x₁, hx1Q⟩ := Subtype.ext hw1
            rw [hu_eq, hdeg_x3'] at hu2; rw [hw_eq, hdeg_x1'] at hw2
            rw [hw1] at hvw
            exact (hok ⟨by omega, by omega, Or.inl ⟨v.1, hvw.symm, hvQ.1, hvQ.2, hvG⟩⟩).elim
          · exact (h13_both ((Finset.mem_singleton.mp hu3).trans (Finset.mem_singleton.mp hw3).symm)).elim
    exact close_by_block_pair ih hx1Q hx3Q ⟨x₀, by simp [Q]⟩ (k := 1) (by omega) hLW'
      (Dab := {x₀}) (Da := {x₀}) (Db := {x₀}) (D0 := {x₁})
      (by simp) (by simp) (by simp) (by simp)
      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq'; exact Or.inl h01.symm; rw [Finset.mem_singleton.mp hq']; exact Or.inl h12)
      ⟨⟨x₀, by simp, h01⟩, ⟨x₀, by simp, h30.symm⟩⟩
      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq'; exact Or.inl h01.symm; rw [Finset.mem_singleton.mp hq']; exact Or.inl h12)
      ⟨x₀, by simp, h30.symm⟩
      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq'; exact Or.inl h30; rw [Finset.mem_singleton.mp hq']; exact Or.inl h23.symm)
      ⟨x₀, by simp, h01⟩
      (fun q hq => by rcases Finset.mem_insert.mp hq with rfl | hq'; exact ⟨x₁, by simp, h01.symm⟩; rw [Finset.mem_singleton.mp hq']; exact ⟨x₁, by simp, h12⟩)
  by_cases hbad : G.degree x₁ = 3 ∧ G.degree x₃ = 3 ∧
      ((∃ y₁, G.Adj x₁ y₁ ∧ y₁ ≠ x₀ ∧ y₁ ≠ x₂ ∧ G.degree y₁ = 2) ∨
       (∃ y₃, G.Adj x₃ y₃ ∧ y₃ ≠ x₀ ∧ y₃ ≠ x₂ ∧ G.degree y₃ = 2))
  · rcases hbad with ⟨hd1, hd3, hsym⟩
    have hsym_solve : ∀ a b : Fin n,
        G.Adj x₀ a → G.Adj a x₂ → G.Adj x₂ b → G.Adj b x₀ → a ≠ b → ¬G.Adj a b →
        G.degree a = 3 → G.degree b = 3 →
        (∀ u, G.Adj x₀ u ↔ u = a ∨ u = b) → (∀ u, G.Adj x₂ u ↔ u = a ∨ u = b) →
        (∃ y₁, G.Adj a y₁ ∧ y₁ ≠ x₀ ∧ y₁ ≠ x₂ ∧ G.degree y₁ = 2) →
        2 * totalDominationNumber G ≤ n := by
      intro a b h0a ha2 h2b hb0 hab hab_nadj hda hdb hN0' hN2' ⟨y₁, hay1, hy1_ne0, hy1_ne2, hdy1⟩
      obtain ⟨y₁', hy1'_ne0, hy1'_ne2, hay1', hNa⟩ := exists_third_neighbor_of_deg3 hda h0a.symm ha2 h02
      have hy1_eq : y₁' = y₁ := by
        rcases (hNa y₁).mp hay1 with h | h | h
        · exact (hy1_ne0 h).elim
        · exact (hy1_ne2 h).elim
        · exact h.symm
      subst y₁'
      obtain ⟨y₃, hy3_ne0, hy3_ne2, hby3, hNb⟩ := exists_third_neighbor_of_deg3 hdb hb0 h2b.symm h02
      have hy1_neb : y₁ ≠ b := fun h => by subst h; omega
      have hy3_nea : y₃ ≠ a := fun h => by subst h; exact hab_nadj hby3.symm
      by_cases hy13 : y₁ = y₃
      · subst hy13
        have hNy1 : ∀ t, G.Adj y₁ t ↔ t = a ∨ t = b := by
          obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdy1 hay1.symm
          have : w = b := by rcases (hiff b).mp hby3.symm with rfl | rfl; exact (hab rfl).elim; rfl
          subst this; exact hiff
        let S : Finset (Fin n) := {x₀, a, x₂, b, y₁}
        have hS5 : S.card = 5 := by
          simp only [S]
          rw [Finset.card_insert_of_notMem (by simp [h0a.ne, h02, hb0.ne.symm, hy1_ne0.symm]),
              Finset.card_insert_of_notMem (by simp [ha2.ne, hab, hay1.ne]),
              Finset.card_insert_of_notMem (by simp [h2b.ne, hy1_ne2.symm]),
              Finset.card_pair hy1_neb.symm]
        refine close_of_closed_tds hconn (S := S) (D := {a, x₀}) ⟨x₀, by simp [S]⟩ ?_ ?_
          (by have := Finset.card_le_two (a := a) (b := x₀); omega)
        · intro p hp q hpq
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl
          · rcases (hN0' q).mp hpq with rfl | rfl <;> simp [S]
          · rcases (hNa q).mp hpq with rfl | rfl | rfl <;> simp [S]
          · rcases (hN2' q).mp hpq with rfl | rfl <;> simp [S]
          · rcases (hNb q).mp hpq with rfl | rfl | rfl <;> simp [S]
          · rcases (hNy1 q).mp hpq with rfl | rfl <;> simp [S]
        · intro v hv
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact ⟨a, by simp, h0a.symm⟩
          · exact ⟨x₀, by simp, h0a⟩
          · exact ⟨a, by simp, ha2⟩
          · exact ⟨x₀, by simp, hb0.symm⟩
          · exact ⟨a, by simp, hay1⟩
      · by_cases hadj : G.Adj y₁ y₃
        · have hdy3_ge3 : 3 ≤ G.degree y₃ := by have := hLW.1 y₃; have := hind y₁ y₃ hadj hdy1; omega
          have hNy1 : ∀ t, G.Adj y₁ t ↔ t = a ∨ t = y₃ := by
            obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdy1 hay1.symm
            have : w = y₃ := by rcases (hiff y₃).mp hadj with rfl | rfl; exact (hy3_nea rfl).elim; rfl
            subst this; exact hiff
          let Q₅ : Finset (Fin n) := {x₀, a, x₂, b, y₁}
          have hQ5 : Q₅.card = 5 := by
            simp only [Q₅]
            rw [Finset.card_insert_of_notMem (by simp [h0a.ne, h02, hb0.ne.symm, hy1_ne0.symm]),
                Finset.card_insert_of_notMem (by simp [ha2.ne, hab, hay1.ne]),
                Finset.card_insert_of_notMem (by simp [h2b.ne, hy1_ne2.symm]),
                Finset.card_pair hy1_neb.symm]
          have hy3Q5 : y₃ ∉ Q₅ := by simp [Q₅, hy3_ne0, hy3_nea, hy3_ne2, hby3.ne.symm, Ne.symm hy13]
          have hQ5_to_y3 : ∀ t : Fin n, t ∉ Q₅ → (∃ q ∈ Q₅, G.Adj t q) → t = y₃ := by
            intro t htQ ⟨q, hqQ, htq⟩
            simp only [Q₅, Finset.mem_insert, Finset.mem_singleton] at hqQ
            rcases hqQ with rfl | rfl | rfl | rfl | rfl
            · rcases (hN0' t).mp htq.symm with rfl | rfl <;> simp [Q₅] at htQ
            · rcases (hNa t).mp htq.symm with rfl | rfl | rfl <;> simp [Q₅] at htQ
            · rcases (hN2' t).mp htq.symm with rfl | rfl <;> simp [Q₅] at htQ
            · rcases (hNb t).mp htq.symm with rfl | rfl | rfl
              · simp [Q₅] at htQ
              · simp [Q₅] at htQ
              · rfl
            · rcases (hNy1 t).mp htq.symm with rfl | rfl
              · simp [Q₅] at htQ
              · rfl
          have hy3_sdiff : (G.neighborFinset y₃ \ Q₅).card = G.degree y₃ - 2 := by
            have h := card_neighborFinset_sdiff_eq G y₃ Q₅ {b, y₁} (fun u => by
              constructor
              · rintro ⟨hy3u, huQ⟩
                simp only [Q₅, Finset.mem_insert, Finset.mem_singleton] at huQ
                rcases huQ with rfl | rfl | rfl | rfl | rfl
                · rcases (hN0' y₃).mp hy3u.symm with h | h; exact (hy3_nea h).elim; exact (hby3.ne.symm h).elim
                · rcases (hNa y₃).mp hy3u.symm with h | h | h; exact (hy3_ne0 h).elim; exact (hy3_ne2 h).elim; exact (hy13 h.symm).elim
                · rcases (hN2' y₃).mp hy3u.symm with h | h; exact (hy3_nea h).elim; exact (hby3.ne.symm h).elim
                · simp
                · simp
              · intro hu; rcases Finset.mem_insert.mp hu with rfl | hu'
                · exact ⟨hby3.symm, by simp [Q₅]⟩
                · rw [Finset.mem_singleton.mp hu']; exact ⟨hadj.symm, by simp [Q₅]⟩)
            rw [h, Finset.card_pair hy1_neb.symm]
          refine close_by_induce_attachX_single ih hLW.1 hind hy3Q5 (k := 2) (by omega) (by omega) ?_ hQ5_to_y3 (by omega)
          refine ⟨{x₀, b}, Finset.card_le_two, fun q hq => ?_, ⟨b, by simp, hby3⟩⟩
          simp only [Q₅, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl
          · exact Or.inr ⟨b, by simp, hb0⟩
          · exact Or.inr ⟨x₀, by simp, h0a⟩
          · exact Or.inr ⟨b, by simp, h2b.symm⟩
          · exact Or.inr ⟨x₀, by simp, hb0.symm⟩
          · exact Or.inl hadj.symm
        · let Q₄ : Finset (Fin n) := {x₀, a, x₂, b}
          have hQ4 : Q₄.card = 4 := by
            simp only [Q₄]
            rw [Finset.card_insert_of_notMem (by simp [h0a.ne, h02, hb0.ne.symm]),
                Finset.card_insert_of_notMem (by simp [ha2.ne, hab]),
                Finset.card_pair h2b.ne]
          have hy1Q : y₁ ∉ Q₄ := by simp [Q₄, hy1_ne0, hay1.ne.symm, hy1_ne2, hy1_neb]
          have hy3Q : y₃ ∉ Q₄ := by simp [Q₄, hy3_ne0, hy3_nea, hy3_ne2, hby3.ne.symm]
          let E : Finset (Sym2 (Fin n)) := {s(y₁, y₃)}
          let G' := induceAddEdges G Q₄ E
          have hQ4_to_y : ∀ t : Fin n, t ∉ Q₄ → (∃ q ∈ Q₄, G.Adj t q) → t = y₁ ∨ t = y₃ := by
            intro t htQ ⟨q, hqQ, htq⟩
            simp only [Q₄, Finset.mem_insert, Finset.mem_singleton] at hqQ
            rcases hqQ with rfl | rfl | rfl | rfl
            · rcases (hN0' t).mp htq.symm with rfl | rfl <;> simp [Q₄] at htQ
            · rcases (hNa t).mp htq.symm with rfl | rfl | rfl
              · simp [Q₄] at htQ
              · simp [Q₄] at htQ
              · exact Or.inl rfl
            · rcases (hN2' t).mp htq.symm with rfl | rfl <;> simp [Q₄] at htQ
            · rcases (hNb t).mp htq.symm with rfl | rfl | rfl
              · simp [Q₄] at htQ
              · simp [Q₄] at htQ
              · exact Or.inr rfl
          have hdeg_y1' : G'.degree ⟨y₁, hy1Q⟩ = G.degree y₁ := by
            have h := induceAddEdges_deg_pair_left G Q₄ hy1Q hy3Q hy13 hadj
            have hs := card_neighborFinset_sdiff_eq G y₁ Q₄ {a} (fun u => by
              constructor
              · rintro ⟨hy1u, huQ⟩
                simp only [Q₄, Finset.mem_insert, Finset.mem_singleton] at huQ
                rcases huQ with h | h | h | h
                · rw [h] at hy1u; exact (hind y₁ x₀ hy1u hdy1 hd0).elim
                · simp [h]
                · rw [h] at hy1u; exact (hind y₁ x₂ hy1u hdy1 hd2).elim
                · rw [h] at hy1u; rcases (hNb y₁).mp hy1u.symm with h' | h' | h'; exact (hy1_ne0 h').elim; exact (hy1_ne2 h').elim; exact (hy13 h').elim
              · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hay1.symm, by simp [Q₄]⟩)
            change G'.degree ⟨y₁, hy1Q⟩ = _ at h; rw [h, hs, Finset.card_singleton]; omega
          have hdeg_y3' : G'.degree ⟨y₃, hy3Q⟩ = G.degree y₃ := by
            have h := induceAddEdges_deg_pair_right G Q₄ hy1Q hy3Q hy13 hadj
            have hs := card_neighborFinset_sdiff_eq G y₃ Q₄ {b} (fun u => by
              constructor
              · rintro ⟨hy3u, huQ⟩
                simp only [Q₄, Finset.mem_insert, Finset.mem_singleton] at huQ
                rcases huQ with rfl | rfl | rfl | rfl
                · rcases (hN0' y₃).mp hy3u.symm with h | h; exact (hy3_nea h).elim; exact (hby3.ne.symm h).elim
                · rcases (hNa y₃).mp hy3u.symm with h | h | h; exact (hy3_ne0 h).elim; exact (hy3_ne2 h).elim; exact (hy13 h.symm).elim
                · rcases (hN2' y₃).mp hy3u.symm with h | h; exact (hy3_nea h).elim; exact (hby3.ne.symm h).elim
                · simp
              · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hby3.symm, by simp [Q₄]⟩)
            change G'.degree ⟨y₃, hy3Q⟩ = _ at h; rw [h, hs, Finset.card_singleton]; have := hLW.1 y₃; omega
          have hdeg_all : ∀ v : {x : Fin n // x ∉ Q₄}, G'.degree v = G.degree v.1 := by
            intro v
            by_cases h1 : v.1 = y₁
            · have : v = ⟨y₁, hy1Q⟩ := Subtype.ext h1; rw [this, hdeg_y1']
            · by_cases h3 : v.1 = y₃
              · have : v = ⟨y₃, hy3Q⟩ := Subtype.ext h3; rw [this, hdeg_y3']
              · exact induceAddEdges_degree_eq G Q₄ E v
                  (fun q hq hadj' => by rcases hQ4_to_y v.1 v.2 ⟨q, hq, hadj'⟩ with h | h; exact h1 h; exact h3 h)
                  (fun e he hv => by rw [Finset.mem_singleton.mp he] at hv; rcases Sym2.mem_iff.mp hv with h | h; exact h1 h; exact h3 h)
          have hLW' : IsLamWei G' := isLamWei_induceAddEdges_degEq_pair hLW.1 hind Q₄ hdeg_all
          exact close_by_block_pair ih hy1Q hy3Q ⟨x₀, by simp [Q₄]⟩ (k := 2) (by omega) hLW'
            (Dab := {a, b}) (Da := {x₀, b}) (Db := {x₀, a}) (D0 := {x₀, a})
            Finset.card_le_two Finset.card_le_two Finset.card_le_two Finset.card_le_two
            (fun q hq => by
              simp only [Q₄, Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl | rfl
              · exact Or.inr (Or.inr ⟨a, by simp, h0a.symm⟩)
              · exact Or.inl hay1.symm
              · exact Or.inr (Or.inr ⟨a, by simp, ha2⟩)
              · exact Or.inr (Or.inl hby3.symm))
            ⟨⟨a, by simp, hay1⟩, ⟨b, by simp, hby3⟩⟩
            (fun q hq => by
              simp only [Q₄, Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl | rfl
              · exact Or.inr ⟨b, by simp, hb0⟩
              · exact Or.inl hay1.symm
              · exact Or.inr ⟨b, by simp, h2b.symm⟩
              · exact Or.inr ⟨x₀, by simp, hb0.symm⟩)
            ⟨b, by simp, hby3⟩
            (fun q hq => by
              simp only [Q₄, Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl | rfl
              · exact Or.inr ⟨a, by simp, h0a.symm⟩
              · exact Or.inr ⟨x₀, by simp, h0a⟩
              · exact Or.inr ⟨a, by simp, ha2⟩
              · exact Or.inl hby3.symm)
            ⟨a, by simp, hay1⟩
            (fun q hq => by
              simp only [Q₄, Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl | rfl
              · exact ⟨a, by simp, h0a.symm⟩
              · exact ⟨x₀, by simp, h0a⟩
              · exact ⟨a, by simp, ha2⟩
              · exact ⟨x₀, by simp, hb0.symm⟩)
    rcases hsym with hy1 | hy3
    · exact hsym_solve x₁ x₃ h01 h12 h23 h30 h13 h13_nadj hd1 hd3 hN0 hN2 hy1
    · exact hsym_solve x₃ x₁ h30.symm h23.symm h12.symm h01.symm h13.symm (fun h => h13_nadj h.symm)
        hd3 hd1 (fun u => (hN0 u).trans or_comm) (fun u => (hN2 u).trans or_comm) hy3
  · exact htryQ2 hbad

set_option maxHeartbeats 800000 in
/-- Claim 5B subcase: `w₁ = w₃`, `d(x₂) ≥ 4`, `a ∈ S₂` (`N(a) = {w₁, z}`), `z ≠ x₂`,
`N(z) = {a, b, c}` with `b, c ∈ S₂`. -/
private lemma claim5B_sameW_d2ge4_star {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G) (hconn : G.Connected)
    (_htri : ∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬G.Adj c a)
    {x₀ x₁ x₂ x₃ u₁ u₃ w₁ a z b c : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h30 : G.Adj x₃ x₀)
    (h1u1 : G.Adj x₁ u₁) (h3u3 : G.Adj x₃ u₃) (hu1w : G.Adj u₁ w₁) (hu3w : G.Adj u₃ w₁)
    (hwa : G.Adj w₁ a) (haz : G.Adj a z) (hzb : G.Adj z b) (hzc : G.Adj z c)
    (hd0 : G.degree x₀ = 2) (hd2_4 : 4 ≤ G.degree x₂)
    (hdu1 : G.degree u₁ = 2) (hdu3 : G.degree u₃ = 2) (hda : G.degree a = 2)
    (hdb : G.degree b = 2) (hdc : G.degree c = 2)
    (hN0 : ∀ u, G.Adj x₀ u ↔ u = x₁ ∨ u = x₃)
    (hN1 : ∀ u, G.Adj x₁ u ↔ u = x₀ ∨ u = x₂ ∨ u = u₁)
    (hN3 : ∀ u, G.Adj x₃ u ↔ u = x₀ ∨ u = x₂ ∨ u = u₃)
    (hNu1 : ∀ u, G.Adj u₁ u ↔ u = x₁ ∨ u = w₁)
    (hNu3 : ∀ u, G.Adj u₃ u ↔ u = x₃ ∨ u = w₁)
    (hNw1 : ∀ u, G.Adj w₁ u ↔ u = u₁ ∨ u = u₃ ∨ u = a)
    (hNa : ∀ u, G.Adj a u ↔ u = w₁ ∨ u = z)
    (hNz : ∀ u, G.Adj z u ↔ u = a ∨ u = b ∨ u = c)
    (hQ8_card : ({x₀, x₁, x₃, u₁, u₃, w₁, a, z} : Finset (Fin n)).card = 8)
    (hx2Q8 : x₂ ∉ ({x₀, x₁, x₃, u₁, u₃, w₁, a, z} : Finset (Fin n)))
    (hbQ8 : b ∉ ({x₀, x₁, x₃, u₁, u₃, w₁, a, z} : Finset (Fin n)))
    (hcQ8 : c ∉ ({x₀, x₁, x₃, u₁, u₃, w₁, a, z} : Finset (Fin n)))
    (hbc : b ≠ c) (hbx2 : b ≠ x₂) (hcx2 : c ≠ x₂) (h13 : x₁ ≠ x₃) :
    2 * totalDominationNumber G ≤ n := by
  let Q₈ : Finset (Fin n) := {x₀, x₁, x₃, u₁, u₃, w₁, a, z}
  change Q₈.card = 8 at hQ8_card
  change x₂ ∉ Q₈ at hx2Q8
  change b ∉ Q₈ at hbQ8
  change c ∉ Q₈ at hcQ8
  have hQ8_to_S : ∀ t : Fin n, t ∉ Q₈ → (∃ q ∈ Q₈, G.Adj t q) → t = x₂ ∨ t = b ∨ t = c := by
    intro t htQ ⟨q, hqQ, htq⟩
    simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hqQ
    rcases hqQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (hN0 t).mp htq.symm with rfl | rfl <;> simp [Q₈] at htQ
    · rcases (hN1 t).mp htq.symm with rfl | rfl | rfl
      · simp [Q₈] at htQ
      · exact Or.inl rfl
      · simp [Q₈] at htQ
    · rcases (hN3 t).mp htq.symm with rfl | rfl | rfl
      · simp [Q₈] at htQ
      · exact Or.inl rfl
      · simp [Q₈] at htQ
    · rcases (hNu1 t).mp htq.symm with rfl | rfl <;> simp [Q₈] at htQ
    · rcases (hNu3 t).mp htq.symm with rfl | rfl <;> simp [Q₈] at htQ
    · rcases (hNw1 t).mp htq.symm with rfl | rfl | rfl <;> simp [Q₈] at htQ
    · rcases (hNa t).mp htq.symm with rfl | rfl <;> simp [Q₈] at htQ
    · rcases (hNz t).mp htq.symm with rfl | rfl | rfl
      · simp [Q₈] at htQ
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hx2_sdiff : (G.neighborFinset x₂ \ Q₈).card = G.degree x₂ - 2 := by
    have h := card_neighborFinset_sdiff_eq G x₂ Q₈ {x₁, x₃} (fun u => by
      constructor
      · rintro ⟨hx2u, huQ⟩
        simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at huQ
        rcases huQ with h | h | h | h | h | h | h | h
        · rw [h] at hx2u; rcases (hN0 x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
        · rw [h]; simp
        · rw [h]; simp
        · rw [h] at hx2u; rcases (hNu1 x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
        · rw [h] at hx2u; rcases (hNu3 x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
        · rw [h] at hx2u; rcases (hNw1 x₂).mp hx2u.symm with h' | h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
        · rw [h] at hx2u; rcases (hNa x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
        · rw [h] at hx2u; rcases (hNz x₂).mp hx2u.symm with h' | h' | h'
          · exact (hx2Q8 (by simp [Q₈, h'])).elim
          · exact (hbx2 h'.symm).elim
          · exact (hcx2 h'.symm).elim
      · intro hu; rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact ⟨h12.symm, by simp [Q₈]⟩
        · rw [Finset.mem_singleton.mp hu']; exact ⟨h23, by simp [Q₈]⟩)
    rw [h, Finset.card_pair h13]
  have hb_sdiff : (G.neighborFinset b \ Q₈).card = 1 := by
    have h := card_neighborFinset_sdiff_eq G b Q₈ {z} (fun u => by
      constructor
      · rintro ⟨hbu, huQ⟩
        simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at huQ
        rcases huQ with h | h | h | h | h | h | h | h
        · rw [h] at hbu; exact (hind b x₀ hbu hdb hd0).elim
        · rw [h] at hbu; rcases (hN1 b).mp hbu.symm with h' | h' | h'
          · exact (hbQ8 (by simp [Q₈, h'])).elim
          · exact (hbx2 h').elim
          · exact (hbQ8 (by simp [Q₈, h'])).elim
        · rw [h] at hbu; rcases (hN3 b).mp hbu.symm with h' | h' | h'
          · exact (hbQ8 (by simp [Q₈, h'])).elim
          · exact (hbx2 h').elim
          · exact (hbQ8 (by simp [Q₈, h'])).elim
        · rw [h] at hbu; exact (hind b u₁ hbu hdb hdu1).elim
        · rw [h] at hbu; exact (hind b u₃ hbu hdb hdu3).elim
        · rw [h] at hbu; rcases (hNw1 b).mp hbu.symm with h' | h' | h' <;> exact (hbQ8 (by simp [Q₈, h'])).elim
        · rw [h] at hbu; exact (hind b a hbu hdb hda).elim
        · rw [h]; simp
      · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hzb.symm, by simp [Q₈]⟩)
    rw [h, hdb, Finset.card_singleton]
  have hc_sdiff : (G.neighborFinset c \ Q₈).card = 1 := by
    have h := card_neighborFinset_sdiff_eq G c Q₈ {z} (fun u => by
      constructor
      · rintro ⟨hcu, huQ⟩
        simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at huQ
        rcases huQ with h | h | h | h | h | h | h | h
        · rw [h] at hcu; exact (hind c x₀ hcu hdc hd0).elim
        · rw [h] at hcu; rcases (hN1 c).mp hcu.symm with h' | h' | h'
          · exact (hcQ8 (by simp [Q₈, h'])).elim
          · exact (hcx2 h').elim
          · exact (hcQ8 (by simp [Q₈, h'])).elim
        · rw [h] at hcu; rcases (hN3 c).mp hcu.symm with h' | h' | h'
          · exact (hcQ8 (by simp [Q₈, h'])).elim
          · exact (hcx2 h').elim
          · exact (hcQ8 (by simp [Q₈, h'])).elim
        · rw [h] at hcu; exact (hind c u₁ hcu hdc hdu1).elim
        · rw [h] at hcu; exact (hind c u₃ hcu hdc hdu3).elim
        · rw [h] at hcu; rcases (hNw1 c).mp hcu.symm with h' | h' | h' <;> exact (hcQ8 (by simp [Q₈, h'])).elim
        · rw [h] at hcu; exact (hind c a hcu hdc hda).elim
        · rw [h]; simp
      · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hzc.symm, by simp [Q₈]⟩)
    rw [h, hdc, Finset.card_singleton]
  -- Helper for one-adjacent subcase: G.Adj b' x₂, ¬G.Adj c' x₂
  have hone : ∀ b' c' : Fin n, b' ≠ c' → b' ≠ x₂ → c' ≠ x₂ → b' ∉ Q₈ → c' ∉ Q₈ →
      G.Adj z b' → G.Adj z c' → G.degree b' = 2 → G.degree c' = 2 →
      (∀ u, G.Adj z u ↔ u = a ∨ u = b' ∨ u = c') →
      (∀ t : Fin n, t ∉ Q₈ → (∃ q ∈ Q₈, G.Adj t q) → t = x₂ ∨ t = b' ∨ t = c') →
      G.Adj b' x₂ → ¬G.Adj c' x₂ → 2 * totalDominationNumber G ≤ n := by
    intro b' c' hbc' hbx2' hcx2' hb'Q hc'Q hzb' hzc' hdb' hdc' hNz' hQ8S' hbx2_adj hcx2_nadj
    have hNb' : ∀ u, G.Adj b' u ↔ u = z ∨ u = x₂ := by
      obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdb' hzb'.symm
      have : w = x₂ := by rcases (hiff x₂).mp hbx2_adj with rfl | rfl; exact (hx2Q8 (by simp [Q₈])).elim; rfl
      subst this; exact hiff
    obtain ⟨wc, hwc_nez, hc'wc, hNc'⟩ := exists_other_neighbor_of_deg2 hdc' hzc'.symm
    have hdwc_ge3 : 3 ≤ G.degree wc := by have := hLW.1 wc; have := hind c' wc hc'wc hdc'; omega
    have hwc_nex2 : wc ≠ x₂ := fun h => by subst h; exact hcx2_nadj hc'wc
    have hwc_neb' : wc ≠ b' := fun h => by subst h; omega
    have hwc_nec' : wc ≠ c' := hc'wc.ne.symm
    have hwcQ8 : wc ∉ Q₈ := by
      intro hmem
      simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h | h
      · exact hind c' x₀ (h ▸ hc'wc) hdc' hd0
      · rcases (hN1 c').mp (h ▸ hc'wc.symm) with h' | h' | h'
        · exact hc'Q (by simp [Q₈, h'])
        · exact hcx2' h'
        · exact hc'Q (by simp [Q₈, h'])
      · rcases (hN3 c').mp (h ▸ hc'wc.symm) with h' | h' | h'
        · exact hc'Q (by simp [Q₈, h'])
        · exact hcx2' h'
        · exact hc'Q (by simp [Q₈, h'])
      · exact hind c' u₁ (h ▸ hc'wc) hdc' hdu1
      · exact hind c' u₃ (h ▸ hc'wc) hdc' hdu3
      · rcases (hNw1 c').mp (h ▸ hc'wc.symm) with h' | h' | h' <;> exact hc'Q (by simp [Q₈, h'])
      · exact hind c' a (h ▸ hc'wc) hdc' hda
      · exact hwc_nez h
    let Q₁₀ : Finset (Fin n) := insert b' (insert c' Q₈)
    have hQ10 : Q₁₀.card = 10 := by
      simp only [Q₁₀]
      rw [Finset.card_insert_of_notMem (by simp [hbc', hb'Q]),
          Finset.card_insert_of_notMem hc'Q, hQ8_card]
    have hx2Q10 : x₂ ∉ Q₁₀ := by simp [Q₁₀, hbx2'.symm, hcx2'.symm, hx2Q8]
    have hwcQ10 : wc ∉ Q₁₀ := by simp [Q₁₀, hwc_neb', hwc_nec', hwcQ8]
    have hQ10_to_S : ∀ t : Fin n, t ∉ Q₁₀ → (∃ q ∈ Q₁₀, G.Adj t q) → t = x₂ ∨ t = wc := by
      intro t htQ ⟨q, hqQ, htq⟩
      rcases Finset.mem_insert.mp hqQ with rfl | hq9
      · rcases (hNb' t).mp htq.symm with rfl | rfl
        · simp [Q₁₀, Q₈] at htQ
        · exact Or.inl rfl
      · rcases Finset.mem_insert.mp hq9 with rfl | hq8
        · rcases (hNc' t).mp htq.symm with rfl | rfl
          · simp [Q₁₀, Q₈] at htQ
          · exact Or.inr rfl
        · have htQ8 : t ∉ Q₈ := fun h => htQ (by simp [Q₁₀, h])
          rcases hQ8S' t htQ8 ⟨q, hq8, htq⟩ with rfl | rfl | rfl
          · exact Or.inl rfl
          · simp [Q₁₀] at htQ
          · simp [Q₁₀] at htQ
    have hx2_sdiff10 : (G.neighborFinset x₂ \ Q₁₀).card = G.degree x₂ - 3 := by
      have h := card_neighborFinset_sdiff_eq G x₂ Q₁₀ {x₁, x₃, b'} (fun u => by
        constructor
        · rintro ⟨hx2u, huQ⟩
          rcases Finset.mem_insert.mp huQ with h | hu9
          · rw [h]; simp
          · rcases Finset.mem_insert.mp hu9 with h | hu8
            · rw [h] at hx2u; exact (hcx2_nadj hx2u.symm).elim
            · have : u ∈ ({x₁, x₃} : Finset (Fin n)) := by
                simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hu8
                rcases hu8 with h | h | h | h | h | h | h | h
                · rw [h] at hx2u; rcases (hN0 x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
                · rw [h]; simp
                · rw [h]; simp
                · rw [h] at hx2u; rcases (hNu1 x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
                · rw [h] at hx2u; rcases (hNu3 x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
                · rw [h] at hx2u; rcases (hNw1 x₂).mp hx2u.symm with h' | h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
                · rw [h] at hx2u; rcases (hNa x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
                · rw [h] at hx2u; rcases (hNz' x₂).mp hx2u.symm with h' | h' | h'
                  · exact (hx2Q8 (by simp [Q₈, h'])).elim
                  · exact (hbx2' h'.symm).elim
                  · exact (hcx2' h'.symm).elim
              rcases Finset.mem_insert.mp this with rfl | h'
              · simp
              · rw [Finset.mem_singleton.mp h']; simp
        · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact ⟨h12.symm, by simp [Q₁₀, Q₈]⟩
          · exact ⟨h23, by simp [Q₁₀, Q₈]⟩
          · exact ⟨hbx2_adj.symm, by simp [Q₁₀]⟩)
      have hx1_neb' : x₁ ≠ b' := fun h => hb'Q (by simp [Q₈, h])
      have hx3_neb' : x₃ ≠ b' := fun h => hb'Q (by simp [Q₈, h])
      have h3 : ({x₁, x₃, b'} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h13, hx1_neb']),
            Finset.card_pair hx3_neb']
      rw [h, h3]
    have hwc_sdiff10 : (G.neighborFinset wc \ Q₁₀).card = G.degree wc - 1 := by
      have h := card_neighborFinset_sdiff_eq G wc Q₁₀ {c'} (fun u => by
        constructor
        · rintro ⟨hwcu, huQ⟩
          rcases Finset.mem_insert.mp huQ with h | hu9
          · rw [h] at hwcu; rcases (hNb' wc).mp hwcu.symm with h' | h'
            · exact (hwcQ8 (by simp [Q₈, h'])).elim
            · exact (hwc_nex2 h').elim
          · rcases Finset.mem_insert.mp hu9 with h | hu8
            · rw [h]; simp
            · rcases hQ8S' wc hwcQ8 ⟨u, hu8, hwcu⟩ with h | h | h
              · exact (hwc_nex2 h).elim
              · exact (hwc_neb' h).elim
              · exact (hwc_nec' h).elim
        · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hc'wc.symm, by simp [Q₁₀]⟩)
      rw [h, Finset.card_singleton]
    have hD5_card : ({x₀, x₁, w₁, a, z} : Finset (Fin n)).card ≤ 5 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
        (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
          (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)) 1)
    have hD5_dom10 : ∀ q ∈ Q₁₀, ∃ d ∈ ({x₀, x₁, w₁, a, z} : Finset (Fin n)), G.Adj d q := by
      intro q hq
      simp only [Q₁₀, Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨z, by simp, hzb'⟩
      · exact ⟨z, by simp, hzc'⟩
      · exact ⟨x₁, by simp, h01.symm⟩
      · exact ⟨x₀, by simp, h01⟩
      · exact ⟨x₀, by simp, h30.symm⟩
      · exact ⟨x₁, by simp, h1u1⟩
      · exact ⟨w₁, by simp, hu3w.symm⟩
      · exact ⟨a, by simp, hwa.symm⟩
      · exact ⟨w₁, by simp, hwa⟩
      · exact ⟨a, by simp, haz⟩
    by_cases hx2wc : G.Adj x₂ wc
    · obtain ⟨hdwc_3, hwc_all2⟩ := claim1_of_deg_ge4 hLW hmin hind hx2wc hd2_4 hdwc_ge3
      obtain ⟨d, hd_nex2, hd_nec', hwcd, hNwc⟩ :=
        exists_third_neighbor_of_deg3 hdwc_3 hx2wc.symm hc'wc.symm hcx2'.symm
      have hdd : G.degree d = 2 := hwc_all2 d hwcd hd_nex2
      by_cases hd2_6 : 6 ≤ G.degree x₂
      · -- domBlock on Q₁₀ with E = ∅, k = 5
        have hLW' : IsLamWei (induceAddEdges G Q₁₀ ∅) := by
          refine isLamWei_induceAddEdges hLW.1 hind Q₁₀ ∅ {x₂, wc}
            (fun t htQ h => by rcases hQ10_to_S t htQ h with rfl | rfl <;> simp)
            (fun _ he => by simp at he) ?_ ?_ ?_
          · intro v hvS
            rw [induceAddEdges_empty_degree]
            rcases Finset.mem_insert.mp hvS with h | h
            · rw [h, hx2_sdiff10]; omega
            · rw [Finset.mem_singleton.mp h, hwc_sdiff10]; omega
          · intro v hvS hv2 u w hvu hvw hu2 hw2
            rw [induceAddEdges_empty_degree] at hv2 hu2 hw2
            rcases Finset.mem_insert.mp hvS with h | h
            · rw [h, hx2_sdiff10] at hv2; omega
            · have hv_wc := Finset.mem_singleton.mp h
              have hvuG : G.Adj wc u.1 := hv_wc ▸ (induceAddEdges_empty_adj G Q₁₀ v u).mp hvu
              have hvwG : G.Adj wc w.1 := hv_wc ▸ (induceAddEdges_empty_adj G Q₁₀ v w).mp hvw
              have hu_d : u.1 = d := by
                rcases (hNwc u.1).mp hvuG with h' | h' | h'
                · rw [h', hx2_sdiff10] at hu2; omega
                · exact (u.2 (by simp [Q₁₀, h'])).elim
                · exact h'
              have hw_d : w.1 = d := by
                rcases (hNwc w.1).mp hvwG with h' | h' | h'
                · rw [h', hx2_sdiff10] at hw2; omega
                · exact (w.2 (by simp [Q₁₀, h'])).elim
                · exact h'
              exact Subtype.ext (hu_d.trans hw_d.symm)
          · intro _ _ _ u huS w hwS _ _ hu2 hw2
            rw [induceAddEdges_empty_degree] at hu2 hw2
            have hu_wc : u.1 = wc := by
              rcases Finset.mem_insert.mp huS with h | h
              · rw [h, hx2_sdiff10] at hu2; omega
              · exact Finset.mem_singleton.mp h
            have hw_wc : w.1 = wc := by
              rcases Finset.mem_insert.mp hwS with h | h
              · rw [h, hx2_sdiff10] at hw2; omega
              · exact Finset.mem_singleton.mp h
            exact Subtype.ext (hu_wc.trans hw_wc.symm)
        exact close_by_domBlock ih (Q := Q₁₀) (D₀ := {x₀, x₁, w₁, a, z}) (k := 5) ∅
          ⟨x₀, by simp [Q₁₀, Q₈]⟩ (by omega) hD5_card hD5_dom10 (fun _ _ _ h => by simp at h) hLW'
      · have hsub_x2 : ({x₁, x₃, b', wc} : Finset (Fin n)) ⊆ G.neighborFinset x₂ := by
          intro t ht; rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact h12.symm
          · exact h23
          · exact hbx2_adj.symm
          · exact hx2wc
        have hx1_neb' : x₁ ≠ b' := fun h => hb'Q (by simp [Q₈, h])
        have hx3_neb' : x₃ ≠ b' := fun h => hb'Q (by simp [Q₈, h])
        have hx1_newc : x₁ ≠ wc := fun h => hwcQ8 (by simp [Q₈, h])
        have hx3_newc : x₃ ≠ wc := fun h => hwcQ8 (by simp [Q₈, h])
        have h4card : ({x₁, x₃, b', wc} : Finset (Fin n)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [h13, hx1_neb', hx1_newc]),
              Finset.card_insert_of_notMem (by simp [hx3_neb', hx3_newc]),
              Finset.card_pair hwc_neb'.symm]
        have hdQ10_shared : d ∉ Q₁₀ := by
          intro h
          have : d ∈ ({c'} : Finset (Fin n)) := by
            rcases Finset.mem_insert.mp h with h' | h9
            · rcases (hNb' wc).mp (h' ▸ hwcd.symm) with h'' | h''
              · exact (hwcQ8 (by simp [Q₈, h''])).elim
              · exact (hwc_nex2 h'').elim
            · rcases Finset.mem_insert.mp h9 with h' | h8
              · rw [h']; simp
              · rcases hQ8S' wc hwcQ8 ⟨d, h8, hwcd⟩ with h' | h' | h'
                · exact (hwc_nex2 h').elim
                · exact (hwc_neb' h').elim
                · exact (hwc_nec' h').elim
          exact hd_nec' (Finset.mem_singleton.mp this)
        by_cases hd2_4eq : G.degree x₂ = 4
        · have hNx2 : G.neighborFinset x₂ = {x₁, x₃, b', wc} :=
            (Finset.eq_of_subset_of_card_le hsub_x2 (by
              rw [SimpleGraph.card_neighborFinset_eq_degree, hd2_4eq, h4card])).symm
          let Q₁₁ : Finset (Fin n) := insert x₂ Q₁₀
          have hQ11 : Q₁₁.card = 11 := by rw [Finset.card_insert_of_notMem hx2Q10, hQ10]
          have hwcQ11 : wc ∉ Q₁₁ := by simp [Q₁₁, hwc_nex2, hwcQ10]
          have hQ11_to_wc : ∀ t : Fin n, t ∉ Q₁₁ → (∃ q ∈ Q₁₁, G.Adj t q) → t = wc := by
            intro t htQ ⟨q, hqQ, htq⟩
            rcases Finset.mem_insert.mp hqQ with h | hq10
            · rw [h] at htq
              have ht_in : t ∈ ({x₁, x₃, b', wc} : Finset (Fin n)) :=
                hNx2 ▸ (SimpleGraph.mem_neighborFinset G x₂ t).mpr htq.symm
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
              rcases ht_in with rfl | rfl | rfl | rfl
              · simp [Q₁₁, Q₁₀, Q₈] at htQ
              · simp [Q₁₁, Q₁₀, Q₈] at htQ
              · simp [Q₁₁, Q₁₀] at htQ
              · rfl
            · have ht10 : t ∉ Q₁₀ := fun h => htQ (by simp [Q₁₁, h])
              rcases hQ10_to_S t ht10 ⟨q, hq10, htq⟩ with rfl | rfl
              · simp [Q₁₁] at htQ
              · rfl
          have hdQ11 : d ∉ Q₁₁ := by simp [Q₁₁, hd_nex2, hdQ10_shared]
          have hwc_out : 1 ≤ (G.neighborFinset wc \ Q₁₁).card :=
            Finset.card_pos.mpr ⟨d, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwcd, hdQ11⟩⟩
          refine close_by_induce_attachX_single ih hLW.1 hind hwcQ11 (k := 5) (by omega) (by omega) ?_ hQ11_to_wc hwc_out
          refine ⟨{x₀, x₁, w₁, a, x₂}, ?_, fun q hq => ?_, ⟨x₂, by simp, hx2wc⟩⟩
          · exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
              (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
                (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)) 1)
          · simp only [Q₁₁, Q₁₀, Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inr ⟨x₁, by simp, h12⟩
            · exact Or.inr ⟨x₂, by simp, hbx2_adj.symm⟩
            · exact Or.inl hc'wc.symm
            · exact Or.inr ⟨x₁, by simp, h01.symm⟩
            · exact Or.inr ⟨x₀, by simp, h01⟩
            · exact Or.inr ⟨x₀, by simp, h30.symm⟩
            · exact Or.inr ⟨x₁, by simp, h1u1⟩
            · exact Or.inr ⟨w₁, by simp, hu3w.symm⟩
            · exact Or.inr ⟨a, by simp, hwa.symm⟩
            · exact Or.inr ⟨w₁, by simp, hwa⟩
            · exact Or.inr ⟨a, by simp, haz⟩
        · have hd2_5 : G.degree x₂ = 5 := by omega
          have hcard1 : (G.neighborFinset x₂ \ {x₁, x₃, b', wc}).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub_x2, SimpleGraph.card_neighborFinset_eq_degree, hd2_5, h4card]
          obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcard1
          have he_mem : e ∈ G.neighborFinset x₂ \ {x₁, x₃, b', wc} := by rw [he_eq]; simp
          have hx2e : G.Adj x₂ e := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp he_mem).1
          have he_not4 : e ∉ ({x₁, x₃, b', wc} : Finset (Fin n)) := (Finset.mem_sdiff.mp he_mem).2
          have hNx2 : ∀ t, G.Adj x₂ t ↔ t = x₁ ∨ t = x₃ ∨ t = b' ∨ t = wc ∨ t = e := by
            intro t; constructor
            · intro ht
              by_cases h4 : t ∈ ({x₁, x₃, b', wc} : Finset (Fin n))
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h4
                rcases h4 with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · have : t ∈ G.neighborFinset x₂ \ {x₁, x₃, b', wc} :=
                  Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ht, h4⟩
                rw [he_eq, Finset.mem_singleton] at this
                exact Or.inr (Or.inr (Or.inr (Or.inr this)))
            · rintro (rfl | rfl | rfl | rfl | rfl)
              · exact h12.symm
              · exact h23
              · exact hbx2_adj.symm
              · exact hx2wc
              · exact hx2e
          let Q₁₂ : Finset (Fin n) := insert x₂ (insert wc Q₁₀)
          have hQ12 : Q₁₂.card = 12 := by
            rw [Finset.card_insert_of_notMem (by simp [hwc_nex2.symm, hx2Q10]),
                Finset.card_insert_of_notMem hwcQ10, hQ10]
          have heQ10 : e ∉ Q₁₀ := by
            intro he10
            have : e ∈ ({x₁, x₃, b'} : Finset (Fin n)) := by
              rcases Finset.mem_insert.mp he10 with h | he9
              · rw [h]; simp
              · rcases Finset.mem_insert.mp he9 with h | he8
                · exact (hcx2_nadj (h ▸ hx2e.symm)).elim
                · simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at he8
                  rcases he8 with h | h | h | h | h | h | h | h
                  · rw [h] at hx2e; rcases (hN0 x₂).mp hx2e.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
                  · rw [h]; simp
                  · rw [h]; simp
                  · rw [h] at hx2e; rcases (hNu1 x₂).mp hx2e.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
                  · rw [h] at hx2e; rcases (hNu3 x₂).mp hx2e.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
                  · rw [h] at hx2e; rcases (hNw1 x₂).mp hx2e.symm with h' | h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
                  · rw [h] at hx2e; rcases (hNa x₂).mp hx2e.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
                  · rw [h] at hx2e; rcases (hNz' x₂).mp hx2e.symm with h' | h' | h'
                    · exact (hx2Q8 (by simp [Q₈, h'])).elim
                    · exact (hbx2' h'.symm).elim
                    · exact (hcx2' h'.symm).elim
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h | h <;> exact he_not4 (by simp [h])
          have heQ12 : e ∉ Q₁₂ := by
            simp only [Q₁₂, Finset.mem_insert, not_or]
            exact ⟨hx2e.ne.symm, fun h => he_not4 (by simp [h]), heQ10⟩
          have hdQ10 : d ∉ Q₁₀ := hdQ10_shared
          have hdQ12 : d ∉ Q₁₂ := by simp [Q₁₂, hd_nex2, hwcd.ne.symm, hdQ10]
          have hQ12_to_ed : ∀ t : Fin n, t ∉ Q₁₂ → (∃ q ∈ Q₁₂, G.Adj t q) → t = e ∨ t = d := by
            intro t htQ ⟨q, hqQ, htq⟩
            rcases Finset.mem_insert.mp hqQ with h | hq11
            · rw [h] at htq
              rcases (hNx2 t).mp htq.symm with rfl | rfl | rfl | rfl | rfl
              · simp [Q₁₂, Q₁₀, Q₈] at htQ
              · simp [Q₁₂, Q₁₀, Q₈] at htQ
              · simp [Q₁₂, Q₁₀] at htQ
              · simp [Q₁₂] at htQ
              · exact Or.inl rfl
            · rcases Finset.mem_insert.mp hq11 with h | hq10
              · rw [h] at htq
                rcases (hNwc t).mp htq.symm with rfl | rfl | rfl
                · simp [Q₁₂] at htQ
                · simp [Q₁₂, Q₁₀] at htQ
                · exact Or.inr rfl
              · have ht10 : t ∉ Q₁₀ := fun h => htQ (by simp [Q₁₂, h])
                rcases hQ10_to_S t ht10 ⟨q, hq10, htq⟩ with rfl | rfl <;> simp [Q₁₂] at htQ
          have hD6_card : ({x₀, x₁, w₁, a, x₂, wc} : Finset (Fin n)).card ≤ 6 :=
            le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
              (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
                (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
                  (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)) 1)) 1)
          have hD6_dom12 : ∀ q ∈ Q₁₂, ∃ t ∈ ({x₀, x₁, w₁, a, x₂, wc} : Finset (Fin n)), G.Adj t q := by
            intro q hq
            simp only [Q₁₂, Q₁₀, Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨x₁, by simp, h12⟩
            · exact ⟨x₂, by simp, hx2wc⟩
            · exact ⟨x₂, by simp, hbx2_adj.symm⟩
            · exact ⟨wc, by simp, hc'wc.symm⟩
            · exact ⟨x₁, by simp, h01.symm⟩
            · exact ⟨x₀, by simp, h01⟩
            · exact ⟨x₀, by simp, h30.symm⟩
            · exact ⟨x₁, by simp, h1u1⟩
            · exact ⟨w₁, by simp, hu3w.symm⟩
            · exact ⟨a, by simp, hwa.symm⟩
            · exact ⟨w₁, by simp, hwa⟩
            · exact ⟨a, by simp, haz⟩
          by_cases hed : e = d
          · subst e
            have hNd : ∀ t, G.Adj d t ↔ t = wc ∨ t = x₂ := by
              obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdd hwcd.symm
              have : w = x₂ := by rcases (hiff x₂).mp hx2e.symm with rfl | rfl; exact (hx2wc.ne rfl).elim; rfl
              subst this; exact hiff
            refine close_of_closed_tds hconn (S := insert d Q₁₂) (D := {x₀, x₁, w₁, a, x₂, wc})
              ⟨d, by simp⟩ ?_ ?_ (by rw [Finset.card_insert_of_notMem hdQ12, hQ12]; omega)
            · intro p hp q hpq
              rcases Finset.mem_insert.mp hp with rfl | hp12
              · rcases (hNd q).mp hpq with rfl | rfl <;> simp [Q₁₂]
              · by_cases hq12 : q ∈ Q₁₂
                · exact Finset.mem_insert_of_mem hq12
                · rcases hQ12_to_ed q hq12 ⟨p, hp12, hpq.symm⟩ with h | h <;> (rw [h]; exact Finset.mem_insert_self d Q₁₂)
            · intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hv12
              · exact ⟨wc, by simp, hwcd⟩
              · exact hD6_dom12 v hv12
          · refine close_by_induce_attachZ_degEq ih hLW.1 hind (Q := Q₁₂) (A_raw := {e, d})
              (D₀ := {x₀, x₁, w₁, a, x₂, wc}) (k := 6)
              ⟨e, by simp⟩
              (by rw [Finset.disjoint_left]; intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'; exact heQ12; rw [Finset.mem_singleton.mp ht']; exact hdQ12)
              (by omega) (by omega) hD6_card hD6_dom12
              (fun t ht => by
                rcases Finset.mem_insert.mp ht with rfl | ht'
                · exact ⟨x₂, by simp, hx2e⟩
                · rw [Finset.mem_singleton.mp ht']; exact ⟨wc, by simp, hwcd⟩)
              (fun t htQ h => by rcases hQ12_to_ed t htQ h with rfl | rfl <;> simp) ?_
            intro t ht
            rcases Finset.mem_insert.mp ht with hte | ht'
            · rw [hte]
              have h := card_neighborFinset_sdiff_eq G e Q₁₂ {x₂} (fun u => by
                constructor
                · rintro ⟨heu, huQ⟩
                  rcases Finset.mem_insert.mp huQ with h' | hu11
                  · rw [h']; simp
                  · rcases Finset.mem_insert.mp hu11 with h' | hu10
                    · rw [h'] at heu; rcases (hNwc e).mp heu.symm with h'' | h'' | h''
                      · exact (hx2e.ne h''.symm).elim
                      · exact (heQ10 (by simp [Q₁₀, h''])).elim
                      · exact (hed h'').elim
                    · rcases hQ10_to_S e heQ10 ⟨u, hu10, heu⟩ with h' | h'
                      · exact (hx2e.ne h'.symm).elim
                      · exact (he_not4 (by simp [h'])).elim
                · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hx2e.symm, by simp [Q₁₂]⟩)
              rw [h, Finset.card_singleton]; have := hLW.1 e; omega
            · rw [Finset.mem_singleton.mp ht']
              have h := card_neighborFinset_sdiff_eq G d Q₁₂ {wc} (fun u => by
                constructor
                · rintro ⟨hdu, huQ⟩
                  rcases Finset.mem_insert.mp huQ with h' | hu11
                  · rw [h'] at hdu; rcases (hNx2 d).mp hdu.symm with h'' | h'' | h'' | h'' | h''
                    · exact (hdQ10 (by simp [Q₁₀, Q₈, h''])).elim
                    · exact (hdQ10 (by simp [Q₁₀, Q₈, h''])).elim
                    · exact (hdQ10 (by simp [Q₁₀, h''])).elim
                    · exact (hwcd.ne h''.symm).elim
                    · exact (hed h''.symm).elim
                  · rcases Finset.mem_insert.mp hu11 with h' | hu10
                    · rw [h']; simp
                    · rcases hQ10_to_S d hdQ10 ⟨u, hu10, hdu⟩ with h' | h'
                      · exact (hd_nex2 h').elim
                      · exact (hwcd.ne h'.symm).elim
                · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hwcd.symm, by simp [Q₁₂]⟩)
              rw [h, Finset.card_singleton, hdd]
    · -- ¬G.Adj x₂ wc: G' = (G - Q₁₀) + s(x₂, wc), k = 5!
      let E : Finset (Sym2 (Fin n)) := {s(x₂, wc)}
      let G' := induceAddEdges G Q₁₀ E
      have hdeg_x2' : G'.degree ⟨x₂, hx2Q10⟩ = G.degree x₂ - 2 := by
        have h := induceAddEdges_deg_pair_left G Q₁₀ hx2Q10 hwcQ10 hwc_nex2.symm hx2wc
        change G'.degree ⟨x₂, hx2Q10⟩ = _ at h; rw [h, hx2_sdiff10]; omega
      have hdeg_wc' : G'.degree ⟨wc, hwcQ10⟩ = G.degree wc := by
        have h := induceAddEdges_deg_pair_right G Q₁₀ hx2Q10 hwcQ10 hwc_nex2.symm hx2wc
        change G'.degree ⟨wc, hwcQ10⟩ = _ at h; rw [h, hwc_sdiff10]; omega
      have hLW' : IsLamWei G' := by
        refine isLamWei_induceAddEdges hLW.1 hind Q₁₀ E {x₂, wc}
          (fun t htQ h => by rcases hQ10_to_S t htQ h with rfl | rfl <;> simp)
          (fun e he t ht _ => by rw [Finset.mem_singleton.mp he] at ht; rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp) ?_ ?_ ?_
        · intro v hvS
          rcases Finset.mem_insert.mp hvS with h | h
          · have : v = ⟨x₂, hx2Q10⟩ := Subtype.ext h; rw [this, hdeg_x2']; omega
          · have : v = ⟨wc, hwcQ10⟩ := Subtype.ext (Finset.mem_singleton.mp h); rw [this, hdeg_wc']; omega
        · intro v hvS hv2 u w hvu hvw hu2 hw2
          rcases Finset.mem_insert.mp hvS with h | h
          · have hveq : v = ⟨x₂, hx2Q10⟩ := Subtype.ext h
            subst hveq
            have hx2wc' : G'.Adj ⟨x₂, hx2Q10⟩ ⟨wc, hwcQ10⟩ :=
              Or.inr ⟨fun h' => hwc_nex2.symm (congrArg Subtype.val h'), by simp [E]⟩
            obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hv2 hx2wc'
            have hu_eq : u = t := by
              rcases (hiff u).mp hvu with rfl | rfl
              · rw [hdeg_wc'] at hu2; omega
              · rfl
            have hw_eq : w = t := by
              rcases (hiff w).mp hvw with rfl | rfl
              · rw [hdeg_wc'] at hw2; omega
              · rfl
            exact hu_eq.trans hw_eq.symm
          · have : v = ⟨wc, hwcQ10⟩ := Subtype.ext (Finset.mem_singleton.mp h); rw [this, hdeg_wc'] at hv2; omega
        · intro _ _ _ u huS w hwS _ _ hu2 hw2
          have hu_x2 : u.1 = x₂ := by
            rcases Finset.mem_insert.mp huS with h | h; exact h
            have : u = ⟨wc, hwcQ10⟩ := Subtype.ext (Finset.mem_singleton.mp h); rw [this, hdeg_wc'] at hu2; omega
          have hw_x2 : w.1 = x₂ := by
            rcases Finset.mem_insert.mp hwS with h | h; exact h
            have : w = ⟨wc, hwcQ10⟩ := Subtype.ext (Finset.mem_singleton.mp h); rw [this, hdeg_wc'] at hw2; omega
          exact Subtype.ext (hu_x2.trans hw_x2.symm)
      have hD5a_card : ({x₁, w₁, a, z, c'} : Finset (Fin n)).card ≤ 5 :=
        le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
          (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
            (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)) 1)
      exact close_by_block_pair ih hx2Q10 hwcQ10 ⟨x₀, by simp [Q₁₀, Q₈]⟩ (k := 5) (by omega) hLW'
        (Dab := {x₁, w₁, a, z, c'}) (Da := {x₁, w₁, a, z, c'})
        (Db := {x₀, x₁, w₁, a, z}) (D0 := {x₀, x₁, w₁, a, z})
        hD5a_card hD5a_card hD5_card hD5_card
        (fun q hq => by
          simp only [Q₁₀, Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr ⟨z, by simp, hzb'⟩)
          · exact Or.inr (Or.inr ⟨z, by simp, hzc'⟩)
          · exact Or.inr (Or.inr ⟨x₁, by simp, h01.symm⟩)
          · exact Or.inl h12.symm
          · exact Or.inl h23
          · exact Or.inr (Or.inr ⟨x₁, by simp, h1u1⟩)
          · exact Or.inr (Or.inr ⟨w₁, by simp, hu3w.symm⟩)
          · exact Or.inr (Or.inr ⟨a, by simp, hwa.symm⟩)
          · exact Or.inr (Or.inr ⟨w₁, by simp, hwa⟩)
          · exact Or.inr (Or.inr ⟨a, by simp, haz⟩))
        ⟨⟨x₁, by simp, h12⟩, ⟨c', by simp, hc'wc⟩⟩
        (fun q hq => by
          simp only [Q₁₀, Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr ⟨z, by simp, hzb'⟩
          · exact Or.inr ⟨z, by simp, hzc'⟩
          · exact Or.inr ⟨x₁, by simp, h01.symm⟩
          · exact Or.inl h12.symm
          · exact Or.inl h23
          · exact Or.inr ⟨x₁, by simp, h1u1⟩
          · exact Or.inr ⟨w₁, by simp, hu3w.symm⟩
          · exact Or.inr ⟨a, by simp, hwa.symm⟩
          · exact Or.inr ⟨w₁, by simp, hwa⟩
          · exact Or.inr ⟨a, by simp, haz⟩)
        ⟨c', by simp, hc'wc⟩
        (fun q hq => Or.inr (hD5_dom10 q hq))
        ⟨x₁, by simp, h12⟩
        hD5_dom10
  by_cases hbx2_adj : G.Adj b x₂ <;> by_cases hcx2_adj : G.Adj c x₂
  · -- Both b, c adjacent to x₂: Q₁₀ = Q₈ ∪ {b, c}, D₀ = {x₀, x₁, w₁, a, z}
    have hNb : ∀ u, G.Adj b u ↔ u = z ∨ u = x₂ := by
      obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdb hzb.symm
      have : w = x₂ := by rcases (hiff x₂).mp hbx2_adj with rfl | rfl; exact (hx2Q8 (by simp [Q₈])).elim; rfl
      subst this; exact hiff
    have hNc : ∀ u, G.Adj c u ↔ u = z ∨ u = x₂ := by
      obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdc hzc.symm
      have : w = x₂ := by rcases (hiff x₂).mp hcx2_adj with rfl | rfl; exact (hx2Q8 (by simp [Q₈])).elim; rfl
      subst this; exact hiff
    let Q₁₀ : Finset (Fin n) := insert b (insert c Q₈)
    have hQ10 : Q₁₀.card = 10 := by
      rw [Finset.card_insert_of_notMem (by simp [hbc, hbQ8]), Finset.card_insert_of_notMem hcQ8, hQ8_card]
    have hx2Q10 : x₂ ∉ Q₁₀ := by simp [Q₁₀, hbx2.symm, hcx2.symm, hx2Q8]
    have hQ10_to_x2 : ∀ t : Fin n, t ∉ Q₁₀ → (∃ q ∈ Q₁₀, G.Adj t q) → t = x₂ := by
      intro t htQ ⟨q, hqQ, htq⟩
      rcases Finset.mem_insert.mp hqQ with rfl | hq9
      · rcases (hNb t).mp htq.symm with rfl | rfl; simp [Q₁₀, Q₈] at htQ; rfl
      · rcases Finset.mem_insert.mp hq9 with rfl | hq8
        · rcases (hNc t).mp htq.symm with rfl | rfl; simp [Q₁₀, Q₈] at htQ; rfl
        · have htQ8 : t ∉ Q₈ := fun h => htQ (by simp [Q₁₀, h])
          rcases hQ8_to_S t htQ8 ⟨q, hq8, htq⟩ with rfl | rfl | rfl
          · rfl
          · simp [Q₁₀] at htQ
          · simp [Q₁₀] at htQ
    have hD5_card : ({x₀, x₁, w₁, a, z} : Finset (Fin n)).card ≤ 5 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
        (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
          (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)) 1)
    have hD5_dom10 : ∀ q ∈ Q₁₀, ∃ d ∈ ({x₀, x₁, w₁, a, z} : Finset (Fin n)), G.Adj d q := by
      intro q hq
      simp only [Q₁₀, Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨z, by simp, hzb⟩
      · exact ⟨z, by simp, hzc⟩
      · exact ⟨x₁, by simp, h01.symm⟩
      · exact ⟨x₀, by simp, h01⟩
      · exact ⟨x₀, by simp, h30.symm⟩
      · exact ⟨x₁, by simp, h1u1⟩
      · exact ⟨w₁, by simp, hu3w.symm⟩
      · exact ⟨a, by simp, hwa.symm⟩
      · exact ⟨w₁, by simp, hwa⟩
      · exact ⟨a, by simp, haz⟩
    have hx2_sdiff10 : (G.neighborFinset x₂ \ Q₁₀).card = G.degree x₂ - 4 := by
      have h := card_neighborFinset_sdiff_eq G x₂ Q₁₀ {x₁, x₃, b, c} (fun u => by
        constructor
        · rintro ⟨hx2u, huQ⟩
          rcases Finset.mem_insert.mp huQ with h | hu9
          · rw [h]; simp
          · rcases Finset.mem_insert.mp hu9 with h | hu8
            · rw [h]; simp
            · simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hu8
              rcases hu8 with h | h | h | h | h | h | h | h
              · rw [h] at hx2u; rcases (hN0 x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
              · rw [h]; simp
              · rw [h]; simp
              · rw [h] at hx2u; rcases (hNu1 x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
              · rw [h] at hx2u; rcases (hNu3 x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
              · rw [h] at hx2u; rcases (hNw1 x₂).mp hx2u.symm with h' | h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
              · rw [h] at hx2u; rcases (hNa x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q8 (by simp [Q₈, h'])).elim
              · rw [h] at hx2u; rcases (hNz x₂).mp hx2u.symm with h' | h' | h'
                · exact (hx2Q8 (by simp [Q₈, h'])).elim
                · exact (hbx2 h'.symm).elim
                · exact (hcx2 h'.symm).elim
        · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact ⟨h12.symm, by simp [Q₁₀, Q₈]⟩
          · exact ⟨h23, by simp [Q₁₀, Q₈]⟩
          · exact ⟨hbx2_adj.symm, by simp [Q₁₀]⟩
          · exact ⟨hcx2_adj.symm, by simp [Q₁₀]⟩)
      have hx1_neb : x₁ ≠ b := fun h => hbQ8 (by simp [Q₈, h])
      have hx1_nec : x₁ ≠ c := fun h => hcQ8 (by simp [Q₈, h])
      have hx3_neb : x₃ ≠ b := fun h => hbQ8 (by simp [Q₈, h])
      have hx3_nec : x₃ ≠ c := fun h => hcQ8 (by simp [Q₈, h])
      have h4 : ({x₁, x₃, b, c} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h13, hx1_neb, hx1_nec]),
            Finset.card_insert_of_notMem (by simp [hx3_neb, hx3_nec]),
            Finset.card_pair hbc]
      rw [h, h4]
    by_cases hd2_4eq : G.degree x₂ = 4
    · have hNx2_sub : G.neighborFinset x₂ ⊆ Q₁₀ := by
        have h0 : (G.neighborFinset x₂ \ Q₁₀).card = 0 := by omega
        exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      refine close_of_closed_tds hconn (S := insert x₂ Q₁₀) (D := {x₀, x₁, w₁, a, z})
        ⟨x₂, by simp⟩ ?_ ?_ (by rw [Finset.card_insert_of_notMem hx2Q10, hQ10]; omega)
      · intro p hp q hpq
        rcases Finset.mem_insert.mp hp with h | hp10
        · rw [h] at hpq; exact Finset.mem_insert_of_mem (hNx2_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hpq))
        · by_cases hq10 : q ∈ Q₁₀
          · exact Finset.mem_insert_of_mem hq10
          · rw [hQ10_to_x2 q hq10 ⟨p, hp10, hpq.symm⟩]; exact Finset.mem_insert_self x₂ Q₁₀
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv10
        · exact ⟨x₁, by simp, h12⟩
        · exact hD5_dom10 v hv10
    · exact close_by_induce_attachZ_single ih hLW.1 hind hx2Q10 (k := 5) (by omega) (by omega)
        hD5_card hD5_dom10 ⟨x₁, by simp, h12⟩ hQ10_to_x2 (by omega)
  · exact hone b c hbc hbx2 hcx2 hbQ8 hcQ8 hzb hzc hdb hdc hNz hQ8_to_S hbx2_adj hcx2_adj
  · exact hone c b hbc.symm hcx2 hbx2 hcQ8 hbQ8 hzc hzb hdc hdb
      (fun u => (hNz u).trans ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
        fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩)
      (fun t ht h => by rcases hQ8_to_S t ht h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
      hcx2_adj hbx2_adj
  · -- Neither b nor c adjacent to x₂: Q₈ + {s(b, x₂), s(c, x₂)}, k = 4!
    let E : Finset (Sym2 (Fin n)) := {s(b, x₂), s(c, x₂)}
    let G' := induceAddEdges G Q₈ E
    have hdeg_b' : G'.degree ⟨b, hbQ8⟩ = 2 := by
      have h := induceAddEdges_deg_star2_left G Q₈ hbQ8 hx2Q8 hbc hbx2 hbx2_adj
      change G'.degree ⟨b, hbQ8⟩ = _ at h; rw [h, hb_sdiff]
    have hdeg_c' : G'.degree ⟨c, hcQ8⟩ = 2 := by
      have h := induceAddEdges_deg_star2_right G Q₈ hcQ8 hx2Q8 hbc hcx2 hcx2_adj
      change G'.degree ⟨c, hcQ8⟩ = _ at h; rw [h, hc_sdiff]
    have hdeg_x2' : G'.degree ⟨x₂, hx2Q8⟩ = G.degree x₂ := by
      have h := induceAddEdges_deg_star2_center G Q₈ hbQ8 hcQ8 hx2Q8 hbc hbx2 hcx2 hbx2_adj hcx2_adj
      change G'.degree ⟨x₂, hx2Q8⟩ = _ at h; rw [h, hx2_sdiff]; omega
    have hdeg_all : ∀ v : {x : Fin n // x ∉ Q₈}, G'.degree v = G.degree v.1 := by
      intro v
      by_cases h1 : v.1 = b
      · have : v = ⟨b, hbQ8⟩ := Subtype.ext h1; rw [this, hdeg_b', hdb]
      · by_cases h2 : v.1 = c
        · have : v = ⟨c, hcQ8⟩ := Subtype.ext h2; rw [this, hdeg_c', hdc]
        · by_cases h3 : v.1 = x₂
          · have : v = ⟨x₂, hx2Q8⟩ := Subtype.ext h3; rw [this, hdeg_x2']
          · exact induceAddEdges_degree_eq G Q₈ E v
              (fun q hq hadj => by rcases hQ8_to_S v.1 v.2 ⟨q, hq, hadj⟩ with h | h | h; exact h3 h; exact h1 h; exact h2 h)
              (fun e he hv => by
                rcases Finset.mem_insert.mp he with rfl | he'
                · rcases Sym2.mem_iff.mp hv with h | h; exact h1 h; exact h3 h
                · rw [Finset.mem_singleton.mp he'] at hv; rcases Sym2.mem_iff.mp hv with h | h; exact h2 h; exact h3 h)
    have hLW' : IsLamWei G' := isLamWei_induceAddEdges_of_noS2Edge hind Q₈ E
      (fun v => by rw [hdeg_all]; exact hLW.1 v.1)
      (fun v hv => by rw [← hdeg_all]; exact hv)
      (fun u w hE hu hw => by
        simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
        rcases hE with (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)
        · rw [h] at hw; omega
        · rw [h] at hu; omega
        · rw [h] at hw; omega
        · rw [h] at hu; omega)
    have hc4 : ∀ p q r s : Fin n, ({p, q, r, s} : Finset (Fin n)).card ≤ 4 := fun _ _ _ _ =>
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
        (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)
    exact close_by_block_star2 ih hbQ8 hcQ8 hx2Q8 ⟨x₀, by simp [Q₈]⟩ (k := 4) (by omega) hLW'
      (Dboth := {x₁, x₃, a, z}) (Dc := {x₁, x₃, a, z})
      (Dab := {x₀, x₁, w₁, a}) (D0 := {x₀, x₁, w₁, a})
      (hc4 _ _ _ _) (hc4 _ _ _ _) (hc4 _ _ _ _) (hc4 _ _ _ _)
      (fun q hq => by
        simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr ⟨x₁, by simp, h01.symm⟩)
        · exact Or.inl h12.symm
        · exact Or.inl h23
        · exact Or.inr (Or.inr ⟨x₁, by simp, h1u1⟩)
        · exact Or.inr (Or.inr ⟨x₃, by simp, h3u3⟩)
        · exact Or.inr (Or.inr ⟨a, by simp, hwa.symm⟩)
        · exact Or.inr (Or.inr ⟨z, by simp, haz.symm⟩)
        · exact Or.inr (Or.inr ⟨a, by simp, haz⟩))
      ⟨⟨z, by simp, hzb⟩, ⟨z, by simp, hzc⟩, ⟨x₁, by simp, h12⟩⟩
      (fun q hq => by
        simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨x₁, by simp, h01.symm⟩
        · exact Or.inl h12.symm
        · exact Or.inl h23
        · exact Or.inr ⟨x₁, by simp, h1u1⟩
        · exact Or.inr ⟨x₃, by simp, h3u3⟩
        · exact Or.inr ⟨a, by simp, hwa.symm⟩
        · exact Or.inr ⟨z, by simp, haz.symm⟩
        · exact Or.inr ⟨a, by simp, haz⟩)
      ⟨⟨z, by simp, hzb⟩, ⟨z, by simp, hzc⟩⟩
      (fun q hq => by
        simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨x₁, by simp, h01.symm⟩
        · exact Or.inr ⟨x₀, by simp, h01⟩
        · exact Or.inr ⟨x₀, by simp, h30.symm⟩
        · exact Or.inr ⟨x₁, by simp, h1u1⟩
        · exact Or.inr ⟨w₁, by simp, hu3w.symm⟩
        · exact Or.inr ⟨a, by simp, hwa.symm⟩
        · exact Or.inr ⟨w₁, by simp, hwa⟩
        · exact Or.inr ⟨a, by simp, haz⟩)
      ⟨x₁, by simp, h12⟩
      (fun q hq => by
        simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨x₁, by simp, h01.symm⟩
        · exact ⟨x₀, by simp, h01⟩
        · exact ⟨x₀, by simp, h30.symm⟩
        · exact ⟨x₁, by simp, h1u1⟩
        · exact ⟨w₁, by simp, hu3w.symm⟩
        · exact ⟨a, by simp, hwa.symm⟩
        · exact ⟨w₁, by simp, hwa⟩
        · exact ⟨a, by simp, haz⟩)

/-- Claim 5B subcase: `w₁ = w₃`, `d(x₂) ≥ 4`. -/
private lemma claim5B_sameW_d2ge4 (hL6 : LWLemma6) {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G) (hconn : G.Connected)
    (htri : ∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬G.Adj c a)
    {x₀ x₁ x₂ x₃ u₁ u₃ w₁ a : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h30 : G.Adj x₃ x₀)
    (h1u1 : G.Adj x₁ u₁) (h3u3 : G.Adj x₃ u₃) (hu1w : G.Adj u₁ w₁) (hu3w : G.Adj u₃ w₁)
    (hwa : G.Adj w₁ a)
    (hd0 : G.degree x₀ = 2) (hd1 : G.degree x₁ = 3) (hd2_4 : 4 ≤ G.degree x₂) (hd3 : G.degree x₃ = 3)
    (hdu1 : G.degree u₁ = 2) (hdu3 : G.degree u₃ = 2) (hdw1 : G.degree w₁ = 3)
    (hN0 : ∀ u, G.Adj x₀ u ↔ u = x₁ ∨ u = x₃)
    (hN1 : ∀ u, G.Adj x₁ u ↔ u = x₀ ∨ u = x₂ ∨ u = u₁)
    (hN3 : ∀ u, G.Adj x₃ u ↔ u = x₀ ∨ u = x₂ ∨ u = u₃)
    (hNu1 : ∀ u, G.Adj u₁ u ↔ u = x₁ ∨ u = w₁)
    (hNu3 : ∀ u, G.Adj u₃ u ↔ u = x₃ ∨ u = w₁)
    (hNw1 : ∀ u, G.Adj w₁ u ↔ u = u₁ ∨ u = u₃ ∨ u = a)
    (hQ6_card : ({x₀, x₁, x₃, u₁, u₃, w₁} : Finset (Fin n)).card = 6)
    (hx2Q6 : x₂ ∉ ({x₀, x₁, x₃, u₁, u₃, w₁} : Finset (Fin n)))
    (h13 : x₁ ≠ x₃) (hu13 : u₁ ≠ u₃) (h0u1 : x₀ ≠ u₁) (h0u3 : x₀ ≠ u₃)
    (ha_neu1 : a ≠ u₁) (ha_neu3 : a ≠ u₃) :
    2 * totalDominationNumber G ≤ n := by
  let Q₆ : Finset (Fin n) := {x₀, x₁, x₃, u₁, u₃, w₁}
  change Q₆.card = 6 at hQ6_card
  change x₂ ∉ Q₆ at hx2Q6
  have hQ6_to_S : ∀ t : Fin n, t ∉ Q₆ → (∃ q ∈ Q₆, G.Adj t q) → t = x₂ ∨ t = a := by
    intro t htQ ⟨q, hqQ, htq⟩
    simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hqQ
    rcases hqQ with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (hN0 t).mp htq.symm with rfl | rfl <;> simp [Q₆] at htQ
    · rcases (hN1 t).mp htq.symm with rfl | rfl | rfl
      · simp [Q₆] at htQ
      · exact Or.inl rfl
      · simp [Q₆] at htQ
    · rcases (hN3 t).mp htq.symm with rfl | rfl | rfl
      · simp [Q₆] at htQ
      · exact Or.inl rfl
      · simp [Q₆] at htQ
    · rcases (hNu1 t).mp htq.symm with rfl | rfl <;> simp [Q₆] at htQ
    · rcases (hNu3 t).mp htq.symm with rfl | rfl <;> simp [Q₆] at htQ
    · rcases (hNw1 t).mp htq.symm with rfl | rfl | rfl
      · simp [Q₆] at htQ
      · simp [Q₆] at htQ
      · exact Or.inr rfl
  have hw1_ne1 : w₁ ≠ x₁ := fun h => by
    rcases (hN1 u₃).mp (h ▸ hu3w.symm) with h' | h' | h'
    · exact h0u3 h'.symm
    · exact hx2Q6 (by simp [Q₆, h'])
    · exact hu13 h'.symm
  have hw1_ne3 : w₁ ≠ x₃ := fun h => by
    rcases (hN3 u₁).mp (h ▸ hu1w.symm) with h' | h' | h'
    · exact h0u1 h'.symm
    · exact hx2Q6 (by simp [Q₆, h'])
    · exact hu13 h'
  have ha_ne0 : a ≠ x₀ := fun h => by
    rcases (hN0 w₁).mp (h ▸ hwa.symm) with h' | h'; exact hw1_ne1 h'; exact hw1_ne3 h'
  have ha_ne1 : a ≠ x₁ := fun h => htri x₁ u₁ w₁ h1u1 hu1w (h ▸ hwa)
  have ha_ne3 : a ≠ x₃ := fun h => htri x₃ u₃ w₁ h3u3 hu3w (h ▸ hwa)
  have haQ6 : a ∉ Q₆ := by simp [Q₆, ha_ne0, ha_ne1, ha_ne3, ha_neu1, ha_neu3, hwa.ne.symm]
  by_cases hax2 : a = x₂
  · subst a
    have hx2_sdiff : (G.neighborFinset x₂ \ Q₆).card = G.degree x₂ - 3 := by
      have h := card_neighborFinset_sdiff_eq G x₂ Q₆ {x₁, x₃, w₁} (fun u => by
        constructor
        · rintro ⟨hx2u, huQ⟩
          simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at huQ
          rcases huQ with h | h | h | h | h | h
          · rw [h] at hx2u; rcases (hN0 x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q6 (by simp [Q₆, h'])).elim
          · rw [h]; simp
          · rw [h]; simp
          · rw [h] at hx2u; rcases (hNu1 x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q6 (by simp [Q₆, h'])).elim
          · rw [h] at hx2u; rcases (hNu3 x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q6 (by simp [Q₆, h'])).elim
          · rw [h]; simp
        · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact ⟨h12.symm, by simp [Q₆]⟩
          · exact ⟨h23, by simp [Q₆]⟩
          · exact ⟨hwa.symm, by simp [Q₆]⟩)
      have h3 : ({x₁, x₃, w₁} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h13, hw1_ne1.symm]),
            Finset.card_pair hw1_ne3.symm]
      rw [h, h3]
    have hD3_card : ({x₁, x₂, w₁} : Finset (Fin n)).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)
    refine close_by_induce_attachZ_single ih hLW.1 hind hx2Q6 (D₀ := {x₁, x₂, w₁}) (k := 3)
      (by omega) (by omega) hD3_card ?_ ⟨x₁, by simp, h12⟩
      (fun t htQ h => by rcases hQ6_to_S t htQ h with rfl | rfl <;> rfl) (by omega)
    intro q hq
    simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨x₁, by simp, h01.symm⟩
    · exact ⟨x₂, by simp, h12.symm⟩
    · exact ⟨x₂, by simp, h23⟩
    · exact ⟨x₁, by simp, h1u1⟩
    · exact ⟨w₁, by simp, hu3w.symm⟩
    · exact ⟨x₂, by simp, hwa.symm⟩
  · by_cases hda2 : G.degree a = 2
    · obtain ⟨z, hz_new, haz, hNa⟩ := exists_other_neighbor_of_deg2 hda2 hwa.symm
      have hdz_ge3 : 3 ≤ G.degree z := by have := hLW.1 z; have := hind a z haz hda2; omega
      by_cases hzx2 : z = x₂
      · subst z
        let Q₇ : Finset (Fin n) := insert a Q₆
        have hQ7 : Q₇.card = 7 := by rw [Finset.card_insert_of_notMem haQ6, hQ6_card]
        have hx2Q7 : x₂ ∉ Q₇ := by simp [Q₇, Ne.symm hax2, hx2Q6]
        have hQ7_to_x2 : ∀ t : Fin n, t ∉ Q₇ → (∃ q ∈ Q₇, G.Adj t q) → t = x₂ := by
          intro t htQ ⟨q, hqQ, htq⟩
          rcases Finset.mem_insert.mp hqQ with rfl | hq6
          · rcases (hNa t).mp htq.symm with rfl | rfl; simp [Q₇, Q₆] at htQ; rfl
          · have ht6 : t ∉ Q₆ := fun h => htQ (by simp [Q₇, h])
            rcases hQ6_to_S t ht6 ⟨q, hq6, htq⟩ with rfl | rfl; rfl; simp [Q₇] at htQ
        have hx2_sdiff7 : (G.neighborFinset x₂ \ Q₇).card = G.degree x₂ - 3 := by
          have h := card_neighborFinset_sdiff_eq G x₂ Q₇ {x₁, x₃, a} (fun u => by
            constructor
            · rintro ⟨hx2u, huQ⟩
              rcases Finset.mem_insert.mp huQ with h | hu6
              · rw [h]; simp
              · simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hu6
                rcases hu6 with h | h | h | h | h | h
                · rw [h] at hx2u; rcases (hN0 x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q6 (by simp [Q₆, h'])).elim
                · rw [h]; simp
                · rw [h]; simp
                · rw [h] at hx2u; rcases (hNu1 x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q6 (by simp [Q₆, h'])).elim
                · rw [h] at hx2u; rcases (hNu3 x₂).mp hx2u.symm with h' | h' <;> exact (hx2Q6 (by simp [Q₆, h'])).elim
                · rw [h] at hx2u; rcases (hNw1 x₂).mp hx2u.symm with h' | h' | h'
                  · exact (hx2Q6 (by simp [Q₆, h'])).elim
                  · exact (hx2Q6 (by simp [Q₆, h'])).elim
                  · exact (hax2 h'.symm).elim
            · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · exact ⟨h12.symm, by simp [Q₇, Q₆]⟩
              · exact ⟨h23, by simp [Q₇, Q₆]⟩
              · exact ⟨haz.symm, by simp [Q₇]⟩)
          have h3 : ({x₁, x₃, a} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h13, ha_ne1.symm]), Finset.card_pair ha_ne3.symm]
          rw [h, h3]
        refine close_by_induce_attachX_single ih hLW.1 hind hx2Q7 (k := 3) (by omega) (by omega) ?_ hQ7_to_x2 (by omega)
        refine ⟨{x₁, x₃, u₁}, le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1),
          fun q hq => ?_, ⟨x₁, by simp, h12⟩⟩
        simp only [Q₇, Q₆, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl haz.symm
        · exact Or.inr ⟨x₁, by simp, h01.symm⟩
        · exact Or.inl h12.symm
        · exact Or.inl h23
        · exact Or.inr ⟨x₁, by simp, h1u1⟩
        · exact Or.inr ⟨x₃, by simp, h3u3⟩
        · exact Or.inr ⟨u₁, by simp, hu1w⟩
      · have hz_ne0 : z ≠ x₀ := fun h => by subst h; omega
        have hz_ne1 : z ≠ x₁ := fun h => by
          subst h; rcases (hN1 a).mp haz.symm with rfl | rfl | rfl
          · exact ha_ne0 rfl
          · exact hax2 rfl
          · exact ha_neu1 rfl
        have hz_ne3 : z ≠ x₃ := fun h => by
          subst h; rcases (hN3 a).mp haz.symm with rfl | rfl | rfl
          · exact ha_ne0 rfl
          · exact hax2 rfl
          · exact ha_neu3 rfl
        have hz_neu1 : z ≠ u₁ := fun h => by subst h; omega
        have hz_neu3 : z ≠ u₃ := fun h => by subst h; omega
        have hzQ6 : z ∉ Q₆ := by simp [Q₆, hz_ne0, hz_ne1, hz_ne3, hz_neu1, hz_neu3, hz_new]
        rcases claim3 hL6 ih hLW hind ha_neu1 hz_ne1 hda2 hdu1 hNa
            (fun u => (hNu1 u).trans or_comm) with
            hdone | ⟨hdz3, hz_all2⟩ | ⟨_, hx1_all2⟩ | ⟨_, _, t, hzt, h1t, hdt⟩ | ⟨_, _, hzx1_adj, _⟩
        · exact hdone
        · obtain ⟨b, c, hbc, hb_nea, hc_nea, hzb, hzc, hNz⟩ := exists_two_other_of_deg3 hdz3 haz.symm
          have hdb : G.degree b = 2 := hz_all2 b hzb hb_nea
          have hdc : G.degree c = 2 := hz_all2 c hzc hc_nea
          have hbx2 : b ≠ x₂ := fun h => by subst h; omega
          have hcx2 : c ≠ x₂ := fun h => by subst h; omega
          have hb_ne0 : b ≠ x₀ := fun h => by
            subst h; rcases (hN0 z).mp hzb.symm with rfl | rfl; exact hz_ne1 rfl; exact hz_ne3 rfl
          have hc_ne0 : c ≠ x₀ := fun h => by
            subst h; rcases (hN0 z).mp hzc.symm with rfl | rfl; exact hz_ne1 rfl; exact hz_ne3 rfl
          have hb_neu1 : b ≠ u₁ := fun h => by
            subst h; rcases (hNu1 z).mp hzb.symm with rfl | rfl; exact hz_ne1 rfl; exact hz_new rfl
          have hc_neu1 : c ≠ u₁ := fun h => by
            subst h; rcases (hNu1 z).mp hzc.symm with rfl | rfl; exact hz_ne1 rfl; exact hz_new rfl
          have hb_neu3 : b ≠ u₃ := fun h => by
            subst h; rcases (hNu3 z).mp hzb.symm with rfl | rfl; exact hz_ne3 rfl; exact hz_new rfl
          have hc_neu3 : c ≠ u₃ := fun h => by
            subst h; rcases (hNu3 z).mp hzc.symm with rfl | rfl; exact hz_ne3 rfl; exact hz_new rfl
          have hQ8_card : ({x₀, x₁, x₃, u₁, u₃, w₁, a, z} : Finset (Fin n)).card = 8 := by
            have : ({x₀, x₁, x₃, u₁, u₃, w₁, a, z} : Finset (Fin n)) = insert z (insert a Q₆) := by
              ext t; simp only [Q₆, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
              · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            rw [this, Finset.card_insert_of_notMem (by simp [haz.ne.symm, hzQ6]),
                Finset.card_insert_of_notMem haQ6, hQ6_card]
          have hx2Q8 : x₂ ∉ ({x₀, x₁, x₃, u₁, u₃, w₁, a, z} : Finset (Fin n)) := by
            intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hx2Q6 (by simp [Q₆])
            · exact hx2Q6 (by simp [Q₆])
            · exact hx2Q6 (by simp [Q₆])
            · exact hx2Q6 (by simp [Q₆])
            · exact hx2Q6 (by simp [Q₆])
            · exact hx2Q6 (by simp [Q₆])
            · exact hax2 rfl
            · exact hzx2 rfl
          have hbQ8 : b ∉ ({x₀, x₁, x₃, u₁, u₃, w₁, a, z} : Finset (Fin n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨hb_ne0, fun h => by subst h; omega, fun h => by subst h; omega, hb_neu1, hb_neu3,
              fun h => by subst h; omega, hb_nea, hzb.ne.symm⟩
          have hcQ8 : c ∉ ({x₀, x₁, x₃, u₁, u₃, w₁, a, z} : Finset (Fin n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨hc_ne0, fun h => by subst h; omega, fun h => by subst h; omega, hc_neu1, hc_neu3,
              fun h => by subst h; omega, hc_nea, hzc.ne.symm⟩
          exact claim5B_sameW_d2ge4_star ih hLW hmin hind hconn htri h01 h12 h23 h30 h1u1 h3u3 hu1w hu3w
            hwa haz hzb hzc hd0 hd2_4 hdu1 hdu3 hda2 hdb hdc hN0 hN1 hN3 hNu1 hNu3 hNw1 hNa hNz
            hQ8_card hx2Q8 hbQ8 hcQ8 hbc hbx2 hcx2 h13
        · have := hx1_all2 x₂ h12 (by intro h; subst h; exact hx2Q6 (by simp [Q₆])); omega
        · rcases (hN1 t).mp h1t with rfl | rfl | rfl
          · rcases (hN0 z).mp hzt.symm with rfl | rfl; exact (hz_ne1 rfl).elim; exact (hz_ne3 rfl).elim
          · omega
          · rcases (hNu1 z).mp hzt.symm with rfl | rfl; exact (hz_ne1 rfl).elim; exact (hz_new rfl).elim
        · rcases (hN1 z).mp hzx1_adj.symm with rfl | rfl | rfl
          · exact (hz_ne0 rfl).elim
          · exact (hzx2 rfl).elim
          · exact (hz_neu1 rfl).elim
    · -- a ≠ x₂ and d(a) ≥ 3: G' = (G - {x₀, x₃, u₁, u₃}) + s(x₁, w₁), k = 2!
      have hda_ge3 : 3 ≤ G.degree a := by have := hLW.1 a; omega
      let Q₄ : Finset (Fin n) := {x₀, x₃, u₁, u₃}
      have h3u1_ne : x₃ ≠ u₁ := fun h => by subst h; omega
      have h1u3_ne : x₁ ≠ u₃ := fun h => by subst h; omega
      have hQ4 : Q₄.card = 4 := by
        simp only [Q₄]
        rw [Finset.card_insert_of_notMem (by simp [h30.ne.symm, h0u1, h0u3]),
            Finset.card_insert_of_notMem (by simp [h3u1_ne, h3u3.ne]),
            Finset.card_pair hu13]
      have hx1Q4 : x₁ ∉ Q₄ := by simp [Q₄, h01.ne.symm, h13, h1u1.ne, h1u3_ne]
      have hw1Q4 : w₁ ∉ Q₄ := by
        simp only [Q₄, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => by subst h; omega, fun h => ?_, hu1w.ne.symm, hu3w.ne.symm⟩
        rcases (hN3 u₁).mp (h ▸ hu1w.symm) with h' | h' | h'
        · exact h0u1 h'.symm
        · exact hx2Q6 (by simp [Q₆, h'])
        · exact hu13 h'
      have hx2Q4 : x₂ ∉ Q₄ := fun h => hx2Q6 (by simp [Q₄, Q₆] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp)
      have haQ4 : a ∉ Q₄ := fun h => haQ6 (by simp [Q₄, Q₆] at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> simp)
      have hx1w1_ne : x₁ ≠ w₁ := fun h => by
        rcases (hN1 u₃).mp (h ▸ hu3w.symm) with h' | h' | h'
        · exact h0u3 h'.symm
        · exact hx2Q6 (by simp [Q₆, h'])
        · exact hu13 h'.symm
      have hx1w1_nadj : ¬G.Adj x₁ w₁ := fun h => htri x₁ u₁ w₁ h1u1 hu1w h.symm
      let E : Finset (Sym2 (Fin n)) := {s(x₁, w₁)}
      let G' := induceAddEdges G Q₄ E
      have hQ4_to_S : ∀ t : Fin n, t ∉ Q₄ → (∃ q ∈ Q₄, G.Adj t q) → t = x₁ ∨ t = w₁ ∨ t = x₂ := by
        intro t htQ ⟨q, hqQ, htq⟩
        simp only [Q₄, Finset.mem_insert, Finset.mem_singleton] at hqQ
        rcases hqQ with rfl | rfl | rfl | rfl
        · rcases (hN0 t).mp htq.symm with rfl | rfl; exact Or.inl rfl; simp [Q₄] at htQ
        · rcases (hN3 t).mp htq.symm with rfl | rfl | rfl; simp [Q₄] at htQ; exact Or.inr (Or.inr rfl); simp [Q₄] at htQ
        · rcases (hNu1 t).mp htq.symm with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
        · rcases (hNu3 t).mp htq.symm with rfl | rfl; simp [Q₄] at htQ; exact Or.inr (Or.inl rfl)
      have hN_x1' : ∀ u : {v : Fin n // v ∉ Q₄}, G'.Adj ⟨x₁, hx1Q4⟩ u ↔ u = ⟨x₂, hx2Q4⟩ ∨ u = ⟨w₁, hw1Q4⟩ := by
        intro u; constructor
        · rintro (hG | ⟨_, hE⟩)
          · rcases (hN1 u.1).mp hG with h | h | h
            · exact (u.2 (by simp [Q₄, h])).elim
            · exact Or.inl (Subtype.ext h)
            · exact (u.2 (by simp [Q₄, h])).elim
          · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
            rcases hE with ⟨_, h⟩ | ⟨h, _⟩; exact Or.inr (Subtype.ext h); exact (hx1w1_ne h).elim
        · rintro (rfl | rfl)
          · exact Or.inl h12
          · exact Or.inr ⟨fun h => hx1w1_ne (congrArg Subtype.val h), by simp [E]⟩
      have hN_w1' : ∀ u : {v : Fin n // v ∉ Q₄}, G'.Adj ⟨w₁, hw1Q4⟩ u ↔ u = ⟨a, haQ4⟩ ∨ u = ⟨x₁, hx1Q4⟩ := by
        intro u; constructor
        · rintro (hG | ⟨_, hE⟩)
          · rcases (hNw1 u.1).mp hG with h | h | h
            · exact (u.2 (by simp [Q₄, h])).elim
            · exact (u.2 (by simp [Q₄, h])).elim
            · exact Or.inl (Subtype.ext h)
          · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
            rcases hE with ⟨h, _⟩ | ⟨_, h⟩; exact (hx1w1_ne.symm h).elim; exact Or.inr (Subtype.ext h)
        · rintro (rfl | rfl)
          · exact Or.inl hwa
          · exact Or.inr ⟨fun h => hx1w1_ne.symm (congrArg Subtype.val h), by simp [E, Sym2.eq_swap]⟩
      have hdeg_x1' : G'.degree ⟨x₁, hx1Q4⟩ = 2 := by
        have h := degree_eq_card_of_adj_iff (G := G') (v := ⟨x₁, hx1Q4⟩) (S := {⟨x₂, hx2Q4⟩, ⟨w₁, hw1Q4⟩})
          (fun u => by rw [hN_x1', Finset.mem_insert, Finset.mem_singleton])
        rw [h, Finset.card_pair (fun h => hx2Q6 (by have h' : x₂ = w₁ := congrArg Subtype.val h; rw [h']; simp [Q₆]))]
      have hdeg_w1' : G'.degree ⟨w₁, hw1Q4⟩ = 2 := by
        have h := degree_eq_card_of_adj_iff (G := G') (v := ⟨w₁, hw1Q4⟩) (S := {⟨a, haQ4⟩, ⟨x₁, hx1Q4⟩})
          (fun u => by rw [hN_w1', Finset.mem_insert, Finset.mem_singleton])
        rw [h, Finset.card_pair (fun h => ha_ne1 (congrArg Subtype.val h))]
      have hdeg_x2' : G'.degree ⟨x₂, hx2Q4⟩ = G.degree x₂ - 1 := by
        have h := induceAddEdges_deg_pair_other G Q₄ (a := x₁) (b := w₁) ⟨x₂, hx2Q4⟩ (fun h => hx2Q6 (by dsimp at h; rw [h]; simp [Q₆])) (fun h => hx2Q6 (by dsimp at h; rw [h]; simp [Q₆]))
        have hs := card_neighborFinset_sdiff_eq G x₂ Q₄ {x₃} (fun u => by
          constructor
          · rintro ⟨hx2u, huQ⟩
            simp only [Q₄, Finset.mem_insert, Finset.mem_singleton] at huQ
            rcases huQ with h' | h' | h' | h'
            · rw [h'] at hx2u; rcases (hN0 x₂).mp hx2u.symm with h'' | h'' <;> exact (hx2Q6 (by simp [Q₆, h''])).elim
            · rw [h']; simp
            · rw [h'] at hx2u; rcases (hNu1 x₂).mp hx2u.symm with h'' | h'' <;> exact (hx2Q6 (by simp [Q₆, h''])).elim
            · rw [h'] at hx2u; rcases (hNu3 x₂).mp hx2u.symm with h'' | h'' <;> exact (hx2Q6 (by simp [Q₆, h''])).elim
          · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨h23, by simp [Q₄]⟩)
        change G'.degree ⟨x₂, hx2Q4⟩ = _ at h; rw [h, hs, Finset.card_singleton]
      have hdeg_a' : G'.degree ⟨a, haQ4⟩ = G.degree a := by
        exact induceAddEdges_degree_eq G Q₄ E ⟨a, haQ4⟩
          (fun q hq hadj => by
            rcases hQ4_to_S a haQ4 ⟨q, hq, hadj⟩ with h | h | h
            · exact ha_ne1 h
            · exact hwa.ne.symm h
            · exact hax2 h)
          (fun e he ha' => by
            rw [Finset.mem_singleton.mp he] at ha'
            rcases Sym2.mem_iff.mp ha' with h | h; exact ha_ne1 h; exact hwa.ne.symm h)
      have hLW' : IsLamWei G' := by
        refine isLamWei_induceAddEdges hLW.1 hind Q₄ E {x₁, w₁, x₂}
          (fun t htQ h => by rcases hQ4_to_S t htQ h with rfl | rfl | rfl <;> simp)
          (fun e he t ht _ => by rw [Finset.mem_singleton.mp he] at ht; rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp) ?_ ?_ ?_
        · intro v hvS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
          rcases hvS with h | h | h
          · have : v = ⟨x₁, hx1Q4⟩ := Subtype.ext h; rw [this, hdeg_x1']
          · have : v = ⟨w₁, hw1Q4⟩ := Subtype.ext h; rw [this, hdeg_w1']
          · have : v = ⟨x₂, hx2Q4⟩ := Subtype.ext h; rw [this, hdeg_x2']; omega
        · intro v hvS hv2 u w hvu hvw hu2 hw2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
          rcases hvS with h | h | h
          · have hveq : v = ⟨x₁, hx1Q4⟩ := Subtype.ext h; subst hveq
            have hu_eq : u = ⟨w₁, hw1Q4⟩ := by
              rcases (hN_x1' u).mp hvu with rfl | rfl; rw [hdeg_x2'] at hu2; omega; rfl
            have hw_eq : w = ⟨w₁, hw1Q4⟩ := by
              rcases (hN_x1' w).mp hvw with rfl | rfl; rw [hdeg_x2'] at hw2; omega; rfl
            exact hu_eq.trans hw_eq.symm
          · have hveq : v = ⟨w₁, hw1Q4⟩ := Subtype.ext h; subst hveq
            have hu_eq : u = ⟨x₁, hx1Q4⟩ := by
              rcases (hN_w1' u).mp hvu with rfl | rfl; rw [hdeg_a'] at hu2; omega; rfl
            have hw_eq : w = ⟨x₁, hx1Q4⟩ := by
              rcases (hN_w1' w).mp hvw with rfl | rfl; rw [hdeg_a'] at hw2; omega; rfl
            exact hu_eq.trans hw_eq.symm
          · have : v = ⟨x₂, hx2Q4⟩ := Subtype.ext h; rw [this, hdeg_x2'] at hv2; omega
        · intro v _ hvG u huS _ _ hvu _ hu2 _
          simp only [Finset.mem_insert, Finset.mem_singleton] at huS
          rcases huS with h | h | h
          · rw [h] at hvu; rcases (hN1 v.1).mp hvu.symm with h' | h' | h'
            · exact (v.2 (by simp [Q₄, h'])).elim
            · rw [h'] at hvG; omega
            · exact (v.2 (by simp [Q₄, h'])).elim
          · rw [h] at hvu; rcases (hNw1 v.1).mp hvu.symm with h' | h' | h'
            · exact (v.2 (by simp [Q₄, h'])).elim
            · exact (v.2 (by simp [Q₄, h'])).elim
            · rw [h'] at hvG; omega
          · have : u = ⟨x₂, hx2Q4⟩ := Subtype.ext h; rw [this, hdeg_x2'] at hu2; omega
      refine close_by_block ih G' ⟨x₀, by simp [Q₄]⟩ hLW' (k := 2) (by omega) ?_
      refine totalDominationNumber_le_of_blockReduction (hasNoIsolated_of_two_le_degree hLW'.1)
        (fun D' hD' => ?_)
      by_cases hx1D : ⟨x₁, hx1Q4⟩ ∈ D' <;> by_cases hw1D : ⟨w₁, hw1Q4⟩ ∈ D'
      · refine ⟨{x₀, u₁}, Finset.card_le_two, fun v => ?_⟩
        by_cases hvQ : v ∈ Q₄
        · simp only [Q₄, Finset.mem_insert, Finset.mem_singleton] at hvQ
          rcases hvQ with rfl | rfl | rfl | rfl
          · exact ⟨x₁, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨x₁, hx1Q4⟩, hx1D, rfl⟩), h01.symm⟩
          · exact ⟨x₀, Finset.mem_union_right _ (by simp), h30.symm⟩
          · exact ⟨x₁, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨x₁, hx1Q4⟩, hx1D, rfl⟩), h1u1⟩
          · exact ⟨w₁, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨w₁, hw1Q4⟩, hw1D, rfl⟩), hu3w.symm⟩
        · by_cases hv1 : v = x₁
          · subst hv1; exact ⟨x₀, Finset.mem_union_right _ (by simp), h01⟩
          · by_cases hvw : v = w₁
            · subst hvw; exact ⟨u₁, Finset.mem_union_right _ (by simp), hu1w⟩
            · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
              rcases hd'v with hG | ⟨_, hE⟩
              · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
              · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
                rcases hE with ⟨_, h⟩ | ⟨_, h⟩; exact (hvw h).elim; exact (hv1 h).elim
      · have hx2D : ⟨x₂, hx2Q4⟩ ∈ D' := by
          obtain ⟨d', hd', hd'1⟩ := hD' ⟨x₁, hx1Q4⟩
          rcases (hN_x1' d').mp hd'1.symm with rfl | rfl
          · exact hd'
          · exact (hw1D hd').elim
        refine ⟨{u₁, w₁}, Finset.card_le_two, fun v => ?_⟩
        by_cases hvQ : v ∈ Q₄
        · simp only [Q₄, Finset.mem_insert, Finset.mem_singleton] at hvQ
          rcases hvQ with rfl | rfl | rfl | rfl
          · exact ⟨x₁, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨x₁, hx1Q4⟩, hx1D, rfl⟩), h01.symm⟩
          · exact ⟨x₂, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨x₂, hx2Q4⟩, hx2D, rfl⟩), h23⟩
          · exact ⟨x₁, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨x₁, hx1Q4⟩, hx1D, rfl⟩), h1u1⟩
          · exact ⟨w₁, Finset.mem_union_right _ (by simp), hu3w.symm⟩
        · by_cases hvw : v = w₁
          · subst hvw; exact ⟨u₁, Finset.mem_union_right _ (by simp), hu1w⟩
          · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
            rcases hd'v with hG | ⟨_, hE⟩
            · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
            · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
              rcases hE with ⟨_, h⟩ | ⟨h1, _⟩
              · exact (hvw h).elim
              · exact (hw1D ((Subtype.ext h1 : d' = ⟨w₁, hw1Q4⟩) ▸ hd')).elim
      · refine ⟨{x₀, x₁}, Finset.card_le_two, fun v => ?_⟩
        by_cases hvQ : v ∈ Q₄
        · simp only [Q₄, Finset.mem_insert, Finset.mem_singleton] at hvQ
          rcases hvQ with rfl | rfl | rfl | rfl
          · exact ⟨x₁, Finset.mem_union_right _ (by simp), h01.symm⟩
          · exact ⟨x₀, Finset.mem_union_right _ (by simp), h30.symm⟩
          · exact ⟨x₁, Finset.mem_union_right _ (by simp), h1u1⟩
          · exact ⟨w₁, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨w₁, hw1Q4⟩, hw1D, rfl⟩), hu3w.symm⟩
        · by_cases hv1 : v = x₁
          · subst hv1; exact ⟨x₀, Finset.mem_union_right _ (by simp), h01⟩
          · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
            rcases hd'v with hG | ⟨_, hE⟩
            · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
            · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
              rcases hE with ⟨h1, _⟩ | ⟨_, h⟩
              · exact (hx1D ((Subtype.ext h1 : d' = ⟨x₁, hx1Q4⟩) ▸ hd')).elim
              · exact (hv1 h).elim
      · have hx2D : ⟨x₂, hx2Q4⟩ ∈ D' := by
          obtain ⟨d', hd', hd'1⟩ := hD' ⟨x₁, hx1Q4⟩
          rcases (hN_x1' d').mp hd'1.symm with rfl | rfl
          · exact hd'
          · exact (hw1D hd').elim
        refine ⟨{x₁, x₃}, Finset.card_le_two, fun v => ?_⟩
        by_cases hvQ : v ∈ Q₄
        · simp only [Q₄, Finset.mem_insert, Finset.mem_singleton] at hvQ
          rcases hvQ with rfl | rfl | rfl | rfl
          · exact ⟨x₁, Finset.mem_union_right _ (by simp), h01.symm⟩
          · exact ⟨x₂, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨x₂, hx2Q4⟩, hx2D, rfl⟩), h23⟩
          · exact ⟨x₁, Finset.mem_union_right _ (by simp), h1u1⟩
          · exact ⟨x₃, Finset.mem_union_right _ (by simp), h3u3⟩
        · obtain ⟨d', hd', hd'v⟩ := hD' ⟨v, hvQ⟩
          rcases hd'v with hG | ⟨_, hE⟩
          · exact ⟨d'.1, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨d', hd', rfl⟩), hG⟩
          · simp only [E, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
            rcases hE with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hx1D ((Subtype.ext h1 : d' = ⟨x₁, hx1Q4⟩) ▸ hd')).elim
            · exact (hw1D ((Subtype.ext h1 : d' = ⟨w₁, hw1Q4⟩) ▸ hd')).elim

set_option maxHeartbeats 800000 in
/-- Claim 5B subcase: `w₁ = w₃`, `d(x₂) = 3` (`N(x₂) = {x₁, x₃, y}`), `a ≠ x₂`, `d(a) ≥ 3`,
`y ∈ S_≥3` with `N(y) = {x₂, b, c}` (`b, c ∈ S₂`). -/
private lemma claim5B_sameW_d2eq3_star {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G) (hconn : G.Connected)
    {x₀ x₁ x₂ x₃ u₁ u₃ w₁ a y b c : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h30 : G.Adj x₃ x₀)
    (h1u1 : G.Adj x₁ u₁) (h3u3 : G.Adj x₃ u₃) (hu1w : G.Adj u₁ w₁) (hu3w : G.Adj u₃ w₁)
    (hwa : G.Adj w₁ a) (h2y : G.Adj x₂ y) (hyb : G.Adj y b) (hyc : G.Adj y c)
    (hd0 : G.degree x₀ = 2) (hdu1 : G.degree u₁ = 2) (hdu3 : G.degree u₃ = 2)
    (hda_ge3 : 3 ≤ G.degree a) (hdb : G.degree b = 2) (hdc : G.degree c = 2)
    (hN0 : ∀ u, G.Adj x₀ u ↔ u = x₁ ∨ u = x₃)
    (hN1 : ∀ u, G.Adj x₁ u ↔ u = x₀ ∨ u = x₂ ∨ u = u₁)
    (hN2 : ∀ u, G.Adj x₂ u ↔ u = x₁ ∨ u = x₃ ∨ u = y)
    (hN3 : ∀ u, G.Adj x₃ u ↔ u = x₀ ∨ u = x₂ ∨ u = u₃)
    (hNu1 : ∀ u, G.Adj u₁ u ↔ u = x₁ ∨ u = w₁)
    (hNu3 : ∀ u, G.Adj u₃ u ↔ u = x₃ ∨ u = w₁)
    (hNw1 : ∀ u, G.Adj w₁ u ↔ u = u₁ ∨ u = u₃ ∨ u = a)
    (hNy : ∀ u, G.Adj y u ↔ u = x₂ ∨ u = b ∨ u = c)
    (hQ8_card : ({x₀, x₁, x₃, u₁, u₃, w₁, x₂, y} : Finset (Fin n)).card = 8)
    (haQ8 : a ∉ ({x₀, x₁, x₃, u₁, u₃, w₁, x₂, y} : Finset (Fin n)))
    (hbQ8 : b ∉ ({x₀, x₁, x₃, u₁, u₃, w₁, x₂, y} : Finset (Fin n)))
    (hcQ8 : c ∉ ({x₀, x₁, x₃, u₁, u₃, w₁, x₂, y} : Finset (Fin n)))
    (hbc : b ≠ c) (hba : b ≠ a) (hca : c ≠ a) :
    2 * totalDominationNumber G ≤ n := by
  let Q₈ : Finset (Fin n) := {x₀, x₁, x₃, u₁, u₃, w₁, x₂, y}
  change Q₈.card = 8 at hQ8_card
  change a ∉ Q₈ at haQ8
  change b ∉ Q₈ at hbQ8
  change c ∉ Q₈ at hcQ8
  have hQ8_to_S : ∀ t : Fin n, t ∉ Q₈ → (∃ q ∈ Q₈, G.Adj t q) → t = a ∨ t = b ∨ t = c := by
    intro t htQ ⟨q, hqQ, htq⟩
    simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hqQ
    rcases hqQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (hN0 t).mp htq.symm with rfl | rfl <;> simp [Q₈] at htQ
    · rcases (hN1 t).mp htq.symm with rfl | rfl | rfl <;> simp [Q₈] at htQ
    · rcases (hN3 t).mp htq.symm with rfl | rfl | rfl <;> simp [Q₈] at htQ
    · rcases (hNu1 t).mp htq.symm with rfl | rfl <;> simp [Q₈] at htQ
    · rcases (hNu3 t).mp htq.symm with rfl | rfl <;> simp [Q₈] at htQ
    · rcases (hNw1 t).mp htq.symm with rfl | rfl | rfl
      · simp [Q₈] at htQ
      · simp [Q₈] at htQ
      · exact Or.inl rfl
    · rcases (hN2 t).mp htq.symm with rfl | rfl | rfl <;> simp [Q₈] at htQ
    · rcases (hNy t).mp htq.symm with rfl | rfl | rfl
      · simp [Q₈] at htQ
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have ha_sdiff : (G.neighborFinset a \ Q₈).card = G.degree a - 1 := by
    have h := card_neighborFinset_sdiff_eq G a Q₈ {w₁} (fun u => by
      constructor
      · rintro ⟨hau, huQ⟩
        simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at huQ
        rcases huQ with h | h | h | h | h | h | h | h
        · rw [h] at hau; rcases (hN0 a).mp hau.symm with h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
        · rw [h] at hau; rcases (hN1 a).mp hau.symm with h' | h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
        · rw [h] at hau; rcases (hN3 a).mp hau.symm with h' | h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
        · rw [h] at hau; rcases (hNu1 a).mp hau.symm with h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
        · rw [h] at hau; rcases (hNu3 a).mp hau.symm with h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
        · rw [h]; simp
        · rw [h] at hau; rcases (hN2 a).mp hau.symm with h' | h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
        · rw [h] at hau; rcases (hNy a).mp hau.symm with h' | h' | h'
          · exact (haQ8 (by simp [Q₈, h'])).elim
          · exact (hba h'.symm).elim
          · exact (hca h'.symm).elim
      · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hwa.symm, by simp [Q₈]⟩)
    rw [h, Finset.card_singleton]
  have hb_sdiff : (G.neighborFinset b \ Q₈).card = 1 := by
    have h := card_neighborFinset_sdiff_eq G b Q₈ {y} (fun u => by
      constructor
      · rintro ⟨hbu, huQ⟩
        simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at huQ
        rcases huQ with h | h | h | h | h | h | h | h
        · rw [h] at hbu; exact (hind b x₀ hbu hdb hd0).elim
        · rw [h] at hbu; rcases (hN1 b).mp hbu.symm with h' | h' | h' <;> exact (hbQ8 (by simp [Q₈, h'])).elim
        · rw [h] at hbu; rcases (hN3 b).mp hbu.symm with h' | h' | h' <;> exact (hbQ8 (by simp [Q₈, h'])).elim
        · rw [h] at hbu; exact (hind b u₁ hbu hdb hdu1).elim
        · rw [h] at hbu; exact (hind b u₃ hbu hdb hdu3).elim
        · rw [h] at hbu; rcases (hNw1 b).mp hbu.symm with h' | h' | h'
          · exact (hbQ8 (by simp [Q₈, h'])).elim
          · exact (hbQ8 (by simp [Q₈, h'])).elim
          · exact (hba h').elim
        · rw [h] at hbu; rcases (hN2 b).mp hbu.symm with h' | h' | h' <;> exact (hbQ8 (by simp [Q₈, h'])).elim
        · rw [h]; simp
      · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hyb.symm, by simp [Q₈]⟩)
    rw [h, hdb, Finset.card_singleton]
  have hc_sdiff : (G.neighborFinset c \ Q₈).card = 1 := by
    have h := card_neighborFinset_sdiff_eq G c Q₈ {y} (fun u => by
      constructor
      · rintro ⟨hcu, huQ⟩
        simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at huQ
        rcases huQ with h | h | h | h | h | h | h | h
        · rw [h] at hcu; exact (hind c x₀ hcu hdc hd0).elim
        · rw [h] at hcu; rcases (hN1 c).mp hcu.symm with h' | h' | h' <;> exact (hcQ8 (by simp [Q₈, h'])).elim
        · rw [h] at hcu; rcases (hN3 c).mp hcu.symm with h' | h' | h' <;> exact (hcQ8 (by simp [Q₈, h'])).elim
        · rw [h] at hcu; exact (hind c u₁ hcu hdc hdu1).elim
        · rw [h] at hcu; exact (hind c u₃ hcu hdc hdu3).elim
        · rw [h] at hcu; rcases (hNw1 c).mp hcu.symm with h' | h' | h'
          · exact (hcQ8 (by simp [Q₈, h'])).elim
          · exact (hcQ8 (by simp [Q₈, h'])).elim
          · exact (hca h').elim
        · rw [h] at hcu; rcases (hN2 c).mp hcu.symm with h' | h' | h' <;> exact (hcQ8 (by simp [Q₈, h'])).elim
        · rw [h]; simp
      · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hyc.symm, by simp [Q₈]⟩)
    rw [h, hdc, Finset.card_singleton]
  have hone : ∀ b' c' : Fin n, b' ≠ c' → b' ≠ a → c' ≠ a → b' ∉ Q₈ → c' ∉ Q₈ →
      G.Adj y b' → G.Adj y c' → G.degree b' = 2 → G.degree c' = 2 →
      (∀ u, G.Adj y u ↔ u = x₂ ∨ u = b' ∨ u = c') →
      (∀ t : Fin n, t ∉ Q₈ → (∃ q ∈ Q₈, G.Adj t q) → t = a ∨ t = b' ∨ t = c') →
      G.Adj b' a → ¬G.Adj c' a → 2 * totalDominationNumber G ≤ n := by
    intro b' c' hbc' hba' hca' hb'Q hc'Q hyb' hyc' hdb' hdc' hNy' hQ8S' hba_adj hca_nadj
    have hNb' : ∀ u, G.Adj b' u ↔ u = y ∨ u = a := by
      obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdb' hyb'.symm
      have : w = a := by rcases (hiff a).mp hba_adj with rfl | rfl; exact (haQ8 (by simp [Q₈])).elim; rfl
      subst this; exact hiff
    obtain ⟨wc, hwc_ney, hc'wc, hNc'⟩ := exists_other_neighbor_of_deg2 hdc' hyc'.symm
    have hdwc_ge3 : 3 ≤ G.degree wc := by have := hLW.1 wc; have := hind c' wc hc'wc hdc'; omega
    have hwc_nea : wc ≠ a := fun h => by subst h; exact hca_nadj hc'wc
    have hwc_neb' : wc ≠ b' := fun h => by subst h; omega
    have hwc_nec' : wc ≠ c' := hc'wc.ne.symm
    have hwcQ8 : wc ∉ Q₈ := by
      intro hmem
      simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h | h
      · rw [h] at hc'wc; exact hind c' x₀ hc'wc hdc' hd0
      · rw [h] at hc'wc; rcases (hN1 c').mp hc'wc.symm with h' | h' | h' <;> exact hc'Q (by simp [Q₈, h'])
      · rw [h] at hc'wc; rcases (hN3 c').mp hc'wc.symm with h' | h' | h' <;> exact hc'Q (by simp [Q₈, h'])
      · rw [h] at hc'wc; exact hind c' u₁ hc'wc hdc' hdu1
      · rw [h] at hc'wc; exact hind c' u₃ hc'wc hdc' hdu3
      · rw [h] at hc'wc; rcases (hNw1 c').mp hc'wc.symm with h' | h' | h'
        · exact hc'Q (by simp [Q₈, h'])
        · exact hc'Q (by simp [Q₈, h'])
        · exact hca' h'
      · rw [h] at hc'wc; rcases (hN2 c').mp hc'wc.symm with h' | h' | h' <;> exact hc'Q (by simp [Q₈, h'])
      · exact hwc_ney h
    let Q₁₀ : Finset (Fin n) := insert b' (insert c' Q₈)
    have hQ10 : Q₁₀.card = 10 := by
      rw [Finset.card_insert_of_notMem (by simp [hbc', hb'Q]), Finset.card_insert_of_notMem hc'Q, hQ8_card]
    have haQ10 : a ∉ Q₁₀ := by simp [Q₁₀, hba'.symm, hca'.symm, haQ8]
    have hwcQ10 : wc ∉ Q₁₀ := by simp [Q₁₀, hwc_neb', hwc_nec', hwcQ8]
    have hQ10_to_S : ∀ t : Fin n, t ∉ Q₁₀ → (∃ q ∈ Q₁₀, G.Adj t q) → t = a ∨ t = wc := by
      intro t htQ ⟨q, hqQ, htq⟩
      rcases Finset.mem_insert.mp hqQ with rfl | hq9
      · rcases (hNb' t).mp htq.symm with rfl | rfl; simp [Q₁₀, Q₈] at htQ; exact Or.inl rfl
      · rcases Finset.mem_insert.mp hq9 with rfl | hq8
        · rcases (hNc' t).mp htq.symm with rfl | rfl; simp [Q₁₀, Q₈] at htQ; exact Or.inr rfl
        · have ht8 : t ∉ Q₈ := fun h => htQ (by simp [Q₁₀, h])
          rcases hQ8S' t ht8 ⟨q, hq8, htq⟩ with rfl | rfl | rfl
          · exact Or.inl rfl
          · simp [Q₁₀] at htQ
          · simp [Q₁₀] at htQ
    have ha_sdiff10 : (G.neighborFinset a \ Q₁₀).card = G.degree a - 2 := by
      have h := card_neighborFinset_sdiff_eq G a Q₁₀ {w₁, b'} (fun u => by
        constructor
        · rintro ⟨hau, huQ⟩
          rcases Finset.mem_insert.mp huQ with h | hu9
          · rw [h]; simp
          · rcases Finset.mem_insert.mp hu9 with h | hu8
            · rw [h] at hau; exact (hca_nadj hau.symm).elim
            · simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hu8
              rcases hu8 with h | h | h | h | h | h | h | h
              · rw [h] at hau; rcases (hN0 a).mp hau.symm with h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
              · rw [h] at hau; rcases (hN1 a).mp hau.symm with h' | h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
              · rw [h] at hau; rcases (hN3 a).mp hau.symm with h' | h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
              · rw [h] at hau; rcases (hNu1 a).mp hau.symm with h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
              · rw [h] at hau; rcases (hNu3 a).mp hau.symm with h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
              · rw [h]; simp
              · rw [h] at hau; rcases (hN2 a).mp hau.symm with h' | h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
              · rw [h] at hau; rcases (hNy' a).mp hau.symm with h' | h' | h'
                · exact (haQ8 (by simp [Q₈, h'])).elim
                · exact (hba' h'.symm).elim
                · exact (hca' h'.symm).elim
        · intro hu; rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact ⟨hwa.symm, by simp [Q₁₀, Q₈]⟩
          · rw [Finset.mem_singleton.mp hu']; exact ⟨hba_adj.symm, by simp [Q₁₀]⟩)
      rw [h, Finset.card_pair (fun h => hb'Q (by simp [Q₈, h]))]
    have hwc_sdiff10 : (G.neighborFinset wc \ Q₁₀).card = G.degree wc - 1 := by
      have h := card_neighborFinset_sdiff_eq G wc Q₁₀ {c'} (fun u => by
        constructor
        · rintro ⟨hwcu, huQ⟩
          rcases Finset.mem_insert.mp huQ with h | hu9
          · rw [h] at hwcu; rcases (hNb' wc).mp hwcu.symm with h' | h'
            · exact (hwcQ8 (by simp [Q₈, h'])).elim
            · exact (hwc_nea h').elim
          · rcases Finset.mem_insert.mp hu9 with h | hu8
            · rw [h]; simp
            · rcases hQ8S' wc hwcQ8 ⟨u, hu8, hwcu⟩ with h | h | h
              · exact (hwc_nea h).elim
              · exact (hwc_neb' h).elim
              · exact (hwc_nec' h).elim
        · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hc'wc.symm, by simp [Q₁₀]⟩)
      rw [h, Finset.card_singleton]
    by_cases hawc : G.Adj a wc
    · by_cases hda_4 : 4 ≤ G.degree a
      · obtain ⟨hdwc_3, hwc_all2⟩ := claim1_of_deg_ge4 hLW hmin hind hawc hda_4 hdwc_ge3
        obtain ⟨d, hd_nea, hd_nec', hwcd, hNwc⟩ :=
          exists_third_neighbor_of_deg3 hdwc_3 hawc.symm hc'wc.symm hca'.symm
        have hdd : G.degree d = 2 := hwc_all2 d hwcd hd_nea
        by_cases hda_5 : 5 ≤ G.degree a
        · have hLW' : IsLamWei (induceAddEdges G Q₁₀ ∅) := by
            refine isLamWei_induceAddEdges hLW.1 hind Q₁₀ ∅ {a, wc}
              (fun t htQ h => by rcases hQ10_to_S t htQ h with rfl | rfl <;> simp)
              (fun _ he => by simp at he) ?_ ?_ ?_
            · intro v hvS
              rw [induceAddEdges_empty_degree]
              rcases Finset.mem_insert.mp hvS with h | h
              · rw [h, ha_sdiff10]; omega
              · rw [Finset.mem_singleton.mp h, hwc_sdiff10]; omega
            · intro v hvS hv2 u w hvu hvw hu2 hw2
              rw [induceAddEdges_empty_degree] at hv2 hu2 hw2
              rcases Finset.mem_insert.mp hvS with h | h
              · rw [h, ha_sdiff10] at hv2; omega
              · have hv_wc := Finset.mem_singleton.mp h
                have hvuG : G.Adj wc u.1 := hv_wc ▸ (induceAddEdges_empty_adj G Q₁₀ v u).mp hvu
                have hvwG : G.Adj wc w.1 := hv_wc ▸ (induceAddEdges_empty_adj G Q₁₀ v w).mp hvw
                have hu_d : u.1 = d := by
                  rcases (hNwc u.1).mp hvuG with h' | h' | h'
                  · rw [h', ha_sdiff10] at hu2; omega
                  · exact (u.2 (by simp [Q₁₀, h'])).elim
                  · exact h'
                have hw_d : w.1 = d := by
                  rcases (hNwc w.1).mp hvwG with h' | h' | h'
                  · rw [h', ha_sdiff10] at hw2; omega
                  · exact (w.2 (by simp [Q₁₀, h'])).elim
                  · exact h'
                exact Subtype.ext (hu_d.trans hw_d.symm)
            · intro _ _ _ u huS w hwS _ _ hu2 hw2
              rw [induceAddEdges_empty_degree] at hu2 hw2
              have hu_wc : u.1 = wc := by
                rcases Finset.mem_insert.mp huS with h | h
                · rw [h, ha_sdiff10] at hu2; omega
                · exact Finset.mem_singleton.mp h
              have hw_wc : w.1 = wc := by
                rcases Finset.mem_insert.mp hwS with h | h
                · rw [h, ha_sdiff10] at hw2; omega
                · exact Finset.mem_singleton.mp h
              exact Subtype.ext (hu_wc.trans hw_wc.symm)
          -- Note: D0 = {x1, x3, u1, x2, y} dominates all 10 of Q10!
          refine close_by_domBlock ih (Q := Q₁₀) (D₀ := {x₁, x₃, u₁, x₂, y}) (k := 5) ∅
            ⟨x₀, by simp [Q₁₀, Q₈]⟩ (by omega)
            (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
              (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
                (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)) 1))
            (fun q hq => by
              simp only [Q₁₀, Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨y, by simp, hyb'⟩
              · exact ⟨y, by simp, hyc'⟩
              · exact ⟨x₁, by simp, h01.symm⟩
              · exact ⟨x₂, by simp, h12.symm⟩
              · exact ⟨x₂, by simp, h23⟩
              · exact ⟨x₁, by simp, h1u1⟩
              · exact ⟨x₃, by simp, h3u3⟩
              · exact ⟨u₁, by simp, hu1w⟩
              · exact ⟨x₁, by simp, h12⟩
              · exact ⟨x₂, by simp, h2y⟩)
            (fun _ _ _ h => by simp at h) hLW'
        · have hda_4eq : G.degree a = 4 := by omega
          have hsub_a : ({w₁, b', wc} : Finset (Fin n)) ⊆ G.neighborFinset a := by
            intro t ht; rw [SimpleGraph.mem_neighborFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl; exact hwa.symm; exact hba_adj.symm; exact hawc
          have hw1_neb' : w₁ ≠ b' := fun h => hb'Q (by simp [Q₈, h])
          have hw1_newc : w₁ ≠ wc := fun h => hwcQ8 (by simp [Q₈, h])
          have h3card : ({w₁, b', wc} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hw1_neb', hw1_newc]),
                Finset.card_pair hwc_neb'.symm]
          have hcard1 : (G.neighborFinset a \ {w₁, b', wc}).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub_a, SimpleGraph.card_neighborFinset_eq_degree, hda_4eq, h3card]
          obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcard1
          have he_mem : e ∈ G.neighborFinset a \ {w₁, b', wc} := by rw [he_eq]; simp
          have hae : G.Adj a e := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp he_mem).1
          have he_not3 : e ∉ ({w₁, b', wc} : Finset (Fin n)) := (Finset.mem_sdiff.mp he_mem).2
          have hNa : ∀ t, G.Adj a t ↔ t = w₁ ∨ t = b' ∨ t = wc ∨ t = e := by
            intro t; constructor
            · intro ht
              by_cases h3 : t ∈ ({w₁, b', wc} : Finset (Fin n))
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h3
                rcases h3 with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
              · have : t ∈ G.neighborFinset a \ {w₁, b', wc} :=
                  Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ht, h3⟩
                rw [he_eq, Finset.mem_singleton] at this
                exact Or.inr (Or.inr (Or.inr this))
            · rintro (rfl | rfl | rfl | rfl); exact hwa.symm; exact hba_adj.symm; exact hawc; exact hae
          let Q₁₂ : Finset (Fin n) := insert a (insert wc Q₁₀)
          have hQ12 : Q₁₂.card = 12 := by
            rw [Finset.card_insert_of_notMem (by simp [hwc_nea.symm, haQ10]),
                Finset.card_insert_of_notMem hwcQ10, hQ10]
          have heQ10 : e ∉ Q₁₀ := by
            intro he10
            have : e ∈ ({w₁, b'} : Finset (Fin n)) := by
              rcases Finset.mem_insert.mp he10 with h | he9
              · rw [h]; simp
              · rcases Finset.mem_insert.mp he9 with h | he8
                · rw [h] at hae; exact (hca_nadj hae.symm).elim
                · simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at he8
                  rcases he8 with h | h | h | h | h | h | h | h
                  · rw [h] at hae; rcases (hN0 a).mp hae.symm with h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
                  · rw [h] at hae; rcases (hN1 a).mp hae.symm with h' | h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
                  · rw [h] at hae; rcases (hN3 a).mp hae.symm with h' | h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
                  · rw [h] at hae; rcases (hNu1 a).mp hae.symm with h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
                  · rw [h] at hae; rcases (hNu3 a).mp hae.symm with h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
                  · rw [h]; simp
                  · rw [h] at hae; rcases (hN2 a).mp hae.symm with h' | h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
                  · rw [h] at hae; rcases (hNy' a).mp hae.symm with h' | h' | h'
                    · exact (haQ8 (by simp [Q₈, h'])).elim
                    · exact (hba' h'.symm).elim
                    · exact (hca' h'.symm).elim
            rcases Finset.mem_insert.mp this with rfl | h'
            · exact he_not3 (by simp)
            · rw [Finset.mem_singleton.mp h'] at he_not3; exact he_not3 (by simp)
          have heQ12 : e ∉ Q₁₂ := by
            simp only [Q₁₂, Finset.mem_insert, not_or]
            exact ⟨hae.ne.symm, fun h => he_not3 (by simp [h]), heQ10⟩
          have hdQ10 : d ∉ Q₁₀ := by
            intro hd10
            have : d = c' := by
              rcases Finset.mem_insert.mp hd10 with h | hd9
              · rcases (hNb' wc).mp (h ▸ hwcd.symm) with h' | h'
                · exact (hwcQ8 (by simp [Q₈, h'])).elim
                · exact (hwc_nea h').elim
              · rcases Finset.mem_insert.mp hd9 with h | hd8
                · exact h
                · rcases hQ8S' wc hwcQ8 ⟨d, hd8, hwcd⟩ with h' | h' | h'
                  · exact (hwc_nea h').elim
                  · exact (hwc_neb' h').elim
                  · exact (hwc_nec' h').elim
            exact hd_nec' this
          have hdQ12 : d ∉ Q₁₂ := by simp [Q₁₂, hd_nea, hwcd.ne.symm, hdQ10]
          have hQ12_to_ed : ∀ t : Fin n, t ∉ Q₁₂ → (∃ q ∈ Q₁₂, G.Adj t q) → t = e ∨ t = d := by
            intro t htQ ⟨q, hqQ, htq⟩
            rcases Finset.mem_insert.mp hqQ with h | hq11
            · rw [h] at htq; rcases (hNa t).mp htq.symm with rfl | rfl | rfl | rfl
              · simp [Q₁₂, Q₁₀, Q₈] at htQ
              · simp [Q₁₂, Q₁₀] at htQ
              · simp [Q₁₂] at htQ
              · exact Or.inl rfl
            · rcases Finset.mem_insert.mp hq11 with h | hq10
              · rw [h] at htq; rcases (hNwc t).mp htq.symm with rfl | rfl | rfl
                · simp [Q₁₂] at htQ
                · simp [Q₁₂, Q₁₀] at htQ
                · exact Or.inr rfl
              · have ht10 : t ∉ Q₁₀ := fun h => htQ (by simp [Q₁₂, h])
                rcases hQ10_to_S t ht10 ⟨q, hq10, htq⟩ with rfl | rfl <;> simp [Q₁₂] at htQ
          have hD6_card : ({x₀, x₁, w₁, x₂, a, wc} : Finset (Fin n)).card ≤ 6 :=
            le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
              (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
                (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
                  (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)) 1)) 1)
          have hD6_dom12 : ∀ q ∈ Q₁₂, ∃ t ∈ ({x₀, x₁, w₁, x₂, a, wc} : Finset (Fin n)), G.Adj t q := by
            intro q hq
            simp only [Q₁₂, Q₁₀, Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨w₁, by simp, hwa⟩
            · exact ⟨a, by simp, hawc⟩
            · exact ⟨a, by simp, hba_adj.symm⟩
            · exact ⟨wc, by simp, hc'wc.symm⟩
            · exact ⟨x₁, by simp, h01.symm⟩
            · exact ⟨x₀, by simp, h01⟩
            · exact ⟨x₀, by simp, h30.symm⟩
            · exact ⟨x₁, by simp, h1u1⟩
            · exact ⟨w₁, by simp, hu3w.symm⟩
            · exact ⟨a, by simp, hwa.symm⟩
            · exact ⟨x₁, by simp, h12⟩
            · exact ⟨x₂, by simp, h2y⟩
          by_cases hed : e = d
          · subst e
            have hNd : ∀ t, G.Adj d t ↔ t = wc ∨ t = a := by
              obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdd hwcd.symm
              have : w = a := by rcases (hiff a).mp hae.symm with rfl | rfl; exact (hawc.ne rfl).elim; rfl
              subst this; exact hiff
            refine close_of_closed_tds hconn (S := insert d Q₁₂) (D := {x₀, x₁, w₁, x₂, a, wc})
              ⟨d, by simp⟩ ?_ ?_ (by rw [Finset.card_insert_of_notMem hdQ12, hQ12]; omega)
            · intro p hp q hpq
              rcases Finset.mem_insert.mp hp with rfl | hp12
              · rcases (hNd q).mp hpq with rfl | rfl <;> simp [Q₁₂]
              · by_cases hq12 : q ∈ Q₁₂
                · exact Finset.mem_insert_of_mem hq12
                · rcases hQ12_to_ed q hq12 ⟨p, hp12, hpq.symm⟩ with h | h <;> (rw [h]; exact Finset.mem_insert_self d Q₁₂)
            · intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hv12
              · exact ⟨wc, by simp, hwcd⟩
              · exact hD6_dom12 v hv12
          · refine close_by_induce_attachZ_degEq ih hLW.1 hind (Q := Q₁₂) (A_raw := {e, d})
              (D₀ := {x₀, x₁, w₁, x₂, a, wc}) (k := 6)
              ⟨e, by simp⟩
              (by rw [Finset.disjoint_left]; intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'; exact heQ12; rw [Finset.mem_singleton.mp ht']; exact hdQ12)
              (by omega) (by omega) hD6_card hD6_dom12
              (fun t ht => by
                rcases Finset.mem_insert.mp ht with rfl | ht'
                · exact ⟨a, by simp, hae⟩
                · rw [Finset.mem_singleton.mp ht']; exact ⟨wc, by simp, hwcd⟩)
              (fun t htQ h => by rcases hQ12_to_ed t htQ h with rfl | rfl <;> simp) ?_
            intro t ht
            rcases Finset.mem_insert.mp ht with hte | ht'
            · rw [hte]
              have h := card_neighborFinset_sdiff_eq G e Q₁₂ {a} (fun u => by
                constructor
                · rintro ⟨heu, huQ⟩
                  rcases Finset.mem_insert.mp huQ with h' | hu11
                  · rw [h']; simp
                  · rcases Finset.mem_insert.mp hu11 with h' | hu10
                    · rw [h'] at heu; rcases (hNwc e).mp heu.symm with h'' | h'' | h''
                      · exact (hae.ne h''.symm).elim
                      · exact (heQ10 (by simp [Q₁₀, h''])).elim
                      · exact (hed h'').elim
                    · rcases hQ10_to_S e heQ10 ⟨u, hu10, heu⟩ with h' | h'
                      · exact (hae.ne h'.symm).elim
                      · exact (he_not3 (by simp [h'])).elim
                · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hae.symm, by simp [Q₁₂]⟩)
              rw [h, Finset.card_singleton]; have := hLW.1 e; omega
            · rw [Finset.mem_singleton.mp ht']
              have h := card_neighborFinset_sdiff_eq G d Q₁₂ {wc} (fun u => by
                constructor
                · rintro ⟨hdu, huQ⟩
                  rcases Finset.mem_insert.mp huQ with h' | hu11
                  · rw [h'] at hdu; rcases (hNa d).mp hdu.symm with h'' | h'' | h'' | h''
                    · exact (hdQ10 (by simp [Q₁₀, Q₈, h''])).elim
                    · exact (hdQ10 (by simp [Q₁₀, h''])).elim
                    · exact (hwcd.ne h''.symm).elim
                    · exact (hed h''.symm).elim
                  · rcases Finset.mem_insert.mp hu11 with h' | hu10
                    · rw [h']; simp
                    · rcases hQ10_to_S d hdQ10 ⟨u, hu10, hdu⟩ with h' | h'
                      · exact (hd_nea h').elim
                      · exact (hwcd.ne h'.symm).elim
                · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hwcd.symm, by simp [Q₁₂]⟩)
              rw [h, Finset.card_singleton, hdd]
      · -- d(a) = 3: N(a) = {w₁, b', wc}, Q₁₁ = insert a Q₁₀, attachX_single on wc, k = 5!
        have hda_3 : G.degree a = 3 := by omega
        have hNa : ∀ t, G.Adj a t ↔ t = w₁ ∨ t = b' ∨ t = wc := by
          obtain ⟨z, hz_new, hz_neb, haz, hiff⟩ :=
            exists_third_neighbor_of_deg3 hda_3 hwa.symm hba_adj.symm (fun h => hb'Q (by simp [Q₈, h]))
          have : z = wc := by
            rcases (hiff wc).mp hawc with rfl | rfl | rfl
            · exact (hwcQ8 (by simp [Q₈])).elim
            · exact (hwc_neb' rfl).elim
            · rfl
          subst this; exact hiff
        let Q₁₁ : Finset (Fin n) := insert a Q₁₀
        have hQ11 : Q₁₁.card = 11 := by rw [Finset.card_insert_of_notMem haQ10, hQ10]
        have hwcQ11 : wc ∉ Q₁₁ := by simp [Q₁₁, hwc_nea, hwcQ10]
        have hQ11_to_wc : ∀ t : Fin n, t ∉ Q₁₁ → (∃ q ∈ Q₁₁, G.Adj t q) → t = wc := by
          intro t htQ ⟨q, hqQ, htq⟩
          rcases Finset.mem_insert.mp hqQ with h | hq10
          · rw [h] at htq; rcases (hNa t).mp htq.symm with rfl | rfl | rfl
            · simp [Q₁₁, Q₁₀, Q₈] at htQ
            · simp [Q₁₁, Q₁₀] at htQ
            · rfl
          · have ht10 : t ∉ Q₁₀ := fun h => htQ (by simp [Q₁₁, h])
            rcases hQ10_to_S t ht10 ⟨q, hq10, htq⟩ with rfl | rfl
            · simp [Q₁₁] at htQ
            · rfl
        have hwc_sdiff11 : (G.neighborFinset wc \ Q₁₁).card = G.degree wc - 2 := by
          have h := card_neighborFinset_sdiff_eq G wc Q₁₁ {a, c'} (fun u => by
            constructor
            · rintro ⟨hwcu, huQ⟩
              rcases Finset.mem_insert.mp huQ with h | hu10
              · rw [h]; simp
              · rcases Finset.mem_insert.mp hu10 with h | hu9
                · rw [h] at hwcu; rcases (hNb' wc).mp hwcu.symm with h' | h'
                  · exact (hwcQ8 (by simp [Q₈, h'])).elim
                  · exact (hwc_nea h').elim
                · rcases Finset.mem_insert.mp hu9 with h | hu8
                  · rw [h]; simp
                  · rcases hQ8S' wc hwcQ8 ⟨u, hu8, hwcu⟩ with h' | h' | h'
                    · exact (hwc_nea h').elim
                    · exact (hwc_neb' h').elim
                    · exact (hwc_nec' h').elim
            · intro hu; rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact ⟨hawc.symm, by simp [Q₁₁]⟩
              · rw [Finset.mem_singleton.mp hu']; exact ⟨hc'wc.symm, by simp [Q₁₁, Q₁₀]⟩)
          rw [h, Finset.card_pair hca'.symm]
        refine close_by_induce_attachX_single ih hLW.1 hind hwcQ11 (k := 5) (by omega) (by omega) ?_ hQ11_to_wc (by omega)
        refine ⟨{x₀, x₁, w₁, x₂, a},
          le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
            (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
              (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)) 1),
          fun q hq => ?_, ⟨a, by simp, hawc⟩⟩
        simp only [Q₁₁, Q₁₀, Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨w₁, by simp, hwa⟩
        · exact Or.inr ⟨a, by simp, hba_adj.symm⟩
        · exact Or.inl hc'wc.symm
        · exact Or.inr ⟨x₁, by simp, h01.symm⟩
        · exact Or.inr ⟨x₀, by simp, h01⟩
        · exact Or.inr ⟨x₀, by simp, h30.symm⟩
        · exact Or.inr ⟨x₁, by simp, h1u1⟩
        · exact Or.inr ⟨w₁, by simp, hu3w.symm⟩
        · exact Or.inr ⟨a, by simp, hwa.symm⟩
        · exact Or.inr ⟨x₁, by simp, h12⟩
        · exact Or.inr ⟨x₂, by simp, h2y⟩
    · -- ¬G.Adj a wc: G' = (G - Q₁₀) + s(a, wc), k = 5!
      let E : Finset (Sym2 (Fin n)) := {s(a, wc)}
      let G' := induceAddEdges G Q₁₀ E
      have hdeg_a' : G'.degree ⟨a, haQ10⟩ = G.degree a - 1 := by
        have h := induceAddEdges_deg_pair_left G Q₁₀ haQ10 hwcQ10 hwc_nea.symm hawc
        change G'.degree ⟨a, haQ10⟩ = _ at h; rw [h, ha_sdiff10]; omega
      have hdeg_wc' : G'.degree ⟨wc, hwcQ10⟩ = G.degree wc := by
        have h := induceAddEdges_deg_pair_right G Q₁₀ haQ10 hwcQ10 hwc_nea.symm hawc
        change G'.degree ⟨wc, hwcQ10⟩ = _ at h; rw [h, hwc_sdiff10]; omega
      have hLW' : IsLamWei G' := by
        refine isLamWei_induceAddEdges hLW.1 hind Q₁₀ E {a, wc}
          (fun t htQ h => by rcases hQ10_to_S t htQ h with rfl | rfl <;> simp)
          (fun e he t ht _ => by rw [Finset.mem_singleton.mp he] at ht; rcases Sym2.mem_iff.mp ht with rfl | rfl <;> simp) ?_ ?_ ?_
        · intro v hvS
          rcases Finset.mem_insert.mp hvS with h | h
          · have : v = ⟨a, haQ10⟩ := Subtype.ext h; rw [this, hdeg_a']; omega
          · have : v = ⟨wc, hwcQ10⟩ := Subtype.ext (Finset.mem_singleton.mp h); rw [this, hdeg_wc']; omega
        · intro v hvS hv2 u w hvu hvw hu2 hw2
          rcases Finset.mem_insert.mp hvS with h | h
          · have hveq : v = ⟨a, haQ10⟩ := Subtype.ext h; subst hveq
            have hawc' : G'.Adj ⟨a, haQ10⟩ ⟨wc, hwcQ10⟩ :=
              Or.inr ⟨fun h' => hwc_nea.symm (congrArg Subtype.val h'), by simp [E]⟩
            obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hv2 hawc'
            have hu_eq : u = t := by
              rcases (hiff u).mp hvu with rfl | rfl
              · rw [hdeg_wc'] at hu2; omega
              · rfl
            have hw_eq : w = t := by
              rcases (hiff w).mp hvw with rfl | rfl
              · rw [hdeg_wc'] at hw2; omega
              · rfl
            exact hu_eq.trans hw_eq.symm
          · have : v = ⟨wc, hwcQ10⟩ := Subtype.ext (Finset.mem_singleton.mp h); rw [this, hdeg_wc'] at hv2; omega
        · intro _ _ _ u huS w hwS _ _ hu2 hw2
          have hu_a : u.1 = a := by
            rcases Finset.mem_insert.mp huS with h | h; exact h
            have : u = ⟨wc, hwcQ10⟩ := Subtype.ext (Finset.mem_singleton.mp h); rw [this, hdeg_wc'] at hu2; omega
          have hw_a : w.1 = a := by
            rcases Finset.mem_insert.mp hwS with h | h; exact h
            have : w = ⟨wc, hwcQ10⟩ := Subtype.ext (Finset.mem_singleton.mp h); rw [this, hdeg_wc'] at hw2; omega
          exact Subtype.ext (hu_a.trans hw_a.symm)
      have hc5 : ∀ p q r s t : Fin n, ({p, q, r, s, t} : Finset (Fin n)).card ≤ 5 := fun _ _ _ _ _ =>
        le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
          (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
            (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)) 1)
      -- Note: D_a = {x0, x1, w1, y, c'}, D_b = {x1, x3, u1, x2, y} (need w1 in Db to dom a! Take {x0, x1, u1, w1, x2} -> doms all except b',c'?! Wait: use {x1, u1, w1, x2, y}!)
      -- Check {x1, u1, w1, x2, y}: x1->x0,u1,x2; u1->x1,w1; w1->u1,u3,a; x2->x1,x3,y; y->x2,b',c'!! ALL 10 OF Q10 + a DOMINATED!!
      have hD5_all : ∀ q ∈ Q₁₀, ∃ d ∈ ({x₁, u₁, w₁, x₂, y} : Finset (Fin n)), G.Adj d q := by
        intro q hq
        simp only [Q₁₀, Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨y, by simp, hyb'⟩
        · exact ⟨y, by simp, hyc'⟩
        · exact ⟨x₁, by simp, h01.symm⟩
        · exact ⟨u₁, by simp, h1u1.symm⟩
        · exact ⟨x₂, by simp, h23⟩
        · exact ⟨x₁, by simp, h1u1⟩
        · exact ⟨w₁, by simp, hu3w.symm⟩
        · exact ⟨u₁, by simp, hu1w⟩
        · exact ⟨x₁, by simp, h12⟩
        · exact ⟨x₂, by simp, h2y⟩
      -- And when a in D': a dominates w1, b'; take {x0, x1, w1, y, c'} -> x0->x1,x3; x1->x0,u1,x2; w1->u1,u3,a; y->x2,b',c'; c'->y,wc! ALL 10 + a + wc!
      exact close_by_block_pair ih haQ10 hwcQ10 ⟨x₀, by simp [Q₁₀, Q₈]⟩ (k := 5) (by omega) hLW'
        (Dab := {x₀, x₁, w₁, y, c'}) (Da := {x₀, x₁, w₁, y, c'})
        (Db := {x₁, u₁, w₁, x₂, y}) (D0 := {x₁, u₁, w₁, x₂, y})
        (hc5 _ _ _ _ _) (hc5 _ _ _ _ _) (hc5 _ _ _ _ _) (hc5 _ _ _ _ _)
        (fun q hq => by
          simp only [Q₁₀, Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr ⟨y, by simp, hyb'⟩)
          · exact Or.inr (Or.inr ⟨y, by simp, hyc'⟩)
          · exact Or.inr (Or.inr ⟨x₁, by simp, h01.symm⟩)
          · exact Or.inr (Or.inr ⟨x₀, by simp, h01⟩)
          · exact Or.inr (Or.inr ⟨x₀, by simp, h30.symm⟩)
          · exact Or.inr (Or.inr ⟨x₁, by simp, h1u1⟩)
          · exact Or.inr (Or.inr ⟨w₁, by simp, hu3w.symm⟩)
          · exact Or.inl hwa.symm
          · exact Or.inr (Or.inr ⟨x₁, by simp, h12⟩)
          · exact Or.inr (Or.inr ⟨c', by simp, hyc'.symm⟩))
        ⟨⟨w₁, by simp, hwa⟩, ⟨c', by simp, hc'wc⟩⟩
        (fun q hq => by
          simp only [Q₁₀, Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr ⟨y, by simp, hyb'⟩
          · exact Or.inr ⟨y, by simp, hyc'⟩
          · exact Or.inr ⟨x₁, by simp, h01.symm⟩
          · exact Or.inr ⟨x₀, by simp, h01⟩
          · exact Or.inr ⟨x₀, by simp, h30.symm⟩
          · exact Or.inr ⟨x₁, by simp, h1u1⟩
          · exact Or.inr ⟨w₁, by simp, hu3w.symm⟩
          · exact Or.inl hwa.symm
          · exact Or.inr ⟨x₁, by simp, h12⟩
          · exact Or.inr ⟨c', by simp, hyc'.symm⟩)
        ⟨c', by simp, hc'wc⟩
        (fun q hq => Or.inr (hD5_all q hq))
        ⟨w₁, by simp, hwa⟩
        hD5_all
  by_cases hba_adj : G.Adj b a <;> by_cases hca_adj : G.Adj c a
  · -- Both b, c adjacent to a: Q₁₀ = insert b (insert c Q₈), D₀ = {x₁, u₁, w₁, x₂, y}
    have hNb : ∀ u, G.Adj b u ↔ u = y ∨ u = a := by
      obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdb hyb.symm
      have : w = a := by rcases (hiff a).mp hba_adj with rfl | rfl; exact (haQ8 (by simp [Q₈])).elim; rfl
      subst this; exact hiff
    have hNc : ∀ u, G.Adj c u ↔ u = y ∨ u = a := by
      obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdc hyc.symm
      have : w = a := by rcases (hiff a).mp hca_adj with rfl | rfl; exact (haQ8 (by simp [Q₈])).elim; rfl
      subst this; exact hiff
    let Q₁₀ : Finset (Fin n) := insert b (insert c Q₈)
    have hQ10 : Q₁₀.card = 10 := by
      rw [Finset.card_insert_of_notMem (by simp [hbc, hbQ8]), Finset.card_insert_of_notMem hcQ8, hQ8_card]
    have haQ10 : a ∉ Q₁₀ := by simp [Q₁₀, hba.symm, hca.symm, haQ8]
    have hQ10_to_a : ∀ t : Fin n, t ∉ Q₁₀ → (∃ q ∈ Q₁₀, G.Adj t q) → t = a := by
      intro t htQ ⟨q, hqQ, htq⟩
      rcases Finset.mem_insert.mp hqQ with rfl | hq9
      · rcases (hNb t).mp htq.symm with rfl | rfl; simp [Q₁₀, Q₈] at htQ; rfl
      · rcases Finset.mem_insert.mp hq9 with rfl | hq8
        · rcases (hNc t).mp htq.symm with rfl | rfl; simp [Q₁₀, Q₈] at htQ; rfl
        · have ht8 : t ∉ Q₈ := fun h => htQ (by simp [Q₁₀, h])
          rcases hQ8_to_S t ht8 ⟨q, hq8, htq⟩ with rfl | rfl | rfl
          · rfl
          · simp [Q₁₀] at htQ
          · simp [Q₁₀] at htQ
    have hD5_card : ({x₁, u₁, w₁, x₂, y} : Finset (Fin n)).card ≤ 5 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
        (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
          (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)) 1)
    have hD5_dom10 : ∀ q ∈ Q₁₀, ∃ d ∈ ({x₁, u₁, w₁, x₂, y} : Finset (Fin n)), G.Adj d q := by
      intro q hq
      simp only [Q₁₀, Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨y, by simp, hyb⟩
      · exact ⟨y, by simp, hyc⟩
      · exact ⟨x₁, by simp, h01.symm⟩
      · exact ⟨u₁, by simp, h1u1.symm⟩
      · exact ⟨x₂, by simp, h23⟩
      · exact ⟨x₁, by simp, h1u1⟩
      · exact ⟨w₁, by simp, hu3w.symm⟩
      · exact ⟨u₁, by simp, hu1w⟩
      · exact ⟨x₁, by simp, h12⟩
      · exact ⟨x₂, by simp, h2y⟩
    have ha_sdiff10 : (G.neighborFinset a \ Q₁₀).card = G.degree a - 3 := by
      have h := card_neighborFinset_sdiff_eq G a Q₁₀ {w₁, b, c} (fun u => by
        constructor
        · rintro ⟨hau, huQ⟩
          rcases Finset.mem_insert.mp huQ with h | hu9
          · rw [h]; simp
          · rcases Finset.mem_insert.mp hu9 with h | hu8
            · rw [h]; simp
            · simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hu8
              rcases hu8 with h | h | h | h | h | h | h | h
              · rw [h] at hau; rcases (hN0 a).mp hau.symm with h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
              · rw [h] at hau; rcases (hN1 a).mp hau.symm with h' | h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
              · rw [h] at hau; rcases (hN3 a).mp hau.symm with h' | h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
              · rw [h] at hau; rcases (hNu1 a).mp hau.symm with h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
              · rw [h] at hau; rcases (hNu3 a).mp hau.symm with h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
              · rw [h]; simp
              · rw [h] at hau; rcases (hN2 a).mp hau.symm with h' | h' | h' <;> exact (haQ8 (by simp [Q₈, h'])).elim
              · rw [h] at hau; rcases (hNy a).mp hau.symm with h' | h' | h'
                · exact (haQ8 (by simp [Q₈, h'])).elim
                · exact (hba h'.symm).elim
                · exact (hca h'.symm).elim
        · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact ⟨hwa.symm, by simp [Q₁₀, Q₈]⟩
          · exact ⟨hba_adj.symm, by simp [Q₁₀]⟩
          · exact ⟨hca_adj.symm, by simp [Q₁₀]⟩)
      have hw1_neb : w₁ ≠ b := fun h => hbQ8 (by simp [Q₈, h])
      have hw1_nec : w₁ ≠ c := fun h => hcQ8 (by simp [Q₈, h])
      have h3 : ({w₁, b, c} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hw1_neb, hw1_nec]),
            Finset.card_pair hbc]
      rw [h, h3]
    by_cases hda_3 : G.degree a = 3
    · have hNa_sub : G.neighborFinset a ⊆ Q₁₀ := by
        have h0 : (G.neighborFinset a \ Q₁₀).card = 0 := by omega
        exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      refine close_of_closed_tds hconn (S := insert a Q₁₀) (D := {x₁, u₁, w₁, x₂, y})
        ⟨a, by simp⟩ ?_ ?_ (by rw [Finset.card_insert_of_notMem haQ10, hQ10]; omega)
      · intro p hp q hpq
        rcases Finset.mem_insert.mp hp with h | hp10
        · rw [h] at hpq; exact Finset.mem_insert_of_mem (hNa_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hpq))
        · by_cases hq10 : q ∈ Q₁₀
          · exact Finset.mem_insert_of_mem hq10
          · rw [hQ10_to_a q hq10 ⟨p, hp10, hpq.symm⟩]; exact Finset.mem_insert_self a Q₁₀
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv10
        · exact ⟨w₁, by simp, hwa⟩
        · exact hD5_dom10 v hv10
    · exact close_by_induce_attachZ_single ih hLW.1 hind haQ10 (k := 5) (by omega) (by omega)
        hD5_card hD5_dom10 ⟨w₁, by simp, hwa⟩ hQ10_to_a (by omega)
  · exact hone b c hbc hba hca hbQ8 hcQ8 hyb hyc hdb hdc hNy hQ8_to_S hba_adj hca_adj
  · exact hone c b hbc.symm hca hba hcQ8 hbQ8 hyc hyb hdc hdb
      (fun u => (hNy u).trans ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
        fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩)
      (fun t ht h => by rcases hQ8_to_S t ht h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
      hca_adj hba_adj
  · -- Neither b nor c adj to a: Q₈ + {s(b, a), s(c, a)}, k = 4!
    let E : Finset (Sym2 (Fin n)) := {s(b, a), s(c, a)}
    let G' := induceAddEdges G Q₈ E
    have hdeg_b' : G'.degree ⟨b, hbQ8⟩ = 2 := by
      have h := induceAddEdges_deg_star2_left G Q₈ hbQ8 haQ8 hbc hba hba_adj
      change G'.degree ⟨b, hbQ8⟩ = _ at h; rw [h, hb_sdiff]
    have hdeg_c' : G'.degree ⟨c, hcQ8⟩ = 2 := by
      have h := induceAddEdges_deg_star2_right G Q₈ hcQ8 haQ8 hbc hca hca_adj
      change G'.degree ⟨c, hcQ8⟩ = _ at h; rw [h, hc_sdiff]
    have hdeg_a' : G'.degree ⟨a, haQ8⟩ = G.degree a + 1 := by
      have h := induceAddEdges_deg_star2_center G Q₈ hbQ8 hcQ8 haQ8 hbc hba hca hba_adj hca_adj
      change G'.degree ⟨a, haQ8⟩ = _ at h; rw [h, ha_sdiff]; omega
    have hdeg_other : ∀ v : {x : Fin n // x ∉ Q₈}, v.1 ≠ b → v.1 ≠ c → v.1 ≠ a → G'.degree v = G.degree v.1 := by
      intro v h1 h2 h3
      exact induceAddEdges_degree_eq G Q₈ E v
        (fun q hq hadj => by rcases hQ8_to_S v.1 v.2 ⟨q, hq, hadj⟩ with h | h | h; exact h3 h; exact h1 h; exact h2 h)
        (fun e he hv => by
          rcases Finset.mem_insert.mp he with rfl | he'
          · rcases Sym2.mem_iff.mp hv with h | h; exact h1 h; exact h3 h
          · rw [Finset.mem_singleton.mp he'] at hv; rcases Sym2.mem_iff.mp hv with h | h; exact h2 h; exact h3 h)
    have hLW' : IsLamWei G' := isLamWei_induceAddEdges_of_noS2Edge hind Q₈ E
      (fun v => by
        by_cases h1 : v.1 = b
        · have : v = ⟨b, hbQ8⟩ := Subtype.ext h1; rw [this, hdeg_b']
        · by_cases h2 : v.1 = c
          · have : v = ⟨c, hcQ8⟩ := Subtype.ext h2; rw [this, hdeg_c']
          · by_cases h3 : v.1 = a
            · have : v = ⟨a, haQ8⟩ := Subtype.ext h3; rw [this, hdeg_a']; omega
            · rw [hdeg_other v h1 h2 h3]; exact hLW.1 v.1)
      (fun v hv => by
        by_cases h1 : v.1 = b
        · rw [h1, hdb]
        · by_cases h2 : v.1 = c
          · rw [h2, hdc]
          · by_cases h3 : v.1 = a
            · have : v = ⟨a, haQ8⟩ := Subtype.ext h3; rw [this, hdeg_a'] at hv; omega
            · rw [hdeg_other v h1 h2 h3] at hv; exact hv)
      (fun u w hE hu hw => by
        simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
        rcases hE with (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)
        · rw [h] at hw; omega
        · rw [h] at hu; omega
        · rw [h] at hw; omega
        · rw [h] at hu; omega)
    have hc4 : ∀ p q r s : Fin n, ({p, q, r, s} : Finset (Fin n)).card ≤ 4 := fun _ _ _ _ =>
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
        (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)
    exact close_by_block_star2 ih hbQ8 hcQ8 haQ8 ⟨x₀, by simp [Q₈]⟩ (k := 4) (by omega) hLW'
      (Dboth := {x₀, x₁, w₁, y}) (Dc := {x₁, x₃, x₂, y})
      (Dab := {x₀, x₁, u₁, w₁}) (D0 := {x₁, x₃, u₁, x₂})
      (hc4 _ _ _ _) (hc4 _ _ _ _) (hc4 _ _ _ _) (hc4 _ _ _ _)
      (fun q hq => by
        simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr ⟨x₁, by simp, h01.symm⟩)
        · exact Or.inr (Or.inr ⟨x₀, by simp, h01⟩)
        · exact Or.inr (Or.inr ⟨x₀, by simp, h30.symm⟩)
        · exact Or.inr (Or.inr ⟨x₁, by simp, h1u1⟩)
        · exact Or.inr (Or.inr ⟨w₁, by simp, hu3w.symm⟩)
        · exact Or.inl hwa.symm
        · exact Or.inr (Or.inr ⟨x₁, by simp, h12⟩)
        · exact Or.inr (Or.inl ⟨hyb.symm, hyc.symm⟩))
      ⟨⟨y, by simp, hyb⟩, ⟨y, by simp, hyc⟩, ⟨w₁, by simp, hwa⟩⟩
      (fun q hq => by
        simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨x₁, by simp, h01.symm⟩
        · exact Or.inr ⟨x₂, by simp, h12.symm⟩
        · exact Or.inr ⟨x₂, by simp, h23⟩
        · exact Or.inr ⟨x₁, by simp, h1u1⟩
        · exact Or.inr ⟨x₃, by simp, h3u3⟩
        · exact Or.inl hwa.symm
        · exact Or.inr ⟨x₁, by simp, h12⟩
        · exact Or.inr ⟨x₂, by simp, h2y⟩)
      ⟨⟨y, by simp, hyb⟩, ⟨y, by simp, hyc⟩⟩
      (fun q hq => by
        simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨x₁, by simp, h01.symm⟩
        · exact Or.inr ⟨x₀, by simp, h01⟩
        · exact Or.inr ⟨x₀, by simp, h30.symm⟩
        · exact Or.inr ⟨x₁, by simp, h1u1⟩
        · exact Or.inr ⟨w₁, by simp, hu3w.symm⟩
        · exact Or.inr ⟨u₁, by simp, hu1w⟩
        · exact Or.inr ⟨x₁, by simp, h12⟩
        · exact Or.inl ⟨hyb.symm, hyc.symm⟩)
      ⟨w₁, by simp, hwa⟩
      (fun q hq => by
        simp only [Q₈, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨x₁, by simp, h01.symm⟩
        · exact ⟨x₂, by simp, h12.symm⟩
        · exact ⟨x₂, by simp, h23⟩
        · exact ⟨x₁, by simp, h1u1⟩
        · exact ⟨x₃, by simp, h3u3⟩
        · exact ⟨u₁, by simp, hu1w⟩
        · exact ⟨x₁, by simp, h12⟩
        · exact ⟨x₂, by simp, h2y⟩)

/-- Claim 5B subcase: `w₁ = w₃`, `d(w₁) = 3`, `d(x₂) = 3` (`N(x₂) = {x₁, x₃, y}`). -/
private lemma claim5B_sameW_d2eq3 {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G) (hconn : G.Connected)
    (htri : ∀ a b c : Fin n, G.Adj a b → G.Adj b c → ¬G.Adj c a)
    {x₀ x₁ x₂ x₃ u₁ u₃ w₁ a y : Fin n}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h30 : G.Adj x₃ x₀)
    (h1u1 : G.Adj x₁ u₁) (h3u3 : G.Adj x₃ u₃) (hu1w : G.Adj u₁ w₁) (hu3w : G.Adj u₃ w₁)
    (hwa : G.Adj w₁ a) (h2y : G.Adj x₂ y)
    (hd0 : G.degree x₀ = 2) (hd1 : G.degree x₁ = 3) (hd2 : G.degree x₂ = 3) (hd3 : G.degree x₃ = 3)
    (hdu1 : G.degree u₁ = 2) (hdu3 : G.degree u₃ = 2) (hdw1 : G.degree w₁ = 3)
    (hN0 : ∀ u, G.Adj x₀ u ↔ u = x₁ ∨ u = x₃)
    (hN1 : ∀ u, G.Adj x₁ u ↔ u = x₀ ∨ u = x₂ ∨ u = u₁)
    (hN2 : ∀ u, G.Adj x₂ u ↔ u = x₁ ∨ u = x₃ ∨ u = y)
    (hN3 : ∀ u, G.Adj x₃ u ↔ u = x₀ ∨ u = x₂ ∨ u = u₃)
    (hNu1 : ∀ u, G.Adj u₁ u ↔ u = x₁ ∨ u = w₁)
    (hNu3 : ∀ u, G.Adj u₃ u ↔ u = x₃ ∨ u = w₁)
    (hNw1 : ∀ u, G.Adj w₁ u ↔ u = u₁ ∨ u = u₃ ∨ u = a)
    (hQ6_card : ({x₀, x₁, x₃, u₁, u₃, w₁} : Finset (Fin n)).card = 6)
    (hx2Q6 : x₂ ∉ ({x₀, x₁, x₃, u₁, u₃, w₁} : Finset (Fin n)))
    (haQ6 : a ∉ ({x₀, x₁, x₃, u₁, u₃, w₁} : Finset (Fin n)))
    (h13 : x₁ ≠ x₃) (hy_ne1 : y ≠ x₁) (hy_ne3 : y ≠ x₃) :
    2 * totalDominationNumber G ≤ n := by
  let Q₆ : Finset (Fin n) := {x₀, x₁, x₃, u₁, u₃, w₁}
  change Q₆.card = 6 at hQ6_card
  change x₂ ∉ Q₆ at hx2Q6
  change a ∉ Q₆ at haQ6
  have hQ6_to_2a : ∀ t : Fin n, t ∉ Q₆ → (∃ q ∈ Q₆, G.Adj t q) → t = x₂ ∨ t = a := by
    intro t htQ ⟨q, hqQ, htq⟩
    simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hqQ
    rcases hqQ with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (hN0 t).mp htq.symm with rfl | rfl <;> simp [Q₆] at htQ
    · rcases (hN1 t).mp htq.symm with rfl | rfl | rfl
      · simp [Q₆] at htQ
      · exact Or.inl rfl
      · simp [Q₆] at htQ
    · rcases (hN3 t).mp htq.symm with rfl | rfl | rfl
      · simp [Q₆] at htQ
      · exact Or.inl rfl
      · simp [Q₆] at htQ
    · rcases (hNu1 t).mp htq.symm with rfl | rfl <;> simp [Q₆] at htQ
    · rcases (hNu3 t).mp htq.symm with rfl | rfl <;> simp [Q₆] at htQ
    · rcases (hNw1 t).mp htq.symm with rfl | rfl | rfl
      · simp [Q₆] at htQ
      · simp [Q₆] at htQ
      · exact Or.inr rfl
  have hc4 : ∀ p q r s : Fin n, ({p, q, r, s} : Finset (Fin n)).card ≤ 4 := fun _ _ _ _ =>
    le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
      (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)) 1)
  have hc5 : ∀ p q r s t : Fin n, ({p, q, r, s, t} : Finset (Fin n)).card ≤ 5 := fun _ _ _ _ _ =>
    le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (hc4 _ _ _ _) 1)
  by_cases hax2 : a = x₂
  · subst a
    let Q₇ : Finset (Fin n) := insert x₂ Q₆
    have hQ7 : Q₇.card = 7 := by rw [Finset.card_insert_of_notMem hx2Q6, hQ6_card]
    have hNw1_2 : G.Adj w₁ x₂ := hwa
    have hw1_ne1 : w₁ ≠ x₁ := fun h => by
      have hsub : Q₆ ⊆ {x₀, x₃, u₁, u₃, x₁} := by
        intro v hv; simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hc5 x₀ x₃ u₁ u₃ x₁); omega
    have hw1_ne3 : w₁ ≠ x₃ := fun h => by
      have hsub : Q₆ ⊆ {x₀, x₁, u₁, u₃, x₃} := by
        intro v hv; simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h]
      have := le_trans (Finset.card_le_card hsub) (hc5 x₀ x₁ u₁ u₃ x₃); omega
    have hyw : y = w₁ := by
      rcases (hN2 w₁).mp hNw1_2.symm with h | h | h
      · exact (hw1_ne1 h).elim
      · exact (hw1_ne3 h).elim
      · exact h.symm
    subst y
    refine close_of_closed_tds hconn (S := Q₇) (D := {x₁, x₂, w₁}) ⟨x₂, by simp [Q₇]⟩ ?_ ?_
      (by have := le_trans (Finset.card_insert_le x₁ {x₂, w₁}) (Nat.add_le_add_right Finset.card_le_two 1); omega)
    · intro p hp q hpq
      rcases Finset.mem_insert.mp hp with rfl | hp6
      · rcases (hN2 q).mp hpq with rfl | rfl | rfl <;> simp [Q₇, Q₆]
      · by_cases hq6 : q ∈ Q₆
        · exact Finset.mem_insert_of_mem hq6
        · rcases hQ6_to_2a q hq6 ⟨p, hp6, hpq.symm⟩ with h | h <;> (rw [h]; exact Finset.mem_insert_self x₂ Q₆)
    · intro v hv
      simp only [Q₇, Q₆, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨x₁, by simp, h12⟩
      · exact ⟨x₁, by simp, h01.symm⟩
      · exact ⟨x₂, by simp, h12.symm⟩
      · exact ⟨x₂, by simp, h23⟩
      · exact ⟨x₁, by simp, h1u1⟩
      · exact ⟨w₁, by simp, hu3w.symm⟩
      · exact ⟨x₂, by simp, hNw1_2.symm⟩
  · have hyQ6 : y ∉ Q₆ := by
      intro hy
      rcases hQ6_to_2a x₂ hx2Q6 ⟨y, hy, h2y⟩ with h | h
      · simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        · rcases (hN0 x₂).mp h2y.symm with h' | h' <;> exact hx2Q6 (by simp [Q₆, h'])
        · exact hy_ne1 rfl
        · exact hy_ne3 rfl
        · rcases (hNu1 x₂).mp h2y.symm with h' | h' <;> exact hx2Q6 (by simp [Q₆, h'])
        · rcases (hNu3 x₂).mp h2y.symm with h' | h' <;> exact hx2Q6 (by simp [Q₆, h'])
        · rcases (hNw1 x₂).mp h2y.symm with h' | h' | h'
          · exact hx2Q6 (by simp [Q₆, h'])
          · exact hx2Q6 (by simp [Q₆, h'])
          · exact hax2 h'.symm
      · exact hax2 h.symm
    let Q₇ : Finset (Fin n) := insert x₂ Q₆
    have hQ7 : Q₇.card = 7 := by rw [Finset.card_insert_of_notMem hx2Q6, hQ6_card]
    have haQ7 : a ∉ Q₇ := by simp [Q₇, hax2, haQ6]
    have hyQ7 : y ∉ Q₇ := by simp [Q₇, h2y.ne.symm, hyQ6]
    have hQ7_to_ay : ∀ t : Fin n, t ∉ Q₇ → (∃ q ∈ Q₇, G.Adj t q) → t = a ∨ t = y := by
      intro t htQ ⟨q, hqQ, htq⟩
      rcases Finset.mem_insert.mp hqQ with rfl | hq6
      · rcases (hN2 t).mp htq.symm with rfl | rfl | rfl
        · simp [Q₇, Q₆] at htQ
        · simp [Q₇, Q₆] at htQ
        · exact Or.inr rfl
      · have ht6 : t ∉ Q₆ := fun h => htQ (by simp [Q₇, h])
        rcases hQ6_to_2a t ht6 ⟨q, hq6, htq⟩ with rfl | rfl
        · simp [Q₇] at htQ
        · exact Or.inl rfl
    by_cases hya : y = a
    · subst y
      have hQ7_to_a : ∀ t : Fin n, t ∉ Q₇ → (∃ q ∈ Q₇, G.Adj t q) → t = a := fun t htQ h => by
        rcases hQ7_to_ay t htQ h with rfl | rfl <;> rfl
      have ha_sdiff7 : (G.neighborFinset a \ Q₇).card = G.degree a - 2 := by
        have h := card_neighborFinset_sdiff_eq G a Q₇ {w₁, x₂} (fun u => by
          constructor
          · rintro ⟨hau, huQ⟩
            rcases Finset.mem_insert.mp huQ with h' | hu6
            · rw [h']; simp
            · simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hu6
              rcases hu6 with h' | h' | h' | h' | h' | h'
              · rw [h'] at hau; rcases (hN0 a).mp hau.symm with h'' | h'' <;> exact (haQ6 (by simp [Q₆, h''])).elim
              · rw [h'] at hau; rcases (hN1 a).mp hau.symm with h'' | h'' | h''
                · exact (haQ6 (by simp [Q₆, h''])).elim
                · exact (hax2 h'').elim
                · exact (haQ6 (by simp [Q₆, h''])).elim
              · rw [h'] at hau; rcases (hN3 a).mp hau.symm with h'' | h'' | h''
                · exact (haQ6 (by simp [Q₆, h''])).elim
                · exact (hax2 h'').elim
                · exact (haQ6 (by simp [Q₆, h''])).elim
              · rw [h'] at hau; rcases (hNu1 a).mp hau.symm with h'' | h'' <;> exact (haQ6 (by simp [Q₆, h''])).elim
              · rw [h'] at hau; rcases (hNu3 a).mp hau.symm with h'' | h'' <;> exact (haQ6 (by simp [Q₆, h''])).elim
              · rw [h']; simp
          · intro hu; rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact ⟨hwa.symm, by simp [Q₇, Q₆]⟩
            · rw [Finset.mem_singleton.mp hu']; exact ⟨h2y.symm, by simp [Q₇]⟩)
        rw [h, Finset.card_pair (fun h => hx2Q6 (by simp [Q₆, h]))]
      by_cases hda2 : G.degree a = 2
      · have hNa_sub : G.neighborFinset a ⊆ Q₇ :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
        refine close_of_closed_tds hconn (S := insert a Q₇) (D := {x₁, u₁, w₁, x₂})
          ⟨a, by simp⟩ ?_ ?_ (by rw [Finset.card_insert_of_notMem haQ7, hQ7]; have := hc4 x₁ u₁ w₁ x₂; omega)
        · intro p hp q hpq
          rcases Finset.mem_insert.mp hp with h | hp7
          · rw [h] at hpq; exact Finset.mem_insert_of_mem (hNa_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hpq))
          · by_cases hq7 : q ∈ Q₇
            · exact Finset.mem_insert_of_mem hq7
            · rw [hQ7_to_a q hq7 ⟨p, hp7, hpq.symm⟩]; exact Finset.mem_insert_self a Q₇
        · intro v hv
          simp only [Q₇, Q₆, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨w₁, by simp, hwa⟩
          · exact ⟨x₁, by simp, h12⟩
          · exact ⟨x₁, by simp, h01.symm⟩
          · exact ⟨u₁, by simp, h1u1.symm⟩
          · exact ⟨x₂, by simp, h23⟩
          · exact ⟨x₁, by simp, h1u1⟩
          · exact ⟨w₁, by simp, hu3w.symm⟩
          · exact ⟨u₁, by simp, hu1w⟩
      · have hda_ge3 : 3 ≤ G.degree a := by have := hLW.1 a; omega
        refine close_by_induce_attachX_single ih hLW.1 hind haQ7 (k := 3) (by omega) (by omega) ?_ hQ7_to_a (by omega)
        refine ⟨{x₀, x₁, w₁}, le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1),
          fun q hq => ?_, ⟨w₁, by simp, hwa⟩⟩
        simp only [Q₇, Q₆, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl h2y.symm
        · exact Or.inr ⟨x₁, by simp, h01.symm⟩
        · exact Or.inr ⟨x₀, by simp, h01⟩
        · exact Or.inr ⟨x₀, by simp, h30.symm⟩
        · exact Or.inr ⟨x₁, by simp, h1u1⟩
        · exact Or.inr ⟨w₁, by simp, hu3w.symm⟩
        · exact Or.inl hwa.symm
    · -- Now a ≠ x₂ and y ≠ a!
      by_cases hda2 : G.degree a = 2
      · obtain ⟨z, hz_new, haz, hNa⟩ := exists_other_neighbor_of_deg2 hda2 hwa.symm
        have hdz_ge3 : 3 ≤ G.degree z := by have := hLW.1 z; have := hind a z haz hda2; omega
        have hz_neq7 : z ∉ Q₇ := by
          intro hz7
          rcases Finset.mem_insert.mp hz7 with h | hz6
          · exact hya (by
              rcases (hN2 a).mp (h ▸ haz.symm) with h' | h' | h'
              · exact (haQ6 (by simp [Q₆, h'])).elim
              · exact (haQ6 (by simp [Q₆, h'])).elim
              · exact h'.symm)
          · rcases hQ6_to_2a a haQ6 ⟨z, hz6, haz⟩ with h | h
            · exact hax2 h
            · simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hz6
              rcases hz6 with h' | h' | h' | h' | h' | h'
              · rw [h'] at haz; exact hind a x₀ haz hda2 hd0
              · rw [h'] at haz; rcases (hN1 a).mp haz.symm with h'' | h'' | h''
                · exact haQ6 (by simp [Q₆, h''])
                · exact hax2 h''
                · exact haQ6 (by simp [Q₆, h''])
              · rw [h'] at haz; rcases (hN3 a).mp haz.symm with h'' | h'' | h''
                · exact haQ6 (by simp [Q₆, h''])
                · exact hax2 h''
                · exact haQ6 (by simp [Q₆, h''])
              · rw [h'] at haz; exact hind a u₁ haz hda2 hdu1
              · rw [h'] at haz; exact hind a u₃ haz hda2 hdu3
              · exact hz_new h'
        let Q₈ : Finset (Fin n) := insert a Q₇
        have hQ8 : Q₈.card = 8 := by rw [Finset.card_insert_of_notMem haQ7, hQ7]
        have hyQ8 : y ∉ Q₈ := by simp [Q₈, hya, hyQ7]
        have hzQ8 : z ∉ Q₈ := by simp [Q₈, haz.ne.symm, hz_neq7]
        have hQ8_to_yz : ∀ t : Fin n, t ∉ Q₈ → (∃ q ∈ Q₈, G.Adj t q) → t = y ∨ t = z := by
          intro t htQ ⟨q, hqQ, htq⟩
          rcases Finset.mem_insert.mp hqQ with rfl | hq7
          · rcases (hNa t).mp htq.symm with rfl | rfl
            · simp [Q₈, Q₇, Q₆] at htQ
            · exact Or.inr rfl
          · have ht7 : t ∉ Q₇ := fun h => htQ (by simp [Q₈, h])
            rcases hQ7_to_ay t ht7 ⟨q, hq7, htq⟩ with rfl | rfl
            · simp [Q₈] at htQ
            · exact Or.inl rfl
        have hD0_dom8 : ∀ q ∈ Q₈, ∃ d ∈ ({x₁, u₁, w₁, x₂} : Finset (Fin n)), G.Adj d q := by
          intro q hq
          simp only [Q₈, Q₇, Q₆, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨w₁, by simp, hwa⟩
          · exact ⟨x₁, by simp, h12⟩
          · exact ⟨x₁, by simp, h01.symm⟩
          · exact ⟨u₁, by simp, h1u1.symm⟩
          · exact ⟨x₂, by simp, h23⟩
          · exact ⟨x₁, by simp, h1u1⟩
          · exact ⟨w₁, by simp, hu3w.symm⟩
          · exact ⟨u₁, by simp, hu1w⟩
        by_cases hyz : y = z
        · subst y
          have hz_sdiff8 : (G.neighborFinset z \ Q₈).card = G.degree z - 2 := by
            have h := card_neighborFinset_sdiff_eq G z Q₈ {a, x₂} (fun u => by
              constructor
              · rintro ⟨hzu, huQ⟩
                rcases Finset.mem_insert.mp huQ with h' | hu7
                · rw [h']; simp
                · rcases Finset.mem_insert.mp hu7 with h' | hu6
                  · rw [h']; simp
                  · rcases hQ6_to_2a z (fun h => hz_neq7 (by simp [Q₇, h])) ⟨u, hu6, hzu⟩ with h' | h'
                    · exact (hz_neq7 (by simp [Q₇, h'])).elim
                    · exact (haz.ne h'.symm).elim
              · intro hu; rcases Finset.mem_insert.mp hu with rfl | hu'
                · exact ⟨haz.symm, by simp [Q₈]⟩
                · rw [Finset.mem_singleton.mp hu']; exact ⟨h2y.symm, by simp [Q₈, Q₇]⟩)
            rw [h, Finset.card_pair hax2]
          exact close_by_induce_attachZ_single ih hLW.1 hind hzQ8 (k := 4) (by omega) (by omega)
            (hc4 _ _ _ _) hD0_dom8 ⟨x₂, by simp, h2y⟩
            (fun t htQ h => by rcases hQ8_to_yz t htQ h with rfl | rfl <;> rfl) (by omega)
        · have hy_sdiff8 : (G.neighborFinset y \ Q₈).card = G.degree y - 1 := by
            have h := card_neighborFinset_sdiff_eq G y Q₈ {x₂} (fun u => by
              constructor
              · rintro ⟨hyu, huQ⟩
                rcases Finset.mem_insert.mp huQ with h' | hu7
                · rw [h'] at hyu; rcases (hNa y).mp hyu.symm with h'' | h''
                  · exact (hyQ6 (by simp [Q₆, h''])).elim
                  · exact (hyz h'').elim
                · rcases Finset.mem_insert.mp hu7 with h' | hu6
                  · rw [h']; simp
                  · rcases hQ6_to_2a y hyQ6 ⟨u, hu6, hyu⟩ with h' | h'
                    · exact (hyQ7 (by simp [Q₇, h'])).elim
                    · exact (hya h').elim
              · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨h2y.symm, by simp [Q₈, Q₇]⟩)
            rw [h, Finset.card_singleton]
          have hz_sdiff8 : (G.neighborFinset z \ Q₈).card = G.degree z - 1 := by
            have h := card_neighborFinset_sdiff_eq G z Q₈ {a} (fun u => by
              constructor
              · rintro ⟨hzu, huQ⟩
                rcases Finset.mem_insert.mp huQ with h' | hu7
                · rw [h']; simp
                · rcases Finset.mem_insert.mp hu7 with h' | hu6
                  · rw [h'] at hzu; rcases (hN2 z).mp hzu.symm with h'' | h'' | h''
                    · exact (hz_neq7 (by simp [Q₇, Q₆, h''])).elim
                    · exact (hz_neq7 (by simp [Q₇, Q₆, h''])).elim
                    · exact (hyz h''.symm).elim
                  · rcases hQ6_to_2a z (fun h => hz_neq7 (by simp [Q₇, h])) ⟨u, hu6, hzu⟩ with h' | h'
                    · exact (hz_neq7 (by simp [Q₇, h'])).elim
                    · exact (haz.ne h'.symm).elim
              · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨haz.symm, by simp [Q₈]⟩)
            rw [h, Finset.card_singleton]
          by_cases hyz_adj : G.Adj y z
          · have hdy2 : G.degree y = 2 := by
              by_contra hdy_ne
              have hdy_ge3 : 3 ≤ G.degree y := by have := hLW.1 y; omega
              rcases claim1_no_common_S2 hLW hmin hind h2y (by omega) hdy_ge3
                  (fun w h2w hyw _ => htri x₂ y w h2y hyw h2w.symm) with ⟨_, hx2_all2⟩ | ⟨_, hy_all2⟩
              · have := hx2_all2 x₁ h12.symm hy_ne1.symm; omega
              · have := hy_all2 z hyz_adj (fun h => hz_neq7 (by simp [Q₇, h])); omega
            have hNy : ∀ u, G.Adj y u ↔ u = x₂ ∨ u = z := by
              obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdy2 h2y.symm
              have : w = z := by rcases (hiff z).mp hyz_adj with rfl | rfl; exact (hz_neq7 (by simp [Q₇])).elim; rfl
              subst this; exact hiff
            let Q₉ : Finset (Fin n) := insert y Q₈
            have hQ9 : Q₉.card = 9 := by rw [Finset.card_insert_of_notMem hyQ8, hQ8]
            have hzQ9 : z ∉ Q₉ := by simp [Q₉, Ne.symm hyz, hzQ8]
            have hQ9_to_z : ∀ t : Fin n, t ∉ Q₉ → (∃ q ∈ Q₉, G.Adj t q) → t = z := by
              intro t htQ ⟨q, hqQ, htq⟩
              rcases Finset.mem_insert.mp hqQ with rfl | hq8
              · rcases (hNy t).mp htq.symm with rfl | rfl; simp [Q₉, Q₈, Q₇] at htQ; rfl
              · have ht8 : t ∉ Q₈ := fun h => htQ (by simp [Q₉, h])
                rcases hQ8_to_yz t ht8 ⟨q, hq8, htq⟩ with rfl | rfl; simp [Q₉] at htQ; rfl
            have hz_sdiff9 : (G.neighborFinset z \ Q₉).card = G.degree z - 2 := by
              have h := card_neighborFinset_sdiff_eq G z Q₉ {a, y} (fun u => by
                constructor
                · rintro ⟨hzu, huQ⟩
                  rcases Finset.mem_insert.mp huQ with h' | hu8
                  · rw [h']; simp
                  · rcases Finset.mem_insert.mp hu8 with h' | hu7
                    · rw [h']; simp
                    · rcases Finset.mem_insert.mp hu7 with h' | hu6
                      · rw [h'] at hzu; rcases (hN2 z).mp hzu.symm with h'' | h'' | h''
                        · exact (hz_neq7 (by simp [Q₇, Q₆, h''])).elim
                        · exact (hz_neq7 (by simp [Q₇, Q₆, h''])).elim
                        · exact (hyz h''.symm).elim
                      · rcases hQ6_to_2a z (fun h => hz_neq7 (by simp [Q₇, h])) ⟨u, hu6, hzu⟩ with h' | h'
                        · exact (hz_neq7 (by simp [Q₇, h'])).elim
                        · exact (haz.ne h'.symm).elim
                · intro hu; rcases Finset.mem_insert.mp hu with rfl | hu'
                  · exact ⟨haz.symm, by simp [Q₉, Q₈]⟩
                  · rw [Finset.mem_singleton.mp hu']; exact ⟨hyz_adj.symm, by simp [Q₉]⟩)
              rw [h, Finset.card_pair (Ne.symm hya)]
            refine close_by_induce_attachX_single ih hLW.1 hind hzQ9 (k := 4) (by omega) (by omega) ?_ hQ9_to_z (by omega)
            refine ⟨{x₀, x₁, w₁, a}, hc4 _ _ _ _, fun q hq => ?_, ⟨a, by simp, haz⟩⟩
            simp only [Q₉, Q₈, Q₇, Q₆, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl hyz_adj.symm
            · exact Or.inr ⟨w₁, by simp, hwa⟩
            · exact Or.inr ⟨x₁, by simp, h12⟩
            · exact Or.inr ⟨x₁, by simp, h01.symm⟩
            · exact Or.inr ⟨x₀, by simp, h01⟩
            · exact Or.inr ⟨x₀, by simp, h30.symm⟩
            · exact Or.inr ⟨x₁, by simp, h1u1⟩
            · exact Or.inr ⟨w₁, by simp, hu3w.symm⟩
            · exact Or.inr ⟨a, by simp, hwa.symm⟩
          · -- ¬G.Adj y z: G' = (G - Q₈) + s(y, z), k = 4!
            have hLW' : IsLamWei (induceAddEdges G Q₈ {s(y, z)}) := by
              refine isLamWei_induceAddEdges_degEq_pair hLW.1 hind Q₈ (fun v => ?_)
              by_cases h1 : v.1 = y
              · have : v = ⟨y, hyQ8⟩ := Subtype.ext h1
                rw [this, induceAddEdges_deg_pair_left G Q₈ hyQ8 hzQ8 hyz hyz_adj, hy_sdiff8]
                dsimp only; have := hLW.1 y; omega
              · by_cases h2 : v.1 = z
                · have : v = ⟨z, hzQ8⟩ := Subtype.ext h2
                  rw [this, induceAddEdges_deg_pair_right G Q₈ hyQ8 hzQ8 hyz hyz_adj, hz_sdiff8]
                  dsimp only; have := hLW.1 z; omega
                · exact induceAddEdges_degree_eq G Q₈ {s(y, z)} v
                    (fun q hq hadj => by rcases hQ8_to_yz v.1 v.2 ⟨q, hq, hadj⟩ with h | h; exact h1 h; exact h2 h)
                    (fun e he hv => by rw [Finset.mem_singleton.mp he] at hv; rcases Sym2.mem_iff.mp hv with h | h; exact h1 h; exact h2 h)
            exact close_by_block_pair ih hyQ8 hzQ8 ⟨x₀, by simp [Q₈, Q₇, Q₆]⟩ (k := 4) (by omega) hLW'
              (Dab := {x₁, x₃, x₂, a}) (Da := {x₀, x₁, w₁, a})
              (Db := {x₁, x₃, u₁, x₂}) (D0 := {x₁, u₁, w₁, x₂})
              (hc4 _ _ _ _) (hc4 _ _ _ _) (hc4 _ _ _ _) (hc4 _ _ _ _)
              (fun q hq => by
                simp only [Q₈, Q₇, Q₆, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact Or.inr (Or.inl haz.symm)
                · exact Or.inr (Or.inr ⟨x₁, by simp, h12⟩)
                · exact Or.inr (Or.inr ⟨x₁, by simp, h01.symm⟩)
                · exact Or.inr (Or.inr ⟨x₂, by simp, h12.symm⟩)
                · exact Or.inr (Or.inr ⟨x₂, by simp, h23⟩)
                · exact Or.inr (Or.inr ⟨x₁, by simp, h1u1⟩)
                · exact Or.inr (Or.inr ⟨x₃, by simp, h3u3⟩)
                · exact Or.inr (Or.inr ⟨a, by simp, hwa.symm⟩))
              ⟨⟨x₂, by simp, h2y⟩, ⟨a, by simp, haz⟩⟩
              (fun q hq => by
                simp only [Q₈, Q₇, Q₆, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact Or.inr ⟨w₁, by simp, hwa⟩
                · exact Or.inl h2y.symm
                · exact Or.inr ⟨x₁, by simp, h01.symm⟩
                · exact Or.inr ⟨x₀, by simp, h01⟩
                · exact Or.inr ⟨x₀, by simp, h30.symm⟩
                · exact Or.inr ⟨x₁, by simp, h1u1⟩
                · exact Or.inr ⟨w₁, by simp, hu3w.symm⟩
                · exact Or.inr ⟨a, by simp, hwa.symm⟩)
              ⟨a, by simp, haz⟩
              (fun q hq => by
                simp only [Q₈, Q₇, Q₆, Finset.mem_insert, Finset.mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact Or.inl haz.symm
                · exact Or.inr ⟨x₁, by simp, h12⟩
                · exact Or.inr ⟨x₁, by simp, h01.symm⟩
                · exact Or.inr ⟨x₂, by simp, h12.symm⟩
                · exact Or.inr ⟨x₂, by simp, h23⟩
                · exact Or.inr ⟨x₁, by simp, h1u1⟩
                · exact Or.inr ⟨x₃, by simp, h3u3⟩
                · exact Or.inr ⟨u₁, by simp, hu1w⟩)
              ⟨x₂, by simp, h2y⟩
              hD0_dom8
      · -- 3 ≤ G.degree a
        have hda_ge3 : 3 ≤ G.degree a := by have := hLW.1 a; omega
        by_cases hdy2 : G.degree y = 2
        · obtain ⟨y', hy'_ne2, hyy', hNy⟩ := exists_other_neighbor_of_deg2 hdy2 h2y.symm
          have hdy'_ge3 : 3 ≤ G.degree y' := by have := hLW.1 y'; have := hind y y' hyy' hdy2; omega
          have hy'Q7 : y' ∉ Q₇ := by
            intro hy'7
            rcases Finset.mem_insert.mp hy'7 with h | hy'6
            · exact hy'_ne2 h
            · rcases hQ6_to_2a y hyQ6 ⟨y', hy'6, hyy'⟩ with h | h
              · exact hyQ7 (by simp [Q₇, h])
              · exact hya h
          let Q₈ : Finset (Fin n) := insert y Q₇
          have hQ8 : Q₈.card = 8 := by rw [Finset.card_insert_of_notMem hyQ7, hQ7]
          have haQ8 : a ∉ Q₈ := by simp [Q₈, Ne.symm hya, haQ7]
          have hy'Q8 : y' ∉ Q₈ := by simp [Q₈, hyy'.ne.symm, hy'Q7]
          have hQ8_to_ay' : ∀ t : Fin n, t ∉ Q₈ → (∃ q ∈ Q₈, G.Adj t q) → t = a ∨ t = y' := by
            intro t htQ ⟨q, hqQ, htq⟩
            rcases Finset.mem_insert.mp hqQ with rfl | hq7
            · rcases (hNy t).mp htq.symm with rfl | rfl; simp [Q₈, Q₇] at htQ; exact Or.inr rfl
            · have ht7 : t ∉ Q₇ := fun h => htQ (by simp [Q₈, h])
              rcases hQ7_to_ay t ht7 ⟨q, hq7, htq⟩ with rfl | rfl; exact Or.inl rfl; simp [Q₈] at htQ
          have hD0_dom8 : ∀ q ∈ Q₈, ∃ d ∈ ({x₁, u₁, w₁, x₂} : Finset (Fin n)), G.Adj d q := by
            intro q hq
            simp only [Q₈, Q₇, Q₆, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨x₂, by simp, h2y⟩
            · exact ⟨x₁, by simp, h12⟩
            · exact ⟨x₁, by simp, h01.symm⟩
            · exact ⟨u₁, by simp, h1u1.symm⟩
            · exact ⟨x₂, by simp, h23⟩
            · exact ⟨x₁, by simp, h1u1⟩
            · exact ⟨w₁, by simp, hu3w.symm⟩
            · exact ⟨u₁, by simp, hu1w⟩
          by_cases hy'a : y' = a
          · subst y'
            have ha_sdiff8 : (G.neighborFinset a \ Q₈).card = G.degree a - 2 := by
              have h := card_neighborFinset_sdiff_eq G a Q₈ {w₁, y} (fun u => by
                constructor
                · rintro ⟨hau, huQ⟩
                  rcases Finset.mem_insert.mp huQ with h' | hu7
                  · rw [h']; simp
                  · rcases Finset.mem_insert.mp hu7 with h' | hu6
                    · rw [h'] at hau; rcases (hN2 a).mp hau.symm with h'' | h'' | h''
                      · exact (haQ6 (by simp [Q₆, h''])).elim
                      · exact (haQ6 (by simp [Q₆, h''])).elim
                      · exact (hya h''.symm).elim
                    · simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hu6
                      rcases hu6 with h' | h' | h' | h' | h' | h'
                      · rw [h'] at hau; rcases (hN0 a).mp hau.symm with h'' | h'' <;> exact (haQ6 (by simp [Q₆, h''])).elim
                      · rw [h'] at hau; rcases (hN1 a).mp hau.symm with h'' | h'' | h''
                        · exact (haQ6 (by simp [Q₆, h''])).elim
                        · exact (hax2 h'').elim
                        · exact (haQ6 (by simp [Q₆, h''])).elim
                      · rw [h'] at hau; rcases (hN3 a).mp hau.symm with h'' | h'' | h''
                        · exact (haQ6 (by simp [Q₆, h''])).elim
                        · exact (hax2 h'').elim
                        · exact (haQ6 (by simp [Q₆, h''])).elim
                      · rw [h'] at hau; rcases (hNu1 a).mp hau.symm with h'' | h'' <;> exact (haQ6 (by simp [Q₆, h''])).elim
                      · rw [h'] at hau; rcases (hNu3 a).mp hau.symm with h'' | h'' <;> exact (haQ6 (by simp [Q₆, h''])).elim
                      · rw [h']; simp
                · intro hu; rcases Finset.mem_insert.mp hu with rfl | hu'
                  · exact ⟨hwa.symm, by simp [Q₈, Q₇, Q₆]⟩
                  · rw [Finset.mem_singleton.mp hu']; exact ⟨hyy'.symm, by simp [Q₈]⟩)
              rw [h, Finset.card_pair (fun h => hyQ6 (by simp [Q₆, h]))]
            exact close_by_induce_attachZ_single ih hLW.1 hind haQ8 (k := 4) (by omega) (by omega)
              (hc4 _ _ _ _) hD0_dom8 ⟨w₁, by simp, hwa⟩
              (fun t htQ h => by rcases hQ8_to_ay' t htQ h with rfl | rfl <;> rfl) (by omega)
          · have ha_sdiff8 : (G.neighborFinset a \ Q₈).card = G.degree a - 1 := by
              have h := card_neighborFinset_sdiff_eq G a Q₈ {w₁} (fun u => by
                constructor
                · rintro ⟨hau, huQ⟩
                  rcases Finset.mem_insert.mp huQ with h' | hu7
                  · rw [h'] at hau; rcases (hNy a).mp hau.symm with h'' | h''
                    · exact (hax2 h'').elim
                    · exact (hy'a h''.symm).elim
                  · rcases Finset.mem_insert.mp hu7 with h' | hu6
                    · rw [h'] at hau; rcases (hN2 a).mp hau.symm with h'' | h'' | h''
                      · exact (haQ6 (by simp [Q₆, h''])).elim
                      · exact (haQ6 (by simp [Q₆, h''])).elim
                      · exact (hya h''.symm).elim
                    · simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hu6
                      rcases hu6 with h' | h' | h' | h' | h' | h'
                      · rw [h'] at hau; rcases (hN0 a).mp hau.symm with h'' | h'' <;> exact (haQ6 (by simp [Q₆, h''])).elim
                      · rw [h'] at hau; rcases (hN1 a).mp hau.symm with h'' | h'' | h''
                        · exact (haQ6 (by simp [Q₆, h''])).elim
                        · exact (hax2 h'').elim
                        · exact (haQ6 (by simp [Q₆, h''])).elim
                      · rw [h'] at hau; rcases (hN3 a).mp hau.symm with h'' | h'' | h''
                        · exact (haQ6 (by simp [Q₆, h''])).elim
                        · exact (hax2 h'').elim
                        · exact (haQ6 (by simp [Q₆, h''])).elim
                      · rw [h'] at hau; rcases (hNu1 a).mp hau.symm with h'' | h'' <;> exact (haQ6 (by simp [Q₆, h''])).elim
                      · rw [h'] at hau; rcases (hNu3 a).mp hau.symm with h'' | h'' <;> exact (haQ6 (by simp [Q₆, h''])).elim
                      · rw [h']; simp
                · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hwa.symm, by simp [Q₈, Q₇, Q₆]⟩)
              rw [h, Finset.card_singleton]
            have hy'_sdiff8 : (G.neighborFinset y' \ Q₈).card = G.degree y' - 1 := by
              have h := card_neighborFinset_sdiff_eq G y' Q₈ {y} (fun u => by
                constructor
                · rintro ⟨hy'u, huQ⟩
                  rcases Finset.mem_insert.mp huQ with h' | hu7
                  · rw [h']; simp
                  · rcases hQ7_to_ay y' hy'Q7 ⟨u, hu7, hy'u⟩ with h' | h'
                    · exact (hy'a h').elim
                    · exact (hyy'.ne.symm h').elim
                · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hyy'.symm, by simp [Q₈]⟩)
              rw [h, Finset.card_singleton]
            by_cases hay'_adj : G.Adj a y'
            · have hdy'_3 : G.degree y' = 3 ∧ ∀ t, G.Adj y' t → t ≠ a → G.degree t = 2 := by
                rcases claim1_no_common_S2 hLW hmin hind hay'_adj hda_ge3 hdy'_ge3
                    (fun w haw hy'w _ => htri a y' w hay'_adj hy'w haw.symm) with ⟨_, ha_all2⟩ | h
                · have := ha_all2 w₁ hwa.symm (fun h => hy'Q7 (by simp [Q₇, Q₆, h])); omega
                · exact h
              obtain ⟨c, hc_nea, hc_ney, hy'c, hNy'⟩ :=
                exists_third_neighbor_of_deg3 hdy'_3.1 hay'_adj.symm hyy'.symm (Ne.symm hya)
              have hdc : G.degree c = 2 := hdy'_3.2 c hy'c hc_nea
              by_cases hda_4 : 4 ≤ G.degree a
              · have hLW' : IsLamWei (induceAddEdges G Q₈ ∅) := by
                  refine isLamWei_induceAddEdges hLW.1 hind Q₈ ∅ {a, y'}
                    (fun t htQ h => by rcases hQ8_to_ay' t htQ h with rfl | rfl <;> simp)
                    (fun _ he => by simp at he) ?_ ?_ ?_
                  · intro v hvS
                    rw [induceAddEdges_empty_degree]
                    rcases Finset.mem_insert.mp hvS with h | h
                    · rw [h, ha_sdiff8]; omega
                    · rw [Finset.mem_singleton.mp h, hy'_sdiff8]; omega
                  · intro v hvS hv2 u w hvu hvw hu2 hw2
                    rw [induceAddEdges_empty_degree] at hv2 hu2 hw2
                    rcases Finset.mem_insert.mp hvS with h | h
                    · rw [h, ha_sdiff8] at hv2; omega
                    · have hv_y' := Finset.mem_singleton.mp h
                      have hvuG : G.Adj y' u.1 := hv_y' ▸ (induceAddEdges_empty_adj G Q₈ v u).mp hvu
                      have hvwG : G.Adj y' w.1 := hv_y' ▸ (induceAddEdges_empty_adj G Q₈ v w).mp hvw
                      have hu_c : u.1 = c := by
                        rcases (hNy' u.1).mp hvuG with h' | h' | h'
                        · rw [h', ha_sdiff8] at hu2; omega
                        · exact (u.2 (by simp [Q₈, h'])).elim
                        · exact h'
                      have hw_c : w.1 = c := by
                        rcases (hNy' w.1).mp hvwG with h' | h' | h'
                        · rw [h', ha_sdiff8] at hw2; omega
                        · exact (w.2 (by simp [Q₈, h'])).elim
                        · exact h'
                      exact Subtype.ext (hu_c.trans hw_c.symm)
                  · intro _ _ _ u huS w hwS _ _ hu2 hw2
                    rw [induceAddEdges_empty_degree] at hu2 hw2
                    have hu_y' : u.1 = y' := by
                      rcases Finset.mem_insert.mp huS with h | h
                      · rw [h, ha_sdiff8] at hu2; omega
                      · exact Finset.mem_singleton.mp h
                    have hw_y' : w.1 = y' := by
                      rcases Finset.mem_insert.mp hwS with h | h
                      · rw [h, ha_sdiff8] at hw2; omega
                      · exact Finset.mem_singleton.mp h
                    exact Subtype.ext (hu_y'.trans hw_y'.symm)
                exact close_by_domBlock ih (Q := Q₈) (D₀ := {x₁, u₁, w₁, x₂}) (k := 4) ∅
                  ⟨x₀, by simp [Q₈, Q₇, Q₆]⟩ (by omega) (hc4 _ _ _ _) hD0_dom8
                  (fun _ _ _ h => by simp at h) hLW'
              · have hda_3 : G.degree a = 3 := by omega
                obtain ⟨b, hb_new, hb_ney', hab, hNa⟩ :=
                  exists_third_neighbor_of_deg3 hda_3 hwa.symm hay'_adj (fun h => hy'Q7 (by simp [Q₇, Q₆, h]))
                let Q₁₀ : Finset (Fin n) := insert a (insert y' Q₈)
                have hQ10 : Q₁₀.card = 10 := by
                  rw [Finset.card_insert_of_notMem (by simp [Ne.symm hy'a, haQ8]),
                      Finset.card_insert_of_notMem hy'Q8, hQ8]
                have hbQ8 : b ∉ Q₈ := by
                  intro hb8
                  rcases Finset.mem_insert.mp hb8 with h | hb7
                  · rcases (hNy a).mp (h ▸ hab.symm) with h' | h'; exact hax2 h'; exact hy'a h'.symm
                  · rcases Finset.mem_insert.mp hb7 with h | hb6
                    · rcases (hN2 a).mp (h ▸ hab.symm) with h' | h' | h'
                      · exact haQ6 (by simp [Q₆, h'])
                      · exact haQ6 (by simp [Q₆, h'])
                      · exact hya h'.symm
                    · simp only [Q₆, Finset.mem_insert, Finset.mem_singleton] at hb6
                      rcases hb6 with rfl | rfl | rfl | rfl | rfl | rfl
                      · rcases (hN0 a).mp hab.symm with h' | h' <;> exact haQ6 (by simp [Q₆, h'])
                      · rcases (hN1 a).mp hab.symm with h' | h' | h'
                        · exact haQ6 (by simp [Q₆, h'])
                        · exact hax2 h'
                        · exact haQ6 (by simp [Q₆, h'])
                      · rcases (hN3 a).mp hab.symm with h' | h' | h'
                        · exact haQ6 (by simp [Q₆, h'])
                        · exact hax2 h'
                        · exact haQ6 (by simp [Q₆, h'])
                      · rcases (hNu1 a).mp hab.symm with h' | h' <;> exact haQ6 (by simp [Q₆, h'])
                      · rcases (hNu3 a).mp hab.symm with h' | h' <;> exact haQ6 (by simp [Q₆, h'])
                      · exact hb_new rfl
                have hbQ10 : b ∉ Q₁₀ := by simp [Q₁₀, hab.ne.symm, hb_ney', hbQ8]
                have hcQ8 : c ∉ Q₈ := by
                  intro hc8
                  rcases Finset.mem_insert.mp hc8 with h | hc7
                  · exact hc_ney h
                  · rcases hQ7_to_ay y' hy'Q7 ⟨c, hc7, hy'c⟩ with h | h
                    · exact hy'a h
                    · exact hyy'.ne.symm h
                have hcQ10 : c ∉ Q₁₀ := by simp [Q₁₀, hc_nea, hy'c.ne.symm, hcQ8]
                have hQ10_to_bc : ∀ t : Fin n, t ∉ Q₁₀ → (∃ q ∈ Q₁₀, G.Adj t q) → t = b ∨ t = c := by
                  intro t htQ ⟨q, hqQ, htq⟩
                  rcases Finset.mem_insert.mp hqQ with rfl | hq9
                  · rcases (hNa t).mp htq.symm with rfl | rfl | rfl
                    · simp [Q₁₀, Q₈, Q₇, Q₆] at htQ
                    · simp [Q₁₀] at htQ
                    · exact Or.inl rfl
                  · rcases Finset.mem_insert.mp hq9 with rfl | hq8
                    · rcases (hNy' t).mp htq.symm with rfl | rfl | rfl
                      · simp [Q₁₀] at htQ
                      · simp [Q₁₀, Q₈] at htQ
                      · exact Or.inr rfl
                    · have ht8 : t ∉ Q₈ := fun h => htQ (by simp [Q₁₀, h])
                      rcases hQ8_to_ay' t ht8 ⟨q, hq8, htq⟩ with rfl | rfl <;> simp [Q₁₀] at htQ
                have hD5_dom10 : ∀ q ∈ Q₁₀, ∃ d ∈ ({x₀, x₁, w₁, a, y'} : Finset (Fin n)), G.Adj d q := by
                  intro q hq
                  simp only [Q₁₀, Q₈, Q₇, Q₆, Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact ⟨w₁, by simp, hwa⟩
                  · exact ⟨a, by simp, hay'_adj⟩
                  · exact ⟨y', by simp, hyy'.symm⟩
                  · exact ⟨x₁, by simp, h12⟩
                  · exact ⟨x₁, by simp, h01.symm⟩
                  · exact ⟨x₀, by simp, h01⟩
                  · exact ⟨x₀, by simp, h30.symm⟩
                  · exact ⟨x₁, by simp, h1u1⟩
                  · exact ⟨w₁, by simp, hu3w.symm⟩
                  · exact ⟨a, by simp, hwa.symm⟩
                by_cases hbc : b = c
                · subst b
                  have hNc : ∀ t, G.Adj c t ↔ t = y' ∨ t = a := by
                    obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hdc hy'c.symm
                    have : w = a := by rcases (hiff a).mp hab.symm with rfl | rfl; exact (hy'a rfl).elim; rfl
                    subst this; exact hiff
                  refine close_of_closed_tds hconn (S := insert c Q₁₀) (D := {x₀, x₁, w₁, a, y'})
                    ⟨c, by simp⟩ ?_ ?_ (by rw [Finset.card_insert_of_notMem hcQ10, hQ10]; have := hc5 x₀ x₁ w₁ a y'; omega)
                  · intro p hp q hpq
                    rcases Finset.mem_insert.mp hp with rfl | hp10
                    · rcases (hNc q).mp hpq with rfl | rfl <;> simp [Q₁₀]
                    · by_cases hq10 : q ∈ Q₁₀
                      · exact Finset.mem_insert_of_mem hq10
                      · rcases hQ10_to_bc q hq10 ⟨p, hp10, hpq.symm⟩ with h | h <;> (rw [h]; exact Finset.mem_insert_self c Q₁₀)
                  · intro v hv
                    rcases Finset.mem_insert.mp hv with rfl | hv10
                    · exact ⟨a, by simp, hab⟩
                    · exact hD5_dom10 v hv10
                · refine close_by_induce_attachZ_degEq ih hLW.1 hind (Q := Q₁₀) (A_raw := {b, c})
                    (D₀ := {x₀, x₁, w₁, a, y'}) (k := 5)
                    ⟨b, by simp⟩
                    (by rw [Finset.disjoint_left]; intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'; exact hbQ10; rw [Finset.mem_singleton.mp ht']; exact hcQ10)
                    (by omega) (by omega) (hc5 _ _ _ _ _) hD5_dom10
                    (fun t ht => by
                      rcases Finset.mem_insert.mp ht with rfl | ht'
                      · exact ⟨a, by simp, hab⟩
                      · rw [Finset.mem_singleton.mp ht']; exact ⟨y', by simp, hy'c⟩)
                    (fun t htQ h => by rcases hQ10_to_bc t htQ h with rfl | rfl <;> simp) ?_
                  intro t ht
                  rcases Finset.mem_insert.mp ht with htb | ht'
                  · rw [htb]
                    have h := card_neighborFinset_sdiff_eq G b Q₁₀ {a} (fun u => by
                      constructor
                      · rintro ⟨hbu, huQ⟩
                        rcases Finset.mem_insert.mp huQ with h' | hu9
                        · rw [h']; simp
                        · rcases Finset.mem_insert.mp hu9 with h' | hu8
                          · rw [h'] at hbu; rcases (hNy' b).mp hbu.symm with h'' | h'' | h''
                            · exact (hab.ne h''.symm).elim
                            · exact (hbQ8 (by simp [Q₈, h''])).elim
                            · exact (hbc h'').elim
                          · rcases hQ8_to_ay' b hbQ8 ⟨u, hu8, hbu⟩ with h' | h'
                            · exact (hab.ne h'.symm).elim
                            · exact (hb_ney' h').elim
                      · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hab.symm, by simp [Q₁₀]⟩)
                    rw [h, Finset.card_singleton]; have := hLW.1 b; omega
                  · rw [Finset.mem_singleton.mp ht']
                    have h := card_neighborFinset_sdiff_eq G c Q₁₀ {y'} (fun u => by
                      constructor
                      · rintro ⟨hcu, huQ⟩
                        rcases Finset.mem_insert.mp huQ with h' | hu9
                        · rw [h'] at hcu; rcases (hNa c).mp hcu.symm with h'' | h'' | h''
                          · exact (hcQ8 (by simp [Q₈, Q₇, Q₆, h''])).elim
                          · exact (hy'c.ne h''.symm).elim
                          · exact (hbc h''.symm).elim
                        · rcases Finset.mem_insert.mp hu9 with h' | hu8
                          · rw [h']; simp
                          · rcases hQ8_to_ay' c hcQ8 ⟨u, hu8, hcu⟩ with h' | h'
                            · exact (hc_nea h').elim
                            · exact (hy'c.ne h'.symm).elim
                      · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hy'c.symm, by simp [Q₁₀]⟩)
                    rw [h, Finset.card_singleton, hdc]
            · -- ¬G.Adj a y': G' = (G - Q₈) + s(a, y'), k = 4!
              have hLW' : IsLamWei (induceAddEdges G Q₈ {s(a, y')}) := by
                refine isLamWei_induceAddEdges_degEq_pair hLW.1 hind Q₈ (fun v => ?_)
                by_cases h1 : v.1 = a
                · have : v = ⟨a, haQ8⟩ := Subtype.ext h1
                  rw [this, induceAddEdges_deg_pair_left G Q₈ haQ8 hy'Q8 (Ne.symm hy'a) hay'_adj, ha_sdiff8]
                  dsimp only; omega
                · by_cases h2 : v.1 = y'
                  · have : v = ⟨y', hy'Q8⟩ := Subtype.ext h2
                    rw [this, induceAddEdges_deg_pair_right G Q₈ haQ8 hy'Q8 (Ne.symm hy'a) hay'_adj, hy'_sdiff8]
                    dsimp only; omega
                  · exact induceAddEdges_degree_eq G Q₈ {s(a, y')} v
                      (fun q hq hadj => by rcases hQ8_to_ay' v.1 v.2 ⟨q, hq, hadj⟩ with h | h; exact h1 h; exact h2 h)
                      (fun e he hv => by rw [Finset.mem_singleton.mp he] at hv; rcases Sym2.mem_iff.mp hv with h | h; exact h1 h; exact h2 h)
              exact close_by_block_pair ih haQ8 hy'Q8 ⟨x₀, by simp [Q₈, Q₇, Q₆]⟩ (k := 4) (by omega) hLW'
                (Dab := {x₀, x₁, w₁, y}) (Da := {x₁, x₃, x₂, y})
                (Db := {x₀, x₁, u₁, w₁}) (D0 := {x₁, u₁, w₁, x₂})
                (hc4 _ _ _ _) (hc4 _ _ _ _) (hc4 _ _ _ _) (hc4 _ _ _ _)
                (fun q hq => by
                  simp only [Q₈, Q₇, Q₆, Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact Or.inr (Or.inl hyy'.symm)
                  · exact Or.inr (Or.inr ⟨x₁, by simp, h12⟩)
                  · exact Or.inr (Or.inr ⟨x₁, by simp, h01.symm⟩)
                  · exact Or.inr (Or.inr ⟨x₀, by simp, h01⟩)
                  · exact Or.inr (Or.inr ⟨x₀, by simp, h30.symm⟩)
                  · exact Or.inr (Or.inr ⟨x₁, by simp, h1u1⟩)
                  · exact Or.inr (Or.inr ⟨w₁, by simp, hu3w.symm⟩)
                  · exact Or.inl hwa.symm)
                ⟨⟨w₁, by simp, hwa⟩, ⟨y, by simp, hyy'⟩⟩
                (fun q hq => by
                  simp only [Q₈, Q₇, Q₆, Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact Or.inr ⟨x₂, by simp, h2y⟩
                  · exact Or.inr ⟨x₁, by simp, h12⟩
                  · exact Or.inr ⟨x₁, by simp, h01.symm⟩
                  · exact Or.inr ⟨x₂, by simp, h12.symm⟩
                  · exact Or.inr ⟨x₂, by simp, h23⟩
                  · exact Or.inr ⟨x₁, by simp, h1u1⟩
                  · exact Or.inr ⟨x₃, by simp, h3u3⟩
                  · exact Or.inl hwa.symm)
                ⟨y, by simp, hyy'⟩
                (fun q hq => by
                  simp only [Q₈, Q₇, Q₆, Finset.mem_insert, Finset.mem_singleton] at hq
                  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact Or.inl hyy'.symm
                  · exact Or.inr ⟨x₁, by simp, h12⟩
                  · exact Or.inr ⟨x₁, by simp, h01.symm⟩
                  · exact Or.inr ⟨x₀, by simp, h01⟩
                  · exact Or.inr ⟨x₀, by simp, h30.symm⟩
                  · exact Or.inr ⟨x₁, by simp, h1u1⟩
                  · exact Or.inr ⟨w₁, by simp, hu3w.symm⟩
                  · exact Or.inr ⟨u₁, by simp, hu1w⟩)
                ⟨w₁, by simp, hwa⟩
                hD0_dom8
        · -- 3 ≤ G.degree a and 3 ≤ G.degree y: call claim5B_sameW_d2eq3_star!
          have hdy_ge3 : 3 ≤ G.degree y := by have := hLW.1 y; omega
          have hdy_3 : G.degree y = 3 ∧ ∀ t, G.Adj y t → t ≠ x₂ → G.degree t = 2 := by
            rcases claim1_no_common_S2 hLW hmin hind h2y (by omega) hdy_ge3
                (fun w h2w hyw _ => htri x₂ y w h2y hyw h2w.symm) with ⟨_, hx2_all2⟩ | h
            · have := hx2_all2 x₁ h12.symm hy_ne1.symm; omega
            · exact h
          obtain ⟨b, c, hbc, hb_ne2, hc_ne2, hyb, hyc, hNy⟩ := exists_two_other_of_deg3 hdy_3.1 h2y.symm
          have hdb : G.degree b = 2 := hdy_3.2 b hyb hb_ne2
          have hdc : G.degree c = 2 := hdy_3.2 c hyc hc_ne2
          have hba : b ≠ a := fun h => by subst h; omega
          have hca : c ≠ a := fun h => by subst h; omega
          have hQ8_card : ({x₀, x₁, x₃, u₁, u₃, w₁, x₂, y} : Finset (Fin n)).card = 8 := by
            have : ({x₀, x₁, x₃, u₁, u₃, w₁, x₂, y} : Finset (Fin n)) = insert y Q₇ := by
              ext t; simp only [Q₇, Q₆, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
              · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            rw [this, Finset.card_insert_of_notMem hyQ7, hQ7]
          have haQ8 : a ∉ ({x₀, x₁, x₃, u₁, u₃, w₁, x₂, y} : Finset (Fin n)) := by
            intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact haQ6 (by simp [Q₆])
            · exact haQ6 (by simp [Q₆])
            · exact haQ6 (by simp [Q₆])
            · exact haQ6 (by simp [Q₆])
            · exact haQ6 (by simp [Q₆])
            · exact haQ6 (by simp [Q₆])
            · exact hax2 rfl
            · exact hya rfl
          have hbQ8 : b ∉ ({x₀, x₁, x₃, u₁, u₃, w₁, x₂, y} : Finset (Fin n)) := by
            intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rcases (hN0 y).mp hyb.symm with h' | h' <;> exact hyQ6 (by simp [Q₆, h'])
            · omega
            · omega
            · rcases (hNu1 y).mp hyb.symm with h' | h' <;> exact hyQ6 (by simp [Q₆, h'])
            · rcases (hNu3 y).mp hyb.symm with h' | h' <;> exact hyQ6 (by simp [Q₆, h'])
            · omega
            · omega
            · exact hyb.ne rfl
          have hcQ8 : c ∉ ({x₀, x₁, x₃, u₁, u₃, w₁, x₂, y} : Finset (Fin n)) := by
            intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rcases (hN0 y).mp hyc.symm with h' | h' <;> exact hyQ6 (by simp [Q₆, h'])
            · omega
            · omega
            · rcases (hNu1 y).mp hyc.symm with h' | h' <;> exact hyQ6 (by simp [Q₆, h'])
            · rcases (hNu3 y).mp hyc.symm with h' | h' <;> exact hyQ6 (by simp [Q₆, h'])
            · omega
            · omega
            · exact hyc.ne rfl
          exact claim5B_sameW_d2eq3_star ih hLW hmin hind hconn h01 h12 h23 h30 h1u1 h3u3 hu1w hu3w
            hwa h2y hyb hyc hd0 hdu1 hdu3 hda_ge3 hdb hdc hN0 hN1 hN2 hN3 hNu1 hNu3 hNw1 hNy
            hQ8_card haQ8 hbQ8 hcQ8 hbc hba hca

/-- Claim 5: Shortest cycle of length `t = 4` (triangle-free). -/
lemma claim5 (hL6 : LWLemma6) {n : ℕ} (ih : LWIndHyp n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hLW : IsLamWei G) (hmin : IsEdgeMinimal G) (hind : IsIndepS2 G) (hconn : G.Connected)
    {c : Fin 4 → Fin n} (hc : IsSimpleCycle G 4 c)
    (hshort : ∀ t' (c' : Fin t' → Fin n), IsSimpleCycle G t' c' → 4 ≤ t') :
    2 * totalDominationNumber G ≤ n := by
  have htri : ∀ a b d : Fin n, G.Adj a b → G.Adj b d → ¬G.Adj d a := by
    intro a b d hab hbd hda
    let f : Fin 3 → Fin n := fun i => match i with | 0 => a | 1 => b | 2 => d
    have hcyc : IsSimpleCycle G 3 f := by
      refine ⟨by omega, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;>
          first | rfl | exact (hab.ne hij).elim | exact (hab.ne.symm hij).elim |
            exact (hbd.ne hij).elim | exact (hbd.ne.symm hij).elim |
            exact (hda.ne hij).elim | exact (hda.ne.symm hij).elim
      · intro i; fin_cases i
        · exact hab
        · exact hbd
        · exact hda
    have := hshort 3 f hcyc; omega
  obtain ⟨i₀, hi₀⟩ := claim2_meets_S2 hLW hmin hind hc hshort
  have h4pos : 0 < 4 := by omega
  let x₀ := c i₀
  let x₁ := c (cycShift h4pos i₀ 1)
  let x₂ := c (cycShift h4pos i₀ 2)
  let x₃ := c (cycShift h4pos i₀ 3)
  have hd0 : G.degree x₀ = 2 := hi₀
  have h01 : G.Adj x₀ x₁ := hc.2.2 i₀
  have h12 : G.Adj x₁ x₂ := by
    have h := hc.2.2 (cycShift h4pos i₀ 1)
    have heq : (⟨((cycShift h4pos i₀ 1).val + 1) % 4, Nat.mod_lt _ h4pos⟩ : Fin 4) = cycShift h4pos i₀ 2 := by
      ext; simp [cycShift]
    rwa [heq] at h
  have h23 : G.Adj x₂ x₃ := by
    have h := hc.2.2 (cycShift h4pos i₀ 2)
    have heq : (⟨((cycShift h4pos i₀ 2).val + 1) % 4, Nat.mod_lt _ h4pos⟩ : Fin 4) = cycShift h4pos i₀ 3 := by
      ext; simp [cycShift]
    rwa [heq] at h
  have h30 : G.Adj x₃ x₀ := by
    have h := hc.2.2 (cycShift h4pos i₀ 3)
    have heq : (⟨((cycShift h4pos i₀ 3).val + 1) % 4, Nat.mod_lt _ h4pos⟩ : Fin 4) = i₀ := by
      ext; simp [cycShift]; omega
    rwa [heq] at h
  have h02 : x₀ ≠ x₂ := fun h => by
    have := hc.2.1 h
    have hval := congrArg Fin.val this
    simp [cycShift] at hval; omega
  have h13 : x₁ ≠ x₃ := fun h => by
    have := hc.2.1 h
    have hval := congrArg Fin.val this
    simp [cycShift] at hval; omega
  by_cases hd2 : G.degree x₂ = 2
  · exact claim5A ih hLW hind hconn htri h01 h12 h23 h30 h02 h13 hd0 hd2
  · have hd2_ge3 : 3 ≤ G.degree x₂ := by have := hLW.1 x₂; omega
    have hd1_ge3 : 3 ≤ G.degree x₁ := by have := hLW.1 x₁; have := hind x₀ x₁ h01 hd0; omega
    have hd3_ge3 : 3 ≤ G.degree x₃ := by have := hLW.1 x₃; have := hind x₀ x₃ h30.symm hd0; omega
    have hN0 : ∀ u, G.Adj x₀ u ↔ u = x₁ ∨ u = x₃ := by
      obtain ⟨w, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hd0 h01
      have : w = x₃ := by rcases (hiff x₃).mp h30.symm with h | h; exact (h13 h.symm).elim; exact h.symm
      subst this; exact hiff
    have hx1_info : G.degree x₁ = 3 ∧ ∀ w, G.Adj x₁ w → w ≠ x₂ → G.degree w = 2 := by
      rcases claim1_no_common_S2 hLW hmin hind h12 hd1_ge3 hd2_ge3
          (fun w h1w h2w _ => htri x₁ x₂ w h12 h2w h1w.symm) with h | ⟨_, hx2_all2⟩
      · exact h
      · have := hx2_all2 x₃ h23 h13.symm; omega
    have hx3_info : G.degree x₃ = 3 ∧ ∀ w, G.Adj x₃ w → w ≠ x₂ → G.degree w = 2 := by
      rcases claim1_no_common_S2 hLW hmin hind h23.symm hd3_ge3 hd2_ge3
          (fun w h3w h2w _ => htri x₃ x₂ w h23.symm h2w h3w.symm) with h | ⟨_, hx2_all2⟩
      · exact h
      · have := hx2_all2 x₁ h12.symm h13; omega
    obtain ⟨u₁, hu1_ne0, hu1_ne2, h1u1, hN1⟩ := exists_third_neighbor_of_deg3 hx1_info.1 h01.symm h12 h02
    obtain ⟨u₃, hu3_ne0, hu3_ne2, h3u3, hN3⟩ := exists_third_neighbor_of_deg3 hx3_info.1 h30 h23.symm h02
    have hdu1 : G.degree u₁ = 2 := hx1_info.2 u₁ h1u1 hu1_ne2
    have hdu3 : G.degree u₃ = 2 := hx3_info.2 u₃ h3u3 hu3_ne2
    by_cases hu13 : u₁ = u₃
    · subst u₃
      exact claim5A ih hLW hind hconn htri h01 h1u1 h3u3.symm h30 hu1_ne0.symm h13 hd0 hdu1
    · obtain ⟨w₁, hw1_ne1, hu1w, hNu1⟩ := exists_other_neighbor_of_deg2 hdu1 h1u1.symm
      obtain ⟨w₃, hw3_ne3, hu3w, hNu3⟩ := exists_other_neighbor_of_deg2 hdu3 h3u3.symm
      have hdw1_ge3 : 3 ≤ G.degree w₁ := by have := hLW.1 w₁; have := hind u₁ w₁ hu1w hdu1; omega
      have hw1_ne3 : w₁ ≠ x₃ := fun h => by
        subst h; rcases (hN3 u₁).mp hu1w.symm with rfl | rfl | rfl
        · exact hu1_ne0 rfl
        · exact hu1_ne2 rfl
        · exact hu13 rfl
      have hw1_ne2 : w₁ ≠ x₂ := fun h => by subst h; exact htri x₁ u₁ x₂ h1u1 hu1w h12.symm
      have hw1_ne0 : w₁ ≠ x₀ := fun h => by subst h; omega
      have hw1_neu3 : w₁ ≠ u₃ := fun h => by subst h; omega
      have hsameW : w₁ = w₃ → G.degree w₁ = 3 → 2 * totalDominationNumber G ≤ n := by
        intro hw13 hdw1_3
        subst w₃
        obtain ⟨a, ha_neu1, ha_neu3, hwa, hNw1⟩ := exists_third_neighbor_of_deg3 hdw1_3 hu1w.symm hu3w.symm hu13
        have h1u3_ne : x₁ ≠ u₃ := fun h => by rw [h] at hd1_ge3; omega
        have h3u1_ne : x₃ ≠ u₁ := fun h => by rw [h] at hd3_ge3; omega
        have hQ6_card : ({x₀, x₁, x₃, u₁, u₃, w₁} : Finset (Fin n)).card = 6 := by
          rw [Finset.card_insert_of_notMem (by simp [h01.ne, h30.ne.symm, hu1_ne0.symm, hu3_ne0.symm, hw1_ne0.symm]),
              Finset.card_insert_of_notMem (by simp [h13, h1u1.ne, h1u3_ne, hw1_ne1.symm]),
              Finset.card_insert_of_notMem (by simp [h3u1_ne, h3u3.ne, hw1_ne3.symm]),
              Finset.card_insert_of_notMem (by simp [hu13, hu1w.ne]),
              Finset.card_pair hu3w.ne]
        have hx2Q6 : x₂ ∉ ({x₀, x₁, x₃, u₁, u₃, w₁} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h02.symm, h12.ne.symm, h23.ne, hu1_ne2.symm, hu3_ne2.symm, hw1_ne2.symm⟩
        by_cases hd2_4 : 4 ≤ G.degree x₂
        · exact claim5B_sameW_d2ge4 hL6 ih hLW hmin hind hconn htri h01 h12 h23 h30 h1u1 h3u3 hu1w hu3w
            hwa hd0 hx1_info.1 hd2_4 hx3_info.1 hdu1 hdu3 hdw1_3 hN0 hN1 hN3 hNu1 hNu3 hNw1
            hQ6_card hx2Q6 h13 hu13 hu1_ne0.symm hu3_ne0.symm ha_neu1 ha_neu3
        · have hd2_3 : G.degree x₂ = 3 := by omega
          obtain ⟨y, hy_ne1, hy_ne3, h2y, hN2⟩ := exists_third_neighbor_of_deg3 hd2_3 h12.symm h23 h13
          have haQ6 : a ∉ ({x₀, x₁, x₃, u₁, u₃, w₁} : Finset (Fin n)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ha_neu1, ha_neu3, hwa.ne.symm⟩
            · subst h; rcases (hN0 w₁).mp hwa.symm with h' | h'; exact hw1_ne1 h'; exact hw1_ne3 h'
            · subst h; rcases (hN1 w₁).mp hwa.symm with h' | h' | h'
              · exact hw1_ne0 h'
              · exact hw1_ne2 h'
              · exact hu1w.ne.symm h'
            · subst h; rcases (hN3 w₁).mp hwa.symm with h' | h' | h'
              · exact hw1_ne0 h'
              · exact hw1_ne2 h'
              · exact hu3w.ne.symm h'
          exact claim5B_sameW_d2eq3 ih hLW hmin hind hconn htri h01 h12 h23 h30 h1u1 h3u3 hu1w hu3w
            hwa h2y hd0 hx1_info.1 hd2_3 hx3_info.1 hdu1 hdu3 hdw1_3 hN0 hN1 hN2 hN3 hNu1 hNu3 hNw1
            hQ6_card hx2Q6 haQ6 h13 hy_ne1 hy_ne3
      rcases claim3 hL6 ih hLW hind hu1_ne0.symm hw1_ne3.symm hd0 hdu1 hN0 hNu1 with
          hdone | ⟨_, hx3_all2⟩ | hw1_all2 | ⟨_, hdw1_3, t, h3t, hw1t, hdt⟩ | ⟨_, _, h3w1, _⟩
      · exact hdone
      · have := hx3_all2 x₂ h23.symm h02.symm; omega
      · by_cases hw13 : w₁ = w₃
        · exact hsameW hw13 hw1_all2.1
        · -- w₁ ≠ w₃ and N(w₁) \ {u₁} = {a, b} ⊆ S₂: 4-path reduction on w₁ - u₁ - x₁ - x₀!
          obtain ⟨a, b, hab, ha_neu1, hb_neu1, hwa, hwb, hNw1⟩ :=
            exists_two_other_of_deg3 hw1_all2.1 hu1w.symm
          have hda : G.degree a = 2 := hw1_all2.2 a hwa ha_neu1
          have hdb : G.degree b = 2 := hw1_all2.2 b hwb hb_neu1
          let P : Finset (Fin n) := {w₁, u₁, x₁, x₀}
          have hP4 : P.card = 4 := by
            simp only [P]
            rw [Finset.card_insert_of_notMem (by simp [hu1w.ne.symm, hw1_ne1, hw1_ne0]),
                Finset.card_insert_of_notMem (by simp [h1u1.ne.symm, hu1_ne0]),
                Finset.card_pair h01.ne.symm]
          have haP : a ∉ P := by
            simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨hwa.ne.symm, ha_neu1, fun h => by subst h; omega, fun h => ?_⟩
            subst h; rcases (hN0 w₁).mp hwa.symm with h' | h'; exact hw1_ne1 h'; exact hw1_ne3 h'
          have hbP : b ∉ P := by
            simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨hwb.ne.symm, hb_neu1, fun h => by subst h; omega, fun h => ?_⟩
            subst h; rcases (hN0 w₁).mp hwb.symm with h' | h'; exact hw1_ne1 h'; exact hw1_ne3 h'
          have hx3P : x₃ ∉ P := by
            simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hw1_ne3.symm, fun h => by subst h; omega, h13.symm, h30.ne⟩
          have hx2P : x₂ ∉ P := by
            simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hw1_ne2.symm, hu1_ne2.symm, h12.ne.symm, h02.symm⟩
          have ha_ne3 : a ≠ x₃ := fun h => by subst h; omega
          have hb_ne3 : b ≠ x₃ := fun h => by subst h; omega
          have ha_ne2 : a ≠ x₂ := fun h => by subst h; omega
          have hb_ne2 : b ≠ x₂ := fun h => by subst h; omega
          have hna3 : ¬G.Adj a x₃ := fun h => by
            rcases (hN3 a).mp h.symm with rfl | rfl | rfl
            · exact haP (by simp [P])
            · omega
            · rcases (hNu3 w₁).mp hwa.symm with h' | h'; exact hw1_ne3 h'; exact hw13 h'
          have hnb3 : ¬G.Adj b x₃ := fun h => by
            rcases (hN3 b).mp h.symm with rfl | rfl | rfl
            · exact hbP (by simp [P])
            · omega
            · rcases (hNu3 w₁).mp hwb.symm with h' | h'; exact hw1_ne3 h'; exact hw13 h'
          let E : Finset (Sym2 (Fin n)) := {s(a, x₃), s(b, x₃)}
          let G' := induceAddEdges G P E
          have hP_to_S : ∀ t : Fin n, t ∉ P → (∃ q ∈ P, G.Adj t q) → t = a ∨ t = b ∨ t = x₃ ∨ t = x₂ := by
            intro t htP ⟨q, hqP, htq⟩
            simp only [P, Finset.mem_insert, Finset.mem_singleton] at hqP
            rcases hqP with rfl | rfl | rfl | rfl
            · rcases (hNw1 t).mp htq.symm with rfl | rfl | rfl
              · simp [P] at htP
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            · rcases (hNu1 t).mp htq.symm with rfl | rfl <;> simp [P] at htP
            · rcases (hN1 t).mp htq.symm with rfl | rfl | rfl
              · simp [P] at htP
              · exact Or.inr (Or.inr (Or.inr rfl))
              · simp [P] at htP
            · rcases (hN0 t).mp htq.symm with rfl | rfl
              · simp [P] at htP
              · exact Or.inr (Or.inr (Or.inl rfl))
          have hdeg_a' : G'.degree ⟨a, haP⟩ = 2 := by
            have h := induceAddEdges_deg_star2_left G P haP hx3P hab ha_ne3 hna3
            have hs := card_neighborFinset_sdiff_eq G a P {w₁} (fun u => by
              constructor
              · rintro ⟨hau, huP⟩
                simp only [P, Finset.mem_insert, Finset.mem_singleton] at huP
                rcases huP with h' | h' | h' | h'
                · rw [h']; simp
                · rw [h'] at hau; exact (hind a u₁ hau hda hdu1).elim
                · rw [h'] at hau; rcases (hN1 a).mp hau.symm with h'' | h'' | h''
                  · exact (haP (by simp [P, h''])).elim
                  · exact (ha_ne2 h'').elim
                  · exact (ha_neu1 h'').elim
                · rw [h'] at hau; exact (hind a x₀ hau hda hd0).elim
              · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hwa.symm, by simp [P]⟩)
            change G'.degree ⟨a, haP⟩ = _ at h; rw [h, hs, hda, Finset.card_singleton]
          have hdeg_b' : G'.degree ⟨b, hbP⟩ = 2 := by
            have h := induceAddEdges_deg_star2_right G P hbP hx3P hab hb_ne3 hnb3
            have hs := card_neighborFinset_sdiff_eq G b P {w₁} (fun u => by
              constructor
              · rintro ⟨hbu, huP⟩
                simp only [P, Finset.mem_insert, Finset.mem_singleton] at huP
                rcases huP with h' | h' | h' | h'
                · rw [h']; simp
                · rw [h'] at hbu; exact (hind b u₁ hbu hdb hdu1).elim
                · rw [h'] at hbu; rcases (hN1 b).mp hbu.symm with h'' | h'' | h''
                  · exact (hbP (by simp [P, h''])).elim
                  · exact (hb_ne2 h'').elim
                  · exact (hb_neu1 h'').elim
                · rw [h'] at hbu; exact (hind b x₀ hbu hdb hd0).elim
              · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨hwb.symm, by simp [P]⟩)
            change G'.degree ⟨b, hbP⟩ = _ at h; rw [h, hs, hdb, Finset.card_singleton]
          have hdeg_x3' : G'.degree ⟨x₃, hx3P⟩ = 4 := by
            have h := induceAddEdges_deg_star2_center G P haP hbP hx3P hab ha_ne3 hb_ne3 hna3 hnb3
            have hs := card_neighborFinset_sdiff_eq G x₃ P {x₀} (fun u => by
              constructor
              · rintro ⟨h3u, huP⟩
                simp only [P, Finset.mem_insert, Finset.mem_singleton] at huP
                rcases huP with h' | h' | h' | h'
                · rw [h'] at h3u; rcases (hNw1 x₃).mp h3u.symm with h'' | h'' | h''
                  · exact (hx3P (by simp [P, h''])).elim
                  · exact (ha_ne3 h''.symm).elim
                  · exact (hb_ne3 h''.symm).elim
                · rw [h'] at h3u; rcases (hNu1 x₃).mp h3u.symm with h'' | h''
                  · exact (h13 h''.symm).elim
                  · exact (hw1_ne3 h''.symm).elim
                · rw [h'] at h3u; exact (htri x₀ x₁ x₃ h01 h3u.symm h30).elim
                · rw [h']; simp
              · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨h30, by simp [P]⟩)
            change G'.degree ⟨x₃, hx3P⟩ = _ at h; rw [h, hs, hx3_info.1, Finset.card_singleton]
          have hdeg_x2' : G'.degree ⟨x₂, hx2P⟩ = G.degree x₂ - 1 := by
            have h := induceAddEdges_deg_star2_other G P ⟨x₂, hx2P⟩ ha_ne2.symm hb_ne2.symm h23.ne
            have hs := card_neighborFinset_sdiff_eq G x₂ P {x₁} (fun u => by
              constructor
              · rintro ⟨h2u, huP⟩
                simp only [P, Finset.mem_insert, Finset.mem_singleton] at huP
                rcases huP with h' | h' | h' | h'
                · rw [h'] at h2u; rcases (hNw1 x₂).mp h2u.symm with h'' | h'' | h''
                  · exact (hx2P (by simp [P, h''])).elim
                  · exact (ha_ne2 h''.symm).elim
                  · exact (hb_ne2 h''.symm).elim
                · rw [h'] at h2u; rcases (hNu1 x₂).mp h2u.symm with h'' | h''
                  · exact (h12.ne.symm h'').elim
                  · exact (hw1_ne2 h''.symm).elim
                · rw [h']; simp
                · rw [h'] at h2u; exact (htri x₀ x₁ x₂ h01 h12 h2u).elim
              · intro hu; rw [Finset.mem_singleton.mp hu]; exact ⟨h12.symm, by simp [P]⟩)
            change G'.degree ⟨x₂, hx2P⟩ = _ at h; rw [h, hs, Finset.card_singleton]
          have hdeg_other : ∀ v : {x : Fin n // x ∉ P}, v.1 ≠ a → v.1 ≠ b → v.1 ≠ x₃ → v.1 ≠ x₂ → G'.degree v = G.degree v.1 := by
            intro v h1 h2 h3 h4
            exact induceAddEdges_degree_eq G P E v
              (fun q hq hadj => by
                rcases hP_to_S v.1 v.2 ⟨q, hq, hadj⟩ with h | h | h | h
                · exact h1 h
                · exact h2 h
                · exact h3 h
                · exact h4 h)
              (fun e he hv => by
                rcases Finset.mem_insert.mp he with rfl | he'
                · rcases Sym2.mem_iff.mp hv with h | h; exact h1 h; exact h3 h
                · rw [Finset.mem_singleton.mp he'] at hv; rcases Sym2.mem_iff.mp hv with h | h; exact h2 h; exact h3 h)
          have hdeg2_case : ∀ v : {x : Fin n // x ∉ P}, G'.degree v = 2 → v.1 = x₂ ∨ G.degree v.1 = 2 := by
            intro v hv
            by_cases h1 : v.1 = a
            · exact Or.inr (h1 ▸ hda)
            · by_cases h2 : v.1 = b
              · exact Or.inr (h2 ▸ hdb)
              · by_cases h3 : v.1 = x₃
                · have : v = ⟨x₃, hx3P⟩ := Subtype.ext h3; rw [this, hdeg_x3'] at hv; omega
                · by_cases h4 : v.1 = x₂
                  · exact Or.inl h4
                  · rw [hdeg_other v h1 h2 h3 h4] at hv; exact Or.inr hv
          have hLW' : IsLamWei G' := by
            refine ⟨fun v => ?_, fun v hv u w hvu hvw hu hw => ?_⟩
            · by_cases h1 : v.1 = a
              · have : v = ⟨a, haP⟩ := Subtype.ext h1; rw [this, hdeg_a']
              · by_cases h2 : v.1 = b
                · have : v = ⟨b, hbP⟩ := Subtype.ext h2; rw [this, hdeg_b']
                · by_cases h3 : v.1 = x₃
                  · have : v = ⟨x₃, hx3P⟩ := Subtype.ext h3; rw [this, hdeg_x3']; omega
                  · by_cases h4 : v.1 = x₂
                    · have : v = ⟨x₂, hx2P⟩ := Subtype.ext h4; rw [this, hdeg_x2']; omega
                    · rw [hdeg_other v h1 h2 h3 h4]; exact hLW.1 v.1
            · have hG_of : ∀ p q : {x : Fin n // x ∉ P}, G'.Adj p q → G'.degree p = 2 → G'.degree q = 2 → G.Adj p.1 q.1 := by
                intro p q hpq hp2 hq2
                rcases hpq with hG | ⟨_, hE⟩
                · exact hG
                · simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
                  rcases hE with (⟨_, h⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)
                  · have : q = ⟨x₃, hx3P⟩ := Subtype.ext h; rw [this, hdeg_x3'] at hq2; omega
                  · have : p = ⟨x₃, hx3P⟩ := Subtype.ext h; rw [this, hdeg_x3'] at hp2; omega
                  · have : q = ⟨x₃, hx3P⟩ := Subtype.ext h; rw [this, hdeg_x3'] at hq2; omega
                  · have : p = ⟨x₃, hx3P⟩ := Subtype.ext h; rw [this, hdeg_x3'] at hp2; omega
              by_cases hv2 : v.1 = x₂
              · have hveq : v = ⟨x₂, hx2P⟩ := Subtype.ext hv2; subst hveq
                have h23' : G'.Adj ⟨x₂, hx2P⟩ ⟨x₃, hx3P⟩ := Or.inl h23
                obtain ⟨t, _, _, hiff⟩ := exists_other_neighbor_of_deg2 hv h23'
                have hu_t : u = t := by rcases (hiff u).mp hvu with rfl | rfl; rw [hdeg_x3'] at hu; omega; rfl
                have hw_t : w = t := by rcases (hiff w).mp hvw with rfl | rfl; rw [hdeg_x3'] at hw; omega; rfl
                exact hu_t.trans hw_t.symm
              · have hvG : G.degree v.1 = 2 := (hdeg2_case v hv).resolve_left hv2
                have hu2 : u.1 = x₂ := by
                  rcases hdeg2_case u hu with h | huG; exact h
                  exact (hind v.1 u.1 (hG_of v u hvu hv hu) hvG huG).elim
                have hw2 : w.1 = x₂ := by
                  rcases hdeg2_case w hw with h | hwG; exact h
                  exact (hind v.1 w.1 (hG_of v w hvw hv hw) hvG hwG).elim
                exact Subtype.ext (hu2.trans hw2.symm)
          exact close_by_fourPath ih hu1w.symm h1u1.symm h01.symm hP4 E (fun p q _ hE => by
            simp only [E, Finset.mem_insert, Finset.mem_singleton, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hE
            rcases hE with (⟨hp, hq⟩ | ⟨hp, hq⟩) | (⟨hp, hq⟩ | ⟨hp, hq⟩)
            · exact Or.inl ⟨hp ▸ hwa, hq ▸ h30.symm⟩
            · exact Or.inr ⟨hp ▸ h30.symm, hq ▸ hwa⟩
            · exact Or.inl ⟨hp ▸ hwb, hq ▸ h30.symm⟩
            · exact Or.inr ⟨hp ▸ h30.symm, hq ▸ hwb⟩) hLW'
      · have ht_u3 : t = u₃ := by
          rcases (hN3 t).mp h3t with rfl | rfl | rfl
          · rcases (hN0 w₁).mp hw1t.symm with rfl | rfl; exact (hw1_ne1 rfl).elim; exact (hw1_ne3 rfl).elim
          · omega
          · rfl
        subst t
        have : w₁ = w₃ := by
          rcases (hNu3 w₁).mp hw1t.symm with rfl | rfl; exact (hw1_ne3 rfl).elim; rfl
        exact hsameW this hdw1_3
      · rcases (hN3 w₁).mp h3w1 with rfl | rfl | rfl
        · exact (hw1_ne0 rfl).elim
        · exact (hw1_ne2 rfl).elim
        · exact (hw1_neu3 rfl).elim

