import Conjectures.LeafBranchCore

set_option autoImplicit false

open SimpleGraph

/-!
# Section 4: Crossing Leaf Branch (`thm:leaf-branch`, Steps 3–5 & Main Theorem)
-/

/-! ### Section 4: Step 3 — No Clean Charged Triple -/

private lemma switchCut_crossingGraph_adj {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {c : V → Bool} {U : Finset V} {u v : V} :
    (crossingGraph H (switchCut c U)).Adj u v ↔
      ((u ∈ U ↔ v ∈ U) ∧ (crossingGraph H c).Adj u v) ∨
      ((u ∈ U ↔ v ∉ U) ∧ (noncrossingGraph H c).Adj u v) := by
  simp only [crossingGraph_adj, noncrossingGraph_adj, ne_eq, switchCut_eq_iff]
  constructor
  · rintro ⟨hadj, hne⟩
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
    · left; refine ⟨by simp [hu, hv], hadj, fun h => hne (Or.inl ⟨by simp [hu, hv], h⟩)⟩
    · right; refine ⟨by simp [hu, hv], hadj, ?_⟩
      by_contra hnc; exact hne (Or.inr ⟨by simp [hu, hv], hnc⟩)
    · right; refine ⟨by simp [hu, hv], hadj, ?_⟩
      by_contra hnc; exact hne (Or.inr ⟨by simp [hu, hv], hnc⟩)
    · left; refine ⟨by simp [hu, hv], hadj, fun h => hne (Or.inl ⟨by simp [hu, hv], h⟩)⟩
  · rintro (⟨hiff, hadj, hne⟩ | ⟨hiff, hadj, heq⟩)
    · refine ⟨hadj, ?_⟩
      rintro (⟨_, h⟩ | ⟨hdiff, _⟩)
      · exact hne h
      · tauto
    · refine ⟨hadj, ?_⟩
      rintro (⟨hsame, _⟩ | ⟨_, hne⟩)
      · tauto
      · exact hne heq

private lemma switchCut_noncrossingGraph_adj {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {c : V → Bool} {U : Finset V} {u v : V} :
    (noncrossingGraph H (switchCut c U)).Adj u v ↔
      ((u ∈ U ↔ v ∈ U) ∧ (noncrossingGraph H c).Adj u v) ∨
      ((u ∈ U ↔ v ∉ U) ∧ (crossingGraph H c).Adj u v) := by
  simp only [crossingGraph_adj, noncrossingGraph_adj, switchCut_eq_iff]
  tauto

namespace OneLeafCtx

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {k : ℕ} {ctx : LeafCtx H k}

/-- If `U` avoids `p, a, b` and `switchCut ol.c U` is a max cut, then `p` remains a crossing leaf
with the same crossing neighbor `a` and noncrossing neighbor `b`. -/
private lemma leaf_persists_of_avoid_pab (ol : OneLeafCtx ctx) {U : Finset V}
    (hpU : ol.p ∉ U) (haU : ol.a ∉ U) (hbU : ol.b ∉ U) :
    ol.p ∈ crossingLeaves H (switchCut ol.c U) ∧
    (crossingGraph H (switchCut ol.c U)).Adj ol.p ol.a ∧
    (noncrossingGraph H (switchCut ol.c U)).Adj ol.p ol.b := by
  have hpa' : (crossingGraph H (switchCut ol.c U)).Adj ol.p ol.a :=
    switchCut_crossingGraph_adj.mpr (Or.inl ⟨by simp [hpU, haU], ol.hpa⟩)
  have hpb' : (noncrossingGraph H (switchCut ol.c U)).Adj ol.p ol.b :=
    switchCut_noncrossingGraph_adj.mpr (Or.inl ⟨by simp [hpU, hbU], ol.hpb⟩)
  have hnb : (crossingGraph H (switchCut ol.c U)).neighborFinset ol.p = {ol.a} := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · intro hpz
      have hzH : z ∈ H.neighborFinset ol.p := (SimpleGraph.mem_neighborFinset H ol.p z).mpr hpz.1
      rw [ol.p_neighborFinset_H, Finset.mem_insert, Finset.mem_singleton] at hzH
      rcases hzH with rfl | rfl
      · rfl
      · exact (hpz.2 hpb'.2).elim
    · rintro rfl; exact hpa'
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hpa', hpb'⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- In any `OneLeafCtx`, a port (`H.degree v = 2`) in `J` cannot have all its `J`-neighbors high. -/
private lemma not_all_neighbors_high_of_port (ol : OneLeafCtx ctx)
    {v : {x : V // x ∉ crossingLeaves H ol.c}}
    (hv_port : H.degree v.1 = 2)
    (hnb_hi : ∀ w, (leafDeletedCrossingGraph H ol.c).Adj v w →
      3 ≤ (leafDeletedCrossingGraph H ol.c).degree w) :
    False := by
  have hvp : v.1 ≠ ol.p := (ol.not_leaf_iff v.1).mp v.2
  have hv_qr : v.1 = ol.q ∨ v.1 = ol.r := by
    rcases (ol.deg_two_iff_pqr v.1).mp hv_port with h | h | h
    · exact (hvp h).elim
    · exact Or.inl h
    · exact Or.inr h
  have hv2 : (leafDeletedCrossingGraph H ol.c).degree v = 2 := by
    rcases hv_qr with hq | hr
    · have : v = ⟨ol.q, ol.q_not_leaf⟩ := Subtype.ext hq; rw [this]; exact ol.J_deg_q
    · have : v = ⟨ol.r, ol.r_not_leaf⟩ := Subtype.ext hr; rw [this]; exact ol.J_deg_r
  let Cv := (lowSubgraph (leafDeletedCrossingGraph H ol.c)).connectedComponentMk ⟨v, hv2⟩
  have hvCv : v ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) Cv :=
    (mem_lowCompVerts _ _ _).mpr ⟨hv2, rfl⟩
  have hsing : lowCompVerts (leafDeletedCrossingGraph H ol.c) Cv = {v} :=
    lowComp_singleton_eq hvCv (fun w hw => by have := hnb_hi w hw; omega)
  have hge3 : 3 ≤ (lowCompVerts (leafDeletedCrossingGraph H ol.c) Cv).card := by
    rcases hv_qr with hq | hr
    · have hv_eq : v = ⟨ol.q, ol.q_not_leaf⟩ := Subtype.ext hq
      have hCeq : Cv = ol.compQ := lowCompVerts_eq_of_mem (hv_eq ▸ hvCv) ol.q_mem_compQ
      rw [hCeq]; exact card_ge_three_of_isChargedLowComp ol.step1_two_charged_components.2.2.1
    · have hv_eq : v = ⟨ol.r, ol.r_not_leaf⟩ := Subtype.ext hr
      have hCeq : Cv = ol.compR := lowCompVerts_eq_of_mem (hv_eq ▸ hvCv) ol.r_mem_compR
      rw [hCeq]; exact card_ge_three_of_isChargedLowComp ol.step1_two_charged_components.2.2.2.1
  rw [hsing, Finset.card_singleton] at hge3; omega

/-- Helper: If `W` is a clean charged triple (`a, b ∉ W`, `m` is a port) and `U ⊇ W.vertsV` avoids
`p, a, b` with `edgeCountIn N U = 0` and `W.t.1, W.s.1 ∈ U`, then `switchCut ol.c U` cannot be a max cut. -/
private lemma clean_triple_switch_contradiction {ol : OneLeafCtx ctx} (W : ChargedTriple ol)
    (hm_port : H.degree W.m.1 = 2)
    (haW : ol.a ∉ W.vertsV) (hbW : ol.b ∉ W.vertsV)
    {U : Finset V}
    (hWU : W.vertsV ⊆ U) (htU : W.t.1 ∈ U) (hsU : W.s.1 ∈ U)
    (hpU : ol.p ∉ U) (haU : ol.a ∉ U) (hbU : ol.b ∉ U)
    (hN0 : edgeCountIn (noncrossingGraph H ol.c) U = 0)
    (hmax' : IsMaxCut H (switchCut ol.c U)) :
    False := by
  obtain ⟨hp_leaf', hpa', _⟩ := ol.leaf_persists_of_avoid_pab hpU haU hbU
  let ol' := OneLeafCtx.mkOfLeaf ctx hmax' ⟨ol.p, hp_leaf'⟩
  have hol'_c : ol'.c = switchCut ol.c U := rfl
  have hol'_p : ol'.p = ol.p := (Finset.mem_singleton.mp (ol'.hleaves ▸ hp_leaf')).symm
  have hol'_a : ol'.a = ol.a := by
    have ha_in : ol.a ∈ (crossingGraph H ol'.c).neighborFinset ol'.p :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hol'_p.symm ▸ hpa')
    rw [ol'.p_neighborFinset_F, Finset.mem_singleton] at ha_in
    exact ha_in.symm
  have hno_nc_in_U : ∀ u ∈ U, ∀ v ∈ U, ¬ (noncrossingGraph H ol.c).Adj u v := by
    intro u hu v hv hnc
    have hpos : 0 < edgeCountIn (noncrossingGraph H ol.c) U := by
      have h1 : 1 ≤ edgeCountIn (noncrossingGraph H ol.c) U := by
        rw [← Finset.card_singleton s(u, v)]
        exact card_le_edgeCountIn (fun e he => by
          rw [Finset.mem_singleton] at he; subst he; exact mk_mem_edgeCountIn_filter hnc hu hv)
      omega
    omega
  have hx_ord : (noncrossingGraph H ol.c).degree W.x.1 = 1 := by
    have hxa : W.x.1 ≠ ol.a := fun h => haW (by simp [ChargedTriple.vertsV, h])
    have hxb : W.x.1 ≠ ol.b := fun h => hbW (by simp [ChargedTriple.vertsV, h])
    have hxH3 : H.degree W.x.1 = 3 := by
      rcases ctx.deg_two_or_three W.x.1 with h2 | h3
      · exact (ctx.ports_nonadj W.x.1 W.m.1 h2 hm_port W.hxm.1).elim
      · exact h3
    have hxq : W.x.1 ≠ ol.q := fun h => by have := ol.q_deg_H; rw [← h] at this; omega
    have hxr : W.x.1 ≠ ol.r := fun h => by have := ol.r_deg_H; rw [← h] at this; omega
    exact (ol.J_ord_low_props W.hdx hxa hxb hxq hxr).2.2.1
  have hy_ord : (noncrossingGraph H ol.c).degree W.y.1 = 1 := by
    have hya : W.y.1 ≠ ol.a := fun h => haW (by simp [ChargedTriple.vertsV, h])
    have hyb : W.y.1 ≠ ol.b := fun h => hbW (by simp [ChargedTriple.vertsV, h])
    have hyH3 : H.degree W.y.1 = 3 := by
      rcases ctx.deg_two_or_three W.y.1 with h2 | h3
      · exact (ctx.ports_nonadj W.m.1 W.y.1 hm_port h2 W.hmy.1).elim
      · exact h3
    have hyq : W.y.1 ≠ ol.q := fun h => by have := ol.q_deg_H; rw [← h] at this; omega
    have hyr : W.y.1 ≠ ol.r := fun h => by have := ol.r_deg_H; rw [← h] at this; omega
    exact (ol.J_ord_low_props W.hdy hya hyb hyq hyr).2.2.1
  obtain ⟨mx, hmx_nc, _⟩ := exists_unique_neighbor_deg_one hx_ord
  obtain ⟨my, hmy_nc, _⟩ := exists_unique_neighbor_deg_one hy_ord
  have hxU : W.x.1 ∈ U := hWU (by simp [ChargedTriple.vertsV])
  have hmU : W.m.1 ∈ U := hWU (by simp [ChargedTriple.vertsV])
  have hyU : W.y.1 ∈ U := hWU (by simp [ChargedTriple.vertsV])
  have hmx_notU : mx ∉ U := fun hm => hno_nc_in_U W.x.1 hxU mx hm hmx_nc
  have hmy_notU : my ∉ U := fun hm => hno_nc_in_U W.y.1 hyU my hm hmy_nc
  -- Both `x` and `y` have degree 3 in `crossingGraph H ol'.c`, hence degree 3 in `J'`.
  have hx_F'_3 : (crossingGraph H ol'.c).degree W.x.1 = 3 := by
    have hxm' : (crossingGraph H ol'.c).Adj W.x.1 W.m.1 :=
      switchCut_crossingGraph_adj.mpr (Or.inl ⟨by simp [hxU, hmU], W.hxm⟩)
    have hxt' : (crossingGraph H ol'.c).Adj W.x.1 W.t.1 :=
      switchCut_crossingGraph_adj.mpr (Or.inl ⟨by simp [hxU, htU], W.hxt⟩)
    have hxmx' : (crossingGraph H ol'.c).Adj W.x.1 mx :=
      switchCut_crossingGraph_adj.mpr (Or.inr ⟨by simp [hxU, hmx_notU], hmx_nc⟩)
    have htm_ne : W.t.1 ≠ W.m.1 := fun h => W.ht_not_in_W (by simp [Subtype.ext h])
    have htmx_ne : W.t.1 ≠ mx := fun h => hmx_notU (h ▸ htU)
    have hmmx_ne : W.m.1 ≠ mx := fun h => hmx_notU (h ▸ hmU)
    have hsub : ({W.t.1, W.m.1, mx} : Finset V) ⊆ (crossingGraph H ol'.c).neighborFinset W.x.1 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({W.t.1, W.m.1, mx} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [htm_ne, htmx_ne]), Finset.card_pair hmmx_ne]
    have hge3 : 3 ≤ (crossingGraph H ol'.c).degree W.x.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard3]; exact Finset.card_le_card hsub
    have hle3 : (crossingGraph H ol'.c).degree W.x.1 ≤ 3 := by
      have := degree_crossing_add_noncrossing H ol'.c W.x.1; have := ctx.subcubic W.x.1; omega
    omega
  have hy_F'_3 : (crossingGraph H ol'.c).degree W.y.1 = 3 := by
    have hym' : (crossingGraph H ol'.c).Adj W.y.1 W.m.1 :=
      switchCut_crossingGraph_adj.mpr (Or.inl ⟨by simp [hyU, hmU], (crossingGraph H ol.c).symm.symm _ _ W.hmy⟩)
    have hys' : (crossingGraph H ol'.c).Adj W.y.1 W.s.1 :=
      switchCut_crossingGraph_adj.mpr (Or.inl ⟨by simp [hyU, hsU], W.hys⟩)
    have hymy' : (crossingGraph H ol'.c).Adj W.y.1 my :=
      switchCut_crossingGraph_adj.mpr (Or.inr ⟨by simp [hyU, hmy_notU], hmy_nc⟩)
    have hsm_ne : W.s.1 ≠ W.m.1 := fun h => W.hs_not_in_W (by simp [Subtype.ext h])
    have hsmy_ne : W.s.1 ≠ my := fun h => hmy_notU (h ▸ hsU)
    have hmmy_ne : W.m.1 ≠ my := fun h => hmy_notU (h ▸ hmU)
    have hsub : ({W.s.1, W.m.1, my} : Finset V) ⊆ (crossingGraph H ol'.c).neighborFinset W.y.1 := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({W.s.1, W.m.1, my} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hsm_ne, hsmy_ne]), Finset.card_pair hmmy_ne]
    have hge3 : 3 ≤ (crossingGraph H ol'.c).degree W.y.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard3]; exact Finset.card_le_card hsub
    have hle3 : (crossingGraph H ol'.c).degree W.y.1 ≤ 3 := by
      have := degree_crossing_add_noncrossing H ol'.c W.y.1; have := ctx.subcubic W.y.1; omega
    omega
  have hm_not_leaf' : W.m.1 ∉ crossingLeaves H ol'.c :=
    (ol'.not_leaf_iff W.m.1).mpr (by rw [hol'_p]; exact (ol.not_leaf_iff W.m.1).mp W.m.2)
  have hm_nbH : H.neighborFinset W.m.1 = {W.x.1, W.y.1} :=
    neighborFinset_eq_pair hm_port (fun h => W.hxy_ne (Subtype.ext h))
      (H.symm.symm _ _ W.hxm.1) W.hmy.1
  apply ol'.not_all_neighbors_high_of_port (v := ⟨W.m.1, hm_not_leaf'⟩) hm_port
  intro w hmw
  have hwH : w.1 ∈ H.neighborFinset W.m.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hmw.1
  rw [hm_nbH, Finset.mem_insert, Finset.mem_singleton] at hwH
  rw [ol'.J_deg_eq]
  rcases hwH with hwx | hwy
  · have hwa : w.1 ≠ ol'.a := by rw [hwx, hol'_a]; exact fun h => haW (by simp [ChargedTriple.vertsV, h])
    rw [if_neg hwa, Nat.sub_zero, hwx, hx_F'_3]
  · have hwa : w.1 ≠ ol'.a := by rw [hwy, hol'_a]; exact fun h => haW (by simp [ChargedTriple.vertsV, h])
    rw [if_neg hwa, Nat.sub_zero, hwy, hy_F'_3]

/-- Step 3(a): Every clean charged triple `W = x - m - y` (`a, b ∉ W`, `m` a port) must fall into
the unique-common-high-neighbor branch of Step 2, with `u`'s third neighbor `h` being a root
`a` or `b`, and `h`'s low neighbor `j` being `N`-adjacent (in `ol.c`) to `x` or `y`. -/
private lemma step3_clean_triple_requires_root_mate {ol : OneLeafCtx ctx} (W : ChargedTriple ol)
    (hm_port : H.degree W.m.1 = 2)
    (haW : ol.a ∉ W.vertsV) (hbW : ol.b ∉ W.vertsV) :
    ∃ u h j g : {v : V // v ∉ crossingLeaves H ol.c},
      u ∉ ({W.x, W.m, W.y} : Finset {v : V // v ∉ crossingLeaves H ol.c}) ∧
      3 ≤ (leafDeletedCrossingGraph H ol.c).degree u ∧
      (leafDeletedCrossingGraph H ol.c).Adj W.t u ∧
      (leafDeletedCrossingGraph H ol.c).Adj W.s u ∧
      (leafDeletedCrossingGraph H ol.c).neighborFinset u = {W.t, W.s, h} ∧
      (h.1 = ol.a ∨ h.1 = ol.b) ∧
      h ≠ j ∧
      (leafDeletedCrossingGraph H ol.c).Adj h j ∧
      (leafDeletedCrossingGraph H ol.c).degree j = 2 ∧
      (leafDeletedCrossingGraph H ol.c).neighborFinset h = {u, j} ∧
      (∃ C_h, lowCompVerts (leafDeletedCrossingGraph H ol.c) C_h = {h, j} ∧
        C_h ≠ W.C ∧ C_h ≠ W.otherCharged) ∧
      g ≠ h ∧ (leafDeletedCrossingGraph H ol.c).Adj j g ∧
      (leafDeletedCrossingGraph H ol.c).neighborFinset j = {h, g} ∧
      3 ≤ (leafDeletedCrossingGraph H ol.c).degree g ∧
      ((noncrossingGraph H ol.c).Adj j.1 W.x.1 ∨ (noncrossingGraph H ol.c).Adj j.1 W.y.1) := by
  have hsep : W.RootSep := ⟨fun ha => (haW ha).elim, fun hb => (hbW hb).elim⟩
  obtain ⟨hts, _, hcases⟩ := step2_common_high_dichotomy W hsep
  have hmN0 : (noncrossingGraph H ol.c).degree W.m.1 = 0 := by
    have hmp : W.m.1 ≠ ol.p := (ol.not_leaf_iff W.m.1).mp W.m.2
    rcases (ol.deg_two_iff_pqr W.m.1).mp hm_port with h | h | h
    · exact (hmp h).elim
    · rw [h]; exact ol.q_deg_F.2
    · rw [h]; exact ol.r_deg_F.2
  have hm_no_nc : ∀ z, ¬ (noncrossingGraph H ol.c).Adj W.m.1 z := fun z hz => by
    have hpos : 0 < (noncrossingGraph H ol.c).degree W.m.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hz⟩
    omega
  have hhigh_no_nc : ∀ w : {v : V // v ∉ crossingLeaves H ol.c},
      3 ≤ (leafDeletedCrossingGraph H ol.c).degree w →
      ∀ z, ¬ (noncrossingGraph H ol.c).Adj w.1 z := fun w hw z hz => by
    have h0 := (ol.J_high_props hw).2.2.2.1
    have hpos : 0 < (noncrossingGraph H ol.c).degree w.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hz⟩
    omega
  have hnot_xy : ¬ H.Adj W.x.1 W.y.1 := not_adj_of_cliqueFree_three ctx.htf W.hxm.1 W.hmy.1
  have ht_not_W : W.t.1 ∉ W.vertsV := fun hm => W.ht_not_in_W (by
    simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h)))
  have hs_not_W : W.s.1 ∉ W.vertsV := fun hm => W.hs_not_in_W (by
    simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h)))
  have hts_v : W.t.1 ≠ W.s.1 := fun h => hts (Subtype.ext h)
  have hxm_v : W.x.1 ≠ W.m.1 := fun h => W.hxm_ne (Subtype.ext h)
  have hmy_v : W.m.1 ≠ W.y.1 := fun h => W.hmy_ne (Subtype.ext h)
  have hxy_v : W.x.1 ≠ W.y.1 := fun h => W.hxy_ne (Subtype.ext h)
  have htx_v : W.t.1 ≠ W.x.1 := fun h => ht_not_W (by simp [ChargedTriple.vertsV, h])
  have htm_v : W.t.1 ≠ W.m.1 := fun h => ht_not_W (by simp [ChargedTriple.vertsV, h])
  have hty_v : W.t.1 ≠ W.y.1 := fun h => ht_not_W (by simp [ChargedTriple.vertsV, h])
  have hsx_v : W.s.1 ≠ W.x.1 := fun h => hs_not_W (by simp [ChargedTriple.vertsV, h])
  have hsm_v : W.s.1 ≠ W.m.1 := fun h => hs_not_W (by simp [ChargedTriple.vertsV, h])
  have hsy_v : W.s.1 ≠ W.y.1 := fun h => hs_not_W (by simp [ChargedTriple.vertsV, h])
  have hWeff : ∑ v ∈ W.vertsV, ol.effSlack v ≤ 4 := by
    have := W.effSlack_sum_le; simp only [haW, hbW, ↓reduceIte] at this; omega
  rcases hcases with ⟨u₁, u₂, hu12, hu1W, hu2W, hu1_hi, hu2_hi, htu1, hsu1, htu2, hsu2⟩ |
    ⟨u, h, j, g, huW, hu_hi, htu, hsu, _, hNu, hhj_ne, hhj, hh_deg2, hj_deg2, hNh,
      ⟨C_h, hCh_eq, hCh_neW, hCh_neO⟩, hgh, hjg, hNj, hg_hi⟩
  -- Subcase 3a: Two distinct common high neighbors `u₁, u₂` -> switch 7-set `U`, contradiction!
  · exfalso
    have hu1_not_W : u₁.1 ∉ W.vertsV := fun hm => hu1W (by
      simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h)))
    have hu2_not_W : u₂.1 ∉ W.vertsV := fun hm => hu2W (by
      simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h)))
    have hu12_v : u₁.1 ≠ u₂.1 := fun h => hu12 (Subtype.ext h)
    have htu1_v : W.t.1 ≠ u₁.1 := (crossingGraph H ol.c).ne_of_adj htu1
    have hsu1_v : W.s.1 ≠ u₁.1 := (crossingGraph H ol.c).ne_of_adj hsu1
    have htu2_v : W.t.1 ≠ u₂.1 := (crossingGraph H ol.c).ne_of_adj htu2
    have hsu2_v : W.s.1 ≠ u₂.1 := (crossingGraph H ol.c).ne_of_adj hsu2
    have hu1x_v : u₁.1 ≠ W.x.1 := fun h => hu1_not_W (by simp [ChargedTriple.vertsV, h])
    have hu1m_v : u₁.1 ≠ W.m.1 := fun h => hu1_not_W (by simp [ChargedTriple.vertsV, h])
    have hu1y_v : u₁.1 ≠ W.y.1 := fun h => hu1_not_W (by simp [ChargedTriple.vertsV, h])
    have hu2x_v : u₂.1 ≠ W.x.1 := fun h => hu2_not_W (by simp [ChargedTriple.vertsV, h])
    have hu2m_v : u₂.1 ≠ W.m.1 := fun h => hu2_not_W (by simp [ChargedTriple.vertsV, h])
    have hu2y_v : u₂.1 ≠ W.y.1 := fun h => hu2_not_W (by simp [ChargedTriple.vertsV, h])
    let U : Finset V := insert u₁.1 (insert u₂.1 (insert W.t.1 (insert W.s.1 W.vertsV)))
    have hpU : ol.p ∉ U := by
      simp only [U, ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(ol.J_high_props hu1_hi).2.2.2.2.2.1.symm, (ol.J_high_props hu2_hi).2.2.2.2.2.1.symm,
        (ol.J_high_props W.ht_hi).2.2.2.2.2.1.symm, (ol.J_high_props W.hs_hi).2.2.2.2.2.1.symm,
        ((ol.not_leaf_iff _).mp W.x.2).symm, ((ol.not_leaf_iff _).mp W.m.2).symm,
        ((ol.not_leaf_iff _).mp W.y.2).symm⟩
    have haU : ol.a ∉ U := by
      simp only [U, Finset.mem_insert, not_or]
      exact ⟨(ol.J_high_props hu1_hi).2.2.2.2.2.2.1.symm, (ol.J_high_props hu2_hi).2.2.2.2.2.2.1.symm,
        (ol.J_high_props W.ht_hi).2.2.2.2.2.2.1.symm, (ol.J_high_props W.hs_hi).2.2.2.2.2.2.1.symm, haW⟩
    have hbU : ol.b ∉ U := by
      simp only [U, Finset.mem_insert, not_or]
      exact ⟨(ol.J_high_props hu1_hi).2.2.2.2.2.2.2.1.symm, (ol.J_high_props hu2_hi).2.2.2.2.2.2.2.1.symm,
        (ol.J_high_props W.ht_hi).2.2.2.2.2.2.2.1.symm, (ol.J_high_props W.hs_hi).2.2.2.2.2.2.2.1.symm, hbW⟩
    have hF_ge8 : 8 ≤ edgeCountIn (crossingGraph H ol.c) U := by
      let E : Finset (Sym2 V) :=
        {s(W.x.1, W.m.1), s(W.m.1, W.y.1), s(W.y.1, W.s.1), s(W.s.1, u₁.1),
         s(u₁.1, W.t.1), s(W.t.1, W.x.1), s(W.s.1, u₂.1), s(u₂.1, W.t.1)}
      have hEcard : E.card = 8 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_pair]
        · simp [hts_v.symm, htu2_v.symm]
        · simp [hu2x_v.symm, hts_v, htu2_v]
        · simp [htu1_v.symm, hu1x_v, hsu1_v.symm, hu12_v]
        · simp [hsu1_v, hts_v.symm, hsx_v, hu12_v, hsu2_v]
        · simp [hsy_v.symm, hu1y_v.symm, hty_v.symm, hxy_v.symm, hu2y_v.symm]
        · simp [hmy_v, hsm_v.symm, hu1m_v.symm, htm_v.symm, hxm_v.symm, hu2m_v.symm]
        · simp [hxm_v, hxy_v, hsx_v.symm, hu1x_v.symm, htx_v.symm, htm_v.symm, hu2x_v.symm]
      rw [← hEcard]
      apply card_le_edgeCountIn
      intro e he
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mk_mem_edgeCountIn_filter W.hxm (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
      · exact mk_mem_edgeCountIn_filter W.hmy (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
      · exact mk_mem_edgeCountIn_filter W.hys (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
      · exact mk_mem_edgeCountIn_filter hsu1 (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
      · exact mk_mem_edgeCountIn_filter ((crossingGraph H ol.c).symm.symm _ _ htu1)
          (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
      · exact mk_mem_edgeCountIn_filter ((crossingGraph H ol.c).symm.symm _ _ W.hxt)
          (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
      · exact mk_mem_edgeCountIn_filter hsu2 (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
      · exact mk_mem_edgeCountIn_filter ((crossingGraph H ol.c).symm.symm _ _ htu2)
          (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
    have hN0 : edgeCountIn (noncrossingGraph H ol.c) U = 0 := by
      apply edgeCountIn_eq_zero_of_indep
      intro v₁ hv₁ v₂ hv₂ hnc
      simp only [U, ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
      rcases hv₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hhigh_no_nc u₁ hu1_hi v₂ hnc
      · exact hhigh_no_nc u₂ hu2_hi v₂ hnc
      · exact hhigh_no_nc W.t W.ht_hi v₂ hnc
      · exact hhigh_no_nc W.s W.hs_hi v₂ hnc
      · rcases hv₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hhigh_no_nc u₁ hu1_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hhigh_no_nc u₂ hu2_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hhigh_no_nc W.t W.ht_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hhigh_no_nc W.s W.hs_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
        · exact hm_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hnot_xy hnc.1
      · exact hm_no_nc v₂ hnc
      · rcases hv₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hhigh_no_nc u₁ hu1_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hhigh_no_nc u₂ hu2_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hhigh_no_nc W.t W.ht_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hhigh_no_nc W.s W.hs_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hnot_xy (H.symm.symm _ _ hnc.1)
        · exact hm_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
    have hsum : ∑ v ∈ U, ol.effSlack v ≤ 16 := by
      rw [Finset.sum_insert (by simp [hu12_v, htu1_v.symm, hsu1_v.symm, hu1_not_W]),
        Finset.sum_insert (by simp [htu2_v.symm, hsu2_v.symm, hu2_not_W]),
        Finset.sum_insert (by simp [hts_v, ht_not_W]),
        Finset.sum_insert hs_not_W,
        ol.effSlack_high hu1_hi, ol.effSlack_high hu2_hi, ol.effSlack_high W.ht_hi, ol.effSlack_high W.hs_hi]
      omega
    have hmax_opt : IsMaxCut H (ol.optRestoreCut U) := by
      apply ol.optRestoreCut_isMaxCut hpU
      simp only [haU, hbU, false_and, or_self, ↓reduceIte]; omega
    have hopt_eq : ol.optRestoreCut U = switchCut ol.c U := by
      unfold optRestoreCut; simp [haU]
    rw [hopt_eq] at hmax_opt
    exact clean_triple_switch_contradiction W hm_port haW hbW
      (fun v hv => by simp [U, hv]) (by simp [U]) (by simp [U]) hpU haU hbU hN0 hmax_opt
  -- Subcase 3b: Unique common high neighbor `u` with 2-vertex tail `{h, j}`.
  · have hu_not_W : u.1 ∉ W.vertsV := fun hm => huW (by
      simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with h' | h' | h'
      · exact Or.inl (Subtype.ext h')
      · exact Or.inr (Or.inl (Subtype.ext h'))
      · exact Or.inr (Or.inr (Subtype.ext h')))
    have hh_mem_Ch : h ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C_h := by rw [hCh_eq]; simp
    have hj_mem_Ch : j ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C_h := by rw [hCh_eq]; simp
    have hh_not_W : h.1 ∉ W.vertsV := fun hm => hCh_neW (lowCompVerts_eq_of_mem hh_mem_Ch (by
      rw [W.hverts]; simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm with h' | h' | h'
      · exact Or.inl (Subtype.ext h')
      · exact Or.inr (Or.inl (Subtype.ext h'))
      · exact Or.inr (Or.inr (Subtype.ext h'))))
    have hj_not_W : j.1 ∉ W.vertsV := fun hm => hCh_neW (lowCompVerts_eq_of_mem hj_mem_Ch (by
      rw [W.hverts]; simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm with h' | h' | h'
      · exact Or.inl (Subtype.ext h')
      · exact Or.inr (Or.inl (Subtype.ext h'))
      · exact Or.inr (Or.inr (Subtype.ext h'))))
    have huh : (leafDeletedCrossingGraph H ol.c).Adj u h :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hNu]; simp)
    have hhu_v : h.1 ≠ u.1 := (crossingGraph H ol.c).ne_of_adj huh |>.symm
    have hht_v : h.1 ≠ W.t.1 := fun he => by have := W.ht_hi; rw [← Subtype.ext he] at this; omega
    have hhs_v : h.1 ≠ W.s.1 := fun he => by have := W.hs_hi; rw [← Subtype.ext he] at this; omega
    have htu_v : W.t.1 ≠ u.1 := (crossingGraph H ol.c).ne_of_adj htu
    have hsu_v : W.s.1 ≠ u.1 := (crossingGraph H ol.c).ne_of_adj hsu
    have hux_v : u.1 ≠ W.x.1 := fun he => hu_not_W (by simp [ChargedTriple.vertsV, he])
    have hum_v : u.1 ≠ W.m.1 := fun he => hu_not_W (by simp [ChargedTriple.vertsV, he])
    have huy_v : u.1 ≠ W.y.1 := fun he => hu_not_W (by simp [ChargedTriple.vertsV, he])
    have hhx_v : h.1 ≠ W.x.1 := fun he => hh_not_W (by simp [ChargedTriple.vertsV, he])
    have hhm_v : h.1 ≠ W.m.1 := fun he => hh_not_W (by simp [ChargedTriple.vertsV, he])
    have hhy_v : h.1 ≠ W.y.1 := fun he => hh_not_W (by simp [ChargedTriple.vertsV, he])
    -- Neither `h` nor `j` can be a port `q` or `r` because `C_h ∉ {W.C, W.otherCharged} = {compQ, compR}`.
    have hCh_ne_Q : C_h ≠ ol.compQ := fun he => by
      rcases W.C_eq_compQ_or_compR with hQ | hR
      · exact hCh_neW (he.trans hQ.symm)
      · have hQR := ol.step1_two_charged_components.2.1
        have hne : W.C ≠ ol.compQ := by rw [hR]; exact hQR.symm
        apply hCh_neO; unfold ChargedTriple.otherCharged; rw [if_neg hne]; exact he
    have hCh_ne_R : C_h ≠ ol.compR := fun he => by
      rcases W.C_eq_compQ_or_compR with hQ | hR
      · apply hCh_neO; unfold ChargedTriple.otherCharged; rw [if_pos hQ]; exact he
      · exact hCh_neW (he.trans hR.symm)
    have hh_ne_q : h.1 ≠ ol.q := fun he => hCh_ne_Q (lowCompVerts_eq_of_mem ((Subtype.ext he : h = ⟨ol.q, ol.q_not_leaf⟩) ▸ hh_mem_Ch) ol.q_mem_compQ)
    have hh_ne_r : h.1 ≠ ol.r := fun he => hCh_ne_R (lowCompVerts_eq_of_mem ((Subtype.ext he : h = ⟨ol.r, ol.r_not_leaf⟩) ▸ hh_mem_Ch) ol.r_mem_compR)
    have hj_ne_q : j.1 ≠ ol.q := fun he => hCh_ne_Q (lowCompVerts_eq_of_mem ((Subtype.ext he : j = ⟨ol.q, ol.q_not_leaf⟩) ▸ hj_mem_Ch) ol.q_mem_compQ)
    have hj_ne_r : j.1 ≠ ol.r := fun he => hCh_ne_R (lowCompVerts_eq_of_mem ((Subtype.ext he : j = ⟨ol.r, ol.r_not_leaf⟩) ▸ hj_mem_Ch) ol.r_mem_compR)
    let U : Finset V := insert h.1 (insert u.1 (insert W.t.1 (insert W.s.1 W.vertsV)))
    have hpU : ol.p ∉ U := by
      simp only [U, ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨((ol.not_leaf_iff _).mp h.2).symm, (ol.J_high_props hu_hi).2.2.2.2.2.1.symm,
        (ol.J_high_props W.ht_hi).2.2.2.2.2.1.symm, (ol.J_high_props W.hs_hi).2.2.2.2.2.1.symm,
        ((ol.not_leaf_iff _).mp W.x.2).symm, ((ol.not_leaf_iff _).mp W.m.2).symm,
        ((ol.not_leaf_iff _).mp W.y.2).symm⟩
    have hF_ge7 : 7 ≤ edgeCountIn (crossingGraph H ol.c) U := by
      let E : Finset (Sym2 V) :=
        {s(W.x.1, W.m.1), s(W.m.1, W.y.1), s(W.y.1, W.s.1), s(W.s.1, u.1),
         s(u.1, W.t.1), s(W.t.1, W.x.1), s(u.1, h.1)}
      have hEcard : E.card = 7 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
        · simp [htu_v, hht_v.symm, hux_v.symm, hhx_v.symm]
        · simp [htu_v.symm, hux_v, hht_v.symm, hhu_v.symm]
        · simp [hsu_v, hts_v.symm, hsx_v, hhs_v.symm]
        · simp [hsy_v.symm, huy_v.symm, hty_v.symm, hxy_v.symm, hhy_v.symm]
        · simp [hmy_v, hsm_v.symm, hum_v.symm, htm_v.symm, hxm_v.symm, hhm_v.symm]
        · simp [hxm_v, hxy_v, hsx_v.symm, hux_v.symm, htx_v.symm, htm_v.symm, hhx_v.symm]
      rw [← hEcard]
      apply card_le_edgeCountIn
      intro e he
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mk_mem_edgeCountIn_filter W.hxm (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
      · exact mk_mem_edgeCountIn_filter W.hmy (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
      · exact mk_mem_edgeCountIn_filter W.hys (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
      · exact mk_mem_edgeCountIn_filter hsu (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
      · exact mk_mem_edgeCountIn_filter ((crossingGraph H ol.c).symm.symm _ _ htu)
          (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
      · exact mk_mem_edgeCountIn_filter ((crossingGraph H ol.c).symm.symm _ _ W.hxt)
          (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
      · exact mk_mem_edgeCountIn_filter huh (by simp [U, ChargedTriple.vertsV]) (by simp [U, ChargedTriple.vertsV])
    have hN0 : edgeCountIn (noncrossingGraph H ol.c) U = 0 := by
      apply edgeCountIn_eq_zero_of_indep
      obtain ⟨hcxy, hctm, _, hcxm⟩ := W.colors
      have hcu_x : ol.c u.1 = ol.c W.x.1 := bool_eq_of_ne_of_ne htu.2.symm W.hxt.2
      have hch_ne_x : ol.c h.1 ≠ ol.c W.x.1 := by rw [← hcu_x]; exact huh.2.symm
      have hch_ne_y : ol.c h.1 ≠ ol.c W.y.1 := by rw [← hcxy]; exact hch_ne_x
      intro v₁ hv₁ v₂ hv₂ hnc
      simp only [U, ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
      rcases hv₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hv₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
        · exact hhigh_no_nc u hu_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hhigh_no_nc W.t W.ht_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hhigh_no_nc W.s W.hs_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hch_ne_x hnc.2
        · exact hm_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hch_ne_y hnc.2
      · exact hhigh_no_nc u hu_hi v₂ hnc
      · exact hhigh_no_nc W.t W.ht_hi v₂ hnc
      · exact hhigh_no_nc W.s W.hs_hi v₂ hnc
      · rcases hv₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hch_ne_x hnc.2.symm
        · exact hhigh_no_nc u hu_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hhigh_no_nc W.t W.ht_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hhigh_no_nc W.s W.hs_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
        · exact hm_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hnot_xy hnc.1
      · exact hm_no_nc v₂ hnc
      · rcases hv₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hch_ne_y hnc.2.symm
        · exact hhigh_no_nc u hu_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hhigh_no_nc W.t W.ht_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hhigh_no_nc W.s W.hs_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact hnot_xy (H.symm.symm _ _ hnc.1)
        · exact hm_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
    have haU_iff : ol.a ∈ U ↔ h.1 = ol.a := by
      simp [U, (ol.J_high_props hu_hi).2.2.2.2.2.2.1.symm, (ol.J_high_props W.ht_hi).2.2.2.2.2.2.1.symm,
        (ol.J_high_props W.hs_hi).2.2.2.2.2.2.1.symm, haW, eq_comm]
    have hbU_iff : ol.b ∈ U ↔ h.1 = ol.b := by
      simp [U, (ol.J_high_props hu_hi).2.2.2.2.2.2.2.1.symm, (ol.J_high_props W.ht_hi).2.2.2.2.2.2.2.1.symm,
        (ol.J_high_props W.hs_hi).2.2.2.2.2.2.2.1.symm, hbW, eq_comm]
    have hsum_eq : ∑ v ∈ U, ol.effSlack v ≤ ol.effSlack h.1 + 13 := by
      rw [Finset.sum_insert (by simp [hhu_v, hht_v, hhs_v, hh_not_W]),
        Finset.sum_insert (by simp [htu_v.symm, hsu_v.symm, hu_not_W]),
        Finset.sum_insert (by simp [hts_v, ht_not_W]),
        Finset.sum_insert hs_not_W,
        ol.effSlack_high hu_hi, ol.effSlack_high W.ht_hi, ol.effSlack_high W.hs_hi]
      omega
    have hmax_opt : IsMaxCut H (ol.optRestoreCut U) := by
      apply ol.optRestoreCut_isMaxCut hpU
      by_cases hha : h.1 = ol.a
      · have hhb : h.1 ≠ ol.b := fun he => ol.a_ne_b (hha.symm.trans he)
        have hhe := ol.effSlack_eq_two_of_root (Or.inl hha)
        rw [if_pos (Or.inl ⟨haU_iff.mpr hha, fun hb => hhb (hbU_iff.mp hb)⟩)]
        omega
      · by_cases hhb : h.1 = ol.b
        · have hhe := ol.effSlack_eq_two_of_root (Or.inr hhb)
          rw [if_pos (Or.inr ⟨hbU_iff.mpr hhb, fun ha => hha (haU_iff.mp ha)⟩)]
          omega
        · have hhe := ol.effSlack_ord_low hh_deg2 hha hhb hh_ne_q hh_ne_r
          rw [if_neg (by intro h'; rcases h' with ⟨ha, _⟩ | ⟨hb, _⟩; exact hha (haU_iff.mp ha); exact hhb (hbU_iff.mp hb))]
          omega
    -- Step 3(b-i): `h` MUST be a root (`a` or `b`), else `optRestoreCut U = switchCut c U` isolates `W.m`!
    have hh_root : h.1 = ol.a ∨ h.1 = ol.b := by
      by_contra hnot
      push Not at hnot
      have haU : ol.a ∉ U := by rw [haU_iff]; exact hnot.1
      have hbU : ol.b ∉ U := by rw [hbU_iff]; exact hnot.2
      have hopt_eq : ol.optRestoreCut U = switchCut ol.c U := by unfold optRestoreCut; simp [haU]
      rw [hopt_eq] at hmax_opt
      exact clean_triple_switch_contradiction W hm_port haW hbW
        (fun v hv => by simp [U, hv]) (by simp [U]) (by simp [U]) hpU haU hbU hN0 hmax_opt
    -- Step 3(b-ii): `j` cannot be a root (`¬H.Adj a b`), so `j` is ordinary low and its unique `N`-mate is `x` or `y`!
    have hnot_ab : ¬ H.Adj ol.a ol.b := not_adj_of_cliqueFree_three ctx.htf (H.symm.symm _ _ ol.hpa.1) ol.hpb.1
    have hj_ne_a : j.1 ≠ ol.a := by
      intro hja
      rcases hh_root with hha | hhb
      · exact hhj_ne (Subtype.ext (hha.trans hja.symm))
      · exact hnot_ab (H.symm.symm _ _ (hhb ▸ hja ▸ hhj.1))
    have hj_ne_b : j.1 ≠ ol.b := by
      intro hjb
      rcases hh_root with hha | hhb
      · exact hnot_ab (hha ▸ hjb ▸ hhj.1)
      · exact hhj_ne (Subtype.ext (hhb.trans hjb.symm))
    obtain ⟨hjH3, _, hjN1, _⟩ := ol.J_ord_low_props hj_deg2 hj_ne_a hj_ne_b hj_ne_q hj_ne_r
    obtain ⟨mj, hjmj_nc, _⟩ := exists_unique_neighbor_deg_one hjN1
    have hj_notU : j.1 ∉ U := by
      simp only [U, Finset.mem_insert, not_or]
      refine ⟨fun he => hhj_ne (Subtype.ext he.symm),
        fun he => by have := hu_hi; rw [← Subtype.ext he] at this; omega,
        fun he => by have := W.ht_hi; rw [← Subtype.ext he] at this; omega,
        fun he => by have := W.hs_hi; rw [← Subtype.ext he] at this; omega, hj_not_W⟩
    -- Let `S₁` be the actual switch set of `ol.optRestoreCut U` (either `insert p U` or `U`).
    let S₁ : Finset V := if ol.a ∈ U ∧ ol.b ∉ U then insert ol.p U else U
    have hopt_S1 : ol.optRestoreCut U = switchCut ol.c S₁ := by
      unfold optRestoreCut; dsimp [S₁]; split_ifs <;> rfl
    have hj_notS1 : j.1 ∉ S₁ := by
      dsimp [S₁]; split_ifs
      · simp [((ol.not_leaf_iff _).mp j.2), hj_notU]
      · exact hj_notU
    have hh_inS1 : h.1 ∈ S₁ := by
      dsimp [S₁]; split_ifs
      · exact Finset.mem_insert_of_mem (by simp [U])
      · simp [U]
    have hjh_nc1 : (noncrossingGraph H (switchCut ol.c S₁)).Adj j.1 h.1 :=
      switchCut_noncrossingGraph_adj.mpr (Or.inr ⟨by simp [hj_notS1, hh_inS1], (crossingGraph H ol.c).symm.symm _ _ hhj⟩)
    -- `H.neighborFinset j.1 = {h.1, g.1, mj}`.
    have hhg_v : h.1 ≠ g.1 := fun he => hgh (Subtype.ext he.symm)
    have hhmj_v : h.1 ≠ mj := fun he => by
      have hne : ol.c h.1 ≠ ol.c j.1 := hhj.2
      rw [he] at hne; exact hne hjmj_nc.2.symm
    have hgmj_v : g.1 ≠ mj := fun he => by
      have hne : ol.c j.1 ≠ ol.c g.1 := hjg.2
      rw [he] at hne; exact hne hjmj_nc.2
    have hj_nbH : H.neighborFinset j.1 = {h.1, g.1, mj} :=
      neighborFinset_eq_triple hjH3 hhg_v hhmj_v hgmj_v (H.symm.symm _ _ hhj.1) hjg.1 hjmj_nc.1
    -- Since `c₁` is a max cut and `H.degree j.1 = 3`, `(crossingGraph H c₁).degree j.1 ≥ 2`.
    -- Since `h.1` is noncrossing to `j.1` in `c₁`, `mj` MUST be crossing to `j.1` in `c₁`!
    have hjmj_cross1 : (crossingGraph H (switchCut ol.c S₁)).Adj j.1 mj := by
      rw [hopt_S1] at hmax_opt
      have hge2 : 2 ≤ (crossingGraph H (switchCut ol.c S₁)).degree j.1 := by
        have hbasic := (maxCut_basic_degree hmax_opt j.1).2.1 hjH3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbasic; omega
      by_contra hnot_c
      have hsub : (crossingGraph H (switchCut ol.c S₁)).neighborFinset j.1 ⊆ {g.1} := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz
        have hzH : z ∈ H.neighborFinset j.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hz.1
        rw [hj_nbH, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzH
        rcases hzH with rfl | rfl | rfl
        · exact (hz.2 hjh_nc1.2).elim
        · exact Finset.mem_singleton_self _
        · exact (hnot_c hz).elim
      have hle1 : (crossingGraph H (switchCut ol.c S₁)).degree j.1 ≤ 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans (by simp)
      omega
    have hmj_inS1 : mj ∈ S₁ := by
      rcases switchCut_crossingGraph_adj.mp hjmj_cross1 with ⟨_, hcr⟩ | ⟨hiff, _⟩
      · exact (hcr.2 hjmj_nc.2).elim
      · by_contra hnot; exact hj_notS1 (hiff.mpr hnot)
    have hmj_ne_p : mj ≠ ol.p := fun he => by
      have hj_in_pN : j.1 ∈ (noncrossingGraph H ol.c).neighborFinset ol.p :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ (he ▸ hjmj_nc))
      rw [ol.p_neighborFinset_N, Finset.mem_singleton] at hj_in_pN
      exact hj_ne_b hj_in_pN
    have hmj_inU : mj ∈ U := by
      dsimp [S₁] at hmj_inS1
      split_ifs at hmj_inS1
      · rcases Finset.mem_insert.mp hmj_inS1 with hmp | hmU
        · exact (hmj_ne_p hmp).elim
        · exact hmU
      · exact hmj_inS1
    have hmj_xy : mj = W.x.1 ∨ mj = W.y.1 := by
      simp only [U, ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hmj_inU
      rcases hmj_inU with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hhmj_v rfl).elim
      · exact (hhigh_no_nc u hu_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hjmj_nc)).elim
      · exact (hhigh_no_nc W.t W.ht_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hjmj_nc)).elim
      · exact (hhigh_no_nc W.s W.hs_hi _ ((noncrossingGraph H ol.c).symm.symm _ _ hjmj_nc)).elim
      · exact Or.inl rfl
      · exact (hm_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hjmj_nc)).elim
      · exact Or.inr rfl
    refine ⟨u, h, j, g, huW, hu_hi, htu, hsu, hNu, hh_root, hhj_ne, hhj, hj_deg2, hNh,
      ⟨C_h, hCh_eq, hCh_neW, hCh_neO⟩, hgh, hjg, hNj, hg_hi, ?_⟩
    rcases hmj_xy with hmx | hmy
    · exact Or.inl (hmx ▸ hjmj_nc)
    · exact Or.inr (hmy ▸ hjmj_nc)

/-- Step 3 (Main Theorem): No charged low component of `J = leafDeletedCrossingGraph H ol.c`
can be clean (disjoint from `{a, b}`). -/
private lemma step3_no_clean_triple (ol : OneLeafCtx ctx)
    {C : (lowSubgraph (leafDeletedCrossingGraph H ol.c)).ConnectedComponent}
    (hCh : IsChargedLowComp (leafDeletedCrossingGraph H ol.c) C)
    (hclean : ⟨ol.a, ol.a_not_leaf⟩ ∉ lowCompVerts (leafDeletedCrossingGraph H ol.c) C ∧
      ⟨ol.b, ol.b_not_leaf⟩ ∉ lowCompVerts (leafDeletedCrossingGraph H ol.c) C) :
    False := by
  obtain ⟨_, x, m, y, t, s, hxm_ne, hmy_ne, hxy_ne, hxm, hmy, hverts, hm_port, ht_hi, hs_hi,
    hNx, hNm, hNy⟩ := ol.step1_clean_comp_structure hCh hclean
  let W : ChargedTriple ol :=
    ⟨C, hCh, x, m, y, t, s, hxm_ne, hmy_ne, hxy_ne, hxm, hmy, hverts, ht_hi, hs_hi, hNx, hNm, hNy⟩
  have haW : ol.a ∉ W.vertsV := fun hm => hclean.1 (by
    rw [hverts]; simp only [ChargedTriple.vertsV, W, Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hm with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h)))
  have hbW : ol.b ∉ W.vertsV := fun hm => hclean.2 (by
    rw [hverts]; simp only [ChargedTriple.vertsV, W, Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hm with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h)))
  -- Apply Step 3(a) to `W` in `ol.c` to obtain root `h₁` with 2-vertex low comp `{h₁, j₁}`.
  obtain ⟨u₁, h₁, j₁, g₁, _, hu1_hi, _, _, _, hh1_root, hh1j1_ne, hh1j1, hj1_deg2, hNh1,
    ⟨Ch1, hCh1_eq, hCh1_neW, hCh1_neO⟩, _, _, _, _, hj1_mateW⟩ :=
    step3_clean_triple_requires_root_mate W hm_port haW hbW
  -- Now switch `W.vertsV = {x.1, m.1, y.1}` alone (`c' = switchCut ol.c W.vertsV`).
  have hmN0 : (noncrossingGraph H ol.c).degree m.1 = 0 := by
    have hmp : m.1 ≠ ol.p := (ol.not_leaf_iff m.1).mp m.2
    rcases (ol.deg_two_iff_pqr m.1).mp hm_port with h | h | h
    · exact (hmp h).elim
    · rw [h]; exact ol.q_deg_F.2
    · rw [h]; exact ol.r_deg_F.2
  have hm_no_nc : ∀ z, ¬ (noncrossingGraph H ol.c).Adj m.1 z := fun z hz => by
    have hpos : 0 < (noncrossingGraph H ol.c).degree m.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset _ _ _).mpr hz⟩
    omega
  have hnot_xy : ¬ H.Adj x.1 y.1 := not_adj_of_cliqueFree_three ctx.htf hxm.1 hmy.1
  have hxm_v : x.1 ≠ m.1 := fun h => hxm_ne (Subtype.ext h)
  have hmy_v : m.1 ≠ y.1 := fun h => hmy_ne (Subtype.ext h)
  have hxy_v : x.1 ≠ y.1 := fun h => hxy_ne (Subtype.ext h)
  have hpW : ol.p ∉ W.vertsV := by
    simp only [ChargedTriple.vertsV, W, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨((ol.not_leaf_iff _).mp x.2).symm, ((ol.not_leaf_iff _).mp m.2).symm,
      ((ol.not_leaf_iff _).mp y.2).symm⟩
  have hFW_ge2 : 2 ≤ edgeCountIn (crossingGraph H ol.c) W.vertsV := by
    have hcard : ({s(x.1, m.1), s(m.1, y.1)} : Finset (Sym2 V)).card = 2 :=
      Finset.card_pair (by simp [hxm_v, hxy_v, hmy_v])
    rw [← hcard]
    apply card_le_edgeCountIn
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact mk_mem_edgeCountIn_filter hxm (by simp [ChargedTriple.vertsV, W]) (by simp [ChargedTriple.vertsV, W])
    · exact mk_mem_edgeCountIn_filter hmy (by simp [ChargedTriple.vertsV, W]) (by simp [ChargedTriple.vertsV, W])
  have hNW_0 : edgeCountIn (noncrossingGraph H ol.c) W.vertsV = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    intro v₁ hv₁ v₂ hv₂ hnc
    simp only [ChargedTriple.vertsV, W, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
    rcases hv₁ with rfl | rfl | rfl
    · rcases hv₂ with rfl | rfl | rfl
      · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
      · exact hm_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
      · exact hnot_xy hnc.1
    · exact hm_no_nc v₂ hnc
    · rcases hv₂ with rfl | rfl | rfl
      · exact hnot_xy (H.symm.symm _ _ hnc.1)
      · exact hm_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
      · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
  have hmax' : IsMaxCut H (switchCut ol.c W.vertsV) := by
    have hopt_eq : ol.optRestoreCut W.vertsV = switchCut ol.c W.vertsV := by
      unfold optRestoreCut; simp [haW]
    rw [← hopt_eq]
    apply ol.optRestoreCut_isMaxCut hpW
    have hWle := W.effSlack_sum_le
    simp only [haW, hbW, false_and, or_self, ↓reduceIte] at hWle ⊢
    omega
  obtain ⟨hp_leaf', hpa', hpb'⟩ := ol.leaf_persists_of_avoid_pab hpW haW hbW
  suffices hmain : ∀ (ol' : OneLeafCtx ctx), ol'.c = switchCut ol.c W.vertsV → False from
    hmain (OneLeafCtx.mkOfLeaf ctx hmax' ⟨ol.p, hp_leaf'⟩) rfl
  intro ol' hol'_c
  have hol'_p : ol'.p = ol.p := by
    have hp_l : ol.p ∈ crossingLeaves H ol'.c := hol'_c ▸ hp_leaf'
    exact (Finset.mem_singleton.mp (ol'.hleaves ▸ hp_l)).symm
  have hol'_a : ol'.a = ol.a := by
    have ha_in : ol.a ∈ (crossingGraph H ol'.c).neighborFinset ol'.p :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hol'_p.symm ▸ hol'_c.symm ▸ hpa')
    rw [ol'.p_neighborFinset_F, Finset.mem_singleton] at ha_in; exact ha_in.symm
  have hol'_b : ol'.b = ol.b := by
    have hb_in : ol.b ∈ (noncrossingGraph H ol'.c).neighborFinset ol'.p :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hol'_p.symm ▸ hol'_c.symm ▸ hpb')
    rw [ol'.p_neighborFinset_N, Finset.mem_singleton] at hb_in; exact hb_in.symm
  -- Find the unique `N`-mates `mx, my` of `x, y` in `ol.c`.
  have hxH3 : H.degree x.1 = 3 := by
    rcases ctx.deg_two_or_three x.1 with h2 | h3
    · exact (ctx.ports_nonadj x.1 m.1 h2 hm_port hxm.1).elim
    · exact h3
  have hyH3 : H.degree y.1 = 3 := by
    rcases ctx.deg_two_or_three y.1 with h2 | h3
    · exact (ctx.ports_nonadj m.1 y.1 hm_port h2 hmy.1).elim
    · exact h3
  have hxa : x.1 ≠ ol.a := fun h => haW (by simp [ChargedTriple.vertsV, W, h])
  have hxb : x.1 ≠ ol.b := fun h => hbW (by simp [ChargedTriple.vertsV, W, h])
  have hya : y.1 ≠ ol.a := fun h => haW (by simp [ChargedTriple.vertsV, W, h])
  have hyb : y.1 ≠ ol.b := fun h => hbW (by simp [ChargedTriple.vertsV, W, h])
  have hxq : x.1 ≠ ol.q := fun h => by have := ol.q_deg_H; rw [← h] at this; omega
  have hxr : x.1 ≠ ol.r := fun h => by have := ol.r_deg_H; rw [← h] at this; omega
  have hyq : y.1 ≠ ol.q := fun h => by have := ol.q_deg_H; rw [← h] at this; omega
  have hyr : y.1 ≠ ol.r := fun h => by have := ol.r_deg_H; rw [← h] at this; omega
  obtain ⟨_, _, hxN1, _⟩ := ol.J_ord_low_props W.hdx hxa hxb hxq hxr
  obtain ⟨_, _, hyN1, _⟩ := ol.J_ord_low_props W.hdy hya hyb hyq hyr
  obtain ⟨mx, hmx_nc, hmx_uniq⟩ := exists_unique_neighbor_deg_one hxN1
  obtain ⟨my, hmy_nc, hmy_uniq⟩ := exists_unique_neighbor_deg_one hyN1
  have hmx_notW : mx ∉ W.vertsV := fun hm => by
    have : 1 ≤ edgeCountIn (noncrossingGraph H ol.c) W.vertsV := by
      rw [← Finset.card_singleton s(x.1, mx)]
      exact card_le_edgeCountIn (fun e he => by
        rw [Finset.mem_singleton] at he; subst he
        exact mk_mem_edgeCountIn_filter hmx_nc (by simp [ChargedTriple.vertsV, W]) hm)
    omega
  have hmy_notW : my ∉ W.vertsV := fun hm => by
    have : 1 ≤ edgeCountIn (noncrossingGraph H ol.c) W.vertsV := by
      rw [← Finset.card_singleton s(y.1, my)]
      exact card_le_edgeCountIn (fun e he => by
        rw [Finset.mem_singleton] at he; subst he
        exact mk_mem_edgeCountIn_filter hmy_nc (by simp [ChargedTriple.vertsV, W]) hm)
    omega
  have hmx_ne_p : mx ≠ ol.p := fun he => by
    have hx_in : x.1 ∈ (noncrossingGraph H ol.c).neighborFinset ol.p :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ (he ▸ hmx_nc))
    rw [ol.p_neighborFinset_N, Finset.mem_singleton] at hx_in; exact hxb hx_in
  have hmy_ne_p : my ≠ ol.p := fun he => by
    have hy_in : y.1 ∈ (noncrossingGraph H ol.c).neighborFinset ol.p :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ (he ▸ hmy_nc))
    rw [ol.p_neighborFinset_N, Finset.mem_singleton] at hy_in; exact hyb hy_in
  have hmx_not_leaf' : mx ∉ crossingLeaves H ol'.c := (ol'.not_leaf_iff mx).mpr (by rw [hol'_p]; exact hmx_ne_p)
  have hmy_not_leaf' : my ∉ crossingLeaves H ol'.c := (ol'.not_leaf_iff my).mpr (by rw [hol'_p]; exact hmy_ne_p)
  -- Show both `mx` and `my` have degree 3 in `J' = leafDeletedCrossingGraph H ol'.c`.
  have hmate_hi' : ∀ z : V, (hzW : z ∉ W.vertsV) → (hzL : z ∉ crossingLeaves H ol'.c) →
      ((noncrossingGraph H ol.c).Adj x.1 z ∨ (noncrossingGraph H ol.c).Adj y.1 z) →
      3 ≤ (leafDeletedCrossingGraph H ol'.c).degree ⟨z, hzL⟩ := by
    intro z hzW hzL hnc
    have hzp : z ≠ ol.p := by rw [← hol'_p]; exact (ol'.not_leaf_iff z).mp hzL
    have hza : z ≠ ol.a := fun he => by
      have ha0 := ol.a_deg.2.2
      have hpos : 0 < (noncrossingGraph H ol.c).degree ol.a := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        rcases hnc with hx | hy
        · exact Finset.card_pos.mpr ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ (he ▸ hx))⟩
        · exact Finset.card_pos.mpr ⟨y.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ (he ▸ hy))⟩
      omega
    have hzH3 : H.degree z = 3 := by
      rcases ctx.deg_two_or_three z with h2 | h3
      · exfalso
        have hz0 : (noncrossingGraph H ol.c).degree z = 0 := by
          rcases (ol.deg_two_iff_pqr z).mp h2 with h | h | h
          · exact (hzp h).elim
          · rw [h]; exact ol.q_deg_F.2
          · rw [h]; exact ol.r_deg_F.2
        have hpos : 0 < (noncrossingGraph H ol.c).degree z := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          rcases hnc with hx | hy
          · exact Finset.card_pos.mpr ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hx)⟩
          · exact Finset.card_pos.mpr ⟨y.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hy)⟩
        omega
      · exact h3
    -- `z` has `ol.c z = ol.c x.1 = ol.c y.1 ≠ ol.c m.1`, so `z` has NO crossing edge to `W.vertsV` in `ol.c`!
    have hcz : ol.c z = ol.c x.1 := by
      rcases hnc with hx | hy
      · exact hx.2.symm
      · exact hy.2.symm.trans W.colors.1.symm
    have hz_noF_W : ∀ w ∈ W.vertsV, ¬ (crossingGraph H ol.c).Adj z w := by
      intro w hw hzw
      simp only [ChargedTriple.vertsV, W, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hzw.2 hcz
      · have hz_not_leaf : z ∉ crossingLeaves H ol.c := (ol.not_leaf_iff z).mpr hzp
        have hz_in_m : (⟨z, hz_not_leaf⟩ : {v // v ∉ crossingLeaves H ol.c}) ∈
            (leafDeletedCrossingGraph H ol.c).neighborFinset m :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H ol.c).symm.symm _ _ hzw)
        rw [hNm, Finset.mem_insert, Finset.mem_singleton] at hz_in_m
        rcases hz_in_m with hzx | hzy
        · have hze : z = x.1 := Subtype.mk.inj hzx
          exact hzW (by simp [ChargedTriple.vertsV, W, hze])
        · have hze : z = y.1 := Subtype.mk.inj hzy
          exact hzW (by simp [ChargedTriple.vertsV, W, hze])
      · exact hzw.2 (hcz.trans W.colors.1)
    -- Therefore EVERY `H`-neighbor of `z` is crossing to `z` in `ol'.c`!
    have hN1 : (noncrossingGraph H ol.c).degree z = 1 := by
      have hpos : 1 ≤ (noncrossingGraph H ol.c).degree z := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        rcases hnc with hx | hy
        · exact Finset.card_pos.mpr ⟨x.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hx)⟩
        · exact Finset.card_pos.mpr ⟨y.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hy)⟩
      have hle1 : (noncrossingGraph H ol.c).degree z ≤ 1 := by
        have hbasic := (maxCut_basic_degree ol.hmax z).2.1 hzH3
        have hsum := degree_crossing_add_noncrossing H ol.c z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbasic; omega
      omega
    have hsub : H.neighborFinset z ⊆ (crossingGraph H ol'.c).neighborFinset z := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      by_cases hcol : ol.c z = ol.c w
      · have hzw_nc : (noncrossingGraph H ol.c).Adj z w := ⟨hw, hcol⟩
        obtain ⟨w0, _, hw0_uniq⟩ := exists_unique_neighbor_deg_one hN1
        have hw_eq_w0 : w = w0 := Finset.mem_singleton.mp (hw0_uniq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hzw_nc)
        have hw_inW : w ∈ W.vertsV := by
          rcases hnc with hx | hy
          · have hx_eq : x.1 = w0 := Finset.mem_singleton.mp (hw0_uniq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hx))
            rw [hw_eq_w0, ← hx_eq]; simp [ChargedTriple.vertsV, W]
          · have hy_eq : y.1 = w0 := Finset.mem_singleton.mp (hw0_uniq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hy))
            rw [hw_eq_w0, ← hy_eq]; simp [ChargedTriple.vertsV, W]
        rw [hol'_c]; exact switchCut_crossingGraph_adj.mpr (Or.inr ⟨by simp [hzW, hw_inW], hzw_nc⟩)
      · have hzw_cr : (crossingGraph H ol.c).Adj z w := ⟨hw, hcol⟩
        have hw_notW : w ∉ W.vertsV := fun hm => hz_noF_W w hm hzw_cr
        rw [hol'_c]; exact switchCut_crossingGraph_adj.mpr (Or.inl ⟨by simp [hzW, hw_notW], hzw_cr⟩)
    rw [ol'.J_deg_eq, if_neg (by rw [hol'_a]; exact hza), Nat.sub_zero,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hzH3] at hle
    exact hle
  have hmx_hi' : 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree ⟨mx, hmx_not_leaf'⟩ :=
    hmate_hi' mx hmx_notW hmx_not_leaf' (Or.inl hmx_nc)
  have hmy_hi' : 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree ⟨my, hmy_not_leaf'⟩ :=
    hmate_hi' my hmy_notW hmy_not_leaf' (Or.inr hmy_nc)
  -- Build the clean charged triple `W'` on `{x', m', y'}` in `ol'` with exterior high neighbors `mx', my'`.
  let x' : {v : V // v ∉ crossingLeaves H ol'.c} := ⟨x.1, (ol'.not_leaf_iff x.1).mpr (by rw [hol'_p]; exact (ol.not_leaf_iff x.1).mp x.2)⟩
  let m' : {v : V // v ∉ crossingLeaves H ol'.c} := ⟨m.1, (ol'.not_leaf_iff m.1).mpr (by rw [hol'_p]; exact (ol.not_leaf_iff m.1).mp m.2)⟩
  let y' : {v : V // v ∉ crossingLeaves H ol'.c} := ⟨y.1, (ol'.not_leaf_iff y.1).mpr (by rw [hol'_p]; exact (ol.not_leaf_iff y.1).mp y.2)⟩
  let mx' : {v : V // v ∉ crossingLeaves H ol'.c} := ⟨mx, hmx_not_leaf'⟩
  let my' : {v : V // v ∉ crossingLeaves H ol'.c} := ⟨my, hmy_not_leaf'⟩
  have ht_notW : t.1 ∉ W.vertsV := fun hm => W.ht_not_in_W (by
    simp only [ChargedTriple.vertsV, W, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h)))
  have hs_notW : s.1 ∉ W.vertsV := fun hm => W.hs_not_in_W (by
    simp only [ChargedTriple.vertsV, W, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h)))
  have hx_nbH : H.neighborFinset x.1 = {t.1, m.1, mx} := by
    have htm_v : t.1 ≠ m.1 := fun h => ht_notW (by simp [ChargedTriple.vertsV, W, h])
    have htmx_v : t.1 ≠ mx := fun h => by
      have hne : ol.c x.1 ≠ ol.c t.1 := W.hxt.2
      rw [h] at hne; exact hne hmx_nc.2
    have hmmx_v : m.1 ≠ mx := fun h => hmx_notW (by simp [ChargedTriple.vertsV, W, h])
    exact neighborFinset_eq_triple hxH3 htm_v htmx_v hmmx_v W.hxt.1 hxm.1 hmx_nc.1
  have hy_nbH : H.neighborFinset y.1 = {s.1, m.1, my} := by
    have hsm_v : s.1 ≠ m.1 := fun h => hs_notW (by simp [ChargedTriple.vertsV, W, h])
    have hsmy_v : s.1 ≠ my := fun h => by
      have hne : ol.c y.1 ≠ ol.c s.1 := W.hys.2
      rw [h] at hne; exact hne hmy_nc.2
    have hmmy_v : m.1 ≠ my := fun h => hmy_notW (by simp [ChargedTriple.vertsV, W, h])
    exact neighborFinset_eq_triple hyH3 hsm_v hsmy_v hmmy_v W.hys.1 (H.symm.symm _ _ hmy.1) hmy_nc.1
  have hm_nbH : H.neighborFinset m.1 = {x.1, y.1} :=
    neighborFinset_eq_pair hm_port hxy_v (H.symm.symm _ _ hxm.1) hmy.1
  have hxW : x.1 ∈ W.vertsV := by simp [ChargedTriple.vertsV, W]
  have hmW : m.1 ∈ W.vertsV := by simp [ChargedTriple.vertsV, W]
  have hyW : y.1 ∈ W.vertsV := by simp [ChargedTriple.vertsV, W]
  have hx't_nc' : (noncrossingGraph H ol'.c).Adj x.1 t.1 := by
    rw [hol'_c]; exact switchCut_noncrossingGraph_adj.mpr (Or.inr ⟨by simp [hxW, ht_notW], W.hxt⟩)
  have hy's_nc' : (noncrossingGraph H ol'.c).Adj y.1 s.1 := by
    rw [hol'_c]; exact switchCut_noncrossingGraph_adj.mpr (Or.inr ⟨by simp [hyW, hs_notW], W.hys⟩)
  have hx'm' : (leafDeletedCrossingGraph H ol'.c).Adj x' m' := by
    change (crossingGraph H ol'.c).Adj x.1 m.1; rw [hol'_c]
    exact switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_true hxW hmW, hxm⟩)
  have hm'y' : (leafDeletedCrossingGraph H ol'.c).Adj m' y' := by
    change (crossingGraph H ol'.c).Adj m.1 y.1; rw [hol'_c]
    exact switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_true hmW hyW, hmy⟩)
  have hx'mx' : (leafDeletedCrossingGraph H ol'.c).Adj x' mx' := by
    change (crossingGraph H ol'.c).Adj x.1 mx; rw [hol'_c]
    exact switchCut_crossingGraph_adj.mpr (Or.inr ⟨iff_of_true hxW hmx_notW, hmx_nc⟩)
  have hy'my' : (leafDeletedCrossingGraph H ol'.c).Adj y' my' := by
    change (crossingGraph H ol'.c).Adj y.1 my; rw [hol'_c]
    exact switchCut_crossingGraph_adj.mpr (Or.inr ⟨iff_of_true hyW hmy_notW, hmy_nc⟩)
  have hNx' : (leafDeletedCrossingGraph H ol'.c).neighborFinset x' = {mx', m'} := by
    ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hxz
      have hzH : z.1 ∈ H.neighborFinset x.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxz.1
      rw [hx_nbH, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzH
      rcases hzH with hzt | hzm | hzmx
      · have hne : ol'.c x.1 ≠ ol'.c z.1 := hxz.2
        rw [hzt] at hne; exact (hne hx't_nc'.2).elim
      · exact Or.inr (Subtype.ext hzm)
      · exact Or.inl (Subtype.ext hzmx)
    · rintro (rfl | rfl); exact hx'mx'; exact hx'm'
  have hNm' : (leafDeletedCrossingGraph H ol'.c).neighborFinset m' = {x', y'} := by
    ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hmz
      have hzH : z.1 ∈ H.neighborFinset m.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hmz.1
      rw [hm_nbH, Finset.mem_insert, Finset.mem_singleton] at hzH
      rcases hzH with hzx | hzy
      · exact Or.inl (Subtype.ext hzx)
      · exact Or.inr (Subtype.ext hzy)
    · rintro (rfl | rfl)
      · exact (leafDeletedCrossingGraph H ol'.c).symm.symm _ _ hx'm'
      · exact hm'y'
  have hNy' : (leafDeletedCrossingGraph H ol'.c).neighborFinset y' = {m', my'} := by
    ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hyz
      have hzH : z.1 ∈ H.neighborFinset y.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hyz.1
      rw [hy_nbH, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzH
      rcases hzH with hzs | hzm | hzmy
      · have hne : ol'.c y.1 ≠ ol'.c z.1 := hyz.2
        rw [hzs] at hne; exact (hne hy's_nc'.2).elim
      · exact Or.inl (Subtype.ext hzm)
      · exact Or.inr (Subtype.ext hzmy)
    · rintro (rfl | rfl)
      · exact (leafDeletedCrossingGraph H ol'.c).symm.symm _ _ hm'y'
      · exact hy'my'
  have hdx' : (leafDeletedCrossingGraph H ol'.c).degree x' = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNx', Finset.card_pair (fun h => hmx_notW (by simp [ChargedTriple.vertsV, W, Subtype.mk.inj h]))]
  have hdm' : (leafDeletedCrossingGraph H ol'.c).degree m' = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNm', Finset.card_pair (fun h => hxy_v (Subtype.mk.inj h))]
  have hdy' : (leafDeletedCrossingGraph H ol'.c).degree y' = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNy', Finset.card_pair (fun h => hmy_notW (by simp [ChargedTriple.vertsV, W, (Subtype.mk.inj h).symm]))]
  let C' := (lowSubgraph (leafDeletedCrossingGraph H ol'.c)).connectedComponentMk ⟨m', hdm'⟩
  have hm'_mem : m' ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) C' := (mem_lowCompVerts _ _ _).mpr ⟨hdm', rfl⟩
  have hx'_mem : x' ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) C' :=
    mem_lowCompVerts_of_adj hm'_mem ((leafDeletedCrossingGraph H ol'.c).symm.symm _ _ hx'm') hdx'
  have hy'_mem : y' ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) C' :=
    mem_lowCompVerts_of_adj hm'_mem hm'y' hdy'
  have hC'_verts : lowCompVerts (leafDeletedCrossingGraph H ol'.c) C' = {x', m', y'} := by
    apply Finset.Subset.antisymm
    · apply lowCompVerts_subset_of_closed hm'_mem (by simp)
      intro v hv w hvw hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl
      · have hwN : w ∈ (leafDeletedCrossingGraph H ol'.c).neighborFinset x' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
        rw [hNx', Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with rfl | rfl
        · change 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree mx' at hmx_hi'; omega
        · exact Or.inr (Or.inl rfl)
      · have hwN : w ∈ (leafDeletedCrossingGraph H ol'.c).neighborFinset m' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
        rw [hNm', Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      · have hwN : w ∈ (leafDeletedCrossingGraph H ol'.c).neighborFinset y' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
        rw [hNy', Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · change 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree my' at hmy_hi'; omega
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
  have hC'_ch : IsChargedLowComp (leafDeletedCrossingGraph H ol'.c) C' := by
    have hmp : m'.1 ≠ ol'.p := (ol'.not_leaf_iff m'.1).mp m'.2
    rcases (ol'.deg_two_iff_pqr m'.1).mp hm_port with h | h | h
    · exact (hmp h).elim
    · have : C' = ol'.compQ := lowCompVerts_eq_of_mem ((Subtype.ext h : m' = ⟨ol'.q, ol'.q_not_leaf⟩) ▸ hm'_mem) ol'.q_mem_compQ
      rw [this]; exact ol'.step1_two_charged_components.2.2.1
    · have : C' = ol'.compR := lowCompVerts_eq_of_mem ((Subtype.ext h : m' = ⟨ol'.r, ol'.r_not_leaf⟩) ▸ hm'_mem) ol'.r_mem_compR
      rw [this]; exact ol'.step1_two_charged_components.2.2.2.1
  let W' : ChargedTriple ol' :=
    ⟨C', hC'_ch, x', m', y', mx', my', fun h => hxm_v (Subtype.mk.inj h),
      fun h => hmy_v (Subtype.mk.inj h), fun h => hxy_v (Subtype.mk.inj h),
      hx'm', hm'y', hC'_verts, hmx_hi', hmy_hi', hNx', hNm', hNy'⟩
  have haW' : ol'.a ∉ W'.vertsV := by rw [hol'_a]; exact haW
  have hbW' : ol'.b ∉ W'.vertsV := by rw [hol'_b]; exact hbW
  -- Apply Step 3(a) to `W'` in `ol'` to get root `h₂ ∈ {a, b}` whose `J'`-neighbors `{u₂, j₂}` are both high in `J`!
  obtain ⟨u₂, h₂, j₂, _, _, hu2_hi', _, _, _, hh2_root', hh2j2_ne, hh2j2', hj2_deg2', hNh2', _, _, _, _, _, hj2_mateW'⟩ :=
    step3_clean_triple_requires_root_mate W' hm_port haW' hbW'
  have hh2_root : h₂.1 = ol.a ∨ h₂.1 = ol.b := by rw [← hol'_a, ← hol'_b]; exact hh2_root'
  -- `j₂.1` is `N'`-adjacent to `x.1` or `y.1`, hence `j₂.1 = t.1 ∨ j₂.1 = s.1`!
  have hj2_ts : j₂.1 = t.1 ∨ j₂.1 = s.1 := by
    rcases hj2_mateW' with hnx | hny
    · have hzH : j₂.1 ∈ H.neighborFinset x.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hnx.1)
      rw [hx_nbH, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzH
      rcases hzH with hjt | hjm | hjmx
      · exact Or.inl hjt
      · have hne : ol'.c x.1 ≠ ol'.c m.1 := hx'm'.2
        rw [← hjm] at hne; exact (hne hnx.2.symm).elim
      · have hne : ol'.c x.1 ≠ ol'.c mx := hx'mx'.2
        rw [← hjmx] at hne; exact (hne hnx.2.symm).elim
    · have hzH : j₂.1 ∈ H.neighborFinset y.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hny.1)
      rw [hy_nbH, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzH
      rcases hzH with hjs | hjm | hjmy
      · exact Or.inr hjs
      · have hne : ol'.c m.1 ≠ ol'.c y.1 := hm'y'.2
        rw [← hjm] at hne; exact (hne hny.2).elim
      · have hne : ol'.c y.1 ≠ ol'.c my := hy'my'.2
        rw [← hjmy] at hne; exact (hne hny.2.symm).elim
  -- Both `u₂` and `j₂` are outside `W.vertsV`, and `h₂ ∉ W.vertsV`, so both are `J`-neighbors of `h₂` AND high in `J`!
  have hh2_notW : h₂.1 ∉ W.vertsV := by rcases hh2_root with h | h <;> rw [h] <;> assumption
  have hu2_notW : u₂.1 ∉ W.vertsV := fun hm => by
    have : u₂ ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) C' := by
      rw [hC'_verts]; simp only [ChargedTriple.vertsV, W, Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    have := lowCompVerts_degree_eq_two this; omega
  have hj2_notW : j₂.1 ∉ W.vertsV := by rcases hj2_ts with h | h <;> rw [h] <;> assumption
  have hu2_not_leaf : u₂.1 ∉ crossingLeaves H ol.c := (ol.not_leaf_iff u₂.1).mpr (by rw [← hol'_p]; exact (ol'.not_leaf_iff u₂.1).mp u₂.2)
  have hh2_not_leaf : h₂.1 ∉ crossingLeaves H ol.c := (ol.not_leaf_iff h₂.1).mpr (by rw [← hol'_p]; exact (ol'.not_leaf_iff h₂.1).mp h₂.2)
  have hj2_not_leaf : j₂.1 ∉ crossingLeaves H ol.c := (ol.not_leaf_iff j₂.1).mpr (by rw [← hol'_p]; exact (ol'.not_leaf_iff j₂.1).mp j₂.2)
  have hh2u2' : (leafDeletedCrossingGraph H ol'.c).Adj h₂ u₂ :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp (by rw [hNh2']; simp)
  have hh2u2_J : (leafDeletedCrossingGraph H ol.c).Adj ⟨h₂.1, hh2_not_leaf⟩ ⟨u₂.1, hu2_not_leaf⟩ := by
    have hh2u2'' : (crossingGraph H (switchCut ol.c W.vertsV)).Adj h₂.1 u₂.1 := hol'_c ▸ hh2u2'
    rcases switchCut_crossingGraph_adj.mp hh2u2'' with ⟨_, hcr⟩ | ⟨hdiff, _⟩
    · exact hcr
    · exact (hh2_notW (hdiff.mpr hu2_notW)).elim
  have hh2j2_J : (leafDeletedCrossingGraph H ol.c).Adj ⟨h₂.1, hh2_not_leaf⟩ ⟨j₂.1, hj2_not_leaf⟩ := by
    have hh2j2'' : (crossingGraph H (switchCut ol.c W.vertsV)).Adj h₂.1 j₂.1 := hol'_c ▸ hh2j2'
    rcases switchCut_crossingGraph_adj.mp hh2j2'' with ⟨_, hcr⟩ | ⟨hdiff, _⟩
    · exact hcr
    · exact (hh2_notW (hdiff.mpr hj2_notW)).elim
  have hj2_hi_J : 3 ≤ (leafDeletedCrossingGraph H ol.c).degree ⟨j₂.1, hj2_not_leaf⟩ := by
    rcases hj2_ts with h | h
    · have : (⟨j₂.1, hj2_not_leaf⟩ : {v // v ∉ crossingLeaves H ol.c}) = t := Subtype.ext h
      rw [this]; exact ht_hi
    · have : (⟨j₂.1, hj2_not_leaf⟩ : {v // v ∉ crossingLeaves H ol.c}) = s := Subtype.ext h
      rw [this]; exact hs_hi
  -- Show `u₂` is also high in `J` (since `ol.c u₂.1 = ol.c j₂.1 ≠ ol.c x.1`, `u₂.1 ∉ {mx, my}`!).
  have hu2_hi_J : 3 ≤ (leafDeletedCrossingGraph H ol.c).degree ⟨u₂.1, hu2_not_leaf⟩ := by
    have hcu2 : ol.c u₂.1 = ol.c j₂.1 := bool_eq_of_ne_of_ne hh2u2_J.2.symm hh2j2_J.2.symm
    have hcj2 : ol.c j₂.1 ≠ ol.c x.1 := by
      rcases hj2_ts with h | h
      · rw [h, W.colors.2.1]; exact W.colors.2.2.2.symm
      · rw [h, W.colors.2.2.1]; exact W.colors.2.2.2.symm
    have hu2_ne_mx : u₂.1 ≠ mx := fun h => hcj2 (hcu2.symm.trans (h ▸ hmx_nc.2.symm))
    have hu2_ne_my : u₂.1 ≠ my := fun h => hcj2 (hcu2.symm.trans (h ▸ hmy_nc.2.symm.trans W.colors.1.symm))
    -- Every `F'`-neighbor of `u₂.1` is also an `F`-neighbor of `u₂.1`!
    have hsub : (crossingGraph H ol'.c).neighborFinset u₂.1 ⊆ (crossingGraph H ol.c).neighborFinset u₂.1 := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      have hw' : (crossingGraph H (switchCut ol.c W.vertsV)).Adj u₂.1 w := hol'_c ▸ hw
      rcases switchCut_crossingGraph_adj.mp hw' with ⟨_, hcr⟩ | ⟨hdiff, hnc⟩
      · exact hcr
      · exfalso
        have hwW : w ∈ W.vertsV := by
          by_contra hnot; exact hu2_notW (hdiff.mpr hnot)
        simp only [ChargedTriple.vertsV, W, Finset.mem_insert, Finset.mem_singleton] at hwW
        rcases hwW with rfl | rfl | rfl
        · have : u₂.1 ∈ (noncrossingGraph H ol.c).neighborFinset x.1 :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
          rw [hmx_uniq, Finset.mem_singleton] at this; exact hu2_ne_mx this
        · exact hm_no_nc _ ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
        · have : u₂.1 ∈ (noncrossingGraph H ol.c).neighborFinset y.1 :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
          rw [hmy_uniq, Finset.mem_singleton] at this; exact hu2_ne_my this
    have hu2_F'_3 := (ol'.J_high_props hu2_hi').2.2.1
    have hu2_ne_a' := (ol'.J_high_props hu2_hi').2.2.2.2.2.2.1
    rw [ol.J_deg_eq, if_neg (by rw [← hol'_a]; exact hu2_ne_a'), Nat.sub_zero,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hu2_F'_3] at hle; exact hle
  -- Therefore `h₂` is an isolated low vertex in `J` (`lowCompVerts J C_h₂ = {h₂}`)!
  have hh2_deg2_J : (leafDeletedCrossingGraph H ol.c).degree ⟨h₂.1, hh2_not_leaf⟩ = 2 := by
    rcases hh2_root with ha | hb
    · have : (⟨h₂.1, hh2_not_leaf⟩ : {v // v ∉ crossingLeaves H ol.c}) = ⟨ol.a, ol.a_not_leaf⟩ := Subtype.ext ha
      rw [this]; exact ol.J_deg_a
    · have : (⟨h₂.1, hh2_not_leaf⟩ : {v // v ∉ crossingLeaves H ol.c}) = ⟨ol.b, ol.b_not_leaf⟩ := Subtype.ext hb
      rw [this]; exact ol.J_deg_b
  have hu2j2_ne_J : (⟨u₂.1, hu2_not_leaf⟩ : {v // v ∉ crossingLeaves H ol.c}) ≠ ⟨j₂.1, hj2_not_leaf⟩ := by
    intro he
    have hu2_eq_j2 : u₂ = j₂ := Subtype.ext (Subtype.mk.inj he)
    rw [hu2_eq_j2] at hu2_hi'; omega
  have hNh2_J : (leafDeletedCrossingGraph H ol.c).neighborFinset ⟨h₂.1, hh2_not_leaf⟩ =
      {⟨u₂.1, hu2_not_leaf⟩, ⟨j₂.1, hj2_not_leaf⟩} :=
    neighborFinset_eq_pair hh2_deg2_J hu2j2_ne_J hh2u2_J hh2j2_J
  let Ch2 := (lowSubgraph (leafDeletedCrossingGraph H ol.c)).connectedComponentMk ⟨⟨h₂.1, hh2_not_leaf⟩, hh2_deg2_J⟩
  have hh2_mem_Ch2 : ⟨h₂.1, hh2_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) Ch2 :=
    (mem_lowCompVerts _ _ _).mpr ⟨hh2_deg2_J, rfl⟩
  have hCh2_eq : lowCompVerts (leafDeletedCrossingGraph H ol.c) Ch2 = {⟨h₂.1, hh2_not_leaf⟩} := by
    apply lowComp_singleton_eq hh2_mem_Ch2
    intro w hw
    have hwN : w ∈ (leafDeletedCrossingGraph H ol.c).neighborFinset ⟨h₂.1, hh2_not_leaf⟩ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hw
    rw [hNh2_J, Finset.mem_insert, Finset.mem_singleton] at hwN
    rcases hwN with rfl | rfl <;> omega
  -- `h₁ ≠ h₂` (since `|Ch1| = 2 ≠ 1 = |Ch2|`), so `{h₁.1, h₂.1} = {ol.a, ol.b}` and `W.otherCharged` is ALSO clean!
  have hh1_ne_h2 : h₁.1 ≠ h₂.1 := by
    intro heq
    have hh1_mem_Ch1 : h₁ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) Ch1 := by rw [hCh1_eq]; simp
    have hCeq : Ch1 = Ch2 := lowCompVerts_eq_of_mem ((Subtype.ext heq : h₁ = ⟨h₂.1, hh2_not_leaf⟩) ▸ hh1_mem_Ch1) hh2_mem_Ch2
    have h1 : (lowCompVerts (leafDeletedCrossingGraph H ol.c) Ch1).card = 2 := by
      rw [hCh1_eq, Finset.card_pair hh1j1_ne]
    rw [hCeq, hCh2_eq, Finset.card_singleton] at h1; omega
  have hO_clean : ⟨ol.a, ol.a_not_leaf⟩ ∉ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged ∧
      ⟨ol.b, ol.b_not_leaf⟩ ∉ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged := by
    have hCh2_neO : Ch2 ≠ W.otherCharged := fun he => by
      have hge3 := card_ge_three_of_isChargedLowComp W.otherCharged_isCharged
      rw [← he, hCh2_eq, Finset.card_singleton] at hge3; omega
    have hh1_notO : h₁ ∉ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged := fun hm =>
      hCh1_neO (lowCompVerts_eq_of_mem (by rw [hCh1_eq]; simp) hm)
    have hh2_notO : ⟨h₂.1, hh2_not_leaf⟩ ∉ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged := fun hm =>
      hCh2_neO (lowCompVerts_eq_of_mem hh2_mem_Ch2 hm)
    rcases hh1_root with h1a | h1b <;> rcases hh2_root with h2a | h2b
    · exact (hh1_ne_h2 (h1a.trans h2a.symm)).elim
    · exact ⟨(Subtype.ext h1a : h₁ = ⟨ol.a, ol.a_not_leaf⟩) ▸ hh1_notO,
        (Subtype.ext h2b : (⟨h₂.1, hh2_not_leaf⟩ : {v // v ∉ crossingLeaves H ol.c}) = ⟨ol.b, ol.b_not_leaf⟩) ▸ hh2_notO⟩
    · exact ⟨(Subtype.ext h2a : (⟨h₂.1, hh2_not_leaf⟩ : {v // v ∉ crossingLeaves H ol.c}) = ⟨ol.a, ol.a_not_leaf⟩) ▸ hh2_notO,
        (Subtype.ext h1b : h₁ = ⟨ol.b, ol.b_not_leaf⟩) ▸ hh1_notO⟩
    · exact (hh1_ne_h2 (h1b.trans h2b.symm)).elim
  -- Apply Step 3(a) to `W.otherCharged`!
  obtain ⟨_, x₂, m₂, y₂, t₂, s₂, hxm2_ne, hmy2_ne, hxy2_ne, hxm2, hmy2, hverts2, hm2_port, ht2_hi, hs2_hi,
    hNx2, hNm2, hNy2⟩ := ol.step1_clean_comp_structure W.otherCharged_isCharged hO_clean
  let W₂ : ChargedTriple ol :=
    ⟨W.otherCharged, W.otherCharged_isCharged, x₂, m₂, y₂, t₂, s₂, hxm2_ne, hmy2_ne, hxy2_ne,
      hxm2, hmy2, hverts2, ht2_hi, hs2_hi, hNx2, hNm2, hNy2⟩
  have haW2 : ol.a ∉ W₂.vertsV := fun hm => hO_clean.1 (by
    rw [hverts2]; simp only [ChargedTriple.vertsV, W₂, Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hm with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h)))
  have hbW2 : ol.b ∉ W₂.vertsV := fun hm => hO_clean.2 (by
    rw [hverts2]; simp only [ChargedTriple.vertsV, W₂, Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hm with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h)))
  obtain ⟨_, h₃, j₃, _, _, _, _, _, _, hh3_root, _, hh3j3, hj3_deg2, _, _, _, _, _, _, hj3_mateW2⟩ :=
    step3_clean_triple_requires_root_mate W₂ hm2_port haW2 hbW2
  -- `h₃` cannot be `h₂` (which has no low `J`-neighbors), so `h₃ = h₁` and `j₃ = j₁`.
  have hh3_ne_h2 : h₃.1 ≠ h₂.1 := by
    intro heq
    have hj3_in : j₃ ∈ (leafDeletedCrossingGraph H ol.c).neighborFinset ⟨h₂.1, hh2_not_leaf⟩ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ((Subtype.ext heq : h₃ = ⟨h₂.1, hh2_not_leaf⟩) ▸ hh3j3)
    rw [hNh2_J, Finset.mem_insert, Finset.mem_singleton] at hj3_in
    rcases hj3_in with rfl | rfl <;> omega
  have hh3_eq_h1 : h₃ = h₁ := by
    apply Subtype.ext
    rcases hh1_root with h1a | h1b <;> rcases hh2_root with h2a | h2b <;> rcases hh3_root with h3a | h3b
    · exact (hh1_ne_h2 (h1a.trans h2a.symm)).elim
    · exact (hh1_ne_h2 (h1a.trans h2a.symm)).elim
    · exact h3a.trans h1a.symm
    · exact (hh3_ne_h2 (h3b.trans h2b.symm)).elim
    · exact (hh3_ne_h2 (h3a.trans h2a.symm)).elim
    · exact h3b.trans h1b.symm
    · exact (hh1_ne_h2 (h1b.trans h2b.symm)).elim
    · exact (hh1_ne_h2 (h1b.trans h2b.symm)).elim
  have hj3_eq_j1 : j₃ = j₁ := by
    have hj3_in : j₃ ∈ (leafDeletedCrossingGraph H ol.c).neighborFinset h₁ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hh3_eq_h1 ▸ hh3j3)
    rw [hNh1, Finset.mem_insert, Finset.mem_singleton] at hj3_in
    rcases hj3_in with rfl | rfl
    · omega
    · rfl
  -- Now `j₁` has `N`-degree `≤ 1`, so its `N`-neighbor in `W.vertsV` must equal its `N`-neighbor in `W₂.vertsV`,
  -- contradicting `W.C ≠ W.otherCharged = W₂.C`!
  rw [hj3_eq_j1] at hj3_mateW2
  have hj1_Nle1 : (noncrossingGraph H ol.c).degree j₁.1 ≤ 1 := by
    have hsum := degree_crossing_add_noncrossing H ol.c j₁.1
    have hle := (maxCut_basic_degree ol.hmax j₁.1).1
    have hsub := ctx.subcubic j₁.1
    omega
  have huniq : ∀ w₁ w₂, (noncrossingGraph H ol.c).Adj j₁.1 w₁ →
      (noncrossingGraph H ol.c).Adj j₁.1 w₂ → w₁ = w₂ := by
    intro w₁ w₂ h1 h2
    have hpos : 1 ≤ (noncrossingGraph H ol.c).degree j₁.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w₁, (SimpleGraph.mem_neighborFinset _ _ _).mpr h1⟩
    obtain ⟨w0, _, hw0⟩ := exists_unique_neighbor_deg_one (by omega : (noncrossingGraph H ol.c).degree j₁.1 = 1)
    have e1 : w₁ = w0 := Finset.mem_singleton.mp (hw0 ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr h1)
    have e2 : w₂ = w0 := Finset.mem_singleton.mp (hw0 ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr h2)
    exact e1.trans e2.symm
  have hdisj := lowCompVerts_disjoint (G := leafDeletedCrossingGraph H ol.c) W.otherCharged_ne.symm
  rcases hj1_mateW with hmW | hmW <;> rcases hj3_mateW2 with hmO | hmO
  · have he : W.x = x₂ := Subtype.ext (huniq x.1 x₂.1 hmW hmO)
    exact Finset.disjoint_left.mp hdisj W.hx_mem (by rw [hverts2, he]; simp)
  · have he : W.x = y₂ := Subtype.ext (huniq x.1 y₂.1 hmW hmO)
    exact Finset.disjoint_left.mp hdisj W.hx_mem (by rw [hverts2, he]; simp)
  · have he : W.y = x₂ := Subtype.ext (huniq y.1 x₂.1 hmW hmO)
    exact Finset.disjoint_left.mp hdisj W.hy_mem (by rw [hverts2, he]; simp)
  · have he : W.y = y₂ := Subtype.ext (huniq y.1 y₂.1 hmW hmO)
    exact Finset.disjoint_left.mp hdisj W.hy_mem (by rw [hverts2, he]; simp)

end OneLeafCtx

/-! ## Section 5: Step 4 — Two Rooted Triples, Neither Port at an End -/

namespace OneLeafCtx

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
variable {k : ℕ} {ctx : LeafCtx H k}

/-- Reverse the orientation of a charged triple `x - m - y` (with exterior high neighbors `t, s`)
to `y - m - x` (with exterior high neighbors `s, t`). -/
private def ChargedTriple.reverse {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    ChargedTriple ol where
  C := W.C
  hCh := W.hCh
  x := W.y
  m := W.m
  y := W.x
  t := W.s
  s := W.t
  hxm_ne := W.hmy_ne.symm
  hmy_ne := W.hxm_ne.symm
  hxy_ne := W.hxy_ne.symm
  hxm := (leafDeletedCrossingGraph H ol.c).symm.symm _ _ W.hmy
  hmy := (leafDeletedCrossingGraph H ol.c).symm.symm _ _ W.hxm
  hverts := by
    rw [W.hverts]; ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  ht_hi := W.hs_hi
  hs_hi := W.ht_hi
  hNx := by rw [W.hNy, Finset.pair_comm]
  hNm := by rw [W.hNm, Finset.pair_comm]
  hNy := by rw [W.hNx, Finset.pair_comm]

/-- Step 4(a): By Step 3 (no clean charged component), BOTH charged low components of
`J = F - p` have order 3, one containing `a` (and not `b`) and the other containing `b`
(and not `a`). -/
private lemma step4_both_rooted_triples (ol : OneLeafCtx ctx)
    {C : (lowSubgraph (leafDeletedCrossingGraph H ol.c)).ConnectedComponent}
    (hCh : IsChargedLowComp (leafDeletedCrossingGraph H ol.c) C) :
    (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card = 3 ∧
    ((⟨ol.a, ol.a_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C ∧
      ⟨ol.b, ol.b_not_leaf⟩ ∉ lowCompVerts (leafDeletedCrossingGraph H ol.c) C) ∨
     (⟨ol.b, ol.b_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C ∧
      ⟨ol.a, ol.a_not_leaf⟩ ∉ lowCompVerts (leafDeletedCrossingGraph H ol.c) C)) := by
  classical
  have hge3 := card_ge_three_of_isChargedLowComp hCh
  have hle4 := ol.step1_lowComp_card_le_four C
  have htwo := ol.step1_two_charged_components
  -- Identify the other charged component `C'` distinct from `C`.
  have hC_eq : C = ol.compQ ∨ C = ol.compR := (htwo.2.2.2.2.1 C).mp hCh
  let C' := if C = ol.compQ then ol.compR else ol.compQ
  have hC'_ne : C' ≠ C := by
    dsimp [C']; rcases hC_eq with rfl | rfl
    · rw [if_pos rfl]; exact htwo.2.1.symm
    · rw [if_neg htwo.2.1.symm]; exact htwo.2.1
  have hC'_ch : IsChargedLowComp (leafDeletedCrossingGraph H ol.c) C' := by
    dsimp [C']; split_ifs
    · exact htwo.2.2.2.1
    · exact htwo.2.2.1
  have hdisj := lowCompVerts_disjoint (G := leafDeletedCrossingGraph H ol.c) hC'_ne
  -- Neither `C` nor `C'` can be clean (`step3_no_clean_triple`), so `C` cannot contain both `a` and `b`.
  have hnot_both : ¬ (⟨ol.a, ol.a_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C ∧
      ⟨ol.b, ol.b_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C) := by
    rintro ⟨haC, hbC⟩
    exact ol.step3_no_clean_triple hC'_ch
      ⟨Finset.disjoint_right.mp hdisj haC, Finset.disjoint_right.mp hdisj hbC⟩
  have hcard3 : (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card = 3 := by
    by_contra hne3
    have hcard4 : (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card = 4 := by omega
    obtain ⟨_, f, _, _, hf_inj, hf_mem, hf_adj, _, _, _, _, _⟩ :=
      lowComp_is_path ol.J_connected ol.J_min_deg ol.J_exists_high C
    let i0 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨0, by omega⟩
    let i1 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨1, by omega⟩
    let i2 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨2, by omega⟩
    let i3 : Fin (lowCompVerts (leafDeletedCrossingGraph H ol.c) C).card := ⟨3, by omega⟩
    have hm0 : f i0 ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := (hf_mem _).mpr ⟨i0, rfl⟩
    have hm1 : f i1 ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := (hf_mem _).mpr ⟨i1, rfl⟩
    have hm2 : f i2 ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := (hf_mem _).mpr ⟨i2, rfl⟩
    have hm3 : f i3 ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C := (hf_mem _).mpr ⟨i3, rfl⟩
    have hroots := ol.step1_four_path_has_both_roots
      (fun h => by have := congrArg Fin.val (hf_inj h); dsimp [i0, i2] at this; omega)
      (fun h => by have := congrArg Fin.val (hf_inj h); dsimp [i0, i3] at this; omega)
      (fun h => by have := congrArg Fin.val (hf_inj h); dsimp [i1, i3] at this; omega)
      ((hf_adj i0 i1).mpr (Or.inl rfl))
      ((hf_adj i1 i2).mpr (Or.inl rfl))
      ((hf_adj i2 i3).mpr (Or.inl rfl))
      (lowCompVerts_degree_eq_two hm0) (lowCompVerts_degree_eq_two hm1)
      (lowCompVerts_degree_eq_two hm2) (lowCompVerts_degree_eq_two hm3)
    rcases hroots with ⟨h0a, h3b⟩ | ⟨h0b, h3a⟩
    · exact hnot_both ⟨(Subtype.ext h0a : f i0 = ⟨ol.a, ol.a_not_leaf⟩) ▸ hm0,
        (Subtype.ext h3b : f i3 = ⟨ol.b, ol.b_not_leaf⟩) ▸ hm3⟩
    · exact hnot_both ⟨(Subtype.ext h3a : f i3 = ⟨ol.a, ol.a_not_leaf⟩) ▸ hm3,
        (Subtype.ext h0b : f i0 = ⟨ol.b, ol.b_not_leaf⟩) ▸ hm0⟩
  refine ⟨hcard3, ?_⟩
  by_cases haC : ⟨ol.a, ol.a_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C
  · exact Or.inl ⟨haC, fun hbC => hnot_both ⟨haC, hbC⟩⟩
  · by_cases hbC : ⟨ol.b, ol.b_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) C
    · exact Or.inr ⟨hbC, haC⟩
    · exact (ol.step3_no_clean_triple hCh ⟨haC, hbC⟩).elim

/-- Every `ChargedTriple` automatically satisfies `RootSep` after Step 3. -/
private lemma ChargedTriple.rootSep_of_step4 {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    W.RootSep := by
  have hW := ol.step4_both_rooted_triples W.hCh
  have hO := ol.step4_both_rooted_triples W.otherCharged_isCharged
  have hdisj := lowCompVerts_disjoint (G := leafDeletedCrossingGraph H ol.c) W.otherCharged_ne.symm
  have hmem_iff : ∀ z : {v : V // v ∉ crossingLeaves H ol.c},
      z.1 ∈ W.vertsV ↔ z ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.C := by
    intro z; rw [W.hverts]; unfold ChargedTriple.vertsV
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (h | h | h); exact Or.inl (Subtype.ext h); exact Or.inr (Or.inl (Subtype.ext h)); exact Or.inr (Or.inr (Subtype.ext h)),
      by rintro (rfl | rfl | rfl) <;> simp⟩
  constructor
  · intro haW
    have haC : ⟨ol.a, ol.a_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.C :=
      (hmem_iff _).mp haW
    have hbC : ⟨ol.b, ol.b_not_leaf⟩ ∉ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.C := by
      rcases hW.2 with ⟨_, hb⟩ | ⟨_, ha⟩; exact hb; exact (ha haC).elim
    refine ⟨fun hbW => hbC ((hmem_iff _).mp hbW), ?_⟩
    rcases hO.2 with ⟨haO, _⟩ | ⟨hbO, _⟩
    · exact (Finset.disjoint_left.mp hdisj haC haO).elim
    · exact hbO
  · intro hbW
    have hbC : ⟨ol.b, ol.b_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.C :=
      (hmem_iff _).mp hbW
    have haC : ⟨ol.a, ol.a_not_leaf⟩ ∉ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.C := by
      rcases hW.2 with ⟨_, hb⟩ | ⟨_, ha⟩; exact (hb hbC).elim; exact ha
    refine ⟨fun haW => haC ((hmem_iff _).mp haW), ?_⟩
    rcases hO.2 with ⟨haO, _⟩ | ⟨hbO, _⟩
    · exact haO
    · exact (Finset.disjoint_left.mp hdisj hbC hbO).elim

/-- Step 4(b-i): Build the new charged triple `W₁'` on `{ol.p, W.m, W.y}` in `ol'` with exterior
high neighbors `{r₂, d}` (parameterized over `ol'` so `mkOfLeaf` never unfolds). -/
private lemma step4_build_W1' {ol ol' : OneLeafCtx ctx} (W : ChargedTriple ol)
    {r₁ r₂ d : V} {o : {v : V // v ∉ crossingLeaves H ol.c}} {S : Finset V}
    (hr12_cases : (r₁ = ol.a ∧ r₂ = ol.b) ∨ (r₁ = ol.b ∧ r₂ = ol.a))
    (hr1_ne_r2 : r₁ ≠ r₂)
    (hr1_my : r₁ = W.m.1 ∨ r₁ = W.y.1)
    (ho_def : o = if r₁ = W.m.1 then W.y else W.m)
    (hoH3 : H.degree o.1 = 3)
    (hod_nc : (noncrossingGraph H ol.c).Adj o.1 d)
    (hm_in_S : W.m.1 ∈ S) (hy_in_S : W.y.1 ∈ S) (ho_in_S : o.1 ∈ S)
    (hs_not_S : W.s.1 ∉ S) (hd_not_S : d ∉ S)
    (hol'_c : ol'.c = switchCut ol.c S) (hol'_p : ol'.p = W.x.1)
    (hpr1_cr' : (crossingGraph H ol'.c).Adj ol.p r₁)
    (hpr2_cr' : (crossingGraph H ol'.c).Adj ol.p r₂)
    (hp_nbH_r12 : H.neighborFinset ol.p = {r₁, r₂})
    (hd_ne_r1 : d ≠ r₁) (hd_ne_x : d ≠ W.x.1)
    (hd_not_leaf : d ∉ crossingLeaves H ol.c)
    (hd_not_leaf' : d ∉ crossingLeaves H ol'.c)
    (hd_deg2_J : (leafDeletedCrossingGraph H ol.c).degree ⟨d, hd_not_leaf⟩ = 2)
    (hd_hi' : 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree ⟨d, hd_not_leaf'⟩)
    (hr2_not_leaf' : r₂ ∉ crossingLeaves H ol'.c)
    (hr2_hi' : 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree ⟨r₂, hr2_not_leaf'⟩) :
    ∃ W₁' : ChargedTriple ol',
      W₁'.vertsV = {ol.p, W.m.1, W.y.1} ∧
      ((W₁'.t = ⟨r₂, hr2_not_leaf'⟩ ∧ W₁'.s = ⟨d, hd_not_leaf'⟩) ∨
       (W₁'.t = ⟨d, hd_not_leaf'⟩ ∧ W₁'.s = ⟨r₂, hr2_not_leaf'⟩)) := by
  classical
  have hxm_v : W.x.1 ≠ W.m.1 := fun h => W.hxm_ne (Subtype.ext h)
  have hmy_v : W.m.1 ≠ W.y.1 := fun h => W.hmy_ne (Subtype.ext h)
  have hxy_v : W.x.1 ≠ W.y.1 := fun h => W.hxy_ne (Subtype.ext h)
  have hp_not_leaf' : ol.p ∉ crossingLeaves H ol'.c :=
    (ol'.not_leaf_iff ol.p).mpr (by rw [hol'_p]; exact ((ol.not_leaf_iff _).mp W.x.2).symm)
  have hm_not_leaf' : W.m.1 ∉ crossingLeaves H ol'.c :=
    (ol'.not_leaf_iff W.m.1).mpr (by rw [hol'_p]; exact hxm_v.symm)
  have hy_not_leaf' : W.y.1 ∉ crossingLeaves H ol'.c :=
    (ol'.not_leaf_iff W.y.1).mpr (by rw [hol'_p]; exact hxy_v.symm)
  have hr1_not_leaf' : r₁ ∉ crossingLeaves H ol'.c := by
    rcases hr1_my with h | h <;> rw [h]; exact hm_not_leaf'; exact hy_not_leaf'
  let p' : {v : V // v ∉ crossingLeaves H ol'.c} := ⟨ol.p, hp_not_leaf'⟩
  let m' : {v : V // v ∉ crossingLeaves H ol'.c} := ⟨W.m.1, hm_not_leaf'⟩
  let y' : {v : V // v ∉ crossingLeaves H ol'.c} := ⟨W.y.1, hy_not_leaf'⟩
  let d' : {v : V // v ∉ crossingLeaves H ol'.c} := ⟨d, hd_not_leaf'⟩
  let r₂' : {v : V // v ∉ crossingLeaves H ol'.c} := ⟨r₂, hr2_not_leaf'⟩
  have hmy' : (leafDeletedCrossingGraph H ol'.c).Adj m' y' := by
    change (crossingGraph H ol'.c).Adj W.m.1 W.y.1
    rw [hol'_c]; exact switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_true hm_in_S hy_in_S, W.hmy⟩)
  have hys_nc' : (noncrossingGraph H ol'.c).Adj W.y.1 W.s.1 := by
    rw [hol'_c]; exact switchCut_noncrossingGraph_adj.mpr (Or.inr ⟨iff_of_true hy_in_S hs_not_S, W.hys⟩)
  have hod_cr' : (crossingGraph H ol'.c).Adj o.1 d := by
    rw [hol'_c]; exact switchCut_crossingGraph_adj.mpr (Or.inr ⟨iff_of_true ho_in_S hd_not_S, hod_nc⟩)
  have hNp' : (leafDeletedCrossingGraph H ol'.c).neighborFinset p' = {r₂', ⟨r₁, hr1_not_leaf'⟩} := by
    ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hpz
      have hzH : z.1 ∈ H.neighborFinset ol.p := (SimpleGraph.mem_neighborFinset _ _ _).mpr hpz.1
      rw [hp_nbH_r12, Finset.mem_insert, Finset.mem_singleton] at hzH
      rcases hzH with hz1 | hz2
      · exact Or.inr (Subtype.ext hz1)
      · exact Or.inl (Subtype.ext hz2)
    · rintro (rfl | rfl)
      · exact hpr2_cr'
      · exact hpr1_cr'
  have hdp' : (leafDeletedCrossingGraph H ol'.c).degree p' = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hNp', Finset.card_pair (fun h => hr1_ne_r2 (Subtype.mk.inj h).symm)]
  have hpm_ne : p' ≠ m' := fun h => ((ol.not_leaf_iff _).mp W.m.2) (Subtype.mk.inj h).symm
  have hpy_ne : p' ≠ y' := fun h => ((ol.not_leaf_iff _).mp W.y.2) (Subtype.mk.inj h).symm
  have hmy'_ne : m' ≠ y' := fun h => hmy_v (Subtype.mk.inj h)
  have hms_v : W.m.1 ≠ W.s.1 := fun h => W.hs_not_in_W (by have : W.s = W.m := Subtype.ext h.symm; simp [this])
  rcases hr1_my with hmr | hyr
  · -- Case 1: `r₁ = W.m.1`, `o = W.y`. Path `p' - m' - y'` with exterior high `r₂', d'`.
    have ho_eq : o = W.y := by rw [ho_def, if_pos hmr]
    have hpm' : (leafDeletedCrossingGraph H ol'.c).Adj p' m' := by
      change (crossingGraph H ol'.c).Adj ol.p W.m.1; rw [← hmr]; exact hpr1_cr'
    have hyd' : (leafDeletedCrossingGraph H ol'.c).Adj y' d' := by
      change (crossingGraph H ol'.c).Adj W.y.1 d; rw [← ho_eq]; exact hod_cr'
    have hm_nbH : H.neighborFinset W.m.1 = {W.x.1, W.y.1, ol.p} := by
      have hmH3 : H.degree W.m.1 = 3 := by
        rcases hr12_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [← hmr, h1]; exact ol.a_deg.1; exact ol.b_deg.1
      have hmp_adj : H.Adj W.m.1 ol.p := by rw [← hmr]; exact H.symm.symm _ _ hpr1_cr'.1
      exact neighborFinset_eq_triple hmH3 hxy_v ((ol.not_leaf_iff _).mp W.x.2) ((ol.not_leaf_iff _).mp W.y.2)
        (H.symm.symm _ _ W.hxm.1) W.hmy.1 hmp_adj
    have hy_nbH : H.neighborFinset W.y.1 = {W.m.1, W.s.1, d} := by
      have hmd_v : W.m.1 ≠ d := fun h => hd_ne_r1 (h.symm.trans hmr.symm)
      have hsd_v : W.s.1 ≠ d := fun h => by
        have := W.hs_hi; have he : (⟨d, hd_not_leaf⟩ : {v : V // v ∉ crossingLeaves H ol.c}) = W.s := Subtype.ext h.symm
        rw [← he] at this; omega
      exact neighborFinset_eq_triple (ho_eq ▸ hoH3) hms_v hmd_v hsd_v
        (H.symm.symm _ _ W.hmy.1) W.hys.1 (ho_eq ▸ hod_nc.1)
    have hNm' : (leafDeletedCrossingGraph H ol'.c).neighborFinset m' = {p', y'} := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hmz
        have hzH : z.1 ∈ H.neighborFinset W.m.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hmz.1
        rw [hm_nbH, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzH
        rcases hzH with hzx | hzy | hzp
        · exact (((ol'.not_leaf_iff _).mp z.2) (by rw [hol'_p]; exact hzx)).elim
        · exact Or.inr (Subtype.ext hzy)
        · exact Or.inl (Subtype.ext hzp)
      · rintro (rfl | rfl)
        · exact (leafDeletedCrossingGraph H ol'.c).symm.symm _ _ hpm'
        · exact hmy'
    have hNy' : (leafDeletedCrossingGraph H ol'.c).neighborFinset y' = {m', d'} := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hyz
        have hzH : z.1 ∈ H.neighborFinset W.y.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hyz.1
        rw [hy_nbH, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzH
        rcases hzH with hzm | hzs | hzd
        · exact Or.inl (Subtype.ext hzm)
        · have hne : ol'.c W.y.1 ≠ ol'.c z.1 := hyz.2
          rw [hzs] at hne; exact (hne hys_nc'.2).elim
        · exact Or.inr (Subtype.ext hzd)
      · rintro (rfl | rfl)
        · exact (leafDeletedCrossingGraph H ol'.c).symm.symm _ _ hmy'
        · exact hyd'
    have hNp'1 : (leafDeletedCrossingGraph H ol'.c).neighborFinset p' = {r₂', m'} := by
      have he : (⟨r₁, hr1_not_leaf'⟩ : {v : V // v ∉ crossingLeaves H ol'.c}) = m' := Subtype.ext hmr
      rw [hNp', he]
    have hdm' : (leafDeletedCrossingGraph H ol'.c).degree m' = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hNm', Finset.card_pair hpy_ne]
    have hdy' : (leafDeletedCrossingGraph H ol'.c).degree y' = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hNy', Finset.card_pair (fun h => hd_ne_r1 ((Subtype.mk.inj h).symm.trans hmr.symm))]
    let C1' := (lowSubgraph (leafDeletedCrossingGraph H ol'.c)).connectedComponentMk ⟨p', hdp'⟩
    have hp'_mem : p' ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) C1' := (mem_lowCompVerts _ _ _).mpr ⟨hdp', rfl⟩
    have hm'_mem : m' ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) C1' := mem_lowCompVerts_of_adj hp'_mem hpm' hdm'
    have hy'_mem : y' ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) C1' := mem_lowCompVerts_of_adj hm'_mem hmy' hdy'
    have hC1'_verts : lowCompVerts (leafDeletedCrossingGraph H ol'.c) C1' = {p', m', y'} := by
      apply Finset.Subset.antisymm
      · apply lowCompVerts_subset_of_closed hp'_mem (by simp)
        intro v hv w hvw hw2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl
        · have hwN : w ∈ (leafDeletedCrossingGraph H ol'.c).neighborFinset p' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
          rw [hNp'1, Finset.mem_insert, Finset.mem_singleton] at hwN
          rcases hwN with rfl | rfl
          · change 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree r₂' at hr2_hi'; omega
          · exact Or.inr (Or.inl rfl)
        · have hwN : w ∈ (leafDeletedCrossingGraph H ol'.c).neighborFinset m' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
          rw [hNm', Finset.mem_insert, Finset.mem_singleton] at hwN
          rcases hwN with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        · have hwN : w ∈ (leafDeletedCrossingGraph H ol'.c).neighborFinset y' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
          rw [hNy', Finset.mem_insert, Finset.mem_singleton] at hwN
          rcases hwN with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · change 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree d' at hd_hi'; omega
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
    have hC1'_ch : IsChargedLowComp (leafDeletedCrossingGraph H ol'.c) C1' := by
      rcases (ol'.deg_two_iff_pqr ol.p).mp ol.p_deg.1 with h | h | h
      · exact (hp_not_leaf' (by rw [ol'.hleaves, Finset.mem_singleton]; exact h)).elim
      · have : C1' = ol'.compQ := lowCompVerts_eq_of_mem ((Subtype.ext h : p' = ⟨ol'.q, ol'.q_not_leaf⟩) ▸ hp'_mem) ol'.q_mem_compQ
        rw [this]; exact ol'.step1_two_charged_components.2.2.1
      · have : C1' = ol'.compR := lowCompVerts_eq_of_mem ((Subtype.ext h : p' = ⟨ol'.r, ol'.r_not_leaf⟩) ▸ hp'_mem) ol'.r_mem_compR
        rw [this]; exact ol'.step1_two_charged_components.2.2.2.1
    exact ⟨⟨C1', hC1'_ch, p', m', y', r₂', d', hpm_ne, hmy'_ne, hpy_ne, hpm', hmy',
      hC1'_verts, hr2_hi', hd_hi', hNp'1, hNm', hNy'⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · -- Case 2: `r₁ = W.y.1`, `o = W.m`. Path `m' - y' - p'` with exterior high `d', r₂'`.
    have hne_mr : r₁ ≠ W.m.1 := fun h => hmy_v (h.symm.trans hyr)
    have ho_eq : o = W.m := by rw [ho_def, if_neg hne_mr]
    have hpy' : (leafDeletedCrossingGraph H ol'.c).Adj p' y' := by
      change (crossingGraph H ol'.c).Adj ol.p W.y.1; rw [← hyr]; exact hpr1_cr'
    have hmd' : (leafDeletedCrossingGraph H ol'.c).Adj m' d' := by
      change (crossingGraph H ol'.c).Adj W.m.1 d; rw [← ho_eq]; exact hod_cr'
    have hm_nbH : H.neighborFinset W.m.1 = {W.x.1, W.y.1, d} := by
      have hyd_v : W.y.1 ≠ d := fun h => hd_ne_r1 (h.symm.trans hyr.symm)
      exact neighborFinset_eq_triple (ho_eq ▸ hoH3) hxy_v hd_ne_x.symm hyd_v
        (H.symm.symm _ _ W.hxm.1) W.hmy.1 (ho_eq ▸ hod_nc.1)
    have hy_nbH : H.neighborFinset W.y.1 = {W.m.1, W.s.1, ol.p} := by
      have hyH3 : H.degree W.y.1 = 3 := by
        rcases hr12_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [← hyr, h1]; exact ol.a_deg.1; exact ol.b_deg.1
      have hyp_adj : H.Adj W.y.1 ol.p := by rw [← hyr]; exact H.symm.symm _ _ hpr1_cr'.1
      exact neighborFinset_eq_triple hyH3 hms_v ((ol.not_leaf_iff _).mp W.m.2) ((ol.not_leaf_iff _).mp W.s.2)
        (H.symm.symm _ _ W.hmy.1) W.hys.1 hyp_adj
    have hNm' : (leafDeletedCrossingGraph H ol'.c).neighborFinset m' = {d', y'} := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hmz
        have hzH : z.1 ∈ H.neighborFinset W.m.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hmz.1
        rw [hm_nbH, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzH
        rcases hzH with hzx | hzy | hzd
        · exact (((ol'.not_leaf_iff _).mp z.2) (by rw [hol'_p]; exact hzx)).elim
        · exact Or.inr (Subtype.ext hzy)
        · exact Or.inl (Subtype.ext hzd)
      · rintro (rfl | rfl); exact hmd'; exact hmy'
    have hNy' : (leafDeletedCrossingGraph H ol'.c).neighborFinset y' = {m', p'} := by
      ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hyz
        have hzH : z.1 ∈ H.neighborFinset W.y.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hyz.1
        rw [hy_nbH, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hzH
        rcases hzH with hzm | hzs | hzp
        · exact Or.inl (Subtype.ext hzm)
        · have hne : ol'.c W.y.1 ≠ ol'.c z.1 := hyz.2
          rw [hzs] at hne; exact (hne hys_nc'.2).elim
        · exact Or.inr (Subtype.ext hzp)
      · rintro (rfl | rfl)
        · exact (leafDeletedCrossingGraph H ol'.c).symm.symm _ _ hmy'
        · exact (leafDeletedCrossingGraph H ol'.c).symm.symm _ _ hpy'
    have hNp'2 : (leafDeletedCrossingGraph H ol'.c).neighborFinset p' = {y', r₂'} := by
      have he : (⟨r₁, hr1_not_leaf'⟩ : {v : V // v ∉ crossingLeaves H ol'.c}) = y' := Subtype.ext hyr
      rw [hNp', he, Finset.pair_comm]
    have hdm' : (leafDeletedCrossingGraph H ol'.c).degree m' = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hNm', Finset.card_pair (fun h => hd_ne_r1 ((Subtype.mk.inj h).trans hyr.symm))]
    have hdy' : (leafDeletedCrossingGraph H ol'.c).degree y' = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hNy', Finset.card_pair hpm_ne.symm]
    let C1' := (lowSubgraph (leafDeletedCrossingGraph H ol'.c)).connectedComponentMk ⟨p', hdp'⟩
    have hp'_mem : p' ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) C1' := (mem_lowCompVerts _ _ _).mpr ⟨hdp', rfl⟩
    have hy'_mem : y' ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) C1' := mem_lowCompVerts_of_adj hp'_mem hpy' hdy'
    have hm'_mem : m' ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) C1' :=
      mem_lowCompVerts_of_adj hy'_mem ((leafDeletedCrossingGraph H ol'.c).symm.symm _ _ hmy') hdm'
    have hC1'_verts : lowCompVerts (leafDeletedCrossingGraph H ol'.c) C1' = {m', y', p'} := by
      apply Finset.Subset.antisymm
      · apply lowCompVerts_subset_of_closed hp'_mem (by simp)
        intro v hv w hvw hw2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl
        · have hwN : w ∈ (leafDeletedCrossingGraph H ol'.c).neighborFinset m' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
          rw [hNm', Finset.mem_insert, Finset.mem_singleton] at hwN
          rcases hwN with rfl | rfl
          · change 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree d' at hd_hi'; omega
          · exact Or.inr (Or.inl rfl)
        · have hwN : w ∈ (leafDeletedCrossingGraph H ol'.c).neighborFinset y' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
          rw [hNy', Finset.mem_insert, Finset.mem_singleton] at hwN
          rcases hwN with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        · have hwN : w ∈ (leafDeletedCrossingGraph H ol'.c).neighborFinset p' := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
          rw [hNp'2, Finset.mem_insert, Finset.mem_singleton] at hwN
          rcases hwN with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · change 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree r₂' at hr2_hi'; omega
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
    have hC1'_ch : IsChargedLowComp (leafDeletedCrossingGraph H ol'.c) C1' := by
      rcases (ol'.deg_two_iff_pqr ol.p).mp ol.p_deg.1 with h | h | h
      · exact (hp_not_leaf' (by rw [ol'.hleaves, Finset.mem_singleton]; exact h)).elim
      · have : C1' = ol'.compQ := lowCompVerts_eq_of_mem ((Subtype.ext h : p' = ⟨ol'.q, ol'.q_not_leaf⟩) ▸ hp'_mem) ol'.q_mem_compQ
        rw [this]; exact ol'.step1_two_charged_components.2.2.1
      · have : C1' = ol'.compR := lowCompVerts_eq_of_mem ((Subtype.ext h : p' = ⟨ol'.r, ol'.r_not_leaf⟩) ▸ hp'_mem) ol'.r_mem_compR
        rw [this]; exact ol'.step1_two_charged_components.2.2.2.1
    refine ⟨⟨C1', hC1'_ch, m', y', p', d', r₂', hmy'_ne, hpy_ne.symm, hpm_ne.symm, hmy',
      (leafDeletedCrossingGraph H ol'.c).symm.symm _ _ hpy',
      hC1'_verts, hd_hi', hr2_hi', hNm', hNy', hNp'2⟩, ?_, Or.inr ⟨rfl, rfl⟩⟩
    change ({W.m.1, W.y.1, ol.p} : Finset V) = {ol.p, W.m.1, W.y.1}
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h,
      fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)⟩

/-- Step 4(b-ii): Finish the contradiction from `W₁'` in `ol'` by identifying `W₂' = t' - z' - w'`
and applying Step 2 to `W₁'`, `W₂'`, and `W`. -/
private lemma step4_finish_contradiction {ol ol' : OneLeafCtx ctx}
    (W : ChargedTriple ol) (W₁' : ChargedTriple ol')
    {r₁ r₂ d : V} {o : {v : V // v ∉ crossingLeaves H ol.c}} {S : Finset V}
    (hx_qr : W.x.1 = ol.q ∨ W.x.1 = ol.r)
    (hm_ne_q : W.m.1 ≠ ol.q) (hm_ne_r : W.m.1 ≠ ol.r)
    (hy_ne_q : W.y.1 ≠ ol.q) (hy_ne_r : W.y.1 ≠ ol.r)
    (hr12_cases : (r₁ = ol.a ∧ r₂ = ol.b) ∨ (r₁ = ol.b ∧ r₂ = ol.a))
    (hr1_my : r₁ = W.m.1 ∨ r₁ = W.y.1)
    (hr2_not_leaf : r₂ ∉ crossingLeaves H ol.c)
    (hr2_in_O : ⟨r₂, hr2_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged)
    (hr2_ne_t : r₂ ≠ W.t.1)
    (hr2_not_leaf' : r₂ ∉ crossingLeaves H ol'.c)
    (hr2_hi' : 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree ⟨r₂, hr2_not_leaf'⟩)
    (hd_not_leaf' : d ∉ crossingLeaves H ol'.c)
    (hod_uniq : (noncrossingGraph H ol.c).neighborFinset o.1 = {d})
    (hS_sub : S ⊆ {ol.p, W.m.1, W.y.1})
    (hS_cases : ∀ w ∈ S, (w = ol.p ∧ r₁ = ol.a) ∨ w = r₁ ∨ w = o.1)
    (hm_in_S : W.m.1 ∈ S) (hy_in_S : W.y.1 ∈ S)
    (hr2_not_S : r₂ ∉ S) (ht_not_S : W.t.1 ∉ S) (hs_not_S : W.s.1 ∉ S)
    (hol'_c : ol'.c = switchCut ol.c S) (hol'_p : ol'.p = W.x.1)
    (hol'_a : ol'.a = W.t.1) (hol'_b : ol'.b = W.m.1)
    (hpr2_cr' : (crossingGraph H ol'.c).Adj ol.p r₂)
    (hW1'_verts : W₁'.vertsV = {ol.p, W.m.1, W.y.1})
    (hW1'_ext : (W₁'.t = ⟨r₂, hr2_not_leaf'⟩ ∧ W₁'.s = ⟨d, hd_not_leaf'⟩) ∨
                (W₁'.t = ⟨d, hd_not_leaf'⟩ ∧ W₁'.s = ⟨r₂, hr2_not_leaf'⟩))
    (hhigh_persist : ∀ v : {v : V // v ∉ crossingLeaves H ol.c},
      3 ≤ (leafDeletedCrossingGraph H ol.c).degree v → v ≠ W.t → v ≠ W.s →
      ∃ hvL' : v.1 ∉ crossingLeaves H ol'.c,
        3 ≤ (leafDeletedCrossingGraph H ol'.c).degree ⟨v.1, hvL'⟩) :
    False := by
  classical
  have hp_not_leaf' : ol.p ∉ crossingLeaves H ol'.c :=
    (ol'.not_leaf_iff ol.p).mpr (by rw [hol'_p]; exact ((ol.not_leaf_iff _).mp W.x.2).symm)
  let p' : {v : V // v ∉ crossingLeaves H ol'.c} := ⟨ol.p, hp_not_leaf'⟩
  let d' : {v : V // v ∉ crossingLeaves H ol'.c} := ⟨d, hd_not_leaf'⟩
  let r₂' : {v : V // v ∉ crossingLeaves H ol'.c} := ⟨r₂, hr2_not_leaf'⟩
  have hp'_deg2 : (leafDeletedCrossingGraph H ol'.c).degree p' = 2 := by
    have hp_in : ol.p ∈ W₁'.vertsV := by rw [hW1'_verts]; simp
    have hp_mem : p' ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) W₁'.C := by
      rw [W₁'.hverts]; unfold ChargedTriple.vertsV at hp_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in ⊢
      rcases hp_in with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    exact lowCompVerts_degree_eq_two hp_mem
  have hys_nc' : (noncrossingGraph H ol'.c).Adj W.y.1 W.s.1 := by
    rw [hol'_c]; exact switchCut_noncrossingGraph_adj.mpr (Or.inr ⟨iff_of_true hy_in_S hs_not_S, W.hys⟩)
  -- Step 4.6: Common high `J`-neighbor `u` of `W.t, W.s` outside `W`; `u'` stays high in `J'`.
  have hstep2_W := step2_common_high_dichotomy W W.rootSep_of_step4
  have hu_ex : ∃ u : {v : V // v ∉ crossingLeaves H ol.c},
      u ∉ ({W.x, W.m, W.y} : Finset {v : V // v ∉ crossingLeaves H ol.c}) ∧
      3 ≤ (leafDeletedCrossingGraph H ol.c).degree u ∧
      (leafDeletedCrossingGraph H ol.c).Adj W.t u ∧
      (leafDeletedCrossingGraph H ol.c).Adj W.s u := by
    rcases hstep2_W.2.2 with ⟨u₁, _, _, huW, _, hu_hi, _, htu, hsu, _, _⟩ | ⟨u, _, _, _, huW, hu_hi, htu, hsu, _⟩
    · exact ⟨u₁, huW, hu_hi, htu, hsu⟩
    · exact ⟨u, huW, hu_hi, htu, hsu⟩
  obtain ⟨u, huW, hu_hi, htu, hsu⟩ := hu_ex
  have hut_ne : u ≠ W.t := (leafDeletedCrossingGraph H ol.c).ne_of_adj ((leafDeletedCrossingGraph H ol.c).symm.symm _ _ htu)
  have hus_ne : u ≠ W.s := (leafDeletedCrossingGraph H ol.c).ne_of_adj ((leafDeletedCrossingGraph H ol.c).symm.symm _ _ hsu)
  obtain ⟨hu_not_leaf', hu_hi'⟩ := hhigh_persist u hu_hi hut_ne hus_ne
  let u' : {v : V // v ∉ crossingLeaves H ol'.c} := ⟨u.1, hu_not_leaf'⟩
  have hu_not_S : u.1 ∉ S := fun huS => by
    have hu_in := hS_sub huS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
    rcases hu_in with h | h | h
    · exact (ol.J_high_props hu_hi).2.2.2.2.2.1 h
    · exact huW (by have : u = W.m := Subtype.ext h; simp [this])
    · exact huW (by have : u = W.y := Subtype.ext h; simp [this])
  have ht_not_leaf' : W.t.1 ∉ crossingLeaves H ol'.c := by rw [← hol'_a]; exact ol'.a_not_leaf
  let t' : {v : V // v ∉ crossingLeaves H ol'.c} := ⟨W.t.1, ht_not_leaf'⟩
  have htu' : (leafDeletedCrossingGraph H ol'.c).Adj t' u' := by
    change (crossingGraph H ol'.c).Adj W.t.1 u.1
    rw [hol'_c]; exact switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_false ht_not_S hu_not_S, htu⟩)
  -- Step 4.7: Identify `W₂'` (`W₁'.otherCharged`) as `t' - z' - w'` with exterior high `{u', r₂'}`.
  have hW2'_card3 := (ol'.step4_both_rooted_triples W₁'.otherCharged_isCharged).1
  let W₂'_raw := ol'.chargedTripleOfCardThree W₁'.otherCharged_isCharged hW2'_card3
  have ht'_in_W2'_raw : t' ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) W₂'_raw.C := by
    have hm_in_W1' : ol'.b ∈ W₁'.vertsV := by rw [hol'_b, hW1'_verts]; simp
    have hta : t' = ⟨ol'.a, ol'.a_not_leaf⟩ := Subtype.ext hol'_a.symm
    rw [hta]; exact (W₁'.rootSep_of_step4.2 hm_in_W1').2
  have ht'_ne_mid : t' ≠ W₂'_raw.m := by
    intro htm
    have hu_in : u' ∈ (leafDeletedCrossingGraph H ol'.c).neighborFinset W₂'_raw.m :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (htm ▸ htu')
    rw [W₂'_raw.hNm, Finset.mem_insert, Finset.mem_singleton] at hu_in
    rcases hu_in with h | h
    · have := W₂'_raw.hdx; rw [← h] at this; change 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree u' at hu_hi'; omega
    · have := W₂'_raw.hdy; rw [← h] at this; change 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree u' at hu_hi'; omega
  have ht'_end : t' = W₂'_raw.x ∨ t' = W₂'_raw.y := by
    rw [W₂'_raw.hverts, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht'_in_W2'_raw
    rcases ht'_in_W2'_raw with h | h | h
    · exact Or.inl h
    · exact (ht'_ne_mid h).elim
    · exact Or.inr h
  let W₂' : ChargedTriple ol' := if t' = W₂'_raw.x then W₂'_raw else W₂'_raw.reverse
  have hW2'_C : W₂'.C = W₁'.otherCharged := by dsimp [W₂', W₂'_raw]; split_ifs <;> rfl
  have hW2'_x : W₂'.x = t' := by
    dsimp [W₂']; split_ifs with h
    · exact h.symm
    · rcases ht'_end with h1 | h2
      · exact (h h1).elim
      · exact h2.symm
  have hW2'_t : W₂'.t = u' := by
    have hu_in : u' ∈ (leafDeletedCrossingGraph H ol'.c).neighborFinset W₂'.x :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hW2'_x.symm ▸ htu')
    rw [W₂'.hNx, Finset.mem_insert, Finset.mem_singleton] at hu_in
    rcases hu_in with h | h
    · exact h.symm
    · exfalso; have := W₂'.hdm; rw [← h] at this; change 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree u' at hu_hi'; omega
  let z' := W₂'.m
  let w' := W₂'.y
  have hdisj12' := lowCompVerts_disjoint (G := leafDeletedCrossingGraph H ol'.c) (hW2'_C ▸ W₁'.otherCharged_ne.symm)
  have hnot_in_W1'_of_W2' : ∀ v ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) W₂'.C, v.1 ∉ W₁'.vertsV := by
    intro v hv hvW1
    have hv_W1_comp : v ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) W₁'.C := by
      rw [W₁'.hverts]; unfold ChargedTriple.vertsV at hvW1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvW1 ⊢
      rcases hvW1 with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    exact Finset.disjoint_left.mp hdisj12' hv_W1_comp hv
  have hz'_not_W1' : z'.1 ∉ W₁'.vertsV := hnot_in_W1'_of_W2' z' W₂'.hm_mem
  have hw'_not_W1' : w'.1 ∉ W₁'.vertsV := hnot_in_W1'_of_W2' w' W₂'.hy_mem
  have hz'_not_S : z'.1 ∉ S := fun h => hz'_not_W1' (by rw [hW1'_verts]; exact hS_sub h)
  have hw'_not_S : w'.1 ∉ S := fun h => hw'_not_W1' (by rw [hW1'_verts]; exact hS_sub h)
  have hz'_ne_p : z'.1 ≠ ol.p := fun h => hz'_not_W1' (by rw [hW1'_verts, h]; simp)
  have hw'_ne_p : w'.1 ≠ ol.p := fun h => hw'_not_W1' (by rw [hW1'_verts, h]; simp)
  have hz_not_leaf : z'.1 ∉ crossingLeaves H ol.c := (ol.not_leaf_iff _).mpr hz'_ne_p
  have hw_not_leaf : w'.1 ∉ crossingLeaves H ol.c := (ol.not_leaf_iff _).mpr hw'_ne_p
  let zJ : {v : V // v ∉ crossingLeaves H ol.c} := ⟨z'.1, hz_not_leaf⟩
  let wJ : {v : V // v ∉ crossingLeaves H ol.c} := ⟨w'.1, hw_not_leaf⟩
  have htz_J : (leafDeletedCrossingGraph H ol.c).Adj W.t zJ := by
    have htz' : (crossingGraph H (switchCut ol.c S)).Adj W.t.1 z'.1 := by
      have h1 : (leafDeletedCrossingGraph H ol'.c).Adj t' z' := hW2'_x ▸ W₂'.hxm
      rw [← hol'_c]; exact h1
    rcases switchCut_crossingGraph_adj.mp htz' with ⟨_, hcr⟩ | ⟨hdiff, _⟩
    · exact hcr
    · exact (ht_not_S (hdiff.mpr hz'_not_S)).elim
  have hzw_J : (leafDeletedCrossingGraph H ol.c).Adj zJ wJ := by
    have hzw' : (crossingGraph H (switchCut ol.c S)).Adj z'.1 w'.1 := by
      rw [← hol'_c]; exact W₂'.hmy
    rcases switchCut_crossingGraph_adj.mp hzw' with ⟨_, hcr⟩ | ⟨hdiff, _⟩
    · exact hcr
    · exact (hz'_not_S (hdiff.mpr hw'_not_S)).elim
  have hzJ_ne_t : zJ ≠ W.t := (leafDeletedCrossingGraph H ol.c).ne_of_adj ((leafDeletedCrossingGraph H ol.c).symm.symm _ _ htz_J)
  have hzJ_ne_s : zJ ≠ W.s := fun h => by
    have hcol : ol.c W.t.1 ≠ ol.c zJ.1 := htz_J.2
    have hts_col : ol.c W.t.1 = ol.c W.s.1 := W.colors.2.1.trans W.colors.2.2.1.symm
    rw [h] at hcol; exact hcol hts_col
  have hzJ_deg2 : (leafDeletedCrossingGraph H ol.c).degree zJ = 2 := by
    have hge2 := ol.J_min_deg zJ
    by_contra hne2
    obtain ⟨hvL', hhi'⟩ := hhigh_persist zJ (by omega) hzJ_ne_t hzJ_ne_s
    have heq : (⟨z'.1, hvL'⟩ : {v : V // v ∉ crossingLeaves H ol'.c}) = z' := Subtype.ext rfl
    rw [heq] at hhi'; have hdm : (leafDeletedCrossingGraph H ol'.c).degree z' = 2 := W₂'.hdm; omega
  have hwJ_ne_t : wJ ≠ W.t := fun h => W₂'.hxy_ne (hW2'_x.trans (Subtype.ext (congrArg Subtype.val h : w'.1 = W.t.1).symm))
  have hwJ_ne_s : wJ ≠ W.s := by
    intro hws
    have hzs_J : (leafDeletedCrossingGraph H ol.c).Adj W.s zJ :=
      (leafDeletedCrossingGraph H ol.c).symm.symm _ _ (hws ▸ hzw_J)
    have hzJ_notW : zJ ∉ ({W.x, W.m, W.y} : Finset {v : V // v ∉ crossingLeaves H ol.c}) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ((ol'.not_leaf_iff _).mp z'.2) (by rw [hol'_p]; exact congrArg Subtype.val h),
        fun h => hz'_not_S (by rw [show z'.1 = W.m.1 from congrArg Subtype.val h]; exact hm_in_S),
        fun h => hz'_not_S (by rw [show z'.1 = W.y.1 from congrArg Subtype.val h]; exact hy_in_S)⟩
    have := hstep2_W.2.1 zJ hzJ_notW htz_J hzs_J
    omega
  have hwJ_deg2 : (leafDeletedCrossingGraph H ol.c).degree wJ = 2 := by
    have hge2 := ol.J_min_deg wJ
    by_contra hne2
    obtain ⟨hvL', hhi'⟩ := hhigh_persist wJ (by omega) hwJ_ne_t hwJ_ne_s
    have heq : (⟨w'.1, hvL'⟩ : {v : V // v ∉ crossingLeaves H ol'.c}) = w' := Subtype.ext rfl
    rw [heq] at hhi'; have hdy : (leafDeletedCrossingGraph H ol'.c).degree w' = 2 := W₂'.hdy; omega
  -- `W₂'` contains the remaining port `r' ∈ {ol.q, ol.r} \ {W.x.1}`, hence `zJ, wJ ∈ W.otherCharged`!
  let r' : V := if W.x.1 = ol.q then ol.r else ol.q
  have hr'_deg2 : H.degree r' = 2 := by
    have hcases : r' = ol.r ∨ r' = ol.q := by dsimp [r']; split_ifs; exact Or.inl rfl; exact Or.inr rfl
    rcases hcases with h | h <;> rw [h]
    · exact ol.r_deg_H
    · exact ol.q_deg_H
  have hr'_ne_x : r' ≠ W.x.1 := by
    dsimp [r']; split_ifs with h
    · rw [h]; exact ol.hqr.symm
    · rcases hx_qr with h1 | h2
      · exact (h h1).elim
      · rw [h2]; exact ol.hqr
  have hr'_ne_p : r' ≠ ol.p := by
    dsimp [r']; split_ifs
    · exact ol.hpr.symm
    · exact ol.hpq.symm
  have hr'_not_leaf : r' ∉ crossingLeaves H ol.c := (ol.not_leaf_iff _).mpr hr'_ne_p
  have hr'_not_leaf' : r' ∉ crossingLeaves H ol'.c := (ol'.not_leaf_iff _).mpr (by rw [hol'_p]; exact hr'_ne_x)
  have hr'_in_O : ⟨r', hr'_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged := by
    dsimp [r']; split_ifs with hxq
    · have hCQ : W.C = ol.compQ := lowCompVerts_eq_of_mem ((Subtype.ext hxq : W.x = ⟨ol.q, ol.q_not_leaf⟩) ▸ W.hx_mem) ol.q_mem_compQ
      have hOR : W.otherCharged = ol.compR := by unfold ChargedTriple.otherCharged; rw [if_pos hCQ]
      rw [hOR]; exact ol.r_mem_compR
    · rcases hx_qr with h1 | hxr
      · exact (hxq h1).elim
      · have hCR : W.C = ol.compR := lowCompVerts_eq_of_mem ((Subtype.ext hxr : W.x = ⟨ol.r, ol.r_not_leaf⟩) ▸ W.hx_mem) ol.r_mem_compR
        have hOQ : W.otherCharged = ol.compQ := by
          unfold ChargedTriple.otherCharged
          rw [if_neg (by rw [hCR]; exact ol.step1_two_charged_components.2.1.symm)]
        rw [hOQ]; exact ol.q_mem_compQ
  have hr'_in_W2' : ⟨r', hr'_not_leaf'⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) W₂'.C := by
    have hr'_qr' : r' = ol'.q ∨ r' = ol'.r := by
      rcases (ol'.deg_two_iff_pqr r').mp hr'_deg2 with hp | hq | hr
      · exact (hr'_ne_x (hp.trans hol'_p)).elim
      · exact Or.inl hq
      · exact Or.inr hr
    have hr'_not_W1' : r' ∉ W₁'.vertsV := by
      rw [hW1'_verts]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hr'_ne_p, ?_, ?_⟩
      · dsimp [r']; split_ifs; exact hm_ne_r.symm; exact hm_ne_q.symm
      · dsimp [r']; split_ifs; exact hy_ne_r.symm; exact hy_ne_q.symm
    have hmem_ch : ∃ C_r', IsChargedLowComp (leafDeletedCrossingGraph H ol'.c) C_r' ∧
        ⟨r', hr'_not_leaf'⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) C_r' := by
      rcases hr'_qr' with hq | hr
      · refine ⟨ol'.compQ, ol'.step1_two_charged_components.2.2.1, ?_⟩
        exact (Subtype.ext hq.symm : (⟨ol'.q, ol'.q_not_leaf⟩ : {v : V // v ∉ crossingLeaves H ol'.c}) = ⟨r', hr'_not_leaf'⟩) ▸ ol'.q_mem_compQ
      · refine ⟨ol'.compR, ol'.step1_two_charged_components.2.2.2.1, ?_⟩
        exact (Subtype.ext hr.symm : (⟨ol'.r, ol'.r_not_leaf⟩ : {v : V // v ∉ crossingLeaves H ol'.c}) = ⟨r', hr'_not_leaf'⟩) ▸ ol'.r_mem_compR
    obtain ⟨C_r', hCr'_ch, hr'_mem_Cr'⟩ := hmem_ch
    rcases (W₁'.isCharged_iff C_r').mp hCr'_ch with rfl | hEq
    · exfalso; apply hr'_not_W1'
      rw [W₁'.hverts, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr'_mem_Cr'
      unfold ChargedTriple.vertsV; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hr'_mem_Cr' with h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (congrArg Subtype.val h))
    · rw [hW2'_C, ← hEq]; exact hr'_mem_Cr'
  have hr'_zw : r' = z'.1 ∨ r' = w'.1 := by
    rw [W₂'.hverts, hW2'_x, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr'_in_W2'
    rcases hr'_in_W2' with h | h | h
    · exfalso; have htH3 : H.degree t'.1 = 3 := (ol.J_high_props W.ht_hi).2.1
      have hrt : r' = t'.1 := congrArg Subtype.val h
      rw [← hrt] at htH3; omega
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
  have hzJ_in_O : zJ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged := by
    rcases hr'_zw with h | h
    · exact (Subtype.ext h : (⟨r', hr'_not_leaf⟩ : {v : V // v ∉ crossingLeaves H ol.c}) = zJ) ▸ hr'_in_O
    · exact mem_lowCompVerts_of_adj ((Subtype.ext h : (⟨r', hr'_not_leaf⟩ : {v : V // v ∉ crossingLeaves H ol.c}) = wJ) ▸ hr'_in_O)
        ((leafDeletedCrossingGraph H ol.c).symm.symm _ _ hzw_J) hzJ_deg2
  have hwJ_in_O : wJ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged :=
    mem_lowCompVerts_of_adj hzJ_in_O hzw_J hwJ_deg2
  let r₂J : {v : V // v ∉ crossingLeaves H ol.c} := ⟨r₂, hr2_not_leaf⟩
  have hr2_ne_z : r₂J ≠ zJ := fun h => by
    have he : r₂' = z' := Subtype.ext (congrArg Subtype.val h : r₂ = z'.1)
    have hdm : (leafDeletedCrossingGraph H ol'.c).degree z' = 2 := W₂'.hdm
    rw [← he] at hdm; change 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree r₂' at hr2_hi'; omega
  have hr2_ne_w : r₂J ≠ wJ := fun h => by
    have he : r₂' = w' := Subtype.ext (congrArg Subtype.val h : r₂ = w'.1)
    have hdy : (leafDeletedCrossingGraph H ol'.c).degree w' = 2 := W₂'.hdy
    rw [← he] at hdy; change 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree r₂' at hr2_hi'; omega
  have hzw_ne_J : zJ ≠ wJ := (leafDeletedCrossingGraph H ol.c).ne_of_adj hzw_J
  have hO_eq : lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged = {zJ, wJ, r₂J} := by
    have hcard3 := (ol.step4_both_rooted_triples W.otherCharged_isCharged).1
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl; exact hzJ_in_O; exact hwJ_in_O; exact hr2_in_O
    · rw [Finset.card_insert_of_notMem (by simp [hzw_ne_J, hr2_ne_z.symm]),
        Finset.card_pair hr2_ne_w.symm, hcard3]
  have hr2w_J : (leafDeletedCrossingGraph H ol.c).Adj r₂J wJ := by
    have hNzJ : (leafDeletedCrossingGraph H ol.c).neighborFinset zJ = {W.t, wJ} :=
      neighborFinset_eq_pair hzJ_deg2 hwJ_ne_t.symm ((leafDeletedCrossingGraph H ol.c).symm.symm _ _ htz_J) hzw_J
    have hWO_card3 := (ol.step4_both_rooted_triples W.otherCharged_isCharged).1
    let WO := ol.chargedTripleOfCardThree W.otherCharged_isCharged hWO_card3
    have hr2_in_WO : r₂J ∈ ({WO.x, WO.m, WO.y} : Finset _) := by rw [← WO.hverts]; exact hr2_in_O
    have hex_adj : ∃ v ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged,
        (leafDeletedCrossingGraph H ol.c).Adj r₂J v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr2_in_WO
      rcases hr2_in_WO with h | h | h
      · exact ⟨WO.m, WO.hm_mem, h.symm ▸ WO.hxm⟩
      · exact ⟨WO.x, WO.hx_mem, h.symm ▸ (leafDeletedCrossingGraph H ol.c).symm.symm _ _ WO.hxm⟩
      · exact ⟨WO.m, WO.hm_mem, h.symm ▸ (leafDeletedCrossingGraph H ol.c).symm.symm _ _ WO.hmy⟩
    obtain ⟨v, hvO, hr2v⟩ := hex_adj
    rw [hO_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvO
    rcases hvO with rfl | rfl | rfl
    · exfalso
      have hr2_in_Nz : r₂J ∈ (leafDeletedCrossingGraph H ol.c).neighborFinset zJ :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ((leafDeletedCrossingGraph H ol.c).symm.symm _ _ hr2v)
      rw [hNzJ, Finset.mem_insert, Finset.mem_singleton] at hr2_in_Nz
      rcases hr2_in_Nz with h | h
      · exact hr2_ne_t (congrArg Subtype.val h)
      · exact hr2_ne_w h
    · exact hr2v
    · exact ((leafDeletedCrossingGraph H ol.c).loopless.irrefl _ hr2v).elim
  have hr2'w' : (leafDeletedCrossingGraph H ol'.c).Adj r₂' w' := by
    have hcr : (crossingGraph H (switchCut ol.c S)).Adj r₂ w'.1 :=
      switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_false hr2_not_S hw'_not_S, hr2w_J⟩)
    change (crossingGraph H ol'.c).Adj r₂ w'.1
    simpa only [hol'_c] using hcr
  have hW2'_s : W₂'.s = r₂' := by
    have hr2_in : r₂' ∈ (leafDeletedCrossingGraph H ol'.c).neighborFinset w' :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ((leafDeletedCrossingGraph H ol'.c).symm.symm _ _ hr2'w')
    rw [W₂'.hNy, Finset.mem_insert, Finset.mem_singleton] at hr2_in
    rcases hr2_in with h | h
    · exfalso; exact hr2_ne_z (Subtype.ext (congrArg Subtype.val h : r₂ = z'.1))
    · exact h.symm
  -- Step 4.8: Apply Step 2 in `ol'` to BOTH `W₁'` and `W₂'`.
  have hv1_ex : ∃ v₁ : {v : V // v ∉ crossingLeaves H ol'.c},
      3 ≤ (leafDeletedCrossingGraph H ol'.c).degree v₁ ∧
      (leafDeletedCrossingGraph H ol'.c).Adj r₂' v₁ ∧
      (leafDeletedCrossingGraph H ol'.c).Adj d' v₁ := by
    have h2 := step2_common_high_dichotomy W₁' W₁'.rootSep_of_step4
    have hts_ex : ∃ v₁, 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree v₁ ∧
        (leafDeletedCrossingGraph H ol'.c).Adj W₁'.t v₁ ∧ (leafDeletedCrossingGraph H ol'.c).Adj W₁'.s v₁ := by
      rcases h2.2.2 with ⟨v₁, _, _, _, _, hv1_hi, _, h1, h2', _, _⟩ | ⟨v₁, _, _, _, _, hv1_hi, h1, h2', _⟩
      · exact ⟨v₁, hv1_hi, h1, h2'⟩
      · exact ⟨v₁, hv1_hi, h1, h2'⟩
    obtain ⟨v₁, hv1_hi, h1, h2'⟩ := hts_ex
    change W₁'.t = r₂' ∧ W₁'.s = d' ∨ W₁'.t = d' ∧ W₁'.s = r₂' at hW1'_ext
    rcases hW1'_ext with ⟨ht1, hs1⟩ | ⟨ht1, hs1⟩
    · exact ⟨v₁, hv1_hi, ht1 ▸ h1, hs1 ▸ h2'⟩
    · exact ⟨v₁, hv1_hi, hs1 ▸ h2', ht1 ▸ h1⟩
  have hv2_ex : ∃ v₂ : {v : V // v ∉ crossingLeaves H ol'.c},
      3 ≤ (leafDeletedCrossingGraph H ol'.c).degree v₂ ∧
      (leafDeletedCrossingGraph H ol'.c).Adj u' v₂ ∧
      (leafDeletedCrossingGraph H ol'.c).Adj r₂' v₂ := by
    have h2 := step2_common_high_dichotomy W₂' W₂'.rootSep_of_step4
    rcases h2.2.2 with ⟨v₂, _, _, _, _, hv2_hi, _, h1, h2', _, _⟩ | ⟨v₂, _, _, _, _, hv2_hi, h1, h2', _⟩
    · exact ⟨v₂, hv2_hi, hW2'_t ▸ h1, hW2'_s ▸ h2'⟩
    · exact ⟨v₂, hv2_hi, hW2'_t ▸ h1, hW2'_s ▸ h2'⟩
  obtain ⟨v₁, hv1_hi', hr2v1', hdv1'⟩ := hv1_ex
  obtain ⟨v₂, hv2_hi', huv2', hr2v2'⟩ := hv2_ex
  have hr2'_deg3 : (leafDeletedCrossingGraph H ol'.c).degree r₂' = 3 :=
    le_antisymm (ol'.J_deg_le_three r₂') hr2_hi'
  have hr2'_nb : (leafDeletedCrossingGraph H ol'.c).neighborFinset r₂' = {p', w', v₁} := by
    have hpw_ne : p' ≠ w' := fun h => hw'_ne_p (congrArg Subtype.val h).symm
    have hpv1_ne : p' ≠ v₁ := fun h => by rw [← h] at hv1_hi'; omega
    have hwv1_ne : w' ≠ v₁ := fun h => by have hdy : (leafDeletedCrossingGraph H ol'.c).degree w' = 2 := W₂'.hdy; rw [h] at hdy; omega
    exact neighborFinset_eq_triple hr2'_deg3 hpw_ne hpv1_ne hwv1_ne
      ((leafDeletedCrossingGraph H ol'.c).symm.symm _ _ hpr2_cr') hr2'w' hr2v1'
  have hv2_eq_v1 : v₂ = v₁ := by
    have hv2_in : v₂ ∈ (leafDeletedCrossingGraph H ol'.c).neighborFinset r₂' :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hr2v2'
    rw [hr2'_nb, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv2_in
    rcases hv2_in with rfl | rfl | rfl
    · omega
    · have hdy : (leafDeletedCrossingGraph H ol'.c).degree w' = 2 := W₂'.hdy; omega
    · rfl
  rw [hv2_eq_v1] at huv2'
  -- Step 4.9: Show `v₁` was ALREADY high in `J`, with `J.Adj u v₁_J` and `v₁_J ∉ {W.t, W.s}`!
  have hv1_not_W1' : v₁.1 ∉ W₁'.vertsV := fun hv => by
    have hv_mem : v₁ ∈ lowCompVerts (leafDeletedCrossingGraph H ol'.c) W₁'.C := by
      rw [W₁'.hverts]; unfold ChargedTriple.vertsV at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    have := lowCompVerts_degree_eq_two hv_mem; omega
  have hv1_not_S : v₁.1 ∉ S := fun h => hv1_not_W1' (by rw [hW1'_verts]; exact hS_sub h)
  have hv1_ne_p : v₁.1 ≠ ol.p := fun h => hv1_not_W1' (by rw [hW1'_verts, h]; simp)
  have hv1_ne_r1 : v₁.1 ≠ r₁ := fun h => hv1_not_W1' (by
    rw [hW1'_verts, h]; rcases hr1_my with h1 | h1 <;> rw [h1] <;> simp)
  have hv1_ne_d : v₁.1 ≠ d := fun h =>
    (leafDeletedCrossingGraph H ol'.c).ne_of_adj hdv1' (Subtype.ext h.symm)
  have hv1_ne_r2 : v₁.1 ≠ r₂ := fun h =>
    (leafDeletedCrossingGraph H ol'.c).ne_of_adj hr2v1' (Subtype.ext h.symm)
  have hv1_ne_a : v₁.1 ≠ ol.a := by rcases hr12_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h1 ▸ hv1_ne_r1; exact h2 ▸ hv1_ne_r2
  have hv1_not_leaf : v₁.1 ∉ crossingLeaves H ol.c := (ol.not_leaf_iff _).mpr hv1_ne_p
  let v₁J : {v : V // v ∉ crossingLeaves H ol.c} := ⟨v₁.1, hv1_not_leaf⟩
  have hv1_hi_J : 3 ≤ (leafDeletedCrossingGraph H ol.c).degree v₁J := by
    have hsub : (crossingGraph H ol'.c).neighborFinset v₁.1 ⊆ (crossingGraph H ol.c).neighborFinset v₁.1 := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      have hw' : (crossingGraph H (switchCut ol.c S)).Adj v₁.1 w := by
        simpa only [hol'_c] using hw
      rcases switchCut_crossingGraph_adj.mp hw' with ⟨_, hcr⟩ | ⟨hdiff, hnc⟩
      · exact hcr
      · exfalso
        have hwS : w ∈ S := by by_contra hnot; exact hv1_not_S (hdiff.mpr hnot)
        rcases hS_cases w hwS with ⟨rfl, hr1a⟩ | rfl | rfl
        · have hv1_in : v₁.1 ∈ (noncrossingGraph H ol.c).neighborFinset ol.p :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
          rw [ol.p_neighborFinset_N, Finset.mem_singleton] at hv1_in
          have hr2b : r₂ = ol.b := by
            rcases hr12_cases with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2
            · exact (ol.a_ne_b (hr1a.symm.trans h1)).elim
          exact hv1_ne_r2 (hv1_in.trans hr2b.symm)
        · rcases hr12_cases with ⟨h1, _⟩ | ⟨h1, _⟩
          · rw [h1] at hnc
            have hpos : 0 < (noncrossingGraph H ol.c).degree ol.a := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨v₁.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hnc)⟩
            have := ol.a_deg.2.2; omega
          · rw [h1] at hnc
            have hv1_in : v₁.1 ∈ (noncrossingGraph H ol.c).neighborFinset ol.b :=
              (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
            obtain ⟨w0, _, hw0⟩ := exists_unique_neighbor_deg_one ol.b_deg.2.2
            have hp_in : ol.p ∈ (noncrossingGraph H ol.c).neighborFinset ol.b :=
              (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ ol.hpb)
            rw [hw0, Finset.mem_singleton] at hv1_in hp_in
            exact hv1_ne_p (hv1_in.trans hp_in.symm)
        · have hv1_in : v₁.1 ∈ (noncrossingGraph H ol.c).neighborFinset o.1 :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hnc)
          rw [hod_uniq, Finset.mem_singleton] at hv1_in
          exact hv1_ne_d hv1_in
    have hv1_F'_3 := (ol'.J_high_props hv1_hi').2.2.1
    have hJ := ol.J_deg_eq v₁J
    simp only [v₁J, hv1_ne_a, ↓reduceIte, Nat.sub_zero] at hJ
    rw [hJ, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hv1_F'_3] at hle; exact hle
  have huv1_J : (leafDeletedCrossingGraph H ol.c).Adj u v₁J := by
    have huv' : (crossingGraph H (switchCut ol.c S)).Adj u.1 v₁.1 := by rw [← hol'_c]; exact huv2'
    rcases switchCut_crossingGraph_adj.mp huv' with ⟨_, hcr⟩ | ⟨hdiff, _⟩
    · exact hcr
    · exact (hu_not_S (hdiff.mpr hv1_not_S)).elim
  -- Step 4.10: Contradiction via Step 2 on `W`!
  have ht_deg3 : (leafDeletedCrossingGraph H ol.c).degree W.t = 3 :=
    le_antisymm (ol.J_deg_le_three W.t) W.ht_hi
  have hNt_J : (leafDeletedCrossingGraph H ol.c).neighborFinset W.t = {W.x, zJ, u} := by
    have hxzJ : W.x ≠ zJ := fun h => ((ol'.not_leaf_iff _).mp z'.2) (by rw [hol'_p]; exact (congrArg Subtype.val h).symm)
    have hxu : W.x ≠ u := fun h => huW (by simp [h])
    have hzJu : zJ ≠ u := fun h => by rw [← h] at hu_hi; omega
    exact neighborFinset_eq_triple ht_deg3 hxzJ hxu hzJu
      ((leafDeletedCrossingGraph H ol.c).symm.symm _ _ W.hxt) htz_J htu
  rcases hstep2_W.2.2 with ⟨u₁, u₂, hu12_ne, _, _, hu1_hi, hu2_hi, htu1, _, htu2, _⟩ |
      ⟨u₀, h₀, _, _, _, _, _, _, huniq_u, hNu0, _, _, hh0_deg2, _, _, _, _, _, _, _⟩
  · have hu1_eq : u₁ = u := by
      have hm : u₁ ∈ (leafDeletedCrossingGraph H ol.c).neighborFinset W.t := (SimpleGraph.mem_neighborFinset _ _ _).mpr htu1
      rw [hNt_J, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · have := W.hdx; omega
      · omega
      · rfl
    have hu2_eq : u₂ = u := by
      have hm : u₂ ∈ (leafDeletedCrossingGraph H ol.c).neighborFinset W.t := (SimpleGraph.mem_neighborFinset _ _ _).mpr htu2
      rw [hNt_J, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · have := W.hdx; omega
      · omega
      · rfl
    exact hu12_ne (hu1_eq.trans hu2_eq.symm)
  · have hu_eq : u = u₀ := huniq_u u huW htu hsu
    rw [← hu_eq] at hNu0
    have hv1_in_Nu : v₁J ∈ (leafDeletedCrossingGraph H ol.c).neighborFinset u :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr huv1_J
    rw [hNu0, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hv1_in_Nu
    rcases hv1_in_Nu with hvt | hvs | hvh
    · have hv1_eq_t' : v₁ = t' := Subtype.ext (congrArg Subtype.val hvt : v₁.1 = W.t.1)
      have ht'_deg2 : (leafDeletedCrossingGraph H ol'.c).degree t' = 2 := by
        have : t' = ⟨ol'.a, ol'.a_not_leaf⟩ := Subtype.ext hol'_a.symm
        rw [this]; exact ol'.J_deg_a
      rw [hv1_eq_t'] at hv1_hi'; omega
    · have hsN0 : (noncrossingGraph H ol.c).degree W.s.1 = 0 := (ol.J_high_props W.hs_hi).2.2.2.1
      have hsub_s : (crossingGraph H ol'.c).neighborFinset W.s.1 ⊆
          (crossingGraph H ol.c).neighborFinset W.s.1 \ {W.y.1} := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rw [hol'_c] at hw
          rcases switchCut_crossingGraph_adj.mp hw with ⟨_, hcr⟩ | ⟨_, hnc⟩
          · exact hcr
          · exfalso
            have hpos : 0 < (noncrossingGraph H ol.c).degree W.s.1 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc⟩
            omega
        · rintro rfl; exact hw.2 hys_nc'.2.symm
      have hy_in_Ns : W.y.1 ∈ (crossingGraph H ol.c).neighborFinset W.s.1 :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H ol.c).symm.symm _ _ W.hys)
      have hcard_le2 : (crossingGraph H ol'.c).degree W.s.1 ≤ 2 := by
        have hle := Finset.card_le_card hsub_s
        rw [Finset.card_sdiff, Finset.singleton_inter_of_mem hy_in_Ns,
          Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.card_neighborFinset_eq_degree,
          (ol.J_high_props W.hs_hi).2.2.1] at hle
        omega
      have hv1_F'_3 : (crossingGraph H ol'.c).degree W.s.1 = 3 := by
        have hv1_eq_s : v₁.1 = W.s.1 := congrArg Subtype.val hvs
        rw [← hv1_eq_s]; exact (ol'.J_high_props hv1_hi').2.2.1
      omega
    · rw [hvh] at hv1_hi_J; omega

/-- Step 4(b): No charged triple can have a port at an endpoint `W.x`. -/
private lemma step4_no_endport_triple_left {ol : OneLeafCtx ctx} (W : ChargedTriple ol)
    (hx_port : H.degree W.x.1 = 2) : False := by
  classical
  have hxm_v : W.x.1 ≠ W.m.1 := fun h => W.hxm_ne (Subtype.ext h)
  have hmy_v : W.m.1 ≠ W.y.1 := fun h => W.hmy_ne (Subtype.ext h)
  have hxy_v : W.x.1 ≠ W.y.1 := fun h => W.hxy_ne (Subtype.ext h)
  have hxW : W.x.1 ∈ W.vertsV := by simp [ChargedTriple.vertsV]
  have hmW : W.m.1 ∈ W.vertsV := by simp [ChargedTriple.vertsV]
  have hyW : W.y.1 ∈ W.vertsV := by simp [ChargedTriple.vertsV]
  have hW_mem_iff : ∀ z : {v : V // v ∉ crossingLeaves H ol.c},
      z.1 ∈ W.vertsV ↔ z ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.C := by
    intro z; rw [W.hverts]; unfold ChargedTriple.vertsV
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro (h | h | h); exact Or.inl (Subtype.ext h); exact Or.inr (Or.inl (Subtype.ext h)); exact Or.inr (Or.inr (Subtype.ext h)),
      by rintro (rfl | rfl | rfl) <;> simp⟩
  have hx_ne_a : W.x.1 ≠ ol.a := fun h => by have := ol.a_deg.1; rw [← h] at this; omega
  have hx_ne_b : W.x.1 ≠ ol.b := fun h => by have := ol.b_deg.1; rw [← h] at this; omega
  have hx_qr : W.x.1 = ol.q ∨ W.x.1 = ol.r := by
    rcases (ol.deg_two_iff_pqr W.x.1).mp hx_port with hp | hq | hr
    · exact (((ol.not_leaf_iff _).mp W.x.2) hp).elim
    · exact Or.inl hq
    · exact Or.inr hr
  have hm_ne_q : W.m.1 ≠ ol.q := fun h => by
    rcases hx_qr with hxq | hxr
    · exact hxm_v (hxq.trans h.symm)
    · exact W.not_both_qr ⟨h ▸ hmW, hxr ▸ hxW⟩
  have hm_ne_r : W.m.1 ≠ ol.r := fun h => by
    rcases hx_qr with hxq | hxr
    · exact W.not_both_qr ⟨hxq ▸ hxW, h ▸ hmW⟩
    · exact hxm_v (hxr.trans h.symm)
  have hy_ne_q : W.y.1 ≠ ol.q := fun h => by
    rcases hx_qr with hxq | hxr
    · exact hxy_v (hxq.trans h.symm)
    · exact W.not_both_qr ⟨h ▸ hyW, hxr ▸ hxW⟩
  have hy_ne_r : W.y.1 ≠ ol.r := fun h => by
    rcases hx_qr with hxq | hxr
    · exact W.not_both_qr ⟨hxq ▸ hxW, h ▸ hyW⟩
    · exact hxy_v (hxr.trans h.symm)
  have hroot_dich : (ol.a ∈ W.vertsV ∧ ol.b ∉ W.vertsV ∧
      ⟨ol.b, ol.b_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged) ∨
      (ol.b ∈ W.vertsV ∧ ol.a ∉ W.vertsV ∧
      ⟨ol.a, ol.a_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged) := by
    have hsep := W.rootSep_of_step4
    rcases (ol.step4_both_rooted_triples W.hCh).2 with ⟨haC, _⟩ | ⟨hbC, _⟩
    · have haW : ol.a ∈ W.vertsV := (hW_mem_iff _).mpr haC
      exact Or.inl ⟨haW, (hsep.1 haW).1, (hsep.1 haW).2⟩
    · have hbW : ol.b ∈ W.vertsV := (hW_mem_iff _).mpr hbC
      exact Or.inr ⟨hbW, (hsep.2 hbW).1, (hsep.2 hbW).2⟩
  let r₁ : V := if ol.a ∈ W.vertsV then ol.a else ol.b
  let r₂ : V := if ol.a ∈ W.vertsV then ol.b else ol.a
  have hr12_cases : (r₁ = ol.a ∧ r₂ = ol.b) ∨ (r₁ = ol.b ∧ r₂ = ol.a) := by
    dsimp [r₁, r₂]; split_ifs <;> simp
  have hr1_ne_r2 : r₁ ≠ r₂ := by
    rcases hr12_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]; exact ol.a_ne_b; exact ol.a_ne_b.symm
  have hr1_in_W : r₁ ∈ W.vertsV := by
    dsimp [r₁]; rcases hroot_dich with ⟨ha, _, _⟩ | ⟨hb, ha, _⟩
    · rw [if_pos ha]; exact ha
    · rw [if_neg ha]; exact hb
  have hr2_not_W : r₂ ∉ W.vertsV := by
    dsimp [r₂]; rcases hroot_dich with ⟨ha, hb, _⟩ | ⟨_, ha, _⟩
    · rw [if_pos ha]; exact hb
    · rw [if_neg ha]; exact ha
  have hr2_not_leaf : r₂ ∉ crossingLeaves H ol.c := by
    rcases hr12_cases with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]; exact ol.b_not_leaf; exact ol.a_not_leaf
  have hr2_in_O : ⟨r₂, hr2_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.otherCharged := by
    rcases hroot_dich with ⟨ha, _, hbO⟩ | ⟨_, ha, haO⟩
    · have h2 : r₂ = ol.b := by dsimp [r₂]; rw [if_pos ha]
      exact (Subtype.ext h2.symm : (⟨ol.b, ol.b_not_leaf⟩ : {v : V // v ∉ crossingLeaves H ol.c}) = ⟨r₂, hr2_not_leaf⟩) ▸ hbO
    · have h2 : r₂ = ol.a := by dsimp [r₂]; rw [if_neg ha]
      exact (Subtype.ext h2.symm : (⟨ol.a, ol.a_not_leaf⟩ : {v : V // v ∉ crossingLeaves H ol.c}) = ⟨r₂, hr2_not_leaf⟩) ▸ haO
  have hr1_my : r₁ = W.m.1 ∨ r₁ = W.y.1 := by
    have hmem := hr1_in_W
    simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1 | h1
    · exfalso; rcases hr12_cases with ⟨ha, _⟩ | ⟨hb, _⟩
      · exact hx_ne_a (h1.symm.trans ha)
      · exact hx_ne_b (h1.symm.trans hb)
    · exact Or.inl h1
    · exact Or.inr h1
  let o : {v : V // v ∉ crossingLeaves H ol.c} := if r₁ = W.m.1 then W.y else W.m
  have ho_my : o = W.m ∨ o = W.y := by dsimp [o]; split_ifs <;> simp
  have ho_ne_r1 : o.1 ≠ r₁ := by
    dsimp [o]; split_ifs with h
    · rw [h]; exact hmy_v.symm
    · rcases hr1_my with hm | hy
      · exact (h hm).elim
      · rw [hy]; exact hmy_v
  have hmy_eq_r1o : ({W.m.1, W.y.1} : Finset V) = {r₁, o.1} := by
    dsimp [o]; split_ifs with h
    · rw [h]
    · rcases hr1_my with hm | hy
      · exact (h hm).elim
      · rw [hy, Finset.pair_comm]
  have ho_deg2 : (leafDeletedCrossingGraph H ol.c).degree o = 2 := by
    rcases ho_my with h | h <;> rw [h]; exact W.hdm; exact W.hdy
  have ho_ne_a : o.1 ≠ ol.a := by
    intro hoa; rcases hr12_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ho_ne_r1 (hoa.trans h1.symm)
    · exact hr2_not_W (by rw [h2, ← hoa]; rcases ho_my with h | h <;> rw [h]; exact hmW; exact hyW)
  have ho_ne_b : o.1 ≠ ol.b := by
    intro hob; rcases hr12_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hr2_not_W (by rw [h2, ← hob]; rcases ho_my with h | h <;> rw [h]; exact hmW; exact hyW)
    · exact ho_ne_r1 (hob.trans h1.symm)
  have ho_ne_q : o.1 ≠ ol.q := by rcases ho_my with h | h <;> rw [h]; exact hm_ne_q; exact hy_ne_q
  have ho_ne_r : o.1 ≠ ol.r := by rcases ho_my with h | h <;> rw [h]; exact hm_ne_r; exact hy_ne_r
  obtain ⟨hoH3, _, hoN1, _⟩ := ol.J_ord_low_props ho_deg2 ho_ne_a ho_ne_b ho_ne_q ho_ne_r
  obtain ⟨d, hod_nc, hod_uniq⟩ := exists_unique_neighbor_deg_one hoN1
  let U : Finset V := {W.m.1, W.y.1}
  have hpU : ol.p ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨((ol.not_leaf_iff _).mp W.m.2).symm, ((ol.not_leaf_iff _).mp W.y.2).symm⟩
  have hr1_in_U : r₁ ∈ U := by rw [show U = {r₁, o.1} from hmy_eq_r1o]; simp
  have hr2_not_U : r₂ ∉ U := fun hm => hr2_not_W (by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h; exact h ▸ hmW; exact h ▸ hyW)
  have hU_one_root : (ol.a ∈ U ∧ ol.b ∉ U) ∨ (ol.b ∈ U ∧ ol.a ∉ U) := by
    rcases hr12_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1 ▸ hr1_in_U, h2 ▸ hr2_not_U⟩
    · exact Or.inr ⟨h1 ▸ hr1_in_U, h2 ▸ hr2_not_U⟩
  have hsum_U : ∑ v ∈ U, ol.effSlack v = 3 := by
    rw [show U = {r₁, o.1} from hmy_eq_r1o, Finset.sum_pair ho_ne_r1.symm,
      ol.effSlack_eq_two_of_root (by rcases hr12_cases with ⟨h1, _⟩ | ⟨h1, _⟩; exact Or.inl h1; exact Or.inr h1),
      ol.effSlack_ord_low ho_deg2 ho_ne_a ho_ne_b ho_ne_q ho_ne_r]
    norm_num
  have hFU_ge1 : 1 ≤ edgeCountIn (crossingGraph H ol.c) U := by
    rw [← Finset.card_singleton s(W.m.1, W.y.1)]
    exact card_le_edgeCountIn (fun e he => by
      rw [Finset.mem_singleton] at he; subst he
      exact mk_mem_edgeCountIn_filter W.hmy (by simp [U]) (by simp [U]))
  have hNU_0 : edgeCountIn (noncrossingGraph H ol.c) U = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    intro v₁ hv₁ v₂ hv₂ hnc
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
    · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
    · exact W.hmy.2 hnc.2
    · exact W.hmy.2 hnc.2.symm
    · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
  have hmax' : IsMaxCut H (ol.optRestoreCut U) := by
    apply ol.optRestoreCut_isMaxCut hpU
    rw [if_pos hU_one_root, hsum_U, hNU_0]; omega
  let S : Finset V := if ol.a ∈ U ∧ ol.b ∉ U then insert ol.p U else U
  have hopt_S : ol.optRestoreCut U = switchCut ol.c S := by
    unfold optRestoreCut; dsimp [S]; split_ifs <;> rfl
  rw [hopt_S] at hmax'
  have hS_sub : S ⊆ {ol.p, W.m.1, W.y.1} := by
    intro w hw; dsimp [S] at hw; split_ifs at hw <;> simp only [U, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    · exact hw
    · exact Or.inr hw
  have hS_cases : ∀ w ∈ S, (w = ol.p ∧ r₁ = ol.a) ∨ w = r₁ ∨ w = o.1 := by
    intro w hw; dsimp [S] at hw; rw [show U = {r₁, o.1} from hmy_eq_r1o] at hw
    split_ifs at hw with hcond
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · refine Or.inl ⟨rfl, ?_⟩
        rcases hr12_cases with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exact (hr2_not_U (h2.symm ▸ (by change ol.a ∈ ({W.m.1, W.y.1} : Finset V); rw [hmy_eq_r1o]; exact hcond.1))).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hm_in_S : W.m.1 ∈ S := by dsimp [S]; split_ifs <;> simp [U]
  have hy_in_S : W.y.1 ∈ S := by dsimp [S]; split_ifs <;> simp [U]
  have hr1_in_S : r₁ ∈ S := by dsimp [S]; split_ifs; exact Finset.mem_insert_of_mem hr1_in_U; exact hr1_in_U
  have ho_in_S : o.1 ∈ S := by rcases ho_my with h | h <;> rw [h]; exact hm_in_S; exact hy_in_S
  have hr2_not_S : r₂ ∉ S := by
    dsimp [S]; split_ifs
    · simp [((ol.not_leaf_iff _).mp hr2_not_leaf), hr2_not_U]
    · exact hr2_not_U
  have hx_not_S : W.x.1 ∉ S := by
    dsimp [S]; split_ifs
    · simp [((ol.not_leaf_iff _).mp W.x.2), U, hxm_v, hxy_v]
    · simp [U, hxm_v, hxy_v]
  have ht_not_S : W.t.1 ∉ S := by
    have htp : W.t.1 ≠ ol.p := (ol.J_high_props W.ht_hi).2.2.2.2.2.1
    have htm : W.t.1 ≠ W.m.1 := fun h => W.ht_not_in_W (by have : W.t = W.m := Subtype.ext h; simp [this])
    have hty : W.t.1 ≠ W.y.1 := fun h => W.ht_not_in_W (by have : W.t = W.y := Subtype.ext h; simp [this])
    dsimp [S]; split_ifs <;> simp [U, htp, htm, hty]
  have hs_not_S : W.s.1 ∉ S := by
    have hsp : W.s.1 ≠ ol.p := (ol.J_high_props W.hs_hi).2.2.2.2.2.1
    have hsm : W.s.1 ≠ W.m.1 := fun h => W.hs_not_in_W (by have : W.s = W.m := Subtype.ext h; simp [this])
    have hsy : W.s.1 ≠ W.y.1 := fun h => W.hs_not_in_W (by have : W.s = W.y := Subtype.ext h; simp [this])
    dsimp [S]; split_ifs <;> simp [U, hsp, hsm, hsy]
  have hxt_cr' : (crossingGraph H (switchCut ol.c S)).Adj W.x.1 W.t.1 :=
    switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_false hx_not_S ht_not_S, W.hxt⟩)
  have hxm_nc' : (noncrossingGraph H (switchCut ol.c S)).Adj W.x.1 W.m.1 :=
    switchCut_noncrossingGraph_adj.mpr (Or.inr ⟨by simp [hx_not_S, hm_in_S], W.hxm⟩)
  have hx_nbH : H.neighborFinset W.x.1 = {W.t.1, W.m.1} := by
    have htm : W.t.1 ≠ W.m.1 := fun h => W.ht_not_in_W (by have : W.t = W.m := Subtype.ext h; simp [this])
    exact neighborFinset_eq_pair hx_port htm W.hxt.1 W.hxm.1
  have hx_nbF' : (crossingGraph H (switchCut ol.c S)).neighborFinset W.x.1 = {W.t.1} := by
    ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    constructor
    · intro hxw
      have hwH : w ∈ H.neighborFinset W.x.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hxw.1
      rw [hx_nbH, Finset.mem_insert, Finset.mem_singleton] at hwH
      rcases hwH with rfl | rfl
      · rfl
      · exact (hxw.2 hxm_nc'.2).elim
    · rintro rfl; exact hxt_cr'
  have hx_leaf' : W.x.1 ∈ crossingLeaves H (switchCut ol.c S) := by
    simp only [crossingLeaves, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hx_nbF', Finset.card_singleton]
  let ol' := OneLeafCtx.mkOfLeaf ctx hmax' ⟨W.x.1, hx_leaf'⟩
  have hol'_c : ol'.c = switchCut ol.c S := rfl
  have hol'_p : ol'.p = W.x.1 := (Finset.mem_singleton.mp (ol'.hleaves ▸ hx_leaf')).symm
  have hol'_a : ol'.a = W.t.1 := by
    have ht_in : W.t.1 ∈ (crossingGraph H ol'.c).neighborFinset ol'.p :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hol'_p.symm ▸ hxt_cr')
    rw [ol'.p_neighborFinset_F, Finset.mem_singleton] at ht_in; exact ht_in.symm
  have hol'_b : ol'.b = W.m.1 := by
    have hm_in : W.m.1 ∈ (noncrossingGraph H ol'.c).neighborFinset ol'.p :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hol'_p.symm ▸ hxm_nc')
    rw [ol'.p_neighborFinset_N, Finset.mem_singleton] at hm_in; exact hm_in.symm
  have hpr1_cr' : (crossingGraph H ol'.c).Adj ol.p r₁ := by
    rcases hr12_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have haU : ol.a ∈ U := h1 ▸ hr1_in_U
      have hbU : ol.b ∉ U := h2 ▸ hr2_not_U
      have hpS : ol.p ∈ S := by dsimp [S]; rw [if_pos ⟨haU, hbU⟩]; simp
      exact switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_true hpS hr1_in_S, h1.symm ▸ ol.hpa⟩)
    · have haU : ol.a ∉ U := h2 ▸ hr2_not_U
      have hpS : ol.p ∉ S := by dsimp [S]; rw [if_neg (by simp [haU])]; exact hpU
      exact switchCut_crossingGraph_adj.mpr (Or.inr ⟨iff_of_false hpS (not_not.mpr hr1_in_S), h1.symm ▸ ol.hpb⟩)
  have hpr2_cr' : (crossingGraph H ol'.c).Adj ol.p r₂ := by
    rcases hr12_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have haU : ol.a ∈ U := h1 ▸ hr1_in_U
      have hbU : ol.b ∉ U := h2 ▸ hr2_not_U
      have hpS : ol.p ∈ S := by dsimp [S]; rw [if_pos ⟨haU, hbU⟩]; simp
      exact switchCut_crossingGraph_adj.mpr (Or.inr ⟨iff_of_true hpS hr2_not_S, h2.symm ▸ ol.hpb⟩)
    · have haU : ol.a ∉ U := h2 ▸ hr2_not_U
      have hpS : ol.p ∉ S := by dsimp [S]; rw [if_neg (by simp [haU])]; exact hpU
      exact switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_false hpS hr2_not_S, h2.symm ▸ ol.hpa⟩)
  have hp_nbH_r12 : H.neighborFinset ol.p = {r₁, r₂} := by
    rw [ol.p_neighborFinset_H]
    rcases hr12_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, Finset.pair_comm]
  have hd_ne_p : d ≠ ol.p := fun h => by
    have ho_in : o.1 ∈ (noncrossingGraph H ol.c).neighborFinset ol.p :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ (h ▸ hod_nc))
    rw [ol.p_neighborFinset_N, Finset.mem_singleton] at ho_in; exact ho_ne_b ho_in
  have hd_ne_a : d ≠ ol.a := fun h => by
    have hpos : 0 < (noncrossingGraph H ol.c).degree ol.a := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨o.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ (h ▸ hod_nc))⟩
    have := ol.a_deg.2.2; omega
  have hd_ne_b : d ≠ ol.b := fun h => by
    have ho_in : o.1 ∈ (noncrossingGraph H ol.c).neighborFinset ol.b :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ (h ▸ hod_nc))
    obtain ⟨w0, _, hw0⟩ := exists_unique_neighbor_deg_one ol.b_deg.2.2
    have hp_in : ol.p ∈ (noncrossingGraph H ol.c).neighborFinset ol.b :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ ol.hpb)
    rw [hw0, Finset.mem_singleton] at ho_in hp_in
    exact ((ol.not_leaf_iff _).mp o.2) (ho_in.trans hp_in.symm)
  have hd_ne_r1 : d ≠ r₁ := by rcases hr12_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]; exact hd_ne_a; exact hd_ne_b
  have hd_ne_o : d ≠ o.1 := (noncrossingGraph H ol.c).ne_of_adj ((noncrossingGraph H ol.c).symm.symm _ _ hod_nc)
  have hd_not_U : d ∉ U := by rw [show U = {r₁, o.1} from hmy_eq_r1o]; simp [hd_ne_r1, hd_ne_o]
  have hd_not_S : d ∉ S := by dsimp [S]; split_ifs; simp [hd_ne_p, hd_not_U]; exact hd_not_U
  have hd_H3 : H.degree d = 3 := by
    rcases ctx.deg_two_or_three d with h2 | h3
    · exfalso
      have hdN0 : (noncrossingGraph H ol.c).degree d = 0 := by
        rcases (ol.deg_two_iff_pqr d).mp h2 with h | h | h
        · exact (hd_ne_p h).elim
        · rw [h]; exact ol.q_deg_F.2
        · rw [h]; exact ol.r_deg_F.2
      have hpos : 0 < (noncrossingGraph H ol.c).degree d := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨o.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hod_nc)⟩
      omega
    · exact h3
  have hd_ne_x : d ≠ W.x.1 := fun h => by rw [h] at hd_H3; omega
  have hd_not_leaf : d ∉ crossingLeaves H ol.c := (ol.not_leaf_iff d).mpr hd_ne_p
  have hd_not_leaf' : d ∉ crossingLeaves H ol'.c := (ol'.not_leaf_iff d).mpr (by rw [hol'_p]; exact hd_ne_x)
  have hd_deg2_J : (leafDeletedCrossingGraph H ol.c).degree ⟨d, hd_not_leaf⟩ = 2 := by
    have hpos : 1 ≤ (noncrossingGraph H ol.c).degree d := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨o.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hod_nc)⟩
    have hsum := degree_crossing_add_noncrossing H ol.c d
    have hle := (maxCut_basic_degree ol.hmax d).1
    have hJ := ol.J_deg_eq ⟨d, hd_not_leaf⟩
    simp only [hd_ne_a, ↓reduceIte, Nat.sub_zero] at hJ; omega
  have hd_ne_t : d ≠ W.t.1 := fun h => by
    have := W.ht_hi; have he : (⟨d, hd_not_leaf⟩ : {v : V // v ∉ crossingLeaves H ol.c}) = W.t := Subtype.ext h
    rw [← he] at this; omega
  have hd_hi' : 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree ⟨d, hd_not_leaf'⟩ := by
    have hdN1 : (noncrossingGraph H ol.c).degree d = 1 := by
      have hsum := degree_crossing_add_noncrossing H ol.c d
      have hF2 : (crossingGraph H ol.c).degree d = 2 := by
        have := hd_deg2_J; rw [ol.J_deg_eq, if_neg hd_ne_a, Nat.sub_zero] at this; exact this
      omega
    obtain ⟨w0, _, hw0⟩ := exists_unique_neighbor_deg_one hdN1
    have ho_eq_w0 : o.1 = w0 :=
      Finset.mem_singleton.mp (hw0 ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hod_nc))
    have hnot_dr1 : ¬ H.Adj d r₁ := by
      have hor1 : H.Adj o.1 r₁ := by
        dsimp [o]; split_ifs with h
        · rw [h]; exact H.symm.symm _ _ W.hmy.1
        · rcases hr1_my with hm | hy
          · exact (h hm).elim
          · rw [hy]; exact W.hmy.1
      exact not_adj_of_cliqueFree_three ctx.htf (H.symm.symm _ _ hod_nc.1) hor1
    have hsub : H.neighborFinset d ⊆ (crossingGraph H ol'.c).neighborFinset d := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      by_cases hcol : ol.c d = ol.c w
      · have hdw_nc : (noncrossingGraph H ol.c).Adj d w := ⟨hw, hcol⟩
        have hw_eq_o : w = o.1 :=
          (Finset.mem_singleton.mp (hw0 ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hdw_nc)).trans ho_eq_w0.symm
        exact switchCut_crossingGraph_adj.mpr (Or.inr ⟨iff_of_false hd_not_S (not_not.mpr (hw_eq_o ▸ ho_in_S)), hdw_nc⟩)
      · have hdw_cr : (crossingGraph H ol.c).Adj d w := ⟨hw, hcol⟩
        have hw_not_S : w ∉ S := fun hwS => by
          rcases hS_cases w hwS with ⟨rfl, _⟩ | rfl | rfl
          · have hd_in : d ∈ H.neighborFinset ol.p := (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hw)
            rw [ol.p_neighborFinset_H, Finset.mem_insert, Finset.mem_singleton] at hd_in
            rcases hd_in with h | h; exact hd_ne_a h; exact hd_ne_b h
          · exact hnot_dr1 hw
          · exact hcol hod_nc.2.symm
        exact switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_false hd_not_S hw_not_S, hdw_cr⟩)
    have hJ' := ol'.J_deg_eq ⟨d, hd_not_leaf'⟩
    simp only [hol'_a, hd_ne_t, ↓reduceIte, Nat.sub_zero] at hJ'
    rw [hJ', ← SimpleGraph.card_neighborFinset_eq_degree]
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hd_H3] at hle; exact hle
  have hr2_ne_x : r₂ ≠ W.x.1 := fun h => hr2_not_W (h ▸ hxW)
  have hr2_ne_t : r₂ ≠ W.t.1 := fun h => by
    have := W.ht_hi; have hd2 := lowCompVerts_degree_eq_two hr2_in_O
    have he : (⟨r₂, hr2_not_leaf⟩ : {v : V // v ∉ crossingLeaves H ol.c}) = W.t := Subtype.ext h
    rw [← he] at this; omega
  have hr2_not_leaf' : r₂ ∉ crossingLeaves H ol'.c := (ol'.not_leaf_iff r₂).mpr (by rw [hol'_p]; exact hr2_ne_x)
  have hr2_hi' : 3 ≤ (leafDeletedCrossingGraph H ol'.c).degree ⟨r₂, hr2_not_leaf'⟩ := by
    have hdisj := lowCompVerts_disjoint (G := leafDeletedCrossingGraph H ol.c) W.otherCharged_ne
    have hsub : H.neighborFinset r₂ ⊆ (crossingGraph H ol'.c).neighborFinset r₂ := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      by_cases hwp : w = ol.p
      · rw [hwp]; exact (crossingGraph H ol'.c).symm.symm _ _ hpr2_cr'
      · have hw_not_leaf : w ∉ crossingLeaves H ol.c := (ol.not_leaf_iff w).mpr hwp
        have hcol : ol.c r₂ ≠ ol.c w := by
          intro hsame
          have hnc : (noncrossingGraph H ol.c).Adj r₂ w := ⟨hw, hsame⟩
          rcases hr12_cases with ⟨_, h2⟩ | ⟨_, h2⟩
          · rw [h2] at hnc
            have hwp' : w ∈ (noncrossingGraph H ol.c).neighborFinset ol.b := (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc
            obtain ⟨w0, _, hw0⟩ := exists_unique_neighbor_deg_one ol.b_deg.2.2
            have hp_in : ol.p ∈ (noncrossingGraph H ol.c).neighborFinset ol.b :=
              (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ ol.hpb)
            rw [hw0, Finset.mem_singleton] at hwp' hp_in
            exact hwp (hwp'.trans hp_in.symm)
          · rw [h2] at hnc
            have hpos : 0 < (noncrossingGraph H ol.c).degree ol.a := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hnc⟩
            have := ol.a_deg.2.2; omega
        have hw_not_S : w ∉ S := by
          intro hwS
          have hwU : w ∈ U := by
            dsimp [S] at hwS; split_ifs at hwS
            · simp only [Finset.mem_insert, hwp, false_or] at hwS; exact hwS
            · exact hwS
          have hw_in_W : ⟨w, hw_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.C := by
            rw [W.hverts]; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hwU
            rcases hwU with h | h
            · have he : (⟨w, hw_not_leaf⟩ : {v : V // v ∉ crossingLeaves H ol.c}) = W.m := Subtype.ext h
              rw [he]; simp
            · have he : (⟨w, hw_not_leaf⟩ : {v : V // v ∉ crossingLeaves H ol.c}) = W.y := Subtype.ext h
              rw [he]; simp
          have hw_in_O := mem_lowCompVerts_of_adj hr2_in_O
            (⟨hw, hcol⟩ : (leafDeletedCrossingGraph H ol.c).Adj ⟨r₂, hr2_not_leaf⟩ ⟨w, hw_not_leaf⟩)
            (lowCompVerts_degree_eq_two hw_in_W)
          exact Finset.disjoint_left.mp hdisj hw_in_O hw_in_W
        exact switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_false hr2_not_S hw_not_S, ⟨hw, hcol⟩⟩)
    have hr2H3 : H.degree r₂ = 3 := by rcases hr12_cases with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]; exact ol.b_deg.1; exact ol.a_deg.1
    have hJ' := ol'.J_deg_eq ⟨r₂, hr2_not_leaf'⟩
    simp only [hol'_a, hr2_ne_t, ↓reduceIte, Nat.sub_zero] at hJ'
    rw [hJ', ← SimpleGraph.card_neighborFinset_eq_degree]
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hr2H3] at hle; exact hle
  have hhigh_persist : ∀ v : {v : V // v ∉ crossingLeaves H ol.c},
      3 ≤ (leafDeletedCrossingGraph H ol.c).degree v → v ≠ W.t → v ≠ W.s →
      ∃ hvL' : v.1 ∉ crossingLeaves H ol'.c,
        3 ≤ (leafDeletedCrossingGraph H ol'.c).degree ⟨v.1, hvL'⟩ := by
    intro v hv_hi hvt hvs
    obtain ⟨_, _, hvF3, _, _, hvp, hva, hvb, _, _⟩ := ol.J_high_props hv_hi
    have hv_ne_x : v.1 ≠ W.x.1 := fun h => by have := W.hdx; have he : v = W.x := Subtype.ext h; rw [← he] at this; omega
    have hv_ne_m : v.1 ≠ W.m.1 := fun h => by have := W.hdm; have he : v = W.m := Subtype.ext h; rw [← he] at this; omega
    have hv_ne_y : v.1 ≠ W.y.1 := fun h => by have := W.hdy; have he : v = W.y := Subtype.ext h; rw [← he] at this; omega
    have hv_not_S : v.1 ∉ S := fun hvS => by
      have hv_in := hS_sub hvS; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
      rcases hv_in with h | h | h; exact hvp h; exact hv_ne_m h; exact hv_ne_y h
    have hvL' : v.1 ∉ crossingLeaves H ol'.c := (ol'.not_leaf_iff v.1).mpr (by rw [hol'_p]; exact hv_ne_x)
    refine ⟨hvL', ?_⟩
    have hsub : (crossingGraph H ol.c).neighborFinset v.1 ⊆ (crossingGraph H ol'.c).neighborFinset v.1 := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      have hw_not_S : w ∉ S := fun hwS => by
        have hw_in := hS_sub hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl | rfl
        · have hv_in : v.1 ∈ H.neighborFinset ol.p := (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ hw.1)
          rw [ol.p_neighborFinset_H, Finset.mem_insert, Finset.mem_singleton] at hv_in
          rcases hv_in with h | h; exact hva h; exact hvb h
        · have hv_in : v ∈ (leafDeletedCrossingGraph H ol.c).neighborFinset W.m :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H ol.c).symm.symm _ _ hw)
          rw [W.hNm, Finset.mem_insert, Finset.mem_singleton] at hv_in
          rcases hv_in with rfl | rfl; exact hv_ne_x rfl; exact hv_ne_y rfl
        · have hv_in : v ∈ (leafDeletedCrossingGraph H ol.c).neighborFinset W.y :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr ((crossingGraph H ol.c).symm.symm _ _ hw)
          rw [W.hNy, Finset.mem_insert, Finset.mem_singleton] at hv_in
          rcases hv_in with rfl | rfl; exact hv_ne_m rfl; exact hvs rfl
      exact switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_false hv_not_S hw_not_S, hw⟩)
    have hJ' := ol'.J_deg_eq ⟨v.1, hvL'⟩
    simp only [hol'_a, show v.1 ≠ W.t.1 from fun h => hvt (Subtype.ext h), ↓reduceIte, Nat.sub_zero] at hJ'
    rw [hJ', ← SimpleGraph.card_neighborFinset_eq_degree]
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hvF3] at hle; exact hle
  obtain ⟨W₁', hW1'_verts, hW1'_ext⟩ := step4_build_W1' W hr12_cases hr1_ne_r2 hr1_my rfl hoH3 hod_nc
    hm_in_S hy_in_S ho_in_S hs_not_S hd_not_S hol'_c hol'_p hpr1_cr' hpr2_cr' hp_nbH_r12
    hd_ne_r1 hd_ne_x hd_not_leaf hd_not_leaf' hd_deg2_J hd_hi' hr2_not_leaf' hr2_hi'
  exact step4_finish_contradiction W W₁' hx_qr hm_ne_q hm_ne_r hy_ne_q hy_ne_r hr12_cases hr1_my
    hr2_not_leaf hr2_in_O hr2_ne_t hr2_not_leaf' hr2_hi' hd_not_leaf' hod_uniq
    hS_sub hS_cases hm_in_S hy_in_S hr2_not_S ht_not_S hs_not_S hol'_c hol'_p hol'_a hol'_b
    hpr2_cr' hW1'_verts hW1'_ext hhigh_persist

/-- Step 4: In every maximum cut with a crossing leaf, BOTH charged low components are triples
with their port CENTRAL (neither endpoint can be a port). -/
private lemma step4_port_central {ol : OneLeafCtx ctx} (W : ChargedTriple ol) :
    H.degree W.m.1 = 2 := by
  have hq_or_r : ol.q ∈ W.vertsV ∨ ol.r ∈ W.vertsV := by
    rcases W.C_eq_compQ_or_compR with hQ | hR
    · left
      have hq : ⟨ol.q, ol.q_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.C :=
        hQ.symm ▸ ol.q_mem_compQ
      rw [W.hverts, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq
      unfold ChargedTriple.vertsV; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hq with h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (congrArg Subtype.val h))
    · right
      have hr : ⟨ol.r, ol.r_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) W.C :=
        hR.symm ▸ ol.r_mem_compR
      rw [W.hverts, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hr
      unfold ChargedTriple.vertsV; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hr with h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (congrArg Subtype.val h))
  have hex_port : H.degree W.x.1 = 2 ∨ H.degree W.m.1 = 2 ∨ H.degree W.y.1 = 2 := by
    rcases hq_or_r with hq | hr
    · simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with h | h | h <;> rw [← h]
      · exact Or.inl ol.q_deg_H
      · exact Or.inr (Or.inl ol.q_deg_H)
      · exact Or.inr (Or.inr ol.q_deg_H)
    · simp only [ChargedTriple.vertsV, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with h | h | h <;> rw [← h]
      · exact Or.inl ol.r_deg_H
      · exact Or.inr (Or.inl ol.r_deg_H)
      · exact Or.inr (Or.inr ol.r_deg_H)
  rcases hex_port with hx | hm | hy
  · exact (step4_no_endport_triple_left W hx).elim
  · exact hm
  · exact (step4_no_endport_triple_left W.reverse hy).elim

/-! ### Section 6: Step 5 — Both Ports Central Contradiction -/

/-- Step 5: Once both charged low components of `J = F - p` are rooted triples with central ports
(`a - q' - y` and `b - r' - e`), switching `{p, a, q', y}` yields a leaf-free maximum cut `c'`
whose crossing graph `F'` has a unique low component of order `≥ 3` (the uncharged 4-path
`p - a - q' - y`), hence `hyChargedCount F' = 0` and Henning–Yeo gives `ι₁(H) ≤ k - 1`. -/
private lemma step5_both_ports_central_contradiction (ol : OneLeafCtx ctx) : False := by
  classical
  -- Step 5.1: Orient the two charged triples as `W_a : a - q' - y` and `W_b : b - r' - e`.
  have hst1 := ol.step1_two_charged_components
  have hQ_ch := hst1.2.2.1
  have hR_ch := hst1.2.2.2.1
  have hQ_card3 := (ol.step4_both_rooted_triples hQ_ch).1
  have hR_card3 := (ol.step4_both_rooted_triples hR_ch).1
  have hQR_ne := hst1.2.1
  let WQ_raw := ol.chargedTripleOfCardThree hQ_ch hQ_card3
  have ha_in_Q_or_R : ⟨ol.a, ol.a_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) ol.compQ ∨
      ⟨ol.a, ol.a_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) ol.compR := by
    rcases (ol.step4_both_rooted_triples hQ_ch).2 with ⟨haQ, _⟩ | ⟨hbQ, _⟩
    · exact Or.inl haQ
    · right
      have hb_in_WQ : ol.b ∈ WQ_raw.vertsV := by
        change ⟨ol.b, ol.b_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) WQ_raw.C at hbQ
        rw [WQ_raw.hverts] at hbQ
        unfold ChargedTriple.vertsV; simp only [Finset.mem_insert, Finset.mem_singleton] at hbQ ⊢
        rcases hbQ with h | h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (congrArg Subtype.val h))
      have ha_other := (WQ_raw.rootSep_of_step4.2 hb_in_WQ).2
      have hO : WQ_raw.otherCharged = ol.compR := by
        unfold ChargedTriple.otherCharged
        have hC : WQ_raw.C = ol.compQ := rfl
        rw [if_pos hC]
      exact hO ▸ ha_other
  let Ca := if ⟨ol.a, ol.a_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) ol.compQ
      then ol.compQ else ol.compR
  have hCa_ch : IsChargedLowComp (leafDeletedCrossingGraph H ol.c) Ca := by
    dsimp [Ca]; split_ifs; exact hQ_ch; exact hR_ch
  have hCa_card3 : (lowCompVerts (leafDeletedCrossingGraph H ol.c) Ca).card = 3 := by
    dsimp [Ca]; split_ifs; exact hQ_card3; exact hR_card3
  have ha_in_Ca : ⟨ol.a, ol.a_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) Ca := by
    dsimp [Ca]; split_ifs with h
    · exact h
    · exact ha_in_Q_or_R.resolve_left h
  let Wa_raw := ol.chargedTripleOfCardThree hCa_ch hCa_card3
  have ha_end_Wa : ⟨ol.a, ol.a_not_leaf⟩ = Wa_raw.x ∨ ⟨ol.a, ol.a_not_leaf⟩ = Wa_raw.y := by
    have hm := step4_port_central Wa_raw
    have hmem : ⟨ol.a, ol.a_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) Wa_raw.C := ha_in_Ca
    rw [Wa_raw.hverts, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact Or.inl h
    · exfalso; have ha3 := ol.a_deg.1; rw [show ol.a = Wa_raw.m.1 from congrArg Subtype.val h] at ha3; omega
    · exact Or.inr h
  let Wa : ChargedTriple ol := if ⟨ol.a, ol.a_not_leaf⟩ = Wa_raw.x then Wa_raw else Wa_raw.reverse
  have hWa_x : Wa.x = ⟨ol.a, ol.a_not_leaf⟩ := by
    dsimp [Wa]; split_ifs with h
    · exact h.symm
    · exact (ha_end_Wa.resolve_left h).symm
  have hWa_x_val : Wa.x.1 = ol.a := congrArg Subtype.val hWa_x
  have hWa_m_port : H.degree Wa.m.1 = 2 := step4_port_central Wa
  have ha_in_WaV : ol.a ∈ Wa.vertsV := by unfold ChargedTriple.vertsV; rw [hWa_x_val]; simp
  have hb_in_Ob : ⟨ol.b, ol.b_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) Wa.otherCharged :=
    (Wa.rootSep_of_step4.1 ha_in_WaV).2
  have hOb_card3 := (ol.step4_both_rooted_triples Wa.otherCharged_isCharged).1
  let Wb_raw := ol.chargedTripleOfCardThree Wa.otherCharged_isCharged hOb_card3
  have hb_end_Wb : ⟨ol.b, ol.b_not_leaf⟩ = Wb_raw.x ∨ ⟨ol.b, ol.b_not_leaf⟩ = Wb_raw.y := by
    have hm := step4_port_central Wb_raw
    have hmem : ⟨ol.b, ol.b_not_leaf⟩ ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) Wb_raw.C := hb_in_Ob
    rw [Wb_raw.hverts, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact Or.inl h
    · exfalso; have hb3 := ol.b_deg.1; rw [show ol.b = Wb_raw.m.1 from congrArg Subtype.val h] at hb3; omega
    · exact Or.inr h
  let Wb : ChargedTriple ol := if ⟨ol.b, ol.b_not_leaf⟩ = Wb_raw.x then Wb_raw else Wb_raw.reverse
  have hWb_C : Wb.C = Wa.otherCharged := by dsimp [Wb, Wb_raw]; split_ifs <;> rfl
  have hWb_x : Wb.x = ⟨ol.b, ol.b_not_leaf⟩ := by
    dsimp [Wb]; split_ifs with h
    · exact h.symm
    · exact (hb_end_Wb.resolve_left h).symm
  have hWb_x_val : Wb.x.1 = ol.b := congrArg Subtype.val hWb_x
  have hWb_m_port : H.degree Wb.m.1 = 2 := step4_port_central Wb
  -- Short aliases for vertices of `W_a = a - q' - y` and `W_b = b - r' - e`.
  let q' := Wa.m
  let y := Wa.y
  let t := Wa.t
  let s := Wa.s
  let r' := Wb.m
  let e := Wb.y
  let tb := Wb.t
  let sb := Wb.s
  have hdisj_ab : Disjoint (lowCompVerts (leafDeletedCrossingGraph H ol.c) Wa.C)
      (lowCompVerts (leafDeletedCrossingGraph H ol.c) Wb.C) :=
    lowCompVerts_disjoint (G := leafDeletedCrossingGraph H ol.c) (hWb_C ▸ Wa.otherCharged_ne.symm)
  have hdisj_vals : ∀ u ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) Wa.C,
      ∀ v ∈ lowCompVerts (leafDeletedCrossingGraph H ol.c) Wb.C, u.1 ≠ v.1 := by
    intro u hu v hv heq
    exact Finset.disjoint_left.mp hdisj_ab hu ((Subtype.ext heq : u = v) ▸ hv)
  -- Distinctness & basic properties.
  have haq_ne : ol.a ≠ q'.1 := by rw [← hWa_x_val]; exact fun h => Wa.hxm_ne (Subtype.ext h)
  have hay_ne : ol.a ≠ y.1 := by rw [← hWa_x_val]; exact fun h => Wa.hxy_ne (Subtype.ext h)
  have hqy_ne : q'.1 ≠ y.1 := fun h => Wa.hmy_ne (Subtype.ext h)
  have hpa_ne : ol.p ≠ ol.a := (crossingGraph H ol.c).ne_of_adj ol.hpa
  have hpb_ne : ol.p ≠ ol.b := (noncrossingGraph H ol.c).ne_of_adj ol.hpb
  have hpq'_ne : ol.p ≠ q'.1 := ((ol.not_leaf_iff _).mp q'.2).symm
  have hpy_ne : ol.p ≠ y.1 := ((ol.not_leaf_iff _).mp y.2).symm
  have hpr'_ne : ol.p ≠ r'.1 := ((ol.not_leaf_iff _).mp r'.2).symm
  have hpe_ne : ol.p ≠ e.1 := ((ol.not_leaf_iff _).mp e.2).symm
  have hqr'_ne : q'.1 ≠ r'.1 := hdisj_vals q' Wa.hm_mem r' Wb.hm_mem
  have hports_pqr' : ∀ v : V, H.degree v = 2 → v = ol.p ∨ v = q'.1 ∨ v = r'.1 := by
    intro v hv2
    have hsub : ({ol.p, q'.1, r'.1} : Finset V) ⊆ {ctx.p₁, ctx.p₂, ctx.p₃} := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact (ctx.deg_two_iff _).mp ol.p_deg.1
      · exact (ctx.deg_two_iff _).mp hWa_m_port
      · exact (ctx.deg_two_iff _).mp hWb_m_port
    have heq : ({ol.p, q'.1, r'.1} : Finset V) = {ctx.p₁, ctx.p₂, ctx.p₃} :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [ctx.ports_card, Finset.card_insert_of_notMem (by simp [hpq'_ne, hpr'_ne]),
          Finset.card_pair hqr'_ne])
    have hv_in : v ∈ ({ol.p, q'.1, r'.1} : Finset V) := heq ▸ (ctx.deg_two_iff v).mp hv2
    simpa [Finset.mem_insert, Finset.mem_singleton] using hv_in
  have hy_ne_q' : y.1 ≠ q'.1 := hqy_ne.symm
  have hy_ne_r' : y.1 ≠ r'.1 := hdisj_vals y Wa.hy_mem r' Wb.hm_mem
  have hy_ne_b : y.1 ≠ ol.b := hWb_x_val ▸ hdisj_vals y Wa.hy_mem Wb.x Wb.hx_mem
  have hy_degH : H.degree y.1 = 3 := by
    by_contra hne3
    rcases ctx.deg_two_or_three y.1 with h2 | h3
    · rcases hports_pqr' y.1 h2 with h | h | h
      · exact hpy_ne h.symm
      · exact hy_ne_q' h
      · exact hy_ne_r' h
    · exact hne3 h3
  have hy_not_qr : y.1 ≠ ol.q ∧ y.1 ≠ ol.r := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at hy_degH; have := ol.q_deg_H; omega
    · rw [h] at hy_degH; have := ol.r_deg_H; omega
  -- Step 5.2: Switch `U = {a, q', y}` and restore `p` -> `S = {p, a, q', y}` is a maximum cut.
  let U : Finset V := {ol.a, q'.1, y.1}
  let S : Finset V := {ol.p, ol.a, q'.1, y.1}
  have hpU : ol.p ∉ U := by simp [U, hpa_ne, hpq'_ne, hpy_ne]
  have haU : ol.a ∈ U := by simp [U]
  have hbU : ol.b ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ol.a_ne_b.symm, (hWb_x_val ▸ hdisj_vals q' Wa.hm_mem Wb.x Wb.hx_mem).symm, hy_ne_b.symm⟩
  have hU_one_root : (ol.a ∈ U ∧ ol.b ∉ U) ∨ (ol.b ∈ U ∧ ol.a ∉ U) := Or.inl ⟨haU, hbU⟩
  have hsum_U : ∑ v ∈ U, ol.effSlack v = 5 := by
    rw [show U = insert ol.a {q'.1, y.1} from rfl,
      Finset.sum_insert (by simp [haq_ne, hay_ne]),
      Finset.sum_pair hqy_ne]
    have ha_s : ol.effSlack ol.a = 2 := ol.effSlack_eq_two_of_root (Or.inl rfl)
    have hq'_s : ol.effSlack q'.1 = 2 := by
      rcases (ol.deg_two_iff_pqr q'.1).mp hWa_m_port with h | h | h
      · exact (hpq'_ne h.symm).elim
      · rw [h]; exact ol.effSlack_q
      · rw [h]; exact ol.effSlack_r
    have hy_s : ol.effSlack y.1 = 1 :=
      ol.effSlack_ord_low Wa.hdy hay_ne.symm hy_ne_b hy_not_qr.1 hy_not_qr.2
    omega
  have haq_cr : (crossingGraph H ol.c).Adj ol.a q'.1 := hWa_x_val ▸ Wa.hxm
  have hqy_cr : (crossingGraph H ol.c).Adj q'.1 y.1 := Wa.hmy
  have hFU_ge2 : 2 ≤ edgeCountIn (crossingGraph H ol.c) U := by
    let E : Finset (Sym2 V) := {s(ol.a, q'.1), s(q'.1, y.1)}
    have hEcard : E.card = 2 := Finset.card_pair (fun heq => by
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact haq_ne h
      · exact hay_ne h)
    rw [← hEcard]
    refine card_le_edgeCountIn (fun e he => ?_)
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact mk_mem_edgeCountIn_filter haq_cr (by simp [U]) (by simp [U])
    · exact mk_mem_edgeCountIn_filter hqy_cr (by simp [U]) (by simp [U])
  have hnot_ay : ¬ H.Adj ol.a y.1 := not_adj_of_cliqueFree_three ctx.htf haq_cr.1 hqy_cr.1
  have hNU_0 : edgeCountIn (noncrossingGraph H ol.c) U = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    intro u hu v hv hnc
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
    · exact haq_cr.2 hnc.2
    · exact hnot_ay hnc.1
    · exact haq_cr.2 hnc.2.symm
    · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
    · exact hqy_cr.2 hnc.2
    · exact hnot_ay (H.symm.symm _ _ hnc.1)
    · exact hqy_cr.2 hnc.2.symm
    · exact (noncrossingGraph H ol.c).loopless.irrefl _ hnc
  let c' : V → Bool := switchCut ol.c S
  have hopt_eq : ol.optRestoreCut U = c' := by
    unfold optRestoreCut; rw [if_pos ⟨haU, hbU⟩]
  have hmax' : IsMaxCut H c' := by
    rw [← hopt_eq]
    apply ol.optRestoreCut_isMaxCut hpU
    rw [if_pos hU_one_root, hsum_U, hNU_0]; omega
  let F' := crossingGraph H c'
  -- Step 5.3: Find `y`'s unique noncrossing mate `d` in `ol.c`; show `d ∉ S`, `d ≠ b`, `¬H.Adj b d`, `F'.degree d = 3`.
  have hy_F_deg : (crossingGraph H ol.c).degree y.1 = 2 := by
    have hJ := ol.J_deg_eq y
    simp only [hay_ne.symm, ↓reduceIte, Nat.sub_zero] at hJ
    rw [← hJ]; exact Wa.hdy
  have hy_N_deg : (noncrossingGraph H ol.c).degree y.1 = 1 := by
    have hsum := degree_crossing_add_noncrossing H ol.c y.1; omega
  obtain ⟨d, hyd_nc, hyd_uniq⟩ := exists_unique_neighbor_deg_one hy_N_deg
  have hd_col : ol.c d = ol.c ol.a := by
    have hcy_a : ol.c y.1 = ol.c ol.a := by rw [← hWa_x_val]; exact Wa.colors.1.symm
    exact hyd_nc.2.symm.trans hcy_a
  have hd_ne_b : d ≠ ol.b := fun h => ol.col_a_ne_b (hd_col.symm.trans (congrArg ol.c h))
  have hd_ne_p : d ≠ ol.p := fun h => by
    have hy_in : y.1 ∈ (noncrossingGraph H ol.c).neighborFinset ol.p :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ (h ▸ hyd_nc))
    rw [ol.p_neighborFinset_N, Finset.mem_singleton] at hy_in
    exact hy_ne_b hy_in
  have hd_ne_a : d ≠ ol.a := fun h => hnot_ay (H.symm.symm _ _ (h ▸ hyd_nc.1))
  have hd_ne_q' : d ≠ q'.1 := fun h => hqy_cr.2 (hyd_nc.2.trans (congrArg ol.c h)).symm
  have hd_ne_y : d ≠ y.1 := (noncrossingGraph H ol.c).ne_of_adj hyd_nc |>.symm
  have hd_not_S : d ∉ S := by simp [S, hd_ne_p, hd_ne_a, hd_ne_q', hd_ne_y]
  have hd_degH : H.degree d = 3 := by
    by_contra hne3
    rcases ctx.deg_two_or_three d with h2 | h3
    · have hd_N_pos : 0 < (noncrossingGraph H ol.c).degree d := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hyd_nc)⟩
      have hd_not_leaf : d ∉ crossingLeaves H ol.c := by
        rw [ol.hleaves, Finset.mem_singleton]; exact hd_ne_p
      have hd_F_ne1 : (crossingGraph H ol.c).degree d ≠ 1 := fun h1 =>
        hd_not_leaf (Finset.mem_filter.mpr ⟨Finset.mem_univ d, h1⟩)
      have hbas := (maxCut_basic_degree ol.hmax d).2.2 h2
      have hsum := degree_crossing_add_noncrossing H ol.c d
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbas
      omega
    · exact hne3 h3
  have hd_ne_r' : d ≠ r'.1 := fun h => by
    have hr'_H2 : H.degree r'.1 = 2 := hWb_m_port
    rw [h] at hd_degH; omega
  have hd_F_deg : (crossingGraph H ol.c).degree d = 2 := by
    have hbas := (maxCut_basic_degree ol.hmax d).2.1 hd_degH
    have hsum := degree_crossing_add_noncrossing H ol.c d
    have hd_N_pos : 0 < (noncrossingGraph H ol.c).degree d := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hyd_nc)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbas
    omega
  -- `q'`'s `H`-neighbors are `{a, y}`, `r'`'s `H`-neighbors are `{b, e}`, `p`'s are `{a, b}`.
  have hq'_nbH : H.neighborFinset q'.1 = {ol.a, y.1} :=
    neighborFinset_eq_pair hWa_m_port hay_ne (H.symm.symm _ _ haq_cr.1) hqy_cr.1
  have hbr'_cr : (crossingGraph H ol.c).Adj ol.b r'.1 := hWb_x_val ▸ Wb.hxm
  have hr'e_cr : (crossingGraph H ol.c).Adj r'.1 e.1 := Wb.hmy
  have hbe_ne : ol.b ≠ e.1 := by rw [← hWb_x_val]; exact fun h => Wb.hxy_ne (Subtype.ext h)
  have hr'_nbH : H.neighborFinset r'.1 = {ol.b, e.1} :=
    neighborFinset_eq_pair hWb_m_port hbe_ne (H.symm.symm _ _ hbr'_cr.1) hr'e_cr.1
  -- Show `F'.degree d = 3`.
  have hyd_cr' : F'.Adj y.1 d :=
    switchCut_crossingGraph_adj.mpr (Or.inr ⟨by simp [S, hd_not_S], hyd_nc⟩)
  have hd_deg_F' : F'.degree d = 3 := by
    have hsub : insert y.1 ((crossingGraph H ol.c).neighborFinset d) ⊆ F'.neighborFinset d := by
      intro w hw
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | hcr
      · exact F'.symm.symm _ _ hyd_cr'
      · have hw_not_S : w ∉ S := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have hd_in : d ∈ H.neighborFinset ol.p :=
              (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ (h ▸ hcr.1))
            rw [ol.p_neighborFinset_H, Finset.mem_insert, Finset.mem_singleton] at hd_in
            rcases hd_in with h1 | h1; exact hd_ne_a h1; exact hd_ne_b h1
          · exact hcr.2 (hd_col.trans (congrArg ol.c h.symm))
          · have hd_in : d ∈ H.neighborFinset q'.1 :=
              (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ (h ▸ hcr.1))
            rw [hq'_nbH, Finset.mem_insert, Finset.mem_singleton] at hd_in
            rcases hd_in with h1 | h1; exact hd_ne_a h1; exact hd_ne_y h1
          · exact hcr.2 (hyd_nc.2.symm.trans (congrArg ol.c h.symm))
        exact switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_false hd_not_S hw_not_S, hcr⟩)
    have hy_not_in : y.1 ∉ (crossingGraph H ol.c).neighborFinset d := fun hm =>
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hm).2 hyd_nc.2.symm
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hy_not_in, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree, hd_F_deg] at hle
    have hleH : F'.degree d ≤ H.degree d := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun w hw => (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).1)
    omega
  -- Step 5.4: `b`'s neighbors in `H` and `F'`: `F'.degree b = 3` and `¬H.Adj b d`.
  have hbtb_cr : (crossingGraph H ol.c).Adj ol.b tb.1 := hWb_x_val ▸ Wb.hxt
  have htb_not_S : tb.1 ∉ S := by
    have hhi : 3 ≤ (leafDeletedCrossingGraph H ol.c).degree tb := Wb.ht_hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨(ol.J_high_props Wb.ht_hi).2.2.2.2.2.1, ?_, ?_, ?_⟩
    · intro h; have h2 := Wa.hdx; rw [show Wa.x = tb from Subtype.ext (hWa_x_val.trans h.symm)] at h2; omega
    · intro h; have h2 : (leafDeletedCrossingGraph H ol.c).degree q' = 2 := Wa.hdm; rw [show q' = tb from Subtype.ext h.symm] at h2; omega
    · intro h; have h2 : (leafDeletedCrossingGraph H ol.c).degree y = 2 := Wa.hdy; rw [show y = tb from Subtype.ext h.symm] at h2; omega
  have htb_ne_p : tb.1 ≠ ol.p := (ol.J_high_props Wb.ht_hi).2.2.2.2.2.1
  have htb_ne_r' : tb.1 ≠ r'.1 := fun h => by
    have hhi : 3 ≤ (leafDeletedCrossingGraph H ol.c).degree tb := Wb.ht_hi
    have h2 : (leafDeletedCrossingGraph H ol.c).degree r' = 2 := Wb.hdm
    rw [show r' = tb from Subtype.ext h.symm] at h2; omega
  have hb_nbH : H.neighborFinset ol.b = {ol.p, r'.1, tb.1} :=
    neighborFinset_eq_triple ol.b_deg.1 hpr'_ne htb_ne_p.symm htb_ne_r'.symm
      (H.symm.symm _ _ ol.hpb.1) hbr'_cr.1 hbtb_cr.1
  have hnot_bd : ¬ H.Adj ol.b d := by
    intro hbd
    have hd_in : d ∈ H.neighborFinset ol.b := (SimpleGraph.mem_neighborFinset _ _ _).mpr hbd
    rw [hb_nbH, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd_in
    rcases hd_in with h | h | h
    · exact hd_ne_p h
    · exact hd_ne_r' h
    · have hN0 : (noncrossingGraph H ol.c).degree tb.1 = 0 := (ol.J_high_props Wb.ht_hi).2.2.2.1
      have hpos : 0 < (noncrossingGraph H ol.c).degree d := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hyd_nc)⟩
      rw [h] at hpos; omega
  have hb_not_S : ol.b ∉ S := by simp [S, hpb_ne.symm, ol.a_ne_b.symm, (hWb_x_val ▸ hdisj_vals q' Wa.hm_mem Wb.x Wb.hx_mem).symm, hy_ne_b.symm]
  have hr'_not_S : r'.1 ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpr'_ne.symm, (hWa_x_val ▸ hdisj_vals Wa.x Wa.hx_mem r' Wb.hm_mem).symm, hqr'_ne.symm, hy_ne_r'.symm⟩
  have he_not_S : e.1 ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hpe_ne.symm, (hWa_x_val ▸ hdisj_vals Wa.x Wa.hx_mem e Wb.hy_mem).symm,
      (hdisj_vals q' Wa.hm_mem e Wb.hy_mem).symm, (hdisj_vals y Wa.hy_mem e Wb.hy_mem).symm⟩
  have hpb_cr' : F'.Adj ol.p ol.b :=
    switchCut_crossingGraph_adj.mpr (Or.inr ⟨by simp [S, hb_not_S], ol.hpb⟩)
  have hpa_cr' : F'.Adj ol.p ol.a :=
    switchCut_crossingGraph_adj.mpr (Or.inl ⟨by simp [S], ol.hpa⟩)
  have haq'_cr' : F'.Adj ol.a q'.1 :=
    switchCut_crossingGraph_adj.mpr (Or.inl ⟨by simp [S], haq_cr⟩)
  have hq'y_cr' : F'.Adj q'.1 y.1 :=
    switchCut_crossingGraph_adj.mpr (Or.inl ⟨by simp [S], hqy_cr⟩)
  have hbr'_cr' : F'.Adj ol.b r'.1 :=
    switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_false hb_not_S hr'_not_S, hbr'_cr⟩)
  have hr'e_cr' : F'.Adj r'.1 e.1 :=
    switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_false hr'_not_S he_not_S, hr'e_cr⟩)
  have hbtb_cr' : F'.Adj ol.b tb.1 :=
    switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_false hb_not_S htb_not_S, hbtb_cr⟩)
  have hb_deg_F' : F'.degree ol.b = 3 := by
    have hnb : F'.neighborFinset ol.b = {ol.p, r'.1, tb.1} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw; have := (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.1; rw [hb_nbH] at this
        simpa [Finset.mem_insert, Finset.mem_singleton] using this
      · rintro (rfl | rfl | rfl)
        · exact F'.symm.symm _ _ hpb_cr'
        · exact hbr'_cr'
        · exact hbtb_cr'
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
      Finset.card_insert_of_notMem (by simp [hpr'_ne, htb_ne_p.symm]), Finset.card_pair htb_ne_r'.symm]
  -- Step 5.5: Exact `F'`-neighborhoods and degrees of `p, a, q', y, r'`, and leaf-freeness of `F'`.
  have hp_nbF' : F'.neighborFinset ol.p = {ol.a, ol.b} := by
    ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw; have := (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.1; rw [ol.p_neighborFinset_H] at this
      simpa [Finset.mem_insert, Finset.mem_singleton] using this
    · rintro (rfl | rfl); exact hpa_cr'; exact hpb_cr'
  have hp_deg_F' : F'.degree ol.p = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hp_nbF', Finset.card_pair ol.a_ne_b]
  have hq'_nbF' : F'.neighborFinset q'.1 = {ol.a, y.1} := by
    ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw; have := (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.1; rw [hq'_nbH] at this
      simpa [Finset.mem_insert, Finset.mem_singleton] using this
    · rintro (rfl | rfl); exact F'.symm.symm _ _ haq'_cr'; exact hq'y_cr'
  have hq'_deg_F' : F'.degree q'.1 = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hq'_nbF', Finset.card_pair hay_ne]
  have hr'_nbF' : F'.neighborFinset r'.1 = {ol.b, e.1} := by
    ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw; have := (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.1; rw [hr'_nbH] at this
      simpa [Finset.mem_insert, Finset.mem_singleton] using this
    · rintro (rfl | rfl); exact F'.symm.symm _ _ hbr'_cr'; exact hr'e_cr'
  have hr'_deg_F' : F'.degree r'.1 = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hr'_nbF', Finset.card_pair hbe_ne]
  have hat_cr : (crossingGraph H ol.c).Adj ol.a t.1 := hWa_x_val ▸ Wa.hxt
  have ht_not_S : t.1 ∉ S := by
    have hhi : 3 ≤ (leafDeletedCrossingGraph H ol.c).degree t := Wa.ht_hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨(ol.J_high_props Wa.ht_hi).2.2.2.2.2.1, ?_, ?_, ?_⟩
    · intro h; have h2 := Wa.hdx; rw [show Wa.x = t from Subtype.ext (hWa_x_val.trans h.symm)] at h2; omega
    · intro h; have h2 : (leafDeletedCrossingGraph H ol.c).degree q' = 2 := Wa.hdm; rw [show q' = t from Subtype.ext h.symm] at h2; omega
    · intro h; have h2 : (leafDeletedCrossingGraph H ol.c).degree y = 2 := Wa.hdy; rw [show y = t from Subtype.ext h.symm] at h2; omega
  have ht_ne_p : t.1 ≠ ol.p := (ol.J_high_props Wa.ht_hi).2.2.2.2.2.1
  have ht_ne_q' : t.1 ≠ q'.1 := fun h => Wa.ht_not_in_W (by have : Wa.t = Wa.m := Subtype.ext h; simp [this])
  have ha_nbH : H.neighborFinset ol.a = {ol.p, q'.1, t.1} :=
    neighborFinset_eq_triple ol.a_deg.1 hpq'_ne ht_ne_p.symm ht_ne_q'.symm
      (H.symm.symm _ _ ol.hpa.1) haq_cr.1 hat_cr.1
  have hat_nc' : (noncrossingGraph H c').Adj ol.a t.1 :=
    switchCut_noncrossingGraph_adj.mpr (Or.inr ⟨by simp [S, ht_not_S], hat_cr⟩)
  have ha_nbF' : F'.neighborFinset ol.a = {ol.p, q'.1} := by
    ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw; have := (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.1; rw [ha_nbH] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hw.2 hat_nc'.2).elim
    · rintro (rfl | rfl); exact F'.symm.symm _ _ hpa_cr'; exact haq'_cr'
  have ha_deg_F' : F'.degree ol.a = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ha_nbF', Finset.card_pair hpq'_ne]
  have hs_not_S : s.1 ∉ S := by
    have hhi : 3 ≤ (leafDeletedCrossingGraph H ol.c).degree s := Wa.hs_hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨(ol.J_high_props Wa.hs_hi).2.2.2.2.2.1, ?_, ?_, ?_⟩
    · intro h; have h2 := Wa.hdx; rw [show Wa.x = s from Subtype.ext (hWa_x_val.trans h.symm)] at h2; omega
    · intro h; have h2 : (leafDeletedCrossingGraph H ol.c).degree q' = 2 := Wa.hdm; rw [show q' = s from Subtype.ext h.symm] at h2; omega
    · intro h; have h2 : (leafDeletedCrossingGraph H ol.c).degree y = 2 := Wa.hdy; rw [show y = s from Subtype.ext h.symm] at h2; omega
  have hs_ne_q' : s.1 ≠ q'.1 := fun h => Wa.hs_not_in_W (by have : Wa.s = Wa.m := Subtype.ext h; simp [this])
  have hs_ne_d : s.1 ≠ d := fun h => by
    have hN0 : (noncrossingGraph H ol.c).degree s.1 = 0 := (ol.J_high_props Wa.hs_hi).2.2.2.1
    have hpos : 0 < (noncrossingGraph H ol.c).degree d := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((noncrossingGraph H ol.c).symm.symm _ _ hyd_nc)⟩
    rw [← h] at hpos; omega
  have hy_nbH : H.neighborFinset y.1 = {q'.1, s.1, d} :=
    neighborFinset_eq_triple hy_degH hs_ne_q'.symm hd_ne_q'.symm hs_ne_d
      (H.symm.symm _ _ hqy_cr.1) Wa.hys.1 hyd_nc.1
  have hys_nc' : (noncrossingGraph H c').Adj y.1 s.1 :=
    switchCut_noncrossingGraph_adj.mpr (Or.inr ⟨by simp [S, hs_not_S], Wa.hys⟩)
  have hy_nbF' : F'.neighborFinset y.1 = {q'.1, d} := by
    ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw; have := (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.1; rw [hy_nbH] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hw.2 hys_nc'.2).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl); exact F'.symm.symm _ _ hq'y_cr'; exact hyd_cr'
  have hy_deg_F' : F'.degree y.1 = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hy_nbF', Finset.card_pair hd_ne_q'.symm]
  have hmin' : ∀ v : V, 2 ≤ F'.degree v := by
    intro v
    rcases ctx.deg_two_or_three v with h2 | h3
    · rcases hports_pqr' v h2 with rfl | rfl | rfl
      · omega
      · omega
      · omega
    · have hbas := (maxCut_basic_degree hmax' v).2.1 h3
      change 2 ≤ (crossingGraph H c').degree v
      simp only [Finset.mem_insert, Finset.mem_singleton] at hbas; omega
  have hconn' : F'.Connected := (maxCut_connected_iff hmax').mp ctx.hconn
  have hhigh' : ∃ v : V, 3 ≤ F'.degree v := ⟨ol.b, by omega⟩
  -- Step 5.6: Low component `C_p = {p, a, q', y}` in `F'` is UNCHARGED (card 4, ext `{b, d}`, nonadj).
  let Cp := (lowSubgraph F').connectedComponentMk ⟨ol.p, hp_deg_F'⟩
  have hp_mem_Cp : ol.p ∈ lowCompVerts F' Cp := (mem_lowCompVerts F' Cp ol.p).mpr ⟨hp_deg_F', rfl⟩
  have ha_mem_Cp : ol.a ∈ lowCompVerts F' Cp := mem_lowCompVerts_of_adj hp_mem_Cp hpa_cr' ha_deg_F'
  have hq'_mem_Cp : q'.1 ∈ lowCompVerts F' Cp := mem_lowCompVerts_of_adj ha_mem_Cp haq'_cr' hq'_deg_F'
  have hy_mem_Cp : y.1 ∈ lowCompVerts F' Cp := mem_lowCompVerts_of_adj hq'_mem_Cp hq'y_cr' hy_deg_F'
  have hCp_eq : lowCompVerts F' Cp = S := by
    apply Finset.Subset.antisymm
    · apply lowCompVerts_subset_of_closed hp_mem_Cp (by simp [S])
      intro v hv w hvw hw2
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl | rfl
      · have hwN : w ∈ F'.neighborFinset ol.p := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
        rw [hp_nbF', Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with rfl | rfl; exact Or.inr (Or.inl rfl); omega
      · have hwN : w ∈ F'.neighborFinset ol.a := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
        rw [ha_nbF', Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl))
      · have hwN : w ∈ F'.neighborFinset q'.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
        rw [hq'_nbF', Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))
      · have hwN : w ∈ F'.neighborFinset y.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
        rw [hy_nbF', Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); omega
    · intro v hv; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hp_mem_Cp
      · exact ha_mem_Cp
      · exact hq'_mem_Cp
      · exact hy_mem_Cp
  have hCp_card : (lowCompVerts F' Cp).card = 4 := by
    rw [hCp_eq, Finset.card_insert_of_notMem (by simp [hpa_ne, hpq'_ne, hpy_ne]),
      Finset.card_insert_of_notMem (by simp [haq_ne, hay_ne]), Finset.card_pair hqy_ne]
  have hCp_ext : lowCompExtNeighbors F' Cp = {ol.b, d} := by
    ext w
    rw [mem_lowCompExtNeighbors, hCp_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw3, z, hz, hzw⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · have hwN : w ∈ F'.neighborFinset ol.p := (SimpleGraph.mem_neighborFinset _ _ _).mpr hzw
        rw [hp_nbF', Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with rfl | rfl; omega; exact Or.inl rfl
      · have hwN : w ∈ F'.neighborFinset ol.a := (SimpleGraph.mem_neighborFinset _ _ _).mpr hzw
        rw [ha_nbF', Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with rfl | rfl <;> omega
      · have hwN : w ∈ F'.neighborFinset q'.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hzw
        rw [hq'_nbF', Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with rfl | rfl <;> omega
      · have hwN : w ∈ F'.neighborFinset y.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hzw
        rw [hy_nbF', Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with rfl | rfl; omega; exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨by omega, ol.p, by simp [S], hpb_cr'⟩
      · exact ⟨by omega, y.1, by simp [S], hyd_cr'⟩
  have hCp_not_ch : ¬ IsChargedLowComp F' Cp := by
    intro hch
    unfold IsChargedLowComp at hch
    rw [hCp_card, hCp_ext, Finset.card_pair hd_ne_b.symm] at hch
    rcases hch with h | ⟨_, h | ⟨u, hu, v, hv, huv⟩⟩ | ⟨h, _⟩
    · omega
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact F'.loopless.irrefl _ huv
      · exact hnot_bd huv.1
      · exact hnot_bd (H.symm.symm _ _ huv.1)
      · exact F'.loopless.irrefl _ huv
    · omega
  -- Step 5.7: Low component `C_r` of `r'` in `F'` has order `≤ 2` (since `sb` stays high in `F'`).
  have hsb_col : ol.c sb.1 = ol.c ol.a := by
    have hce_b : ol.c e.1 = ol.c ol.b := by rw [← hWb_x_val]; exact Wb.colors.1.symm
    have hcsb_ne_b : ol.c sb.1 ≠ ol.c ol.b := by
      have h1 : ol.c e.1 ≠ ol.c sb.1 := Wb.hys.2
      rw [hce_b] at h1; exact h1.symm
    exact bool_eq_of_ne_of_ne hcsb_ne_b ol.col_a_ne_b
  have hsb_not_S : sb.1 ∉ S := by
    have hhi : 3 ≤ (leafDeletedCrossingGraph H ol.c).degree sb := Wb.hs_hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨(ol.J_high_props Wb.hs_hi).2.2.2.2.2.1, ?_, ?_, ?_⟩
    · intro h; have h2 := Wa.hdx; rw [show Wa.x = sb from Subtype.ext (hWa_x_val.trans h.symm)] at h2; omega
    · intro h; have h2 : (leafDeletedCrossingGraph H ol.c).degree q' = 2 := Wa.hdm; rw [show q' = sb from Subtype.ext h.symm] at h2; omega
    · intro h; have h2 : (leafDeletedCrossingGraph H ol.c).degree y = 2 := Wa.hdy; rw [show y = sb from Subtype.ext h.symm] at h2; omega
  have hsb_deg_F' : F'.degree sb.1 = 3 := by
    have hsb_F3 : (crossingGraph H ol.c).degree sb.1 = 3 := (ol.J_high_props Wb.hs_hi).2.2.1
    have hsb_H3 : H.degree sb.1 = 3 := (ol.J_high_props Wb.hs_hi).2.1
    have hsub : (crossingGraph H ol.c).neighborFinset sb.1 ⊆ F'.neighborFinset sb.1 := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      have hw_not_S : w ∉ S := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have hsb_in : sb.1 ∈ H.neighborFinset ol.p :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ (h ▸ hw.1))
          rw [ol.p_neighborFinset_H, Finset.mem_insert, Finset.mem_singleton] at hsb_in
          rcases hsb_in with h1 | h1
          · exact (ol.J_high_props Wb.hs_hi).2.2.2.2.2.2.1 h1
          · exact (ol.J_high_props Wb.hs_hi).2.2.2.2.2.2.2.1 h1
        · exact hw.2 (hsb_col.trans (congrArg ol.c h.symm))
        · have hsb_in : sb.1 ∈ H.neighborFinset q'.1 :=
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (H.symm.symm _ _ (h ▸ hw.1))
          rw [hq'_nbH, Finset.mem_insert, Finset.mem_singleton] at hsb_in
          rcases hsb_in with h1 | h1
          · exact (ol.J_high_props Wb.hs_hi).2.2.2.2.2.2.1 h1
          · have h2 : (leafDeletedCrossingGraph H ol.c).degree y = 2 := Wa.hdy
            have hhi : 3 ≤ (leafDeletedCrossingGraph H ol.c).degree sb := Wb.hs_hi
            rw [show y = sb from Subtype.ext h1.symm] at h2; omega
        · have hcy_a : ol.c y.1 = ol.c ol.a := by rw [← hWa_x_val]; exact Wa.colors.1.symm
          exact hw.2 (hsb_col.trans (hcy_a.symm.trans (congrArg ol.c h.symm)))
      exact switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_false hsb_not_S hw_not_S, hw⟩)
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree, hsb_F3] at hle
    have hleH : F'.degree sb.1 ≤ H.degree sb.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun w hw => (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).1)
    omega
  let Cr := (lowSubgraph F').connectedComponentMk ⟨r'.1, hr'_deg_F'⟩
  have hr'_mem_Cr : r'.1 ∈ lowCompVerts F' Cr := (mem_lowCompVerts F' Cr r'.1).mpr ⟨hr'_deg_F', rfl⟩
  have hCr_le2 : (lowCompVerts F' Cr).card ≤ 2 := by
    by_cases he2 : F'.degree e.1 = 2
    · have hesb_cr' : F'.Adj e.1 sb.1 :=
        switchCut_crossingGraph_adj.mpr (Or.inl ⟨iff_of_false he_not_S hsb_not_S, Wb.hys⟩)
      have hr'sb_ne : r'.1 ≠ sb.1 := fun h => by rw [h] at hr'_deg_F'; omega
      have he_nbF' : F'.neighborFinset e.1 = {r'.1, sb.1} :=
        neighborFinset_eq_pair he2 hr'sb_ne (F'.symm.symm _ _ hr'e_cr') hesb_cr'
      have hsub : lowCompVerts F' Cr ⊆ {r'.1, e.1} := by
        apply lowCompVerts_subset_of_closed hr'_mem_Cr (by simp)
        intro v hv w hvw hw2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl
        · have hwN : w ∈ F'.neighborFinset r'.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
          rw [hr'_nbF', Finset.mem_insert, Finset.mem_singleton] at hwN
          rcases hwN with rfl | rfl; omega; exact Or.inr rfl
        · have hwN : w ∈ F'.neighborFinset e.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw
          rw [he_nbF', Finset.mem_insert, Finset.mem_singleton] at hwN
          rcases hwN with rfl | rfl; exact Or.inl rfl; omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsing : lowCompVerts F' Cr = {r'.1} := by
        apply lowComp_singleton_eq hr'_mem_Cr
        intro w hw
        have hwN : w ∈ F'.neighborFinset r'.1 := (SimpleGraph.mem_neighborFinset _ _ _).mpr hw
        rw [hr'_nbF', Finset.mem_insert, Finset.mem_singleton] at hwN
        rcases hwN with rfl | rfl
        · omega
        · exact he2
      rw [hsing, Finset.card_singleton]; omega
  -- Step 5.8: Every low component of `F'` with `card ≥ 3` equals `Cp`!
  have hleaves_empty' : crossingLeaves H c' = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have h1 := (Finset.mem_filter.mp hv).2
    have h2 := hmin' v
    dsimp only [F'] at h2
    omega
  have hge3_eq_Cp : ∀ C : (lowSubgraph F').ConnectedComponent,
      3 ≤ (lowCompVerts F' C).card → C = Cp := by
    intro C hge3
    obtain ⟨_, p, _, _, hp_inj, hp_mem, hp_adj, _, _, _, _, _⟩ :=
      lowComp_is_path hconn' hmin' hhigh' C
    let i0 : Fin (lowCompVerts F' C).card := ⟨0, by omega⟩
    let i1 : Fin (lowCompVerts F' C).card := ⟨1, by omega⟩
    let i2 : Fin (lowCompVerts F' C).card := ⟨2, by omega⟩
    have h01 : F'.Adj (p i0) (p i1) := (hp_adj i0 i1).mpr (Or.inl rfl)
    have h12 : F'.Adj (p i1) (p i2) := (hp_adj i1 i2).mpr (Or.inl rfl)
    have hne02 : p i0 ≠ p i2 := fun h => by
      have := congrArg Fin.val (hp_inj h); dsimp [i0, i2] at this; omega
    have hm0 : p i0 ∈ lowCompVerts F' C := (hp_mem _).mpr ⟨i0, rfl⟩
    have hm1 : p i1 ∈ lowCompVerts F' C := (hp_mem _).mpr ⟨i1, rfl⟩
    have hm2 : p i2 ∈ lowCompVerts F' C := (hp_mem _).mpr ⟨i2, rfl⟩
    have hnotL : ∀ v : V, v ∉ crossingLeaves H c' := fun v => by rw [hleaves_empty']; exact Finset.notMem_empty v
    have hdeg_eq : ∀ v : V, (leafDeletedCrossingGraph H c').degree ⟨v, hnotL v⟩ = F'.degree v := by
      intro v; rw [leafDeleted_degree_eq]; dsimp only
      simp only [hleaves_empty', Finset.sdiff_empty, SimpleGraph.card_neighborFinset_eq_degree]; rfl
    have hport := leafDeleted_three_path_has_port ctx.htf ctx.deg_two_or_three ctx.ports_nonadj
      hmax' (x := ⟨p i0, hnotL (p i0)⟩) (y := ⟨p i1, hnotL (p i1)⟩) (z := ⟨p i2, hnotL (p i2)⟩)
      (fun h => hne02 (congrArg Subtype.val h)) h01 h12
      ((hdeg_eq _).trans (lowCompVerts_degree_eq_two hm0))
      ((hdeg_eq _).trans (lowCompVerts_degree_eq_two hm1))
      ((hdeg_eq _).trans (lowCompVerts_degree_eq_two hm2))
    dsimp only at hport
    have hcase : ∀ v ∈ lowCompVerts F' C, H.degree v = 2 → C = Cp := by
      intro v hv hv2
      rcases hports_pqr' v hv2 with rfl | rfl | rfl
      · exact lowCompVerts_eq_of_mem hv hp_mem_Cp
      · exact lowCompVerts_eq_of_mem hv hq'_mem_Cp
      · exfalso
        have hEq : C = Cr := lowCompVerts_eq_of_mem hv hr'_mem_Cr
        rw [hEq] at hge3; omega
    rcases hport with h | h | h
    · exact hcase (p i0) hm0 h
    · exact hcase (p i1) hm1 h
    · exact hcase (p i2) hm2 h
  have hunique4' : ∀ C₁ C₂ : (lowSubgraph F').ConnectedComponent,
      4 ≤ (lowCompVerts F' C₁).card → 4 ≤ (lowCompVerts F' C₂).card → C₁ = C₂ :=
    fun C₁ C₂ h1 h2 => (hge3_eq_Cp C₁ (by omega)).trans (hge3_eq_Cp C₂ (by omega)).symm
  have hch0 : hyChargedCount F' = 0 := by
    unfold hyChargedCount
    have hemp : IsEmpty {C : (lowSubgraph F').ConnectedComponent // IsChargedLowComp F' C} :=
      ⟨fun ⟨C, hC⟩ => hCp_not_ch ((hge3_eq_Cp C (card_ge_three_of_isChargedLowComp hC)) ▸ hC)⟩
    exact Nat.card_eq_zero.mpr (Or.inl hemp)
  -- Step 5.9: Henning–Yeo on `F'` gives `2 * γ_t(F') ≤ 4k - 1`, hence `ι₁(H) ≤ k - 1`, contradiction!
  have hhy := lb_hy_bound_of_fin ctx.hHY F' hconn' hmin' hhigh' hunique4'
  have hiso' : HasNoIsolated F' := hasNoIsolated_of_two_le_degree hmin'
  have hk12 := two_mul_k12_le_tds_crossing ctx.subcubic hmax' hiso'
  have hk1 := ctx.hk
  have hcard := ctx.hcard
  have hcontra := ctx.hcontra
  dsimp only [F'] at hhy hch0 hk12
  rw [hcard, hch0] at hhy
  omega

end OneLeafCtx

/-! ## 7. Main Theorem (`thm:leaf-branch`) -/

/-- Section 4 (`thm:leaf-branch`) of `paper.tex`:
If `H` is a finite, simple, connected, triangle-free graph of order `4k - 1` (`k ≥ 1`) with three
independent degree-2 ports and all other vertices cubic, and some maximum cut of `H` admits a
crossing leaf, then `k12IsolationNumber H ≤ k - 1` (assuming Henning–Yeo Theorem 2 for graphs with
at most one low component of order `≥ 4`). -/
theorem crossing_leaf_branch
    (hHY : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H)
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hconn : H.Connected)
    (htf : H.CliqueFree 3)
    (k : ℕ) (hk : 1 ≤ k) (hcard : Fintype.card V = 4 * k - 1)
    (p₁ p₂ p₃ : V) (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hp₁ : H.degree p₁ = 2) (hp₂ : H.degree p₂ = 2) (hp₃ : H.degree p₃ = 2)
    (hports_indep : ¬ H.Adj p₁ p₂ ∧ ¬ H.Adj p₁ p₃ ∧ ¬ H.Adj p₂ p₃)
    (hcubic : ∀ x : V, x ≠ p₁ → x ≠ p₂ → x ≠ p₃ → H.degree x = 3)
    (hleaf : ∃ c : V → Bool, IsMaxCut H c ∧ (crossingLeaves H c).Nonempty) :
    k12IsolationNumber H ≤ k - 1 := by
  by_contra hlt
  have hcontra : k ≤ k12IsolationNumber H := by omega
  let ctx : LeafCtx H k :=
    { hHY := hHY
      hconn := hconn
      htf := htf
      hk := hk
      hcard := hcard
      p₁ := p₁
      p₂ := p₂
      p₃ := p₃
      h12 := h12
      h13 := h13
      h23 := h23
      hp₁ := hp₁
      hp₂ := hp₂
      hp₃ := hp₃
      hports_indep := hports_indep
      hcubic := hcubic
      hcontra := hcontra }
  obtain ⟨c, hmax, hne⟩ := hleaf
  exact (OneLeafCtx.mkOfLeaf ctx hmax hne).step5_both_ports_central_contradiction
