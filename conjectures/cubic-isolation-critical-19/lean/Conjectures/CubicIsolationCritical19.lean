import Conjectures.Spec
import Conjectures.TotalDomination
import Conjectures.MaxCut
import Conjectures.HenningYeo
import Conjectures.OnePoleTwoPort
import Conjectures.LeafBranch
import Conjectures.LeafFreeStruct
import Conjectures.EndportPendant
import Conjectures.EndportDistinctFinish
import Conjectures.NoEndportMu3Mu2
import Conjectures.NoEndportMu1

/-!
# Problem 19 — `K_{1,2}`-Isolation Vertex-Criticality in Triangle-Free Cubic Graphs

Final assembly (Section 8 of `paper.tex`) proving Büyükçolak–Yetgin Problem 19
(`arXiv:2611.39474v1`, Section 4, Problem 19):

> Let `G` be a finite, simple, connected, triangle-free, cubic graph satisfying
> `4 * k12IsolationNumber G = Fintype.card V`. Then for every vertex `v : V`,
> `k12IsolationNumber (G.induce {x : V | x ≠ v}) = k12IsolationNumber G - 1`.

Every external theorem invoked in the proof (Thomassé–Yeo Theorem 1, Lam–Wei Theorem 1,
and the exact `atMostOne_ge4` specialization of Henning–Yeo Theorem 2 covering every
application in `paper.tex`) is formally proved from scratch in this repository
with zero custom axioms.
-/

set_option autoImplicit false

open SimpleGraph

/-- Exact `Fin n` Henning–Yeo hypothesis instantiated from our zero-axiom proof
`henning_yeo_atMostOne_ge4`. -/
private lemma hy_atMostOne_ge4_fin :
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.Connected → (∀ v : Fin n, 2 ≤ H.degree v) → (∃ v : Fin n, 3 ≤ H.degree v) →
      (∀ C₁ C₂ : (lowSubgraph H).ConnectedComponent,
        4 ≤ (lowCompVerts H C₁).card → 4 ≤ (lowCompVerts H C₂).card → C₁ = C₂) →
      2 * totalDominationNumber H ≤ n + hyChargedCount H := by
  intro n H _ hconn hmin hmax hatMostOne
  simpa only [Fintype.card_fin] using
    henning_yeo_atMostOne_ge4 H hconn hmin hmax hatMostOne

/-- Exact `Fin n` One-Pole Bound instantiated from `one_pole_bound` and
`hy_atMostOne_ge4_fin`. -/
private lemma onePole_fin :
    ∀ (n : ℕ) (A : SimpleGraph (Fin n)) [DecidableRel A.Adj],
      A.Connected → A.CliqueFree 3 → ∀ r : Fin n, A.degree r = 2 →
      (∀ x : Fin n, x ≠ r → A.degree x = 3) → k12IsolationNumber A ≤ n / 4 := by
  intro n A _ hconn htf r hr hcub
  simpa only [Fintype.card_fin] using
    one_pole_bound hy_atMostOne_ge4_fin A hconn htf r hr hcub

/-- Exact `Fin n` Two-Port `4m` Bound instantiated from `two_port_4m_bound` and
`hy_atMostOne_ge4_fin`. -/
private lemma twoPort_fin :
    ∀ (n : ℕ) (B : SimpleGraph (Fin n)) [DecidableRel B.Adj],
      B.CliqueFree 3 → ∀ m : ℕ, 1 ≤ m → n = 4 * m →
      ∀ p q : Fin n, p ≠ q → B.degree p = 2 → B.degree q = 2 →
      (∀ x : Fin n, x ≠ p → x ≠ q → B.degree x = 3) → k12IsolationNumber B ≤ m := by
  intro n B _ htf m hm hcard p q hpq hp hq hcub
  exact two_port_4m_bound hy_atMostOne_ge4_fin B htf m hm
    (by simpa only [Fintype.card_fin] using hcard) p q hpq hp hq hcub

/-- Extract the three distinct degree-2 ports of `H = G - v` when `G` is cubic. -/
private lemma exists_three_ports_of_card_three
    {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : ∀ x : W, H.degree x = 2 ∨ H.degree x = 3)
    (hcard : (Finset.univ.filter (fun x : W => H.degree x = 2)).card = 3) :
    ∃ p₁ p₂ p₃ : W,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      H.degree p₁ = 2 ∧ H.degree p₂ = 2 ∧ H.degree p₃ = 2 ∧
      (∀ x : W, x ≠ p₁ → x ≠ p₂ → x ≠ p₃ → H.degree x = 3) := by
  obtain ⟨p₁, p₂, p₃, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp hcard
  have hmem : ∀ x : W, H.degree x = 2 ↔ x = p₁ ∨ x = p₂ ∨ x = p₃ := by
    intro x
    have := Finset.ext_iff.mp hset x
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using this
  refine ⟨p₁, p₂, p₃, h12, h13, h23,
    (hmem p₁).mpr (Or.inl rfl),
    (hmem p₂).mpr (Or.inr (Or.inl rfl)),
    (hmem p₃).mpr (Or.inr (Or.inr rfl)), ?_⟩
  intro x hx1 hx2 hx3
  rcases hdeg x with h2 | h3
  · rcases (hmem x).mp h2 with rfl | rfl | rfl
    · exact (hx1 rfl).elim
    · exact (hx2 rfl).elim
    · exact (hx3 rfl).elim
  · exact h3

/-- Büyükçolak–Yetgin Problem 19 (`arXiv:2611.39474v1`, Section 4):
every finite, simple, connected, triangle-free cubic graph `G` attaining
`4 * k12IsolationNumber G = |V(G)|` is vertex-critical for `K_{1,2}`-isolation. -/
theorem problem19_vertex_critical
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (htf : G.CliqueFree 3)
    (hcubic : G.IsRegularOfDegree 3)
    (htight : 4 * k12IsolationNumber G = Fintype.card V)
    (v : V) :
    k12IsolationNumber (G.induce {x : V | x ≠ v}) = k12IsolationNumber G - 1 := by
  let H : SimpleGraph {x : V | x ≠ v} := G.induce {x : V | x ≠ v}
  let k : ℕ := k12IsolationNumber G
  -- Branch 0: `H = G - v` is disconnected (`cor:disconnected`).
  by_cases hconnH : H.Connected
  swap
  · exact disconnected_H_critical hy_atMostOne_ge4_fin G hconn htf hcubic htight v hconnH
  -- Lower bound `k - 1 ≤ ι₁(H)` always holds by adding `v` to any isolating set of `H`.
  have hge : k - 1 ≤ k12IsolationNumber H := by
    have hle1 : k ≤ k12IsolationNumber H + 1 := k12IsolationNumber_le_delete_add_one G v
    omega
  suffices hle : k12IsolationNumber H ≤ k - 1 by
    change k12IsolationNumber H = k - 1; omega
  -- Structural properties of connected `H = G - v`.
  have hk2 : 2 ≤ k := two_le_k12IsolationNumber_of_tight htf hcubic htight v
  have hcardH : Fintype.card {x : V | x ≠ v} = 4 * k - 1 := by
    have := induce_ne_card v
    omega
  have htfH : H.CliqueFree 3 := induce_ne_cliqueFree_three htf v
  have hdegH : ∀ x : {x : V | x ≠ v}, H.degree x = 2 ∨ H.degree x = 3 :=
    induce_ne_degree_two_or_three hcubic v
  have hports_card :
      (Finset.univ.filter (fun x : {x : V | x ≠ v} => H.degree x = 2)).card = 3 :=
    induce_ne_ports_card hcubic v
  have hports_all : ∀ p q : {x : V | x ≠ v}, H.degree p = 2 → H.degree q = 2 → ¬ H.Adj p q :=
    fun p q hp hq => induce_ne_ports_indep htf hcubic v p q hp hq
  obtain ⟨p₁, p₂, p₃, h12, h13, h23, hp₁, hp₂, hp₃, hcubicH⟩ :=
    exists_three_ports_of_card_three H hdegH hports_card
  have hports_indep : ¬ H.Adj p₁ p₂ ∧ ¬ H.Adj p₁ p₃ ∧ ¬ H.Adj p₂ p₃ :=
    ⟨hports_all p₁ p₂ hp₁ hp₂, hports_all p₁ p₃ hp₁ hp₃, hports_all p₂ p₃ hp₂ hp₃⟩
  -- Branch 1: Some maximum cut of `H` admits a crossing leaf (`thm:leaf-branch`, §4).
  by_cases hleaf : ∃ c : {x : V | x ≠ v} → Bool, IsMaxCut H c ∧ (crossingLeaves H c).Nonempty
  · exact crossing_leaf_branch hy_atMostOne_ge4_fin H hconnH htfH k (by omega) hcardH
      p₁ p₂ p₃ h12 h13 h23 hp₁ hp₂ hp₃ hports_indep hcubicH hleaf
  -- Otherwise, every maximum cut of `H` is leaf-free (`δ(F) ≥ 2`).
  have hnoleaf : ∀ c : {x : V | x ≠ v} → Bool,
      IsMaxCut H c → ∀ x : {x : V | x ≠ v}, 2 ≤ (crossingGraph H c).degree x := by
    intro c hmax x
    by_contra hlt
    have hdeg_ge2 : 2 ≤ H.degree x := by rcases hdegH x with h | h <;> omega
    have hge_nc := maxCut_noncrossing_le_crossing hmax x
    have hsum := degree_crossing_add_noncrossing H c x
    have hdeg1 : (crossingGraph H c).degree x = 1 := by omega
    exact hleaf ⟨c, hmax, ⟨x, by simp [crossingLeaves, hdeg1]⟩⟩
  -- Branch 2: Every maximum cut of `H` has an endport triple (`prop:pendant` & `prop:endport-distinct`, §6).
  by_cases huni : ∀ c : {x : V | x ≠ v} → Bool, IsMaxCut H c → hasEndport H c
  · obtain ⟨c, hmax⟩ := exists_isMaxCut H
    obtain ⟨P, u, Q, hPQ, hP, hu, hQ, hdP, hdu, hdQ, hPu, huQ⟩ := huni c hmax
    obtain ⟨a, hPa, ha_ne_u⟩ :=
      exists_other_neighbor_of_deg_two (G := crossingGraph H c) (a := u) hdP
    obtain ⟨b, hQb, hb_ne_u⟩ :=
      exists_other_neighbor_of_deg_two (G := crossingGraph H c) (a := u) hdQ
    by_cases hab : a = b
    · subst hab
      exact endport_pendant_square hy_atMostOne_ge4_fin onePole_fin H hconnH htfH k hk2 hcardH
        p₁ p₂ p₃ h12 h13 h23 hp₁ hp₂ hp₃ hports_indep hcubicH hnoleaf huni
        c hmax P u Q a hPQ hP hu hQ hdP hdu hdQ hPu huQ ha_ne_u hPa hQb
    · exact endport_distinct hy_atMostOne_ge4_fin onePole_fin G hconn htf hcubic htight v
        hconnH hnoleaf huni c hmax P u Q a b hPQ hP hu hQ hdP hdu hdQ hPu huQ
        ha_ne_u hb_ne_u hab hPa hQb
  -- Branch 3: At least one maximum cut of `H` has no endport triple (§7, `μ ∈ {0, 1, 2, 3}`).
  push Not at huni
  obtain ⟨c_init, hmax_init, hnoend_init⟩ := huni
  let M : Set ℕ := {m : ℕ | ∃ c : {x : V | x ≠ v} → Bool,
    IsMaxCut H c ∧ ¬ hasEndport H c ∧ middleCount H c = m}
  have hM_ne : M.Nonempty := ⟨middleCount H c_init, c_init, hmax_init, hnoend_init, rfl⟩
  let μ : ℕ := sInf M
  obtain ⟨c₀, hmax₀, hnoend₀, hmu₀⟩ : ∃ c : {x : V | x ≠ v} → Bool,
      IsMaxCut H c ∧ ¬ hasEndport H c ∧ middleCount H c = μ :=
    Nat.sInf_mem hM_ne
  have hmin_mu : ∀ c' : {x : V | x ≠ v} → Bool,
      IsMaxCut H c' → ¬ hasEndport H c' → μ ≤ middleCount H c' :=
    fun c' hmax' hnoend' => Nat.sInf_le ⟨c', hmax', hnoend', rfl⟩
  have hmu_le3 : μ ≤ 3 := by
    rw [← hmu₀, middleCount, ← hports_card]
    apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    obtain ⟨_, _, _, hr2, _⟩ := hr
    exact hr2
  -- Common Section 5 structural hypotheses (`prop:antipodal`, `prop:mated`) for §7.
  have hAntipodal : ∀ (c' : {x : V | x ≠ v} → Bool), IsMaxCut H c' →
      ∀ (x r y a b w : {x : V | x ≠ v}),
        x ≠ y → H.degree r = 2 → H.degree x = 3 → H.degree y = 3 →
        (crossingGraph H c').degree x = 2 → (crossingGraph H c').degree r = 2 →
        (crossingGraph H c').degree y = 2 →
        (crossingGraph H c').Adj x r → (crossingGraph H c').Adj r y →
        a ≠ r → b ≠ r → a ≠ b →
        (crossingGraph H c').Adj x a → (crossingGraph H c').Adj y b →
        w ≠ r → H.degree w = 2 →
        (crossingGraph H c').Adj a w → (crossingGraph H c').Adj b w →
        k12IsolationNumber H ≤ k - 1 := by
    intro c' hmax' x r y a b w hxy hr hx hy hdx hdr hdy hxr hry har hbr _ hxa hyb hwr hw haw hbw
    exact antipodal_two_port_hexagon hy_atMostOne_ge4_fin hconn htf hcubic htight v
      hconnH hnoleaf hmax' ⟨hxy, hr, hx, hy, hdx, hdr, hdy, hxr, hry⟩ hxa har hyb hbr hw hwr
      ((crossingGraph H c').symm.symm _ _ haw) ((crossingGraph H c').symm.symm _ _ hbw)
  have hmu_cases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by omega
  rcases hmu_cases with h0 | h1 | h2 | h3
  · -- `μ = 0`
    exact no_endport_mu0 hy_atMostOne_ge4_fin hcardH hconnH htfH hdegH hports_all
      hnoleaf hmax₀ hnoend₀ (hmu₀.trans h0)
  · -- `μ = 1` (`prop:mu1`)
    have hMated : ∀ (c' : {x : V | x ≠ v} → Bool), IsMaxCut H c' →
        ∀ (x r y X s Y : {x : V | x ≠ v}),
          r ≠ s → x ≠ y → X ≠ Y →
          H.degree r = 2 → H.degree x = 3 → H.degree y = 3 →
          H.degree s = 2 → H.degree X = 3 → H.degree Y = 3 →
          (crossingGraph H c').degree x = 2 → (crossingGraph H c').degree r = 2 →
          (crossingGraph H c').degree y = 2 →
          (crossingGraph H c').degree X = 2 → (crossingGraph H c').degree s = 2 →
          (crossingGraph H c').degree Y = 2 →
          (crossingGraph H c').Adj x r → (crossingGraph H c').Adj r y →
          (crossingGraph H c').Adj X s → (crossingGraph H c').Adj s Y →
          (∀ t : {x : V | x ≠ v}, H.degree t = 2 → t ≠ r → t ≠ s →
            ¬ ∃ u w : {x : V | x ≠ v}, u ≠ w ∧ H.degree u = 3 ∧ H.degree w = 3 ∧
              (crossingGraph H c').degree u = 2 ∧ (crossingGraph H c').degree t = 2 ∧
              (crossingGraph H c').degree w = 2 ∧
              (crossingGraph H c').Adj u t ∧ (crossingGraph H c').Adj t w) →
          (noncrossingGraph H c').Adj x X →
          k12IsolationNumber H ≤ k - 1 := by
      intro c' hmax' x r y X s Y hrs hxy hXY hr hx hy hs hX hY hdx hdr hdy hdX hds hdY
        hxr hry hXs hsY hnot3 hxX
      exact mated_pair_of_middle_triples hy_atMostOne_ge4_fin hconn htf hcubic htight v
        hconnH hnoleaf hmax'
        ⟨hxy, hr, hx, hy, hdx, hdr, hdy, hxr, hry⟩
        ⟨hXY, hs, hX, hY, hdX, hds, hdY, hXs, hsY⟩
        hrs
        (fun {p x' y'} hpr hps hmid =>
          hnot3 p hmid.2.1 hpr hps
            ⟨x', y', hmid.1, hmid.2.2.1, hmid.2.2.2.1,
              hmid.2.2.2.2.1, hmid.2.2.2.2.2.1, hmid.2.2.2.2.2.2.1,
              hmid.2.2.2.2.2.2.2.1, hmid.2.2.2.2.2.2.2.2⟩)
        hxX
    have hmin_mu1 : ∀ c' : {x : V | x ≠ v} → Bool, IsMaxCut H c' →
        (¬ hasEndport H c') →
        ∃ x r y : {x : V | x ≠ v}, x ≠ y ∧ H.degree r = 2 ∧ H.degree x = 3 ∧ H.degree y = 3 ∧
          (crossingGraph H c').degree x = 2 ∧ (crossingGraph H c').degree r = 2 ∧
          (crossingGraph H c').degree y = 2 ∧
          (crossingGraph H c').Adj x r ∧ (crossingGraph H c').Adj r y := by
      intro c' hmax' hnoend'
      have hpos : 0 < (Finset.univ.filter (fun r => hasMiddleAt H c' r)).card := by
        have := hmin_mu c' hmax' hnoend'
        unfold middleCount at this
        omega
      obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨x, y, hxy, hr2, hx, hy, hdx, hdr, hdy, hxr, hry⟩ := hr
      exact ⟨x, r, y, hxy, hr2, hx, hy, hdx, hdr, hdy, hxr, hry⟩
    have hhas_singleton : ∃ c : {x : V | x ≠ v} → Bool, IsMaxCut H c ∧
        (¬ hasEndport H c) ∧
        ∃ r : {x : V | x ≠ v}, H.degree r = 2 ∧
          (∃ x y : {x : V | x ≠ v}, x ≠ y ∧ H.degree x = 3 ∧ H.degree y = 3 ∧
            (crossingGraph H c).degree x = 2 ∧ (crossingGraph H c).degree r = 2 ∧
            (crossingGraph H c).degree y = 2 ∧
            (crossingGraph H c).Adj x r ∧ (crossingGraph H c).Adj r y) ∧
          (∀ r' : {x : V | x ≠ v}, H.degree r' = 2 → r' ≠ r →
            ¬ ∃ x y : {x : V | x ≠ v}, x ≠ y ∧ H.degree x = 3 ∧ H.degree y = 3 ∧
              (crossingGraph H c).degree x = 2 ∧ (crossingGraph H c).degree r' = 2 ∧
              (crossingGraph H c).degree y = 2 ∧
              (crossingGraph H c).Adj x r' ∧ (crossingGraph H c).Adj r' y) := by
      have hcard1 : (Finset.univ.filter (fun r => hasMiddleAt H c₀ r)).card = 1 :=
        hmu₀.trans h1
      obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard1
      have hr_mem : hasMiddleAt H c₀ r := by
        have h1' : r ∈ Finset.univ.filter (fun r => hasMiddleAt H c₀ r) := by
          rw [hr_eq]; exact Finset.mem_singleton_self r
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h1'
      obtain ⟨x₀, y₀, hxy₀, hr2₀, hx₀, hy₀, hdx₀, hdr₀, hdy₀, hxr₀, hry₀⟩ := hr_mem
      refine ⟨c₀, hmax₀, hnoend₀, r, hr2₀, ⟨x₀, y₀, hxy₀, hx₀, hy₀, hdx₀, hdr₀, hdy₀, hxr₀, hry₀⟩, ?_⟩
      intro r' hr'2 hne ⟨x', y', hxy', hx', hy', hdx', hdr', hdy', hxr', hry'⟩
      have hmem' : r' ∈ Finset.univ.filter (fun t => hasMiddleAt H c₀ t) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x', y', hxy', hr'2, hx', hy', hdx', hdr', hdy', hxr', hry'⟩
      rw [hr_eq, Finset.mem_singleton] at hmem'
      exact hne hmem'
    exact no_endport_mu1 hy_atMostOne_ge4_fin twoPort_fin H hconnH htfH k hk2 hcardH
      p₁ p₂ p₃ h12 h13 h23 hp₁ hp₂ hp₃ hports_indep hcubicH hnoleaf hAntipodal hMated
      hmin_mu1 hhas_singleton
  · -- `μ = 2` (`prop:mu2`)
    exact no_endport_mu2 hy_atMostOne_ge4_fin hcardH hconnH htfH hdegH hports_card hports_all
      hnoleaf hAntipodal (fun c' hm hne => h2 ▸ hmin_mu c' hm hne)
      ⟨c₀, hmax₀, hnoend₀, hmu₀.trans h2⟩
  · -- `μ = 3` (`prop:mu3`)
    exact no_endport_mu3 hy_atMostOne_ge4_fin hcardH hconnH htfH hdegH hports_card hports_all
      hnoleaf hAntipodal (fun c' hm hne => h3 ▸ hmin_mu c' hm hne)
      ⟨c₀, hmax₀, hnoend₀, hmu₀.trans h3⟩
