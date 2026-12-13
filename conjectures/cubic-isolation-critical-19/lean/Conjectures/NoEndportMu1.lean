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

/-!
# Section 7 (`prop:mu1`): Singleton Minimum `μ = 1`

This file proves `no_endport_mu1`: under the standing leaf-free hypothesis on `H`
(`|V(H)| = 4k - 1`, `k ≥ 2`, triangle-free, connected, three pairwise non-adjacent
degree-2 ports `p₁, p₂, p₃`, all other vertices cubic), if every endport-free maximum cut
contains a middle triple and some endport-free maximum cut has a unique middle triple
(`μ = 1`), then `k12IsolationNumber H ≤ k - 1`.
-/

section Mu1

/-! ## 1. Context, Core Definitions, and Basic Helpers -/

private def IsMiddle {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) (x r y : V) : Prop :=
  x ≠ y ∧ H.degree r = 2 ∧ H.degree x = 3 ∧ H.degree y = 3 ∧
  (crossingGraph H c).degree x = 2 ∧ (crossingGraph H c).degree r = 2 ∧
  (crossingGraph H c).degree y = 2 ∧
  (crossingGraph H c).Adj x r ∧ (crossingGraph H c).Adj r y

private def HasMiddleAt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) (r : V) : Prop :=
  H.degree r = 2 ∧ ∃ x y : V, IsMiddle H c x r y

private def IsEndport {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) (p u q : V) : Prop :=
  p ≠ q ∧ H.degree p = 2 ∧ H.degree u = 3 ∧ H.degree q = 2 ∧
  (crossingGraph H c).degree p = 2 ∧ (crossingGraph H c).degree u = 2 ∧
  (crossingGraph H c).degree q = 2 ∧
  (crossingGraph H c).Adj p u ∧ (crossingGraph H c).Adj u q

private def HasEndport {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) : Prop :=
  ∃ p u q : V, IsEndport H c p u q

private def IsSingleton {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) (r : V) : Prop :=
  IsMaxCut H c ∧ ¬ HasEndport H c ∧ HasMiddleAt H c r ∧
  ∀ r' : V, H.degree r' = 2 → r' ≠ r → ¬ HasMiddleAt H c r'

private structure Mu1Ctx {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] where
  hHY : ∀ (n : ℕ) (X : SimpleGraph (Fin n)) [DecidableRel X.Adj],
    X.Connected → (∀ v : Fin n, 2 ≤ X.degree v) → (∃ v : Fin n, 3 ≤ X.degree v) →
    (∀ C₁ C₂ : (lowSubgraph X).ConnectedComponent,
      4 ≤ (lowCompVerts X C₁).card → 4 ≤ (lowCompVerts X C₂).card → C₁ = C₂) →
    2 * totalDominationNumber X ≤ n + hyChargedCount X
  hTwoPort : ∀ (n : ℕ) (B : SimpleGraph (Fin n)) [DecidableRel B.Adj],
    B.CliqueFree 3 → ∀ m : ℕ, 1 ≤ m → n = 4 * m →
    ∀ p q : Fin n, p ≠ q → B.degree p = 2 → B.degree q = 2 →
    (∀ x : Fin n, x ≠ p → x ≠ q → B.degree x = 3) → k12IsolationNumber B ≤ m
  hconn : H.Connected
  htf : H.CliqueFree 3
  k : ℕ
  hk : 2 ≤ k
  hcard : Fintype.card V = 4 * k - 1
  p₁ : V
  p₂ : V
  p₃ : V
  h12 : p₁ ≠ p₂
  h13 : p₁ ≠ p₃
  h23 : p₂ ≠ p₃
  hp₁ : H.degree p₁ = 2
  hp₂ : H.degree p₂ = 2
  hp₃ : H.degree p₃ = 2
  hports_indep : ¬ H.Adj p₁ p₂ ∧ ¬ H.Adj p₁ p₃ ∧ ¬ H.Adj p₂ p₃
  hcubic : ∀ x : V, x ≠ p₁ → x ≠ p₂ → x ≠ p₃ → H.degree x = 3
  hnoleaf : ∀ c' : V → Bool, IsMaxCut H c' → ∀ x, 2 ≤ (crossingGraph H c').degree x
  hAntipodal : ∀ (c : V → Bool), IsMaxCut H c →
    ∀ (x r y a b w : V),
      x ≠ y → H.degree r = 2 → H.degree x = 3 → H.degree y = 3 →
      (crossingGraph H c).degree x = 2 → (crossingGraph H c).degree r = 2 →
      (crossingGraph H c).degree y = 2 →
      (crossingGraph H c).Adj x r → (crossingGraph H c).Adj r y →
      a ≠ r → b ≠ r → a ≠ b →
      (crossingGraph H c).Adj x a → (crossingGraph H c).Adj y b →
      w ≠ r → H.degree w = 2 →
      (crossingGraph H c).Adj a w → (crossingGraph H c).Adj b w →
      k12IsolationNumber H ≤ k - 1
  hMated : ∀ (c : V → Bool), IsMaxCut H c →
    ∀ (x r y X s Y : V),
      r ≠ s → x ≠ y → X ≠ Y →
      H.degree r = 2 → H.degree x = 3 → H.degree y = 3 →
      H.degree s = 2 → H.degree X = 3 → H.degree Y = 3 →
      (crossingGraph H c).degree x = 2 → (crossingGraph H c).degree r = 2 →
      (crossingGraph H c).degree y = 2 →
      (crossingGraph H c).degree X = 2 → (crossingGraph H c).degree s = 2 →
      (crossingGraph H c).degree Y = 2 →
      (crossingGraph H c).Adj x r → (crossingGraph H c).Adj r y →
      (crossingGraph H c).Adj X s → (crossingGraph H c).Adj s Y →
      (∀ t : V, H.degree t = 2 → t ≠ r → t ≠ s →
        ¬ ∃ u w : V, u ≠ w ∧ H.degree u = 3 ∧ H.degree w = 3 ∧
          (crossingGraph H c).degree u = 2 ∧ (crossingGraph H c).degree t = 2 ∧
          (crossingGraph H c).degree w = 2 ∧
          (crossingGraph H c).Adj u t ∧ (crossingGraph H c).Adj t w) →
      (noncrossingGraph H c).Adj x X →
      k12IsolationNumber H ≤ k - 1
  hmin_mu1 : ∀ c' : V → Bool, IsMaxCut H c' →
    ¬ HasEndport H c' → ∃ x r y : V, IsMiddle H c' x r y
  hgt : ¬ (k12IsolationNumber H ≤ k - 1)

private lemma Mu1Ctx.hdeg {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H) (x : V) :
    H.degree x = 2 ∨ H.degree x = 3 := by
  by_cases h1 : x = ctx.p₁
  · exact Or.inl (h1 ▸ ctx.hp₁)
  · by_cases h2 : x = ctx.p₂
    · exact Or.inl (h2 ▸ ctx.hp₂)
    · by_cases h3 : x = ctx.p₃
      · exact Or.inl (h3 ▸ ctx.hp₃)
      · exact Or.inr (ctx.hcubic x h1 h2 h3)

private lemma Mu1Ctx.hsub {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H) (x : V) :
    H.degree x ≤ 3 := by
  rcases ctx.hdeg x with h | h <;> omega

private lemma Mu1Ctx.port_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H) (x : V) :
    H.degree x = 2 ↔ x = ctx.p₁ ∨ x = ctx.p₂ ∨ x = ctx.p₃ := by
  constructor
  · intro h2
    by_contra h
    push Not at h
    have h3 := ctx.hcubic x h.1 h.2.1 h.2.2
    omega
  · rintro (rfl | rfl | rfl)
    · exact ctx.hp₁
    · exact ctx.hp₂
    · exact ctx.hp₃

private lemma Mu1Ctx.hports_indep' {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    (p q : V) (hp : H.degree p = 2) (hq : H.degree q = 2) : ¬ H.Adj p q := by
  rw [ctx.port_iff] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact H.loopless.irrefl _
  · exact ctx.hports_indep.1
  · exact ctx.hports_indep.2.1
  · exact fun h => ctx.hports_indep.1 h.symm
  · exact H.loopless.irrefl _
  · exact ctx.hports_indep.2.2
  · exact fun h => ctx.hports_indep.2.1 h.symm
  · exact fun h => ctx.hports_indep.2.2 h.symm
  · exact H.loopless.irrefl _

private lemma Mu1Ctx.exists_other_ports {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {r : V} (hr : H.degree r = 2) :
    ∃ s t : V, H.degree s = 2 ∧ H.degree t = 2 ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
      ∀ p : V, H.degree p = 2 → p = r ∨ p = s ∨ p = t := by
  rcases (ctx.port_iff r).mp hr with rfl | rfl | rfl
  · refine ⟨ctx.p₂, ctx.p₃, ctx.hp₂, ctx.hp₃, ctx.h12, ctx.h13, ctx.h23, ?_⟩
    intro p hp; exact (ctx.port_iff p).mp hp
  · refine ⟨ctx.p₁, ctx.p₃, ctx.hp₁, ctx.hp₃, ctx.h12.symm, ctx.h23, ctx.h13, ?_⟩
    intro p hp; rcases (ctx.port_iff p).mp hp with rfl | rfl | rfl <;> tauto
  · refine ⟨ctx.p₁, ctx.p₂, ctx.hp₁, ctx.hp₂, ctx.h13.symm, ctx.h23.symm, ctx.h12, ?_⟩
    intro p hp; rcases (ctx.port_iff p).mp hp with rfl | rfl | rfl <;> tauto

private lemma Mu1Ctx.antipodal_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} (hmax : IsMaxCut H c)
    {x r y a b w : V} (hmid : IsMiddle H c x r y)
    (har : a ≠ r) (hbr : b ≠ r) (hab : a ≠ b)
    (hxa : (crossingGraph H c).Adj x a) (hyb : (crossingGraph H c).Adj y b)
    (hwr : w ≠ r) (hw2 : H.degree w = 2)
    (haw : (crossingGraph H c).Adj a w) (hbw : (crossingGraph H c).Adj b w) :
    False :=
  ctx.hgt (ctx.hAntipodal c hmax x r y a b w hmid.1 hmid.2.1 hmid.2.2.1 hmid.2.2.2.1
    hmid.2.2.2.2.1 hmid.2.2.2.2.2.1 hmid.2.2.2.2.2.2.1 hmid.2.2.2.2.2.2.2.1 hmid.2.2.2.2.2.2.2.2
    har hbr hab hxa hyb hwr hw2 haw hbw)

private lemma Mu1Ctx.mated_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} (hmax : IsMaxCut H c)
    {x r y X s Y : V} (hrs : r ≠ s) (hmid1 : IsMiddle H c x r y) (hmid2 : IsMiddle H c X s Y)
    (hno3 : ∀ t : V, H.degree t = 2 → t ≠ r → t ≠ s → ¬ HasMiddleAt H c t)
    (hnc : (noncrossingGraph H c).Adj x X) :
    False := by
  apply ctx.hgt
  refine ctx.hMated c hmax x r y X s Y hrs hmid1.1 hmid2.1
    hmid1.2.1 hmid1.2.2.1 hmid1.2.2.2.1 hmid2.2.1 hmid2.2.2.1 hmid2.2.2.2.1
    hmid1.2.2.2.2.1 hmid1.2.2.2.2.2.1 hmid1.2.2.2.2.2.2.1
    hmid2.2.2.2.2.1 hmid2.2.2.2.2.2.1 hmid2.2.2.2.2.2.2.1
    hmid1.2.2.2.2.2.2.2.1 hmid1.2.2.2.2.2.2.2.2
    hmid2.2.2.2.2.2.2.2.1 hmid2.2.2.2.2.2.2.2.2
    ?_ hnc
  intro t ht2 htr hts ⟨u, w, huw, hu3, hw3, hdu, hdt, hdw, hut, htw⟩
  exact hno3 t ht2 htr hts ⟨ht2, u, w, huw, ht2, hu3, hw3, hdu, hdt, hdw, hut, htw⟩

private lemma Mu1Ctx.apply_HY_no_low_triple {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    (X : SimpleGraph W) [DecidableRel X.Adj]
    (hconn : X.Connected) (hmin : ∀ v : W, 2 ≤ X.degree v) (hhigh : ∃ v : W, 3 ≤ X.degree v)
    (hno : ∀ v : W, X.degree v = 2 →
      ∀ u w : W, X.Adj v u → X.Adj v w → X.degree u = 2 → X.degree w = 2 → u = w) :
    2 * totalDominationNumber X ≤ Fintype.card W := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let X' : SimpleGraph (Fin (Fintype.card W)) :=
    { Adj := fun i j => X.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h => X.symm.symm _ _ h⟩
      loopless := ⟨fun _ h => X.loopless.irrefl _ h⟩ }
  let _ : DecidableRel X'.Adj := fun i j => inferInstanceAs (Decidable (X.Adj (e.symm i) (e.symm j)))
  let iso : X ≃g X' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => by simp [X'] }
  have hconn' : X'.Connected := by
    have : Nonempty (Fin (Fintype.card W)) := ⟨e hconn.nonempty.some⟩
    refine ⟨fun i j => ?_⟩
    obtain ⟨p⟩ := hconn.preconnected (e.symm i) (e.symm j)
    have hmap : X'.Reachable (iso (e.symm i)) (iso (e.symm j)) := ⟨p.map iso.toHom⟩
    simpa [iso] using hmap
  have hmin' : ∀ i : Fin (Fintype.card W), 2 ≤ X'.degree i := fun i => by
    have hdeg := iso.symm.degree_eq i
    have := hmin (e.symm i)
    simpa [iso] using hdeg ▸ this
  obtain ⟨v₀, hv₀⟩ := hhigh
  have hhigh' : ∃ i : Fin (Fintype.card W), 3 ≤ X'.degree i := by
    refine ⟨e v₀, ?_⟩
    have hdeg := iso.degree_eq v₀
    simpa [iso] using hdeg ▸ hv₀
  have hno' : ∀ v : Fin (Fintype.card W), X'.degree v = 2 →
      ∀ u w : Fin (Fintype.card W), X'.Adj v u → X'.Adj v w →
        X'.degree u = 2 → X'.degree w = 2 → u = w := by
    intro v hv u w hvu hvw hdu hdw
    have hv' : X.degree (e.symm v) = 2 := by convert (iso.symm.degree_eq v).trans hv; rfl
    have hu' : X.degree (e.symm u) = 2 := by convert (iso.symm.degree_eq u).trans hdu; rfl
    have hw' : X.degree (e.symm w) = 2 := by convert (iso.symm.degree_eq w).trans hdw; rfl
    exact e.symm.injective (hno (e.symm v) hv' (e.symm u) (e.symm w) hvu hvw hu' hw')
  have hle2 : ∀ C : (lowSubgraph X').ConnectedComponent, (lowCompVerts X' C).card ≤ 2 :=
    lowCompVerts_card_le_two_of_no_low_triple hno'
  have hge4 : ∀ C₁ C₂ : (lowSubgraph X').ConnectedComponent,
      4 ≤ (lowCompVerts X' C₁).card → 4 ≤ (lowCompVerts X' C₂).card → C₁ = C₂ :=
    fun C₁ _ h4 _ => absurd h4 (by have := hle2 C₁; omega)
  have h := ctx.hHY (Fintype.card W) X' hconn' hmin' hhigh' hge4
  have hzero : hyChargedCount X' = 0 := hyChargedCount_eq_zero_of_card_le_two hle2
  rw [hzero, add_zero, ← totalDominationNumber_iso iso] at h
  exact h

private lemma Mu1Ctx.apply_TwoPort {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (htf : B.CliqueFree 3) (m : ℕ) (hm : 1 ≤ m) (hcard : Fintype.card W = 4 * m)
    (p q : W) (hpq : p ≠ q) (hp : B.degree p = 2) (hq : B.degree q = 2)
    (hcub : ∀ x : W, x ≠ p → x ≠ q → B.degree x = 3) :
    k12IsolationNumber B ≤ m := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let B' : SimpleGraph (Fin (Fintype.card W)) :=
    { Adj := fun i j => B.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h => B.symm.symm _ _ h⟩
      loopless := ⟨fun _ h => B.loopless.irrefl _ h⟩ }
  let _ : DecidableRel B'.Adj := fun i j => inferInstanceAs (Decidable (B.Adj (e.symm i) (e.symm j)))
  let iso : B ≃g B' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} => by simp [B'] }
  have htf' : B'.CliqueFree 3 := by
    intro s ⟨hcl, hscard⟩
    apply htf (s.map e.symm.toEmbedding)
    refine ⟨?_, by rw [Finset.card_map, hscard]⟩
    intro a ha b hb hab
    rw [Finset.coe_map, Set.mem_image] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact hcl ha' hb' (fun h => hab (congrArg e.symm h))
  have hpq' : e p ≠ e q := fun h => hpq (e.injective h)
  have hp' : B'.degree (e p) = 2 := by simpa [iso] using (iso.degree_eq p).trans hp
  have hq' : B'.degree (e q) = 2 := by simpa [iso] using (iso.degree_eq q).trans hq
  have hcub' : ∀ i : Fin (Fintype.card W), i ≠ e p → i ≠ e q → B'.degree i = 3 := by
    intro i hip hiq
    have h1 : e.symm i ≠ p := fun h => hip (by rw [← h, e.apply_symm_apply])
    have h2 : e.symm i ≠ q := fun h => hiq (by rw [← h, e.apply_symm_apply])
    have hdeg := iso.symm.degree_eq i
    simpa [iso] using hdeg.symm.trans (hcub (e.symm i) h1 h2)
  rw [k12IsolationNumber_iso iso]
  exact ctx.hTwoPort (Fintype.card W) B' htf' m hm hcard (e p) (e q) hpq' hp' hq' hcub'

/-- In any bipartite graph of odd order with `δ ≥ 2`, there is a vertex of degree `≥ 3`. -/
private lemma bipartite_exists_high_of_odd {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {col : W → Bool}
    (hbip : ∀ u v, G.Adj u v → col u ≠ col v)
    (hodd : Fintype.card W % 2 = 1)
    (hmin : ∀ v : W, 2 ≤ G.degree v) :
    ∃ v : W, 3 ≤ G.degree v := by
  by_contra hno
  push Not at hno
  have hreg : ∀ v : W, G.degree v = 2 := fun v => by have := hmin v; have := hno v; omega
  let A : Finset W := Finset.univ.filter (fun v => col v = true)
  let B : Finset W := Finset.univ.filter (fun v => col v = false)
  have hsum : ∑ u ∈ A, G.degree u = ∑ v ∈ B, G.degree v := by
    have h1 : ∀ u ∈ A, G.degree u = ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
      intro u hu
      have hcu : col u = true := (Finset.mem_filter.mp hu).2
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, B]
      constructor
      · intro huv
        refine ⟨?_, huv⟩
        have hne := hbip u v huv
        cases hcv : col v <;> simp_all
      · exact fun h => h.2
    have h2 : ∀ v ∈ B, G.degree v = ∑ u ∈ A, if G.Adj u v then 1 else 0 := by
      intro v hv
      have hcv : col v = false := (Finset.mem_filter.mp hv).2
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
      congr 1
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, A]
      constructor
      · intro hvu
        refine ⟨?_, hvu.symm⟩
        have hne := hbip v u hvu
        cases hcu : col u <;> simp_all
      · exact fun h => h.2.symm
    calc ∑ u ∈ A, G.degree u
        = ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0 := Finset.sum_congr rfl h1
      _ = ∑ v ∈ B, ∑ u ∈ A, if G.Adj u v then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ B, G.degree v := Finset.sum_congr rfl fun v hv => (h2 v hv).symm
  have hA : ∑ u ∈ A, G.degree u = 2 * A.card := by
    rw [Finset.sum_congr rfl fun u _ => hreg u, Finset.sum_const, smul_eq_mul, mul_comm]
  have hB : ∑ v ∈ B, G.degree v = 2 * B.card := by
    rw [Finset.sum_congr rfl fun v _ => hreg v, Finset.sum_const, smul_eq_mul, mul_comm]
  have hAB : A.card + B.card = Fintype.card W := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      have h1 := (Finset.mem_filter.mp hvA).2
      have h2 := (Finset.mem_filter.mp hvB).2
      simp [h1] at h2
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.card_univ]
    congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
    cases col v <;> simp
  omega

/-! ### Basic Bool, Degree, and Neighborhood Helpers -/

private lemma bool_eq_of_ne_ne {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma neighborFinset_eq_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u a b : V}
    (hdeg : G.degree u = 2) (hab : a ≠ b) (ha : G.Adj u a) (hb : G.Adj u b) :
    G.neighborFinset u = {a, b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl <;> assumption
  · rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hab]

private lemma neighborFinset_eq_triple {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u a b c : V}
    (hdeg : G.degree u = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c) :
    G.neighborFinset u = {a, b, c} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg,
      Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private lemma exists_other_neighbor_of_deg_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u a : V}
    (hdeg : G.degree u = 2) (ha : G.Adj u a) :
    ∃ b : V, b ≠ a ∧ G.Adj u b ∧ G.neighborFinset u = {a, b} := by
  have hgt : 1 < (G.neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]; omega
  obtain ⟨b, hb_mem, hba⟩ := Finset.exists_mem_ne hgt a
  have hb : G.Adj u b := (SimpleGraph.mem_neighborFinset G u b).mp hb_mem
  exact ⟨b, hba, hb, neighborFinset_eq_pair hdeg hba.symm ha hb⟩

private lemma exists_third_neighbor_of_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u a b : V}
    (hdeg : G.degree u = 3) (hab : a ≠ b) (ha : G.Adj u a) (hb : G.Adj u b) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ G.Adj u c ∧ G.neighborFinset u = {a, b, c} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset u := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl <;> assumption
  have hpos : 0 < (G.neighborFinset u \ {a, b}).card := by
    rw [Finset.card_sdiff_of_subset hsub, SimpleGraph.card_neighborFinset_eq_degree, hdeg,
      Finset.card_pair hab]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hc
  have hca : c ≠ a := hc.2.1
  have hcb : c ≠ b := hc.2.2
  exact ⟨c, hca, hcb, hc.1,
    neighborFinset_eq_triple hdeg hab hca.symm hcb.symm ha hb hc.1⟩

private lemma exists_unique_neighbor_of_deg_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} (hdeg : G.degree u = 1) :
    ∃ a : V, G.Adj u a ∧ G.neighborFinset u = {a} := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hdeg
  have hadj : G.Adj u a := (SimpleGraph.mem_neighborFinset G u a).mp (by rw [ha]; simp)
  exact ⟨a, hadj, ha⟩

/-! ### Max-Cut Degree, Mate, and Switch Toolkit -/

private lemma port_Fdeg_Ndeg {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} (hmax : IsMaxCut H c) {p : V} (hp : H.degree p = 2) :
    (crossingGraph H c).degree p = 2 ∧ (noncrossingGraph H c).degree p = 0 ∧
      switchSlack H c p = 2 := by
  have hge := ctx.hnoleaf c hmax p
  have hsum := degree_crossing_add_noncrossing H c p
  have hF : (crossingGraph H c).degree p = 2 := by omega
  have hN : (noncrossingGraph H c).degree p = 0 := by omega
  refine ⟨hF, hN, ?_⟩
  unfold switchSlack; omega

private lemma port_no_N_adj {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} (hmax : IsMaxCut H c) {p v : V} (hp : H.degree p = 2) :
    ¬ (noncrossingGraph H c).Adj p v := by
  intro hadj
  have hN0 := (port_Fdeg_Ndeg ctx hmax hp).2.1
  have hpos : 0 < (noncrossingGraph H c).degree p := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
  omega

private lemma high_no_N_adj {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} {u v : V} (hu : (crossingGraph H c).degree u = 3) :
    ¬ (noncrossingGraph H c).Adj u v := by
  intro hadj
  have hsum := degree_crossing_add_noncrossing H c u
  have hle := ctx.hsub u
  have hpos : 0 < (noncrossingGraph H c).degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
  omega

private lemma high_is_cubic {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} {u : V} (hu : (crossingGraph H c).degree u = 3) :
    H.degree u = 3 ∧ (noncrossingGraph H c).degree u = 0 ∧ switchSlack H c u = 3 := by
  have hsum := degree_crossing_add_noncrossing H c u
  have hle := ctx.hsub u
  have h3 : H.degree u = 3 := by omega
  have h0 : (noncrossingGraph H c).degree u = 0 := by omega
  refine ⟨h3, h0, ?_⟩
  unfold switchSlack; omega

private lemma low_cubic_Ndeg {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {c : V → Bool} {u : V} (hu3 : H.degree u = 3) (huF : (crossingGraph H c).degree u = 2) :
    (noncrossingGraph H c).degree u = 1 ∧ switchSlack H c u = 1 := by
  have hsum := degree_crossing_add_noncrossing H c u
  refine ⟨by omega, ?_⟩
  unfold switchSlack; omega

private lemma Fdeg_two_or_three {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} (hmax : IsMaxCut H c) (x : V) :
    (crossingGraph H c).degree x = 2 ∨ (crossingGraph H c).degree x = 3 := by
  have hge := ctx.hnoleaf c hmax x
  have hsum := degree_crossing_add_noncrossing H c x
  have hle := ctx.hsub x
  omega

private lemma N_adj_props {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} (hmax : IsMaxCut H c) {u v : V}
    (huv : (noncrossingGraph H c).Adj u v) :
    H.degree u = 3 ∧ H.degree v = 3 ∧
    (crossingGraph H c).degree u = 2 ∧ (crossingGraph H c).degree v = 2 ∧
    (noncrossingGraph H c).degree u = 1 ∧ (noncrossingGraph H c).degree v = 1 ∧
    c u = c v := by
  have hu3 : H.degree u = 3 := by
    rcases ctx.hdeg u with h2 | h3
    · exact (port_no_N_adj ctx hmax h2 huv).elim
    · exact h3
  have hv3 : H.degree v = 3 := by
    rcases ctx.hdeg v with h2 | h3
    · exact (port_no_N_adj ctx hmax h2 huv.symm).elim
    · exact h3
  have huNpos : 1 ≤ (noncrossingGraph H c).degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv⟩
  have hvNpos : 1 ≤ (noncrossingGraph H c).degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm⟩
  have huF := ctx.hnoleaf c hmax u
  have hvF := ctx.hnoleaf c hmax v
  have hsu := degree_crossing_add_noncrossing H c u
  have hsv := degree_crossing_add_noncrossing H c v
  exact ⟨hu3, hv3, by omega, by omega, by omega, by omega, huv.2⟩

private lemma switchSlack_le_three {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    (c : V → Bool) (x : V) :
    switchSlack H c x ≤ 3 := by
  have hsum := degree_crossing_add_noncrossing H c x
  have hle := ctx.hsub x
  unfold switchSlack; omega

private lemma isMaxCut_switchCut_of_loss_le_zero {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool}
    (hmax : IsMaxCut H c) {U : Finset V}
    (hle : (∑ x ∈ U, switchSlack H c x) -
      2 * (edgeCountIn (crossingGraph H c) U : ℤ) +
      2 * (edgeCountIn (noncrossingGraph H c) U : ℤ) ≤ 0) :
    IsMaxCut H (switchCut c U) := by
  have hge := isMaxCut_switchLoss_nonneg hmax U
  exact isMaxCut_switchCut_of_loss_eq_zero hmax (le_antisymm hle hge)

private lemma switchCut_F_neighborFinset_mem {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) (U : Finset V) {x : V} (hx : x ∈ U) :
    (crossingGraph H (switchCut c U)).neighborFinset x =
      ((crossingGraph H c).neighborFinset x ∩ U) ∪
      ((noncrossingGraph H c).neighborFinset x \ U) ∧
    Disjoint ((crossingGraph H c).neighborFinset x ∩ U)
      ((noncrossingGraph H c).neighborFinset x \ U) := by
  refine ⟨?_, ?_⟩
  · ext y
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      SimpleGraph.mem_neighborFinset, crossingGraph_adj, noncrossingGraph_adj, switchCut]
    by_cases hy : y ∈ U <;> simp [hx, hy]
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact (Finset.mem_sdiff.mp hy2).2 (Finset.mem_inter.mp hy1).2

private lemma switchCut_F_neighborFinset_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) (U : Finset V) {x : V} (hx : x ∉ U) :
    (crossingGraph H (switchCut c U)).neighborFinset x =
      ((crossingGraph H c).neighborFinset x \ U) ∪
      ((noncrossingGraph H c).neighborFinset x ∩ U) ∧
    Disjoint ((crossingGraph H c).neighborFinset x \ U)
      ((noncrossingGraph H c).neighborFinset x ∩ U) := by
  refine ⟨?_, ?_⟩
  · ext y
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
      SimpleGraph.mem_neighborFinset, crossingGraph_adj, noncrossingGraph_adj, switchCut]
    by_cases hy : y ∈ U <;> simp [hx, hy]
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact (Finset.mem_sdiff.mp hy1).2 (Finset.mem_inter.mp hy2).2

private lemma switchCut_F_degree_mem {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) (U : Finset V) {x : V} (hx : x ∈ U) :
    (crossingGraph H (switchCut c U)).degree x =
      ((crossingGraph H c).neighborFinset x ∩ U).card +
      ((noncrossingGraph H c).neighborFinset x \ U).card := by
  obtain ⟨heq, hdisj⟩ := switchCut_F_neighborFinset_mem H c U hx
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, Finset.card_union_of_disjoint hdisj]

private lemma switchCut_F_degree_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) (U : Finset V) {x : V} (hx : x ∉ U) :
    (crossingGraph H (switchCut c U)).degree x =
      ((crossingGraph H c).neighborFinset x \ U).card +
      ((noncrossingGraph H c).neighborFinset x ∩ U).card := by
  obtain ⟨heq, hdisj⟩ := switchCut_F_neighborFinset_notMem H c U hx
  rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, Finset.card_union_of_disjoint hdisj]

private lemma switchCut_F_adj_of_both_notMem {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {c : V → Bool} {U : Finset V} {u v : V}
    (hu : u ∉ U) (hv : v ∉ U) :
    (crossingGraph H (switchCut c U)).Adj u v ↔ (crossingGraph H c).Adj u v := by
  simp [crossingGraph_adj, switchCut, hu, hv]

private lemma switchCut_F_adj_of_both_mem {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {c : V → Bool} {U : Finset V} {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) :
    (crossingGraph H (switchCut c U)).Adj u v ↔ (crossingGraph H c).Adj u v := by
  simp [crossingGraph_adj, switchCut, hu, hv]

private lemma switchCut_F_adj_of_mem_notMem {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {c : V → Bool} {U : Finset V} {u v : V}
    (hu : u ∈ U) (hv : v ∉ U) :
    (crossingGraph H (switchCut c U)).Adj u v ↔ (noncrossingGraph H c).Adj u v := by
  simp [crossingGraph_adj, noncrossingGraph_adj, switchCut, hu, hv]

private lemma switchCut_N_adj_of_mem_notMem {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {c : V → Bool} {U : Finset V} {u v : V}
    (hu : u ∈ U) (hv : v ∉ U) :
    (noncrossingGraph H (switchCut c U)).Adj u v ↔ (crossingGraph H c).Adj u v := by
  simp only [noncrossingGraph_adj, crossingGraph_adj, switchCut, hu, hv, ↓reduceIte]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by cases hc1 : c u <;> cases hc2 : c v <;> simp_all⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by cases hc1 : c u <;> cases hc2 : c v <;> simp_all⟩

private lemma switchCut_N_adj_of_both_notMem {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {c : V → Bool} {U : Finset V} {u v : V}
    (hu : u ∉ U) (hv : v ∉ U) :
    (noncrossingGraph H (switchCut c U)).Adj u v ↔ (noncrossingGraph H c).Adj u v := by
  simp [noncrossingGraph_adj, switchCut, hu, hv]

private lemma switchCut_F_degree_unchanged {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool} {U : Finset V} {x : V}
    (hx : x ∉ U) (hno : ∀ u ∈ U, ¬ H.Adj x u) :
    (crossingGraph H (switchCut c U)).neighborFinset x = (crossingGraph H c).neighborFinset x ∧
    (crossingGraph H (switchCut c U)).degree x = (crossingGraph H c).degree x := by
  have heq : (crossingGraph H (switchCut c U)).neighborFinset x =
      (crossingGraph H c).neighborFinset x := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, crossingGraph_adj, switchCut, hx, ↓reduceIte]
    by_cases hy : y ∈ U
    · simp [hno y hy]
    · simp [hy]
  exact ⟨heq, by rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree, heq]⟩

private lemma card_inter_ge_of_subset {V : Type*} [DecidableEq V]
    {A B C : Finset V} (hAB : A ⊆ B) (hAC : A ⊆ C) : A.card ≤ (B ∩ C).card :=
  Finset.card_le_card (Finset.subset_inter hAB hAC)

/-- If every vertex of a nonempty set `S` has all its `H`-neighbors inside `S` and `H` is
connected, then `S = Finset.univ`. -/
private lemma eq_univ_of_closed_connected {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hconn : H.Connected) {S : Finset V} (hne : S.Nonempty)
    (hclosed : ∀ u ∈ S, ∀ v : V, H.Adj u v → v ∈ S) :
    S = Finset.univ := by
  obtain ⟨u₀, hu₀⟩ := hne
  ext v
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨p⟩ := hconn.preconnected u₀ v
  suffices h : ∀ {a b : V} (w : H.Walk a b), a ∈ S → b ∈ S from h p hu₀
  intro a b w
  induction w with
  | nil => exact id
  | cons hadj _ ih => intro ha; exact ih (hclosed _ ha _ hadj)

/-! ### Middle Triple Structure (`MiddleData`) and `lem:disjoint-ext` -/

private structure MiddleData {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (c : V → Bool) (r : V) where
  x : V
  y : V
  a : V
  b : V
  mx : V
  my : V
  hmid : IsMiddle H c x r y
  hxa : (crossingGraph H c).Adj x a
  hyb : (crossingGraph H c).Adj y b
  har : a ≠ r
  hbr : b ≠ r
  hab : a ≠ b
  ha_hi : (crossingGraph H c).degree a = 3
  hb_hi : (crossingGraph H c).degree b = 3
  ha_cub : H.degree a = 3
  hb_cub : H.degree b = 3
  hmx : (noncrossingGraph H c).Adj x mx
  hmy : (noncrossingGraph H c).Adj y my
  hmxmy : mx ≠ my
  hnb_rF : (crossingGraph H c).neighborFinset r = {x, y}
  hnb_rH : H.neighborFinset r = {x, y}
  hnb_xF : (crossingGraph H c).neighborFinset x = {r, a}
  hnb_yF : (crossingGraph H c).neighborFinset y = {r, b}
  hnb_xH : H.neighborFinset x = {r, a, mx}
  hnb_yH : H.neighborFinset y = {r, b, my}
  hcol_xy : c x = c y
  hcol_ar : c a = c r
  hcol_br : c b = c r
  hcol_xr : c x ≠ c r
  hcol_mx : c mx = c x
  hcol_my : c my = c x

private def MiddleData.swap {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : V → Bool} {r : V}
    (md : MiddleData H c r) : MiddleData H c r :=
  { x := md.y
    y := md.x
    a := md.b
    b := md.a
    mx := md.my
    my := md.mx
    hmid := ⟨md.hmid.1.symm, md.hmid.2.1, md.hmid.2.2.2.1, md.hmid.2.2.1,
      md.hmid.2.2.2.2.2.2.1, md.hmid.2.2.2.2.2.1, md.hmid.2.2.2.2.1,
      md.hmid.2.2.2.2.2.2.2.2.symm, md.hmid.2.2.2.2.2.2.2.1.symm⟩
    hxa := md.hyb
    hyb := md.hxa
    har := md.hbr
    hbr := md.har
    hab := md.hab.symm
    ha_hi := md.hb_hi
    hb_hi := md.ha_hi
    ha_cub := md.hb_cub
    hb_cub := md.ha_cub
    hmx := md.hmy
    hmy := md.hmx
    hmxmy := md.hmxmy.symm
    hnb_rF := md.hnb_rF.trans (Finset.pair_comm _ _)
    hnb_rH := md.hnb_rH.trans (Finset.pair_comm _ _)
    hnb_xF := md.hnb_yF
    hnb_yF := md.hnb_xF
    hnb_xH := md.hnb_yH
    hnb_yH := md.hnb_xH
    hcol_xy := md.hcol_xy.symm
    hcol_ar := md.hcol_br
    hcol_br := md.hcol_ar
    hcol_xr := md.hcol_xy ▸ md.hcol_xr
    hcol_mx := md.hcol_my.trans md.hcol_xy
    hcol_my := md.hcol_mx.trans md.hcol_xy }

private lemma exists_middleData_of_isMiddle {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} (hmax : IsMaxCut H c) {x r y : V} (hmid : IsMiddle H c x r y) :
    Nonempty (MiddleData H c r) := by
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  obtain ⟨hxy, hr2, hx3, hy3, hxF, hrF, hyF, hxr, hry⟩ := hmid
  obtain ⟨a, har, hxa, hnb_xF⟩ := exists_other_neighbor_of_deg_two hxF hxr
  obtain ⟨b, hbr, hyb, hnb_yF⟩ := exists_other_neighbor_of_deg_two hyF hry.symm
  have hcol_xr : c x ≠ c r := hxr.2
  have hcol_ry : c r ≠ c y := hry.2
  have hcol_xy : c x = c y := bool_eq_of_ne_ne hcol_xr hcol_ry
  have hcol_ar : c a = c r := bool_eq_of_ne_ne hxa.2.symm hcol_xr
  have hcol_br : c b = c r := bool_eq_of_ne_ne hyb.2.symm (hcol_xy ▸ hcol_xr)
  have hay : a ≠ y := fun h => hcol_xr (hcol_xy.trans (h ▸ hcol_ar))
  have hbx : b ≠ x := fun h => hcol_xr (h ▸ hcol_br)
  have ha_hi : F.degree a = 3 := by
    rcases Fdeg_two_or_three ctx hmax a with ha2 | ha3
    · exfalso
      exact maxCut_noleaf_no_four_path ctx.htf ctx.hdeg ctx.hports_indep' ctx.hnoleaf hmax
        har hay hxy hxa.symm hxr hry ha2 hxF hrF hyF
    · exact ha3
  have hb_hi : F.degree b = 3 := by
    rcases Fdeg_two_or_three ctx hmax b with hb2 | hb3
    · exfalso
      exact maxCut_noleaf_no_four_path ctx.htf ctx.hdeg ctx.hports_indep' ctx.hnoleaf hmax
        hbr hbx hxy.symm hyb.symm hry.symm hxr.symm hb2 hyF hrF hxF
    · exact hb3
  obtain ⟨ha_cub, _, ha_sl⟩ := high_is_cubic ctx ha_hi
  obtain ⟨hb_cub, _, _⟩ := high_is_cubic ctx hb_hi
  have hab : a ≠ b := by
    intro heq
    subst heq
    let U : Finset V := {x, r, y, a}
    have hxr_ne : x ≠ r := F.ne_of_adj hxr
    have hxa_ne : x ≠ a := F.ne_of_adj hxa
    have hry_ne : r ≠ y := F.ne_of_adj hry
    have hya_ne : y ≠ a := F.ne_of_adj hyb
    have hsum_sl : ∑ v ∈ U, switchSlack H c v = 7 := by
      rw [Finset.sum_insert (by simp [hxr_ne, hxy, hxa_ne]),
        Finset.sum_insert (by simp [hry_ne, har.symm]),
        Finset.sum_pair hya_ne]
      have hsl_x := (low_cubic_Ndeg hx3 hxF).2
      have hsl_r := (port_Fdeg_Ndeg ctx hmax hr2).2.2
      have hsl_y := (low_cubic_Ndeg hy3 hyF).2
      omega
    have hF_ge : 8 ≤ 2 * edgeCountIn (crossingGraph H c) U := by
      rw [two_mul_edgeCountIn (crossingGraph H c) U]
      rw [Finset.sum_insert (by simp [hxr_ne, hxy, hxa_ne]),
        Finset.sum_insert (by simp [hry_ne, har.symm]),
        Finset.sum_pair hya_ne]
      have cx : 2 ≤ (F.neighborFinset x ∩ U).card := by
        calc 2 = ({r, a} : Finset V).card := (Finset.card_pair har.symm).symm
          _ ≤ (F.neighborFinset x ∩ U).card := card_inter_ge_of_subset
              (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl <;> assumption)
              (by intro w hw; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto)
      have cr : 2 ≤ (F.neighborFinset r ∩ U).card := by
        calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy).symm
          _ ≤ (F.neighborFinset r ∩ U).card := card_inter_ge_of_subset
              (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl
                  · exact hxr.symm
                  · exact hry)
              (by intro w hw; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto)
      have cy : 2 ≤ (F.neighborFinset y ∩ U).card := by
        calc 2 = ({r, a} : Finset V).card := (Finset.card_pair har.symm).symm
          _ ≤ (F.neighborFinset y ∩ U).card := card_inter_ge_of_subset
              (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl
                  · exact hry.symm
                  · exact hyb)
              (by intro w hw; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto)
      have ca : 2 ≤ (F.neighborFinset a ∩ U).card := by
        calc 2 = ({x, y} : Finset V).card := (Finset.card_pair hxy).symm
          _ ≤ (F.neighborFinset a ∩ U).card := card_inter_ge_of_subset
              (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rw [SimpleGraph.mem_neighborFinset]; rcases hw with rfl | rfl
                  · exact hxa.symm
                  · exact hyb.symm)
              (by intro w hw; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto)
      dsimp only [F] at cx cr cy ca
      omega
    have hN0 : edgeCountIn (noncrossingGraph H c) U = 0 := by
      apply edgeCountIn_eq_zero_of_indep
      have hnotxy : ¬ H.Adj x y := not_adj_of_cliqueFree_three ctx.htf hxr.1 hry.1
      intro u hu v hv hadj
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact N.loopless.irrefl _ hadj
      · exact hcol_xr hadj.2
      · exact hnotxy hadj.1
      · exact hxa.2 hadj.2
      · exact port_no_N_adj ctx hmax hr2 hadj
      · exact port_no_N_adj ctx hmax hr2 hadj
      · exact port_no_N_adj ctx hmax hr2 hadj
      · exact port_no_N_adj ctx hmax hr2 hadj
      · exact hnotxy hadj.1.symm
      · exact hcol_ry hadj.2.symm
      · exact N.loopless.irrefl _ hadj
      · exact hyb.2 hadj.2
      · exact high_no_N_adj ctx ha_hi hadj
      · exact high_no_N_adj ctx ha_hi hadj
      · exact high_no_N_adj ctx ha_hi hadj
      · exact high_no_N_adj ctx ha_hi hadj
    have hloss := isMaxCut_switchLoss_nonneg hmax U
    rw [hsum_sl, hN0] at hloss
    omega
  obtain ⟨mx, hmx, _⟩ := exists_unique_neighbor_of_deg_one (low_cubic_Ndeg hx3 hxF).1
  obtain ⟨my, hmy, _⟩ := exists_unique_neighbor_of_deg_one (low_cubic_Ndeg hy3 hyF).1
  have hmxmy : mx ≠ my := fun h => hxy (maxCut_noncrossing_matching ctx.hsub hmax
    hmx.symm (h ▸ hmy.symm))
  have hnb_rF : F.neighborFinset r = {x, y} := neighborFinset_eq_pair hrF hxy hxr.symm hry
  have hnb_rH : H.neighborFinset r = {x, y} := neighborFinset_eq_pair hr2 hxy hxr.1.symm hry.1
  have hrmx : r ≠ mx := fun h => hcol_xr (h ▸ hmx.2)
  have hamx : a ≠ mx := fun h => hxa.2 (h ▸ hmx.2)
  have hrmy : r ≠ my := fun h => hcol_ry (h ▸ hmy.2.symm)
  have hbmy : b ≠ my := fun h => hyb.2 (h ▸ hmy.2)
  have hnb_xH : H.neighborFinset x = {r, a, mx} :=
    neighborFinset_eq_triple hx3 har.symm hrmx hamx hxr.1 hxa.1 hmx.1
  have hnb_yH : H.neighborFinset y = {r, b, my} :=
    neighborFinset_eq_triple hy3 hbr.symm hrmy hbmy hry.1.symm hyb.1 hmy.1
  exact ⟨⟨x, y, a, b, mx, my, ⟨hxy, hr2, hx3, hy3, hxF, hrF, hyF, hxr, hry⟩,
    hxa, hyb, har, hbr, hab, ha_hi, hb_hi, ha_cub, hb_cub,
    hmx, hmy, hmxmy, hnb_rF, hnb_rH, hnb_xF, hnb_yF, hnb_xH, hnb_yH,
    hcol_xy, hcol_ar, hcol_br, hcol_xr, hmx.2.symm, hmy.2.symm.trans hcol_xy.symm⟩⟩

private lemma exists_middleData_of_hasMiddleAt {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} (hmax : IsMaxCut H c) {r : V} (hm : HasMiddleAt H c r) :
    Nonempty (MiddleData H c r) := by
  obtain ⟨_, _, _, hmid⟩ := hm
  exact exists_middleData_of_isMiddle ctx hmax hmid

/-- Lemma `lem:disjoint-ext`(b) core: the center `r` of a middle triple shares no `H`-neighbor
with any other port `r' ≠ r`. -/
private lemma middle_port_no_shared_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} (hmax : IsMaxCut H c) {r r' z : V}
    (hmid : HasMiddleAt H c r) (hr' : H.degree r' = 2) (hne : r' ≠ r)
    (hrz : H.Adj r z) (hr'z : H.Adj r' z) : False := by
  obtain ⟨md⟩ := exists_middleData_of_hasMiddleAt ctx hmax hmid
  have hz_mem : z ∈ H.neighborFinset r := (SimpleGraph.mem_neighborFinset H r z).mpr hrz
  rw [md.hnb_rH] at hz_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
  rcases hz_mem with rfl | rfl
  · have hr'_mem : r' ∈ H.neighborFinset md.x :=
      (SimpleGraph.mem_neighborFinset H md.x r').mpr hr'z.symm
    rw [md.hnb_xH] at hr'_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr'_mem
    rcases hr'_mem with rfl | rfl | rfl
    · exact hne rfl
    · have := md.ha_cub; omega
    · exact port_no_N_adj ctx hmax hr' md.hmx.symm
  · have hr'_mem : r' ∈ H.neighborFinset md.y :=
      (SimpleGraph.mem_neighborFinset H md.y r').mpr hr'z.symm
    rw [md.hnb_yH] at hr'_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr'_mem
    rcases hr'_mem with rfl | rfl | rfl
    · exact hne rfl
    · have := md.hb_cub; omega
    · exact port_no_N_adj ctx hmax hr' md.hmy.symm

/-- Switching `{x, r, y}` of a middle triple is neutral (`IsMaxCut`) and preserves `x - r - y`
as a middle triple with swapped exterior pair `{mx, my}` and mates `{a, b}`. -/
private lemma switch_middle_basic {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} (hmax : IsMaxCut H c) {r : V} (md : MiddleData H c r) :
    let W : Finset V := {md.x, r, md.y}
    let c' := switchCut c W
    let F' := crossingGraph H c'
    let N' := noncrossingGraph H c'
    IsMaxCut H c' ∧
    IsMiddle H c' md.x r md.y ∧
    F'.Adj md.x md.mx ∧ F'.Adj md.y md.my ∧
    N'.Adj md.x md.a ∧ N'.Adj md.y md.b ∧
    F'.degree md.a = 2 ∧ F'.degree md.b = 2 ∧
    F'.degree md.mx = 3 ∧ F'.degree md.my = 3 ∧
    (∀ v : V, v ∉ ({md.x, r, md.y, md.a, md.b, md.mx, md.my} : Finset V) →
      F'.neighborFinset v = (crossingGraph H c).neighborFinset v ∧
      F'.degree v = (crossingGraph H c).degree v) := by
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  let W : Finset V := {md.x, r, md.y}
  let c' := switchCut c W
  let F' := crossingGraph H c'
  let N' := noncrossingGraph H c'
  have hxy : md.x ≠ md.y := md.hmid.1
  have hr2 : H.degree r = 2 := md.hmid.2.1
  have hx3 : H.degree md.x = 3 := md.hmid.2.2.1
  have hy3 : H.degree md.y = 3 := md.hmid.2.2.2.1
  have hxF : F.degree md.x = 2 := md.hmid.2.2.2.2.1
  have hrF : F.degree r = 2 := md.hmid.2.2.2.2.2.1
  have hyF : F.degree md.y = 2 := md.hmid.2.2.2.2.2.2.1
  have hxr : F.Adj md.x r := md.hmid.2.2.2.2.2.2.2.1
  have hry : F.Adj r md.y := md.hmid.2.2.2.2.2.2.2.2
  have hxr_ne : md.x ≠ r := F.ne_of_adj hxr
  have hry_ne : r ≠ md.y := F.ne_of_adj hry
  have hnotxy : ¬ H.Adj md.x md.y := not_adj_of_cliqueFree_three ctx.htf hxr.1 hry.1
  have hmax' : IsMaxCut H c' := by
    apply isMaxCut_switchCut_of_loss_le_zero hmax
    have hsum_sl : ∑ v ∈ W, switchSlack H c v = 4 := by
      rw [Finset.sum_insert (by simp [hxr_ne, hxy]), Finset.sum_pair hry_ne]
      have hsl_x := (low_cubic_Ndeg hx3 hxF).2
      have hsl_r := (port_Fdeg_Ndeg ctx hmax hr2).2.2
      have hsl_y := (low_cubic_Ndeg hy3 hyF).2
      omega
    have hF_ge : 4 ≤ 2 * edgeCountIn (crossingGraph H c) W := by
      rw [two_mul_edgeCountIn (crossingGraph H c) W]
      rw [Finset.sum_insert (by simp [hxr_ne, hxy]), Finset.sum_pair hry_ne]
      have cx : 1 ≤ (F.neighborFinset md.x ∩ W).card :=
        Finset.card_pos.mpr ⟨r, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr hxr, by simp [W]⟩⟩
      have cr : 2 ≤ (F.neighborFinset r ∩ W).card := by
        calc 2 = ({md.x, md.y} : Finset V).card := (Finset.card_pair hxy).symm
          _ ≤ (F.neighborFinset r ∩ W).card := card_inter_ge_of_subset
              (by rw [md.hnb_rF])
              (by intro w hw; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto)
      have cy : 1 ≤ (F.neighborFinset md.y ∩ W).card :=
        Finset.card_pos.mpr ⟨r, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr hry.symm, by simp [W]⟩⟩
      dsimp only [F] at cx cr cy
      omega
    have hN0 : edgeCountIn (noncrossingGraph H c) W = 0 := by
      apply edgeCountIn_eq_zero_of_indep
      intro u hu v hv hadj
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact N.loopless.irrefl _ hadj
      · exact md.hcol_xr hadj.2
      · exact hnotxy hadj.1
      · exact port_no_N_adj ctx hmax hr2 hadj
      · exact port_no_N_adj ctx hmax hr2 hadj
      · exact port_no_N_adj ctx hmax hr2 hadj
      · exact hnotxy hadj.1.symm
      · exact md.hcol_xr (md.hcol_xy.trans hadj.2)
      · exact N.loopless.irrefl _ hadj
    rw [hsum_sl, hN0]
    omega
  have ha_notW : md.a ∉ W := by
    simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨F.ne_of_adj md.hxa.symm, md.har, fun h => md.hcol_xr (md.hcol_xy.trans (h ▸ md.hcol_ar))⟩
  have hb_notW : md.b ∉ W := by
    simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => md.hcol_xr (h ▸ md.hcol_br), md.hbr, F.ne_of_adj md.hyb.symm⟩
  have hmx_notW : md.mx ∉ W := by
    simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨N.ne_of_adj md.hmx.symm, ?_, ?_⟩
    · intro h; apply md.hcol_xr; rw [← md.hcol_mx, h]
    · intro h; exact hnotxy (h ▸ md.hmx.1)
  have hmy_notW : md.my ∉ W := by
    simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, N.ne_of_adj md.hmy.symm⟩
    · intro h; exact hnotxy (h ▸ md.hmy.1.symm)
    · intro h; apply md.hcol_xr; rw [← md.hcol_my, h]
  have hxW : md.x ∈ W := by simp [W]
  have hrW : r ∈ W := by simp [W]
  have hyW : md.y ∈ W := by simp [W]
  have hxr' : F'.Adj md.x r := (switchCut_F_adj_of_both_mem hxW hrW).mpr hxr
  have hry' : F'.Adj r md.y := (switchCut_F_adj_of_both_mem hrW hyW).mpr hry
  have hxmx' : F'.Adj md.x md.mx := (switchCut_F_adj_of_mem_notMem hxW hmx_notW).mpr md.hmx
  have hymy' : F'.Adj md.y md.my := (switchCut_F_adj_of_mem_notMem hyW hmy_notW).mpr md.hmy
  have hxaN' : N'.Adj md.x md.a := (switchCut_N_adj_of_mem_notMem hxW ha_notW).mpr md.hxa
  have hybN' : N'.Adj md.y md.b := (switchCut_N_adj_of_mem_notMem hyW hb_notW).mpr md.hyb
  have hrF' : F'.degree r = 2 := (port_Fdeg_Ndeg ctx hmax' hr2).1
  have hxF' : F'.degree md.x = 2 := (N_adj_props ctx hmax' hxaN').2.2.1
  have hyF' : F'.degree md.y = 2 := (N_adj_props ctx hmax' hybN').2.2.1
  have haF' : F'.degree md.a = 2 := (N_adj_props ctx hmax' hxaN').2.2.2.1
  have hbF' : F'.degree md.b = 2 := (N_adj_props ctx hmax' hybN').2.2.2.1
  have hmxF' : F'.degree md.mx = 3 := by
    rw [switchCut_F_degree_notMem H c W hmx_notW]
    have hFsub : F.neighborFinset md.mx \ W = F.neighborFinset md.mx := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
      intro w hw hwW
      rw [SimpleGraph.mem_neighborFinset] at hw
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hwW
      rcases hwW with hw_eq | hw_eq | hw_eq
      · rw [hw_eq] at hw; exact hw.2 md.hcol_mx
      · rw [hw_eq] at hw
        have hmem : md.mx ∈ F.neighborFinset r := (SimpleGraph.mem_neighborFinset F _ _).mpr hw.symm
        rw [md.hnb_rF] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> exact hmx_notW (by simp [W, h])
      · rw [hw_eq] at hw; exact hw.2 (md.hcol_mx.trans md.hcol_xy)
    have hNinter : N.neighborFinset md.mx ∩ W = {md.x} := by
      ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, _⟩
        exact maxCut_noncrossing_matching ctx.hsub hmax hw md.hmx.symm
      · rintro rfl
        exact ⟨md.hmx.symm, hxW⟩
    dsimp only [F, N] at hFsub hNinter
    rw [hFsub, hNinter, SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton,
      (N_adj_props ctx hmax md.hmx).2.2.2.1]
  have hmyF' : F'.degree md.my = 3 := by
    rw [switchCut_F_degree_notMem H c W hmy_notW]
    have hFsub : F.neighborFinset md.my \ W = F.neighborFinset md.my := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
      intro w hw hwW
      rw [SimpleGraph.mem_neighborFinset] at hw
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hwW
      rcases hwW with hw_eq | hw_eq | hw_eq
      · rw [hw_eq] at hw; exact hw.2 md.hcol_my
      · rw [hw_eq] at hw
        have hmem : md.my ∈ F.neighborFinset r := (SimpleGraph.mem_neighborFinset F _ _).mpr hw.symm
        rw [md.hnb_rF] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> exact hmy_notW (by simp [W, h])
      · rw [hw_eq] at hw; exact hw.2 (md.hcol_my.trans md.hcol_xy)
    have hNinter : N.neighborFinset md.my ∩ W = {md.y} := by
      ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, _⟩
        exact maxCut_noncrossing_matching ctx.hsub hmax hw md.hmy.symm
      · rintro rfl
        exact ⟨md.hmy.symm, hyW⟩
    dsimp only [F, N] at hFsub hNinter
    rw [hFsub, hNinter, SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton,
      (N_adj_props ctx hmax md.hmy).2.2.2.1]
  have hother : ∀ v : V, v ∉ ({md.x, r, md.y, md.a, md.b, md.mx, md.my} : Finset V) →
      F'.neighborFinset v = F.neighborFinset v ∧ F'.degree v = F.degree v := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    apply switchCut_F_degree_unchanged
    · simp [W, hv.1, hv.2.1, hv.2.2.1]
    · intro u hu hadj
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu_eq | hu_eq | hu_eq
      · rw [hu_eq] at hadj
        have hmem : v ∈ H.neighborFinset md.x := (SimpleGraph.mem_neighborFinset H _ _).mpr hadj.symm
        rw [md.hnb_xH] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h <;> tauto
      · rw [hu_eq] at hadj
        have hmem : v ∈ H.neighborFinset r := (SimpleGraph.mem_neighborFinset H _ _).mpr hadj.symm
        rw [md.hnb_rH] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> tauto
      · rw [hu_eq] at hadj
        have hmem : v ∈ H.neighborFinset md.y := (SimpleGraph.mem_neighborFinset H _ _).mpr hadj.symm
        rw [md.hnb_yH] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h <;> tauto
  exact ⟨hmax', ⟨hxy, hr2, hx3, hy3, hxF', hrF', hyF', hxr', hry'⟩,
    hxmx', hymy', hxaN', hybN', haF', hbF', hmxF', hmyF', hother⟩

/-- Lemma `lem:disjoint-ext`(a): in any maximum cut of `H`, two distinct middle triples
have disjoint exterior crossing neighbor pairs. -/
private lemma disjoint_ext_pairs {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} (hmax : IsMaxCut H c) {r R : V} (hrR : r ≠ R)
    (md1 : MiddleData H c r) (md2 : MiddleData H c R)
    (hshared : md1.a = md2.a) : False := by
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have hdisj_arm : ∀ u ∈ ({md2.x, R, md2.y} : Finset V), u ∉ ({md1.x, r, md1.y} : Finset V) := by
    intro u hu2 hu1
    have hnot_eq : ∀ z, H.Adj r z → H.Adj R z → False := fun z h1 h2 =>
      middle_port_no_shared_neighbor ctx hmax ⟨md1.hmid.2.1, md1.x, md1.y, md1.hmid⟩
        md2.hmid.2.1 hrR.symm h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    rcases hu2 with rfl | rfl | rfl <;> rcases hu1 with h | h | h
    · exact hnot_eq md1.x md1.hmid.2.2.2.2.2.2.2.1.1.symm (h ▸ md2.hmid.2.2.2.2.2.2.2.1.1.symm)
    · have h1 := md2.hmid.2.2.1; have h2 := md1.hmid.2.1; rw [h] at h1; omega
    · exact hnot_eq md1.y md1.hmid.2.2.2.2.2.2.2.2.1 (h ▸ md2.hmid.2.2.2.2.2.2.2.1.1.symm)
    · have h1 := md2.hmid.2.1; have h2 := md1.hmid.2.2.1; rw [h] at h1; omega
    · exact hrR h.symm
    · have h1 := md2.hmid.2.1; have h2 := md1.hmid.2.2.2.1; rw [h] at h1; omega
    · exact hnot_eq md1.x md1.hmid.2.2.2.2.2.2.2.1.1.symm (h ▸ md2.hmid.2.2.2.2.2.2.2.2.1)
    · have h1 := md2.hmid.2.2.2.1; have h2 := md1.hmid.2.1; rw [h] at h1; omega
    · exact hnot_eq md1.y md1.hmid.2.2.2.2.2.2.2.2.1 (h ▸ md2.hmid.2.2.2.2.2.2.2.2.1)
  have hmate_sym : ∀ (r₁ r₂ : V) (m1 : MiddleData H c r₁) (m2 : MiddleData H c r₂),
      r₁ ≠ r₂ → m1.a = m2.a → N.Adj m1.y m2.x := by
    intro r₁ r₂ m1 m2 h12 hsh
    obtain ⟨hmax', _, _, _, _, _, haF', _, _, _, hother⟩ := switch_middle_basic ctx hmax m1
    let W₁ : Finset V := {m1.x, r₁, m1.y}
    let c' := switchCut c W₁
    let F' := crossingGraph H c'
    have hR_not : r₂ ∉ W₁ := by
      simp only [W₁, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by have h1 := m2.hmid.2.1; have h2 := m1.hmid.2.2.1; rw [h] at h1; omega,
        h12.symm,
        fun h => by have h1 := m2.hmid.2.1; have h2 := m1.hmid.2.2.2.1; rw [h] at h1; omega⟩
    have hX_not : m2.x ∉ W₁ := by
      simp only [W₁, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => middle_port_no_shared_neighbor ctx hmax ⟨m1.hmid.2.1, m1.x, m1.y, m1.hmid⟩
          m2.hmid.2.1 h12.symm m1.hmid.2.2.2.2.2.2.2.1.1.symm (h ▸ m2.hmid.2.2.2.2.2.2.2.1.1.symm),
        fun h => by have h1 := m2.hmid.2.2.1; have h2 := m1.hmid.2.1; rw [h] at h1; omega,
        fun h => middle_port_no_shared_neighbor ctx hmax ⟨m1.hmid.2.1, m1.x, m1.y, m1.hmid⟩
          m2.hmid.2.1 h12.symm m1.hmid.2.2.2.2.2.2.2.2.1 (h ▸ m2.hmid.2.2.2.2.2.2.2.1.1.symm)⟩
    have ha_not : m1.a ∉ W₁ := by
      simp only [W₁, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨F.ne_of_adj m1.hxa.symm, m1.har,
        fun h => m1.hcol_xr (m1.hcol_xy.trans (h ▸ m1.hcol_ar))⟩
    have hRX' : F'.Adj r₂ m2.x :=
      (switchCut_F_adj_of_both_notMem hR_not hX_not).mpr m2.hmid.2.2.2.2.2.2.2.1.symm
    have hXa' : F'.Adj m2.x m1.a :=
      (switchCut_F_adj_of_both_notMem hX_not ha_not).mpr (hsh ▸ m2.hxa)
    have hRF' : F'.degree r₂ = 2 := (port_Fdeg_Ndeg ctx hmax' m2.hmid.2.1).1
    have hXF' : F'.degree m2.x = 3 := by
      rcases Fdeg_two_or_three ctx hmax' m2.x with h2 | h3
      · exfalso
        have hRa_ne : r₂ ≠ m1.a := fun h => by
          have h1 := m2.hmid.2.1; have h2 := m1.ha_cub; rw [h] at h1; omega
        have htp := maxCut_noleaf_triple_type ctx.htf ctx.hdeg ctx.hports_indep' ctx.hnoleaf hmax'
          hRa_ne hRX' hXa' hRF' h2 haF'
        have h1 := m2.hmid.2.1; have h2 := m1.ha_cub
        rcases htp with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      · exact h3
    have hX_in_set : m2.x ∈ ({m1.x, r₁, m1.y, m1.a, m1.b, m1.mx, m1.my} : Finset V) := by
      by_contra hnot
      have h1 : F'.degree m2.x = (crossingGraph H c).degree m2.x := (hother m2.x hnot).2
      have h2 : (crossingGraph H c).degree m2.x = 2 := m2.hmid.2.2.2.2.1
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX_in_set
    have hnot_ax : ¬ H.Adj m1.x m2.x :=
      not_adj_of_cliqueFree_three ctx.htf m1.hxa.1 (hsh ▸ m2.hxa).1.symm
    rcases hX_in_set with h | h | h | h | h | h | h
    · exact (hX_not (by simp [W₁, h])).elim
    · exact (hX_not (by simp [W₁, h])).elim
    · exact (hX_not (by simp [W₁, h])).elim
    · have h1 := m2.hmid.2.2.2.2.1; have h2 := m1.ha_hi; rw [h] at h1; omega
    · have h1 := m2.hmid.2.2.2.2.1; have h2 := m1.hb_hi; rw [h] at h1; omega
    · exact (hnot_ax (h ▸ m1.hmx.1)).elim
    · exact h ▸ m1.hmy
  have hmy_eq : N.Adj md1.y md2.x := hmate_sym r R md1 md2 hrR hshared
  have hmx_eq : N.Adj md2.y md1.x := hmate_sym R r md2 md1 hrR.symm hshared.symm
  have hmx_val : md1.mx = md2.y := maxCut_noncrossing_matching ctx.hsub hmax md1.hmx hmx_eq.symm
  have hmy_val : md1.my = md2.x := maxCut_noncrossing_matching ctx.hsub hmax md1.hmy hmy_eq
  obtain ⟨hmax', hmid', hxmx', hymy', _, _, _, _, _, _, _⟩ := switch_middle_basic ctx hmax md1
  let W₁ : Finset V := {md1.x, r, md1.y}
  have hR_not : R ∉ W₁ := hdisj_arm R (by simp)
  have hX_not : md2.x ∉ W₁ := hdisj_arm md2.x (by simp)
  have hY_not : md2.y ∉ W₁ := hdisj_arm md2.y (by simp)
  have hYR' : (crossingGraph H (switchCut c W₁)).Adj md2.y R :=
    (switchCut_F_adj_of_both_notMem hY_not hR_not).mpr md2.hmid.2.2.2.2.2.2.2.2.symm
  have hXR' : (crossingGraph H (switchCut c W₁)).Adj md2.x R :=
    (switchCut_F_adj_of_both_notMem hX_not hR_not).mpr md2.hmid.2.2.2.2.2.2.2.1
  rw [hmx_val] at hxmx'
  rw [hmy_val] at hymy'
  exact ctx.antipodal_absurd hmax' hmid'
    (fun h => hY_not (by simp [W₁, h]))
    (fun h => hX_not (by simp [W₁, h]))
    md2.hmid.1.symm hxmx' hymy' hrR.symm md2.hmid.2.1 hYR' hXR'

/-! ## 2. Step 1: Generic Triple-Quotient Degrees, Bad Identifications, Orientation Freedom -/

private lemma tripleQuotient_a_notMem {W : Type*} [DecidableEq W]
    {G : SimpleGraph W} {col : W → Bool}
    (hbip : ∀ u v, G.Adj u v → col u ≠ col v)
    {x r y a b : W} (hxr : G.Adj x r) (hry : G.Adj r y)
    (hxa : G.Adj x a) (_hyb : G.Adj y b) (har : a ≠ r) (hab : a ≠ b) :
    a ∉ ({x, r, y, b} : Finset W) := by
  have h1 : col x ≠ col r := hbip x r hxr
  have h2 : col r ≠ col y := hbip r y hry
  have h3 : col x ≠ col a := hbip x a hxa
  have hxy : col x = col y := bool_eq_of_ne_ne h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h => h3 (h ▸ rfl), har, fun h => h3 (hxy.trans (h ▸ rfl)), hab⟩

private lemma tripleQuotient_degree_q {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {col : W → Bool}
    (hbip : ∀ u v, G.Adj u v → col u ≠ col v)
    {x r y a b : W}
    (hxr : G.Adj x r) (hry : G.Adj r y) (_hxy : x ≠ y)
    (hdx : G.degree x = 2) (_hdr : G.degree r = 2) (hdy : G.degree y = 2)
    (hxa : G.Adj x a) (hyb : G.Adj y b)
    (har : a ≠ r) (hbr : b ≠ r) (hab : a ≠ b) :
    let haMem := tripleQuotient_a_notMem hbip hxr hry hxa hyb har hab
    (tripleQuotientGraph G x r y a b).degree ⟨a, haMem⟩ +
      (G.neighborFinset a ∩ G.neighborFinset b).card =
      (G.degree a - 1) + (G.degree b - 1) := by
  intro haMem
  let J := tripleQuotientGraph G x r y a b
  let q : {v : W // v ∉ ({x, r, y, b} : Finset W)} := ⟨a, haMem⟩
  have hnb_x : G.neighborFinset x = {r, a} := neighborFinset_eq_pair hdx har.symm hxr hxa
  have hnb_y : G.neighborFinset y = {r, b} := neighborFinset_eq_pair hdy hbr.symm hry.symm hyb
  have hnot_ay : ¬ G.Adj a y := fun h => by
    have hmem : a ∈ G.neighborFinset y := (SimpleGraph.mem_neighborFinset G y a).mpr h.symm
    rw [hnb_y] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1
    · exact har h1
    · exact hab h1
  have hnot_bx : ¬ G.Adj b x := fun h => by
    have hmem : b ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x b).mpr h.symm
    rw [hnb_x] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1
    · exact hbr h1
    · exact hab h1.symm
  have hcol_ar : col a = col r := bool_eq_of_ne_ne (hbip x a hxa).symm (hbip x r hxr)
  have hcol_br : col b = col r :=
    bool_eq_of_ne_ne (hbip y b hyb).symm (hbip r y hry).symm
  have hcol_ab : col a = col b := hcol_ar.trans hcol_br.symm
  have hbij : (J.neighborFinset q).card =
      ((G.neighborFinset a \ {x}) ∪ (G.neighborFinset b \ {y})).card := by
    refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      obtain ⟨hne, hadj⟩ := hu
      simp only [q, ↓reduceIte] at hadj
      have hu_not : u.1 ∉ ({x, r, y, b} : Finset W) := u.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff,
        SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
        Finset.mem_singleton, Finset.mem_singleton]
      rcases hadj with ha | hb
      · exact Or.inl ⟨ha, hu_not.1⟩
      · exact Or.inr ⟨hb, hu_not.2.2.1⟩
    · intro u₁ _ u₂ _ heq; exact Subtype.ext heq
    · intro w hw
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff,
        SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
        Finset.mem_singleton, Finset.mem_singleton] at hw
      have hw_not : w ∉ ({x, r, y, b} : Finset W) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        rcases hw with ⟨haw, hwx⟩ | ⟨hbw, hwy⟩
        · refine ⟨hwx, fun h => hbip a w haw (h ▸ hcol_ar), fun h => hnot_ay (h ▸ haw),
            fun h => hbip a w haw (h ▸ hcol_ab)⟩
        · refine ⟨fun h => hnot_bx (h ▸ hbw), fun h => hbip b w hbw (h ▸ hcol_br), hwy,
            fun h => G.loopless.irrefl b (h ▸ hbw)⟩
      have hwa : w ≠ a := by
        rcases hw with ⟨haw, _⟩ | ⟨hbw, _⟩
        · exact G.ne_of_adj haw.symm
        · exact fun h => hbip b w hbw (h ▸ hcol_ab.symm)
      refine ⟨⟨w, hw_not⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      refine ⟨fun heq => hwa (congrArg Subtype.val heq).symm, ?_⟩
      simp only [q, ↓reduceIte]
      rcases hw with ⟨haw, _⟩ | ⟨hbw, _⟩
      · exact Or.inl haw
      · exact Or.inr hbw
  have hinter : (G.neighborFinset a \ {x}) ∩ (G.neighborFinset b \ {y}) =
      G.neighborFinset a ∩ G.neighborFinset b := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨ha, _⟩, ⟨hb, _⟩⟩; exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨⟨ha, fun h => hnot_bx (h ▸ hb)⟩, ⟨hb, fun h => hnot_ay (h ▸ ha)⟩⟩
  have hca : (G.neighborFinset a \ {x}).card = G.degree a - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
      ((SimpleGraph.mem_neighborFinset G a x).mpr hxa.symm)),
      SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton]
  have hcb : (G.neighborFinset b \ {y}).card = G.degree b - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
      ((SimpleGraph.mem_neighborFinset G b y).mpr hyb.symm)),
      SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton]
  have hu := Finset.card_union_add_card_inter (G.neighborFinset a \ {x}) (G.neighborFinset b \ {y})
  rw [hinter, hca, hcb] at hu
  change (J.neighborFinset q).card + (G.neighborFinset a ∩ G.neighborFinset b).card =
      G.degree a - 1 + (G.degree b - 1)
  rw [hbij]
  exact hu

private lemma tripleQuotient_degree_ne_q {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {col : W → Bool}
    (hbip : ∀ u v, G.Adj u v → col u ≠ col v)
    {x r y a b : W}
    (hxr : G.Adj x r) (hry : G.Adj r y) (hxy : x ≠ y)
    (hdx : G.degree x = 2) (hdr : G.degree r = 2) (hdy : G.degree y = 2)
    (hxa : G.Adj x a) (hyb : G.Adj y b)
    (har : a ≠ r) (hbr : b ≠ r) (hab : a ≠ b)
    (u : {v : W // v ∉ ({x, r, y, b} : Finset W)}) (hu : u.1 ≠ a) :
    (G.Adj u.1 a ∧ G.Adj u.1 b → (tripleQuotientGraph G x r y a b).degree u + 1 = G.degree u.1) ∧
    (¬ (G.Adj u.1 a ∧ G.Adj u.1 b) → (tripleQuotientGraph G x r y a b).degree u = G.degree u.1) := by
  let J := tripleQuotientGraph G x r y a b
  have haMem := tripleQuotient_a_notMem hbip hxr hry hxa hyb har hab
  have hnb_x : G.neighborFinset x = {r, a} := neighborFinset_eq_pair hdx har.symm hxr hxa
  have hnb_r : G.neighborFinset r = {x, y} := neighborFinset_eq_pair hdr hxy hxr.symm hry
  have hnb_y : G.neighborFinset y = {r, b} := neighborFinset_eq_pair hdy hbr.symm hry.symm hyb
  have hu_not : u.1 ∉ ({x, r, y, b} : Finset W) := u.2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
  have hno_xry : ∀ w : W, G.Adj u.1 w → w ∉ ({x, r, y} : Finset W) := by
    intro w hw hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hw_eq | hw_eq | hw_eq
    · rw [hw_eq] at hw
      have : u.1 ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x u.1).mpr hw.symm
      rw [hnb_x] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h
      · exact hu_not.2.1 h
      · exact hu h
    · rw [hw_eq] at hw
      have : u.1 ∈ G.neighborFinset r := (SimpleGraph.mem_neighborFinset G r u.1).mpr hw.symm
      rw [hnb_r] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h
      · exact hu_not.1 h
      · exact hu_not.2.2.1 h
    · rw [hw_eq] at hw
      have : u.1 ∈ G.neighborFinset y := (SimpleGraph.mem_neighborFinset G y u.1).mpr hw.symm
      rw [hnb_y] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h
      · exact hu_not.2.1 h
      · exact hu_not.2.2.2 h
  constructor
  · rintro ⟨hua, hub⟩
    have hbij : (J.neighborFinset u).card = (G.neighborFinset u.1 \ {b}).card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        obtain ⟨_, hadj⟩ := hv
        rw [if_neg hu] at hadj
        have hv_not := v.2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        by_cases hva : v.1 = a
        · exact ⟨hva ▸ hua, hv_not.2.2.2⟩
        · rw [if_neg hva] at hadj; exact ⟨hadj, hv_not.2.2.2⟩
      · intro v₁ _ v₂ _ heq; exact Subtype.ext heq
      · intro w hw
        rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw
        have hw_not : w ∉ ({x, r, y, b} : Finset W) := by
          have h3 := hno_xry w hw.1
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3 ⊢
          exact ⟨h3.1, h3.2.1, h3.2.2, hw.2⟩
        refine ⟨⟨w, hw_not⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        refine ⟨fun heq => G.ne_of_adj hw.1 (congrArg Subtype.val heq), ?_⟩
        rw [if_neg hu]
        by_cases hwa : w = a
        · rw [if_pos hwa]; exact Or.inl hua
        · rw [if_neg hwa]; exact hw.1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij,
      Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        ((SimpleGraph.mem_neighborFinset G u.1 b).mpr hub)),
      SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton]
    have hpos : 1 ≤ G.degree u.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset G u.1 b).mpr hub⟩
    omega
  · intro hnotboth
    by_cases hub : G.Adj u.1 b
    · have hnua : ¬ G.Adj u.1 a := fun h => hnotboth ⟨h, hub⟩
      have hbij : (J.neighborFinset u).card = (insert a (G.neighborFinset u.1 \ {b})).card := by
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv
          rw [SimpleGraph.mem_neighborFinset] at hv
          obtain ⟨_, hadj⟩ := hv
          rw [if_neg hu] at hadj
          have hv_not := v.2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
          rw [Finset.mem_insert, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
            Finset.mem_singleton]
          by_cases hva : v.1 = a
          · exact Or.inl hva
          · rw [if_neg hva] at hadj; exact Or.inr ⟨hadj, hv_not.2.2.2⟩
        · intro v₁ _ v₂ _ heq; exact Subtype.ext heq
        · intro w hw
          rw [Finset.mem_insert, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset,
            Finset.mem_singleton] at hw
          rcases hw with hw_eq | ⟨huw, hwb⟩
          · refine ⟨⟨a, haMem⟩, ?_, hw_eq.symm⟩
            rw [SimpleGraph.mem_neighborFinset]
            refine ⟨fun heq => hu (congrArg Subtype.val heq), ?_⟩
            rw [if_neg hu, if_pos rfl]
            exact Or.inr hub
          · have hw_not : w ∉ ({x, r, y, b} : Finset W) := by
              have h3 := hno_xry w huw
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3 ⊢
              exact ⟨h3.1, h3.2.1, h3.2.2, hwb⟩
            refine ⟨⟨w, hw_not⟩, ?_, rfl⟩
            rw [SimpleGraph.mem_neighborFinset]
            refine ⟨fun heq => G.ne_of_adj huw (congrArg Subtype.val heq), ?_⟩
            rw [if_neg hu]
            have hwa : w ≠ a := fun h => hnua (h ▸ huw)
            rw [if_neg hwa]
            exact huw
      have ha_not : a ∉ G.neighborFinset u.1 \ {b} := fun h =>
        hnua ((SimpleGraph.mem_neighborFinset G u.1 a).mp (Finset.mem_sdiff.mp h).1)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij,
        Finset.card_insert_of_notMem ha_not,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
          ((SimpleGraph.mem_neighborFinset G u.1 b).mpr hub)),
        SimpleGraph.card_neighborFinset_eq_degree, Finset.card_singleton]
      have hpos : 1 ≤ G.degree u.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset G u.1 b).mpr hub⟩
      omega
    · have hbij : (J.neighborFinset u).card = (G.neighborFinset u.1).card := by
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv
          rw [SimpleGraph.mem_neighborFinset] at hv ⊢
          obtain ⟨_, hadj⟩ := hv
          rw [if_neg hu] at hadj
          by_cases hva : v.1 = a
          · rw [if_pos hva] at hadj
            rcases hadj with ha | hb
            · exact hva ▸ ha
            · exact (hub hb).elim
          · rw [if_neg hva] at hadj; exact hadj
        · intro v₁ _ v₂ _ heq; exact Subtype.ext heq
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          have hwb : w ≠ b := fun h => hub (h ▸ hw)
          have hw_not : w ∉ ({x, r, y, b} : Finset W) := by
            have h3 := hno_xry w hw
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3 ⊢
            exact ⟨h3.1, h3.2.1, h3.2.2, hwb⟩
          refine ⟨⟨w, hw_not⟩, ?_, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          refine ⟨fun heq => G.ne_of_adj hw (congrArg Subtype.val heq), ?_⟩
          rw [if_neg hu]
          by_cases hwa : w = a
          · rw [if_pos hwa]; exact Or.inl (hwa ▸ hw)
          · rw [if_neg hwa]; exact hw
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree, hbij]

/-- Every common `F`-neighbor `U` of the exterior pair `a, b` of a middle triple is high
(`F.degree U = 3` and `H.degree U = 3`). -/
private lemma common_ext_neighbor_is_high {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} (hmax : IsMaxCut H c) {r : V} (md : MiddleData H c r)
    {U : V} (haU : (crossingGraph H c).Adj md.a U) (hbU : (crossingGraph H c).Adj md.b U) :
    (crossingGraph H c).degree U = 3 ∧ H.degree U = 3 := by
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have hUr : U ≠ r := fun h => haU.2 (md.hcol_ar.trans (h ▸ rfl))
  have hU3 : H.degree U = 3 := by
    rcases ctx.hdeg U with h2 | h3
    · exact (ctx.antipodal_absurd hmax md.hmid md.har md.hbr md.hab
        md.hxa md.hyb hUr h2 haU hbU).elim
    · exact h3
  have hUF : F.degree U = 3 := by
    rcases Fdeg_two_or_three ctx hmax U with h2 | h3
    · exfalso
      have hUx : U ≠ md.x := fun h => by
        have hmem : md.b ∈ F.neighborFinset md.x :=
          (SimpleGraph.mem_neighborFinset F _ _).mpr (h ▸ hbU.symm)
        rw [md.hnb_xF] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h1
        · exact md.hbr h1
        · exact md.hab h1.symm
      have hUy : U ≠ md.y := fun h => by
        have hmem : md.a ∈ F.neighborFinset md.y :=
          (SimpleGraph.mem_neighborFinset F _ _).mpr (h ▸ haU.symm)
        rw [md.hnb_yF] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h1
        · exact md.har h1
        · exact md.hab h1
      have hUa : U ≠ md.a := F.ne_of_adj haU.symm
      have hUb : U ≠ md.b := F.ne_of_adj hbU.symm
      have hxr := md.hmid.2.2.2.2.2.2.2.1
      have hry := md.hmid.2.2.2.2.2.2.2.2
      have hxr_ne : md.x ≠ r := F.ne_of_adj hxr
      have hry_ne : r ≠ md.y := F.ne_of_adj hry
      have hxy_ne : md.x ≠ md.y := md.hmid.1
      have hxa_ne : md.x ≠ md.a := F.ne_of_adj md.hxa
      have hxb_ne : md.x ≠ md.b := fun h => md.hcol_xr (h ▸ md.hcol_br)
      have hya_ne : md.y ≠ md.a := fun h => md.hcol_xr (md.hcol_xy.trans (h ▸ md.hcol_ar))
      have hyb_ne : md.y ≠ md.b := F.ne_of_adj md.hyb
      let S : Finset V := {md.x, r, md.y, md.a, md.b, U}
      have hsum_sl : ∑ v ∈ S, switchSlack H c v = 11 := by
        rw [Finset.sum_insert (by simp [hxr_ne, hxy_ne, hxa_ne, hxb_ne, hUx.symm]),
          Finset.sum_insert (by simp [hry_ne, md.har.symm, md.hbr.symm, hUr.symm]),
          Finset.sum_insert (by simp [hya_ne, hyb_ne, hUy.symm]),
          Finset.sum_insert (by simp [md.hab, hUa.symm]),
          Finset.sum_pair hUb.symm]
        have s1 := (low_cubic_Ndeg md.hmid.2.2.1 md.hmid.2.2.2.2.1).2
        have s2 := (port_Fdeg_Ndeg ctx hmax md.hmid.2.1).2.2
        have s3 := (low_cubic_Ndeg md.hmid.2.2.2.1 md.hmid.2.2.2.2.2.2.1).2
        have s4 := (high_is_cubic ctx md.ha_hi).2.2
        have s5 := (high_is_cubic ctx md.hb_hi).2.2
        have s6 := (low_cubic_Ndeg hU3 h2).2
        omega
      have hF_ge : 12 ≤ 2 * edgeCountIn (crossingGraph H c) S := by
        rw [two_mul_edgeCountIn (crossingGraph H c) S]
        rw [Finset.sum_insert (by simp [hxr_ne, hxy_ne, hxa_ne, hxb_ne, hUx.symm]),
          Finset.sum_insert (by simp [hry_ne, md.har.symm, md.hbr.symm, hUr.symm]),
          Finset.sum_insert (by simp [hya_ne, hyb_ne, hUy.symm]),
          Finset.sum_insert (by simp [md.hab, hUa.symm]),
          Finset.sum_pair hUb.symm]
        have hpair : ∀ (v w₁ w₂ : V), w₁ ≠ w₂ → F.Adj v w₁ → F.Adj v w₂ →
            w₁ ∈ S → w₂ ∈ S → 2 ≤ ((crossingGraph H c).neighborFinset v ∩ S).card := by
          intro v w₁ w₂ hne h1 h2 hm1 hm2
          calc 2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hne).symm
            _ ≤ ((crossingGraph H c).neighborFinset v ∩ S).card := card_inter_ge_of_subset
                (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption)
                (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;> assumption)
        have hxS : md.x ∈ S := by simp [S]
        have hrS : r ∈ S := by simp [S]
        have hyS : md.y ∈ S := by simp [S]
        have haS : md.a ∈ S := by simp [S]
        have hbS : md.b ∈ S := by simp [S]
        have hUS : U ∈ S := by simp [S]
        have cx := hpair md.x r md.a md.har.symm hxr md.hxa hrS haS
        have cr := hpair r md.x md.y hxy_ne hxr.symm hry hxS hyS
        have cy := hpair md.y r md.b md.hbr.symm hry.symm md.hyb hrS hbS
        have ca := hpair md.a md.x U hUx.symm md.hxa.symm haU hxS hUS
        have cb := hpair md.b md.y U hUy.symm md.hyb.symm hbU hyS hUS
        have cU := hpair U md.a md.b md.hab haU.symm hbU.symm haS hbS
        omega
      have hN0 : edgeCountIn (noncrossingGraph H c) S = 0 := by
        apply edgeCountIn_eq_zero_of_indep
        have hnotxy : ¬ H.Adj md.x md.y := not_adj_of_cliqueFree_three ctx.htf hxr.1 hry.1
        have hnotxU : ¬ H.Adj md.x U := not_adj_of_cliqueFree_three ctx.htf md.hxa.1 haU.1
        have hnotyU : ¬ H.Adj md.y U := not_adj_of_cliqueFree_three ctx.htf md.hyb.1 hbU.1
        have hred : ∀ {u v : V}, u ∈ S → (noncrossingGraph H c).Adj u v →
            u = md.x ∨ u = md.y ∨ u = U := by
          intro u v hu hadj
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (port_no_N_adj ctx hmax md.hmid.2.1 hadj).elim
          · exact Or.inr (Or.inl rfl)
          · exact (high_no_N_adj ctx md.ha_hi hadj).elim
          · exact (high_no_N_adj ctx md.hb_hi hadj).elim
          · exact Or.inr (Or.inr rfl)
        intro u hu v hv hadj
        rcases hred hu hadj with rfl | rfl | rfl <;> rcases hred hv hadj.symm with rfl | rfl | rfl
        · exact N.loopless.irrefl _ hadj
        · exact hnotxy hadj.1
        · exact hnotxU hadj.1
        · exact hnotxy hadj.1.symm
        · exact N.loopless.irrefl _ hadj
        · exact hnotyU hadj.1
        · exact hnotxU hadj.1.symm
        · exact hnotyU hadj.1.symm
        · exact N.loopless.irrefl _ hadj
      have hloss := isMaxCut_switchLoss_nonneg hmax S
      rw [hsum_sl, hN0] at hloss
      omega
    · exact h3
  exact ⟨hUF, hU3⟩

/-- Step 1A: For any singleton `(c, r)` with middle `x - r - y` and exterior high neighbors
`a, b`, either (Twin) `a, b` have two distinct common high `F`-neighbors `U, V`, or
(Tail) `a, b` have a unique common high `F`-neighbor `U` whose third `F`-neighbor `w` lies
in a 2-vertex low edge `w - j`. -/
private lemma singleton_ext_pair_structure {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} {r : V} (hsing : IsSingleton H c r) (md : MiddleData H c r) :
    let F := crossingGraph H c
    (∃ U V' : V, U ≠ V' ∧ F.degree U = 3 ∧ F.degree V' = 3 ∧
      F.Adj md.a U ∧ F.Adj md.b U ∧ F.Adj md.a V' ∧ F.Adj md.b V') ∨
    (∃ U w j : V, F.degree U = 3 ∧ F.Adj md.a U ∧ F.Adj md.b U ∧
      (∀ z : V, F.Adj md.a z → F.Adj md.b z → z = U) ∧
      F.Adj U w ∧ F.Adj w j ∧ U ≠ j ∧ F.degree w = 2 ∧ F.degree j = 2 ∧
      w ∉ ({md.x, r, md.y, md.a, md.b} : Finset V) ∧
      j ∉ ({md.x, r, md.y, md.a, md.b} : Finset V)) := by
  let F := crossingGraph H c
  have hmax := hsing.1
  have hnoend := hsing.2.1
  have huniq := hsing.2.2.2
  have hbip : ∀ u v, F.Adj u v → c u ≠ c v := fun _ _ h => h.2
  have hxr := md.hmid.2.2.2.2.2.2.2.1
  have hry := md.hmid.2.2.2.2.2.2.2.2
  have haMem := tripleQuotient_a_notMem hbip hxr hry md.hxa md.hyb md.har md.hab
  let V_J := {v : V // v ∉ ({md.x, r, md.y, md.b} : Finset V)}
  let J := tripleQuotientGraph F md.x r md.y md.a md.b
  let q : V_J := ⟨md.a, haMem⟩
  have hcard_J : Fintype.card V_J = 4 * ctx.k - 5 := by
    have h4 : Fintype.card V_J + 4 = Fintype.card V :=
      tripleQuotientGraph_card hbip hxr hry md.hmid.1 md.hxa md.hyb md.har md.hbr md.hab
    have hc := ctx.hcard; have hk := ctx.hk
    omega
  have hconn_J : J.Connected := tripleQuotientGraph_connected hbip
    ((maxCut_connected_iff hmax).mp ctx.hconn)
    hxr hry md.hmid.1 md.hmid.2.2.2.2.1 md.hmid.2.2.2.2.2.1 md.hmid.2.2.2.2.2.2.1
    md.hxa md.hyb md.har md.hbr md.hab
  have hcab : c md.a = c md.b := md.hcol_ar.trans md.hcol_br.symm
  have hbip_J : ∀ u v : V_J, J.Adj u v → c u.1 ≠ c v.1 := fun _ _ h =>
    tripleQuotientGraph_bipartite hbip hcab h
  have hdeg_q := tripleQuotient_degree_q hbip hxr hry md.hmid.1
    md.hmid.2.2.2.2.1 md.hmid.2.2.2.2.2.1 md.hmid.2.2.2.2.2.2.1 md.hxa md.hyb
    md.har md.hbr md.hab
  have hdeg_ne := tripleQuotient_degree_ne_q hbip hxr hry md.hmid.1
    md.hmid.2.2.2.2.1 md.hmid.2.2.2.2.2.1 md.hmid.2.2.2.2.2.2.1 md.hxa md.hyb
    md.har md.hbr md.hab
  have hcomm_le2 : (F.neighborFinset md.a ∩ F.neighborFinset md.b).card ≤ 2 := by
    have hsub : F.neighborFinset md.a ∩ F.neighborFinset md.b ⊆ F.neighborFinset md.a \ {md.x} := by
      intro w hw
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      refine ⟨hw.1, fun h => ?_⟩
      have hmem : md.b ∈ F.neighborFinset md.x :=
        (SimpleGraph.mem_neighborFinset F _ _).mpr (h ▸ hw.2.symm)
      rw [md.hnb_xF] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h1
      · exact md.hbr h1
      · exact md.hab h1.symm
    calc (F.neighborFinset md.a ∩ F.neighborFinset md.b).card
        ≤ (F.neighborFinset md.a \ {md.x}).card := Finset.card_le_card hsub
      _ = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
          ((SimpleGraph.mem_neighborFinset F _ _).mpr md.hxa.symm)),
          SimpleGraph.card_neighborFinset_eq_degree, md.ha_hi, Finset.card_singleton]
  have hdeg_q' : J.degree q + (F.neighborFinset md.a ∩ F.neighborFinset md.b).card = 4 := by
    have h1 : J.degree q + (F.neighborFinset md.a ∩ F.neighborFinset md.b).card =
        (F.degree md.a - 1) + (F.degree md.b - 1) := hdeg_q
    have ha3 : F.degree md.a = 3 := md.ha_hi
    have hb3 : F.degree md.b = 3 := md.hb_hi
    omega
  have hmin_J : ∀ u : V_J, 2 ≤ J.degree u := by
    intro u
    by_cases hua : u.1 = md.a
    · have huq : u = q := Subtype.ext hua
      rw [huq]
      omega
    · by_cases hboth : F.Adj u.1 md.a ∧ F.Adj u.1 md.b
      · have hd : J.degree u + 1 = F.degree u.1 := (hdeg_ne u hua).1 hboth
        have hhi : F.degree u.1 = 3 :=
          (common_ext_neighbor_is_high ctx hmax md hboth.1.symm hboth.2.symm).1
        omega
      · have hd : J.degree u = F.degree u.1 := (hdeg_ne u hua).2 hboth
        have hge : 2 ≤ F.degree u.1 := ctx.hnoleaf c hmax u.1
        omega
  have hhigh_J : ∃ u : V_J, 3 ≤ J.degree u :=
    bipartite_exists_high_of_odd hbip_J (by have hk := ctx.hk; omega) hmin_J
  -- Hence `J` has a low triple `u₁ - u₂ - u₃`
  have hex_triple : ∃ u₁ u₂ u₃ : V_J, u₁ ≠ u₃ ∧
      J.Adj u₁ u₂ ∧ J.Adj u₂ u₃ ∧
      J.degree u₁ = 2 ∧ J.degree u₂ = 2 ∧ J.degree u₃ = 2 := by
    by_contra hno
    have hno_triple : ∀ v : V_J, J.degree v = 2 →
        ∀ u w : V_J, J.Adj v u → J.Adj v w → J.degree u = 2 → J.degree w = 2 → u = w := by
      intro v hv u w hvu hvw hdu hdw
      by_contra hne
      exact hno ⟨u, v, w, hne, hvu.symm, hvw, hdu, hv, hdw⟩
    have hhy := ctx.apply_HY_no_low_triple J hconn_J hmin_J hhigh_J hno_triple
    rw [hcard_J] at hhy
    have hk := ctx.hk
    have htd_le : totalDominationNumber J ≤ 2 * ctx.k - 3 := by omega
    obtain ⟨D_J, hDJ_card, hDJ_tds⟩ :=
      exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hmin_J)
    obtain ⟨D_F, hDF_tds, hDF_card, _, _⟩ :=
      bipartite_triple_quotient_lift hbip hxr hry md.hxa md.hyb md.har md.hab hDJ_tds
    have hiso := two_mul_k12IsolationNumber_le_of_tds ctx.hsub hmax hDF_tds
    apply ctx.hgt
    omega
  -- Helper: no low triple in `F` outside `{x, r, y}`
  have hno_F_triple : ∀ u₁ u₂ u₃ : V, u₁ ≠ u₃ →
      u₂ ∉ ({md.x, r, md.y} : Finset V) →
      F.Adj u₁ u₂ → F.Adj u₂ u₃ →
      F.degree u₁ = 2 → F.degree u₂ = 2 → F.degree u₃ = 2 → False := by
    intro u₁ u₂ u₃ h13 hu2_not h12 h23 hd1 hd2 hd3
    have htp := maxCut_noleaf_triple_type ctx.htf ctx.hdeg ctx.hports_indep' ctx.hnoleaf hmax
      h13 h12 h23 hd1 hd2 hd3
    rcases htp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hu2r : u₂ ≠ r := fun h => hu2_not (by simp [h])
      exact huniq u₂ h2 hu2r ⟨h2, u₁, u₃, h13, h2, h1, h3, hd1, hd2, hd3, h12, h23⟩
    · exact hnoend ⟨u₁, u₂, u₃, h13, h1, h2, h3, hd1, hd2, hd3, h12, h23⟩
  -- Split on `|N_F(a) ∩ N_F(b)| ∈ {0, 1, 2}`
  have hcases : (F.neighborFinset md.a ∩ F.neighborFinset md.b).card = 0 ∨
      (F.neighborFinset md.a ∩ F.neighborFinset md.b).card = 1 ∨
      (F.neighborFinset md.a ∩ F.neighborFinset md.b).card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exfalso
    have hq_deg : J.degree q = 4 := by omega
    obtain ⟨u₁, u₂, u₃, h13, h12, h23, hd1, hd2, hd3⟩ := hex_triple
    have hneq : ∀ u : V_J, J.degree u = 2 → u.1 ≠ md.a := fun u hdu hua => by
      have : u = q := Subtype.ext hua
      rw [this] at hdu; omega
    have hne1 := hneq u₁ hd1
    have hne2 := hneq u₂ hd2
    have hne3 := hneq u₃ hd3
    have hno_comm : ∀ u : V_J, ¬ (F.Adj u.1 md.a ∧ F.Adj u.1 md.b) := by
      intro u ⟨ha, hb⟩
      have hpos : 0 < (F.neighborFinset md.a ∩ F.neighborFinset md.b).card :=
        Finset.card_pos.mpr ⟨u.1, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr ha.symm,
           (SimpleGraph.mem_neighborFinset F _ _).mpr hb.symm⟩⟩
      omega
    have hF1 : F.degree u₁.1 = 2 := ((hdeg_ne u₁ hne1).2 (hno_comm u₁)).symm.trans hd1
    have hF2 : F.degree u₂.1 = 2 := ((hdeg_ne u₂ hne2).2 (hno_comm u₂)).symm.trans hd2
    have hF3 : F.degree u₃.1 = 2 := ((hdeg_ne u₃ hne3).2 (hno_comm u₃)).symm.trans hd3
    have hF12 : F.Adj u₁.1 u₂.1 := by
      obtain ⟨_, hadj⟩ := h12; rw [if_neg hne1, if_neg hne2] at hadj; exact hadj
    have hF23 : F.Adj u₂.1 u₃.1 := by
      obtain ⟨_, hadj⟩ := h23; rw [if_neg hne2, if_neg hne3] at hadj; exact hadj
    have hu2_not : u₂.1 ∉ ({md.x, r, md.y} : Finset V) := by
      have h4 := u₂.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h4 ⊢
      exact ⟨h4.1, h4.2.1, h4.2.2.1⟩
    exact hno_F_triple u₁.1 u₂.1 u₃.1 (fun h => h13 (Subtype.ext h)) hu2_not hF12 hF23 hF1 hF2 hF3
  · right
    obtain ⟨U, hU_eq⟩ := Finset.card_eq_one.mp h1
    have hU_mem : U ∈ F.neighborFinset md.a ∩ F.neighborFinset md.b := by rw [hU_eq]; simp
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hU_mem
    obtain ⟨haU, hbU⟩ := hU_mem
    have hU_uniq : ∀ z : V, F.Adj md.a z → F.Adj md.b z → z = U := by
      intro z haz hbz
      have hz : z ∈ F.neighborFinset md.a ∩ F.neighborFinset md.b :=
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr haz,
          (SimpleGraph.mem_neighborFinset F _ _).mpr hbz⟩
      rw [hU_eq, Finset.mem_singleton] at hz
      exact hz
    obtain ⟨hUF, _⟩ := common_ext_neighbor_is_high ctx hmax md haU hbU
    have hq_deg : J.degree q = 3 := by omega
    obtain ⟨u₁, u₂, u₃, h13, h12, h23, hd1, hd2, hd3⟩ := hex_triple
    have hneq : ∀ u : V_J, J.degree u = 2 → u.1 ≠ md.a := fun u hdu hua => by
      have : u = q := Subtype.ext hua
      rw [this] at hdu; omega
    have hne1 := hneq u₁ hd1
    have hne2 := hneq u₂ hd2
    have hne3 := hneq u₃ hd3
    have hF12 : F.Adj u₁.1 u₂.1 := by
      obtain ⟨_, hadj⟩ := h12; rw [if_neg hne1, if_neg hne2] at hadj; exact hadj
    have hF23 : F.Adj u₂.1 u₃.1 := by
      obtain ⟨_, hadj⟩ := h23; rw [if_neg hne2, if_neg hne3] at hadj; exact hadj
    have hdeg_if : ∀ u : V_J, u.1 ≠ md.a → u.1 ≠ U → J.degree u = F.degree u.1 := by
      intro u hua huU
      apply (hdeg_ne u hua).2
      rintro ⟨ha, hb⟩
      exact huU (hU_uniq u.1 ha.symm hb.symm)
    -- `u₂.1` cannot be `U` because `U` is adjacent in `J` to `q` (which has degree 3)
    have hU_not_mem_set : U ∉ ({md.x, r, md.y, md.b} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => haU.2 (md.hcol_ar.trans (h ▸ rfl)), fun h => ?_,
        F.ne_of_adj hbU.symm⟩
      · have h1 := md.hmid.2.2.2.2.1; rw [h] at hUF; omega
      · have h1 := md.hmid.2.2.2.2.2.2.1; rw [h] at hUF; omega
    have hqU_adj : J.Adj q ⟨U, hU_not_mem_set⟩ := by
      refine ⟨fun h => F.ne_of_adj haU (congrArg Subtype.val h), ?_⟩
      simp only [q, ↓reduceIte]
      exact Or.inl haU
    have hu2_ne_U : u₂.1 ≠ U := by
      intro hu2U
      have hu2_eq : u₂ = ⟨U, hU_not_mem_set⟩ := Subtype.ext hu2U
      have hnb_u2 : J.neighborFinset u₂ = {u₁, u₃} :=
        neighborFinset_eq_pair hd2 h13 h12.symm h23
      have hq_mem : q ∈ J.neighborFinset u₂ := by
        rw [SimpleGraph.mem_neighborFinset, hu2_eq]; exact hqU_adj.symm
      rw [hnb_u2] at hq_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
      rcases hq_mem with rfl | rfl
      · exact hne1 rfl
      · exact hne3 rfl
    have hF2 : F.degree u₂.1 = 2 := (hdeg_if u₂ hne2 hu2_ne_U).symm.trans hd2
    -- At least one of `u₁, u₃` must be `U`, else `u₁ - u₂ - u₃` is a low triple in `F` outside `{x, r, y}`
    have hu1_or_u3 : u₁.1 = U ∨ u₃.1 = U := by
      by_contra hneither
      push Not at hneither
      have hF1 : F.degree u₁.1 = 2 := (hdeg_if u₁ hne1 hneither.1).symm.trans hd1
      have hF3 : F.degree u₃.1 = 2 := (hdeg_if u₃ hne3 hneither.2).symm.trans hd3
      have hu2_not : u₂.1 ∉ ({md.x, r, md.y} : Finset V) := by
        have h4 := u₂.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h4 ⊢
        exact ⟨h4.1, h4.2.1, h4.2.2.1⟩
      exact hno_F_triple u₁.1 u₂.1 u₃.1 (fun h => h13 (Subtype.ext h)) hu2_not hF12 hF23 hF1 hF2 hF3
    have hnot5 : ∀ u : V_J, u.1 ≠ md.a → u.1 ∉ ({md.x, r, md.y, md.a, md.b} : Finset V) := by
      intro u hua
      have h4 := u.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h4 ⊢
      exact ⟨h4.1, h4.2.1, h4.2.2.1, hua, h4.2.2.2⟩
    rcases hu1_or_u3 with hu1U | hu3U
    · have hu3_ne_U : u₃.1 ≠ U := fun h => h13 (Subtype.ext (hu1U.trans h.symm))
      have hF3 : F.degree u₃.1 = 2 := (hdeg_if u₃ hne3 hu3_ne_U).symm.trans hd3
      exact ⟨U, u₂.1, u₃.1, hUF, haU, hbU, hU_uniq, hu1U ▸ hF12, hF23, hu3_ne_U.symm,
        hF2, hF3, hnot5 u₂ hne2, hnot5 u₃ hne3⟩
    · have hu1_ne_U : u₁.1 ≠ U := fun h => h13 (Subtype.ext (h.trans hu3U.symm))
      have hF1 : F.degree u₁.1 = 2 := (hdeg_if u₁ hne1 hu1_ne_U).symm.trans hd1
      exact ⟨U, u₂.1, u₁.1, hUF, haU, hbU, hU_uniq, hu3U ▸ hF23.symm, hF12.symm, hu1_ne_U.symm,
        hF2, hF1, hnot5 u₂ hne2, hnot5 u₁ hne1⟩
  · left
    obtain ⟨U, V', hUV, hUV_eq⟩ := Finset.card_eq_two.mp h2
    have hU_mem : U ∈ F.neighborFinset md.a ∩ F.neighborFinset md.b := by rw [hUV_eq]; simp
    have hV_mem : V' ∈ F.neighborFinset md.a ∩ F.neighborFinset md.b := by rw [hUV_eq]; simp
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hU_mem hV_mem
    have hUF := (common_ext_neighbor_is_high ctx hmax md hU_mem.1 hU_mem.2).1
    have hVF := (common_ext_neighbor_is_high ctx hmax md hV_mem.1 hV_mem.2).1
    exact ⟨U, V', hUV, hUF, hVF, hU_mem.1, hU_mem.2, hV_mem.1, hV_mem.2⟩

/-- Step 1B: Orientation freedom — switching `{x, r, y}` in a singleton `(c, r)` always
yields another singleton `(switchCut c {x, r, y}, r)`. -/
private lemma singleton_flip_is_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} {r : V} (hsing : IsSingleton H c r) (md : MiddleData H c r) :
    IsSingleton H (switchCut c {md.x, r, md.y}) r := by
  let F := crossingGraph H c
  let W : Finset V := {md.x, r, md.y}
  let c' := switchCut c W
  let F' := crossingGraph H c'
  let N' := noncrossingGraph H c'
  have hmax := hsing.1
  have hnoend := hsing.2.1
  have huniq := hsing.2.2.2
  obtain ⟨hmax', hmid', _, _, hxaN', hybN', haF', hbF', hmxF', hmyF', hother⟩ :=
    switch_middle_basic ctx hmax md
  -- From Step 1A, `a` and `b` share a common high `F`-neighbor `U`
  have hex_U : ∃ U : V, F.degree U = 3 ∧ F.Adj md.a U ∧ F.Adj md.b U := by
    rcases singleton_ext_pair_structure ctx hsing md with
      ⟨U, _, _, hUF, _, haU, hbU, _, _⟩ | ⟨U, _, _, hUF, haU, hbU, _, _, _, _, _, _, _, _⟩
    · exact ⟨U, hUF, haU, hbU⟩
    · exact ⟨U, hUF, haU, hbU⟩
  obtain ⟨U, hUF, haU, hbU⟩ := hex_U
  -- Helper: any newly low vertex outside `W` is `a` or `b`
  have hnew_low : ∀ v : V, v ∉ W → F'.degree v = 2 → F.degree v ≠ 2 → v = md.a ∨ v = md.b := by
    intro v hvW hv2 hvF
    by_contra hab
    push Not at hab
    have hv_not : v ∉ ({md.x, r, md.y, md.a, md.b, md.mx, md.my} : Finset V) := by
      simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or] at hvW ⊢
      refine ⟨hvW.1, hvW.2.1, hvW.2.2, hab.1, hab.2, ?_, ?_⟩
      · intro h; rw [h] at hv2; have h3 : F'.degree md.mx = 3 := hmxF'; omega
      · intro h; rw [h] at hv2; have h3 : F'.degree md.my = 3 := hmyF'; omega
    have heq : F'.degree v = F.degree v := (hother v hv_not).2
    omega
  -- 1. No endport triple in `c'`
  have hnoend' : ¬ HasEndport H c' := by
    rintro ⟨p, u, q, hpq, hp2, hu3, hq2, hpF', huF', hqF', hpu', huq'⟩
    have hpr : p ≠ r := fun h => by
      subst h
      exact middle_port_no_shared_neighbor ctx hmax hsing.2.2.1 hq2 hpq.symm
        hpu'.1 huq'.1.symm
    have hqr : q ≠ r := fun h => by
      subst h
      exact middle_port_no_shared_neighbor ctx hmax hsing.2.2.1 hp2 hpq
        huq'.1.symm hpu'.1
    have hp_notW : p ∉ W := by
      simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by have h1 := md.hmid.2.2.1; rw [h] at hp2; omega, hpr,
        fun h => by have h1 := md.hmid.2.2.2.1; rw [h] at hp2; omega⟩
    have hq_notW : q ∉ W := by
      simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by have h1 := md.hmid.2.2.1; rw [h] at hq2; omega, hqr,
        fun h => by have h1 := md.hmid.2.2.2.1; rw [h] at hq2; omega⟩
    have hu_notW : u ∉ W := by
      simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => middle_port_no_shared_neighbor ctx hmax hsing.2.2.1 hp2 hpr
          md.hmid.2.2.2.2.2.2.2.1.1.symm (h ▸ hpu'.1),
        fun h => by have h1 := md.hmid.2.1; rw [h] at hu3; omega,
        fun h => middle_port_no_shared_neighbor ctx hmax hsing.2.2.1 hp2 hpr
          md.hmid.2.2.2.2.2.2.2.2.1 (h ▸ hpu'.1)⟩
    have hpu : F.Adj p u := (switchCut_F_adj_of_both_notMem hp_notW hu_notW).mp hpu'
    have huq : F.Adj u q := (switchCut_F_adj_of_both_notMem hu_notW hq_notW).mp huq'
    have huF_ne2 : F.degree u ≠ 2 := fun huF2 =>
      hnoend ⟨p, u, q, hpq, hp2, hu3, hq2,
        (port_Fdeg_Ndeg ctx hmax hp2).1, huF2, (port_Fdeg_Ndeg ctx hmax hq2).1, hpu, huq⟩
    have hu_ab := hnew_low u hu_notW huF' huF_ne2
    -- Neither `a` nor `b` can have 2 distinct port neighbors `p, q`, since `a` (resp. `b`)
    -- has F-degree 3 and already meets `x` (resp. `y`) and high `U`, leaving at most 1 slot!
    have hnot_two_ports : ∀ (v arm : V), F.degree v = 3 → F.Adj v arm → F.Adj v U →
        F.Adj v p → F.Adj v q → H.degree arm = 3 → F.degree arm = 2 → False := by
      intro v arm hv3 hva hvU hvp hvq harm3 harmF
      have hpU : p ≠ U := fun h => by have h1 := (high_is_cubic ctx hUF).1; rw [h] at hp2; omega
      have hqU : q ≠ U := fun h => by have h1 := (high_is_cubic ctx hUF).1; rw [h] at hq2; omega
      have hpa : p ≠ arm := fun h => by rw [h] at hp2; omega
      have hqa : q ≠ arm := fun h => by rw [h] at hq2; omega
      have haU_ne : arm ≠ U := fun h => by rw [h] at harmF; omega
      have hsub : ({p, q, arm, U} : Finset V) ⊆ F.neighborFinset v := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [SimpleGraph.mem_neighborFinset]
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      have h4 : ({p, q, arm, U} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hpq, hpa, hpU]),
          Finset.card_insert_of_notMem (by simp [hqa, hqU]),
          Finset.card_pair haU_ne]
      have hle := Finset.card_le_card hsub
      rw [h4, SimpleGraph.card_neighborFinset_eq_degree, hv3] at hle
      omega
    rcases hu_ab with rfl | rfl
    · exact hnot_two_ports md.a md.x md.ha_hi md.hxa.symm haU hpu.symm huq
        md.hmid.2.2.1 md.hmid.2.2.2.2.1
    · exact hnot_two_ports md.b md.y md.hb_hi md.hyb.symm hbU hpu.symm huq
        md.hmid.2.2.2.1 md.hmid.2.2.2.2.2.2.1
  -- 2. No spare port `s ≠ r` can be a middle center in `c'`
  have huniq' : ∀ s : V, H.degree s = 2 → s ≠ r → ¬ HasMiddleAt H c' s := by
    intro s hs2 hsr hms
    obtain ⟨t, ht2, hst, htr, hall_ports⟩ : ∃ t : V, H.degree t = 2 ∧ s ≠ t ∧ t ≠ r ∧
        ∀ p : V, H.degree p = 2 → p = r ∨ p = s ∨ p = t := by
      obtain ⟨p, q, hp2, hq2, hrp, hrq, hpq, hall⟩ := ctx.exists_other_ports md.hmid.2.1
      rcases hall s hs2 with rfl | rfl | rfl
      · exact (hsr rfl).elim
      · exact ⟨q, hq2, hpq, hrq.symm, hall⟩
      · exact ⟨p, hp2, hpq.symm, hrp.symm, fun x hx => by rcases hall x hx with h | h | h <;> tauto⟩
    -- Helper: any new middle at a spare port `p ≠ r` in `c'` must use `a` or `b` as an arm
    have hspare_uses_ab : ∀ (p : V), H.degree p = 2 → p ≠ r →
        ∀ (mp : MiddleData H c' p), mp.x = md.a ∨ mp.x = md.b ∨ mp.y = md.a ∨ mp.y = md.b := by
      intro p hp2 hpr mp
      have hp_notW : p ∉ W := by
        simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by have h1 := md.hmid.2.2.1; rw [h] at hp2; omega, hpr,
          fun h => by have h1 := md.hmid.2.2.2.1; rw [h] at hp2; omega⟩
      have hmx_notW : mp.x ∉ W := by
        simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => middle_port_no_shared_neighbor ctx hmax hsing.2.2.1 hp2 hpr
            md.hmid.2.2.2.2.2.2.2.1.1.symm (h ▸ mp.hmid.2.2.2.2.2.2.2.1.1.symm),
          fun h => by have h1 := md.hmid.2.1; have h2 := mp.hmid.2.2.1; rw [h] at h2; omega,
          fun h => middle_port_no_shared_neighbor ctx hmax hsing.2.2.1 hp2 hpr
            md.hmid.2.2.2.2.2.2.2.2.1 (h ▸ mp.hmid.2.2.2.2.2.2.2.1.1.symm)⟩
      have hmy_notW : mp.y ∉ W := by
        simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => middle_port_no_shared_neighbor ctx hmax hsing.2.2.1 hp2 hpr
            md.hmid.2.2.2.2.2.2.2.1.1.symm (h ▸ mp.hmid.2.2.2.2.2.2.2.2.1),
          fun h => by have h1 := md.hmid.2.1; have h2 := mp.hmid.2.2.2.1; rw [h] at h2; omega,
          fun h => middle_port_no_shared_neighbor ctx hmax hsing.2.2.1 hp2 hpr
            md.hmid.2.2.2.2.2.2.2.2.1 (h ▸ mp.hmid.2.2.2.2.2.2.2.2.1)⟩
      by_cases hxF2 : F.degree mp.x = 2
      · by_cases hyF2 : F.degree mp.y = 2
        · exfalso
          exact huniq p hp2 hpr ⟨hp2, mp.x, mp.y, mp.hmid.1, hp2, mp.hmid.2.2.1, mp.hmid.2.2.2.1,
            hxF2, (port_Fdeg_Ndeg ctx hmax hp2).1, hyF2,
            (switchCut_F_adj_of_both_notMem hmx_notW hp_notW).mp mp.hmid.2.2.2.2.2.2.2.1,
            (switchCut_F_adj_of_both_notMem hp_notW hmy_notW).mp mp.hmid.2.2.2.2.2.2.2.2⟩
        · rcases hnew_low mp.y hmy_notW mp.hmid.2.2.2.2.2.2.1 hyF2 with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      · rcases hnew_low mp.x hmx_notW mp.hmid.2.2.2.2.1 hxF2 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    obtain ⟨ms⟩ := exists_middleData_of_hasMiddleAt ctx hmax' hms
    by_cases hmt : HasMiddleAt H c' t
    · -- Both spare ports `s` and `t` became middles in `c'`: use `lem:disjoint-ext(a)` on `U`!
      obtain ⟨mt⟩ := exists_middleData_of_hasMiddleAt ctx hmax' hmt
      -- Normalize `ms` and `mt` so `ms.x ∈ {a, b}` and `mt.x ∈ {a, b}`
      have hnorm : ∀ (p : V) (hp2 : H.degree p = 2) (hpr : p ≠ r) (mp : MiddleData H c' p),
          ∃ mp' : MiddleData H c' p, mp'.x = md.a ∨ mp'.x = md.b := fun p hp2 hpr mp => by
        rcases hspare_uses_ab p hp2 hpr mp with h | h | h | h
        · exact ⟨mp, Or.inl h⟩
        · exact ⟨mp, Or.inr h⟩
        · exact ⟨mp.swap, Or.inl h⟩
        · exact ⟨mp.swap, Or.inr h⟩
      obtain ⟨ms', hms'⟩ := hnorm s hs2 hsr ms
      obtain ⟨mt', hmt'⟩ := hnorm t ht2 htr mt
      have hne_arms : ms'.x ≠ mt'.x := fun h =>
        middle_port_no_shared_neighbor ctx hmax' hms ht2 hst.symm
          ms'.hmid.2.2.2.2.2.2.2.1.1.symm (h ▸ mt'.hmid.2.2.2.2.2.2.2.1.1.symm)
      -- Both `a` and `b` are adjacent in `F'` to `U`, and `U ≠ s, t` (cubic), so `ms'.a = U = mt'.a`
      have hU_notW : U ∉ W := by
        simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => by have h1 : F.degree md.x = 2 := md.hmid.2.2.2.2.1; rw [h] at hUF; omega,
          fun h => haU.2 (md.hcol_ar.trans (h ▸ rfl)),
          fun h => by have h1 : F.degree md.y = 2 := md.hmid.2.2.2.2.2.2.1; rw [h] at hUF; omega⟩
      have ha_notW : md.a ∉ W := by
        simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨F.ne_of_adj md.hxa.symm, md.har,
          fun h => md.hcol_xr (md.hcol_xy.trans (h ▸ md.hcol_ar))⟩
      have hb_notW : md.b ∉ W := by
        simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => md.hcol_xr (h ▸ md.hcol_br), md.hbr, F.ne_of_adj md.hyb.symm⟩
      have haU' : F'.Adj md.a U := (switchCut_F_adj_of_both_notMem ha_notW hU_notW).mpr haU
      have hbU' : F'.Adj md.b U := (switchCut_F_adj_of_both_notMem hb_notW hU_notW).mpr hbU
      have hU_is_ext : ∀ (p : V) (mp' : MiddleData H c' p),
          (mp'.x = md.a ∨ mp'.x = md.b) → mp'.a = U := by
        intro p mp' hmem
        have hU_adj : F'.Adj mp'.x U := by rcases hmem with h | h <;> rw [h] <;> assumption
        have hU_in : U ∈ F'.neighborFinset mp'.x := (SimpleGraph.mem_neighborFinset F' _ _).mpr hU_adj
        rw [mp'.hnb_xF] at hU_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hU_in
        rcases hU_in with hUp | hUa
        · exfalso; have h1 := mp'.hmid.2.1; have h2 := (high_is_cubic ctx hUF).1; rw [hUp] at h2; omega
        · exact hUa.symm
      have hshared : ms'.a = mt'.a := (hU_is_ext s ms' hms').trans (hU_is_ext t mt' hmt').symm
      exact disjoint_ext_pairs ctx hmax' hst ms' mt' hshared
    · -- Exactly two middles (`r` and `s`) with an inter-arm mate -> triggers `hMated`!
      have hno3 : ∀ p : V, H.degree p = 2 → p ≠ r → p ≠ s → ¬ HasMiddleAt H c' p := by
        intro p hp2 hpr hps
        rcases hall_ports p hp2 with rfl | rfl | rfl
        · exact (hpr rfl).elim
        · exact (hps rfl).elim
        · exact hmt
      rcases hspare_uses_ab s hs2 hsr ms with h | h | h | h
      · exact ctx.mated_absurd hmax' hsr.symm hmid' ms.hmid hno3 (h ▸ hxaN')
      · exact ctx.mated_absurd hmax' hsr.symm
          ⟨md.hmid.1.symm, hmid'.2.1, hmid'.2.2.2.1, hmid'.2.2.1,
           hmid'.2.2.2.2.2.2.1, hmid'.2.2.2.2.2.1, hmid'.2.2.2.2.1,
           hmid'.2.2.2.2.2.2.2.2.symm, hmid'.2.2.2.2.2.2.2.1.symm⟩
          ms.hmid hno3 (h ▸ hybN')
      · exact ctx.mated_absurd hmax' hsr.symm hmid' ms.swap.hmid hno3
          (by change N'.Adj md.x ms.y; rw [h]; exact hxaN')
      · exact ctx.mated_absurd hmax' hsr.symm
          ⟨md.hmid.1.symm, hmid'.2.1, hmid'.2.2.2.1, hmid'.2.2.1,
           hmid'.2.2.2.2.2.2.1, hmid'.2.2.2.2.2.1, hmid'.2.2.2.2.1,
           hmid'.2.2.2.2.2.2.2.2.symm, hmid'.2.2.2.2.2.2.2.1.symm⟩
          ms.swap.hmid hno3 (by change N'.Adj md.y ms.y; rw [h]; exact hybN')
  exact ⟨hmax', hnoend', ⟨md.hmid.2.1, md.x, md.y, hmid'⟩, huniq'⟩

/-! ## 3. Step 2: Twin Transfer and Ordinary-Tail Exclusion -/

private lemma high_neighborFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} {u : V} (hu : (crossingGraph H c).degree u = 3) :
    H.neighborFinset u = (crossingGraph H c).neighborFinset u := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw.1
  · rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      hu, (high_is_cubic ctx hu).1]

private lemma port_neighborFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} (hmax : IsMaxCut H c) {p : V} (hp : H.degree p = 2) :
    H.neighborFinset p = (crossingGraph H c).neighborFinset p := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw.1
  · rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      (port_Fdeg_Ndeg ctx hmax hp).1, hp]

/-- Flipping `{md.x, r, md.y}` in a singleton `(c, r)` yields a common high neighbor `Z` of the
old mates `md.mx, md.my` in the flipped crossing graph. -/
private lemma singleton_flip_common_high {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} {r : V} (hsing : IsSingleton H c r) (md : MiddleData H c r) :
    let F' := crossingGraph H (switchCut c {md.x, r, md.y})
    ∃ Z : V, F'.degree Z = 3 ∧ F'.Adj md.mx Z ∧ F'.Adj md.my Z := by
  let c' := switchCut c {md.x, r, md.y}
  let F' := crossingGraph H c'
  have hsing' := singleton_flip_is_singleton ctx hsing md
  obtain ⟨hmax', hmid', hxmx', hymy', _, _, _, _, _, _, _⟩ := switch_middle_basic ctx hsing.1 md
  obtain ⟨md'⟩ := exists_middleData_of_isMiddle ctx hmax' hmid'
  have hnb_r' : F'.neighborFinset r = {md.x, md.y} :=
    neighborFinset_eq_pair hmid'.2.2.2.2.2.1 md.hmid.1 hmid'.2.2.2.2.2.2.2.1.symm
      hmid'.2.2.2.2.2.2.2.2
  have hmx_ne_r : md.mx ≠ r := fun heq => by
    have h1 := (N_adj_props ctx hsing.1 md.hmx).2.1
    have h2 := md.hmid.2.1
    rw [heq] at h1; omega
  have hmy_ne_r : md.my ≠ r := fun heq => by
    have h1 := (N_adj_props ctx hsing.1 md.hmy).2.1
    have h2 := md.hmid.2.1
    rw [heq] at h1; omega
  have hnb_x' : F'.neighborFinset md.x = {r, md.mx} :=
    neighborFinset_eq_pair hmid'.2.2.2.2.1 hmx_ne_r.symm hmid'.2.2.2.2.2.2.2.1 hxmx'
  have hnb_y' : F'.neighborFinset md.y = {r, md.my} :=
    neighborFinset_eq_pair hmid'.2.2.2.2.2.2.1 hmy_ne_r.symm hmid'.2.2.2.2.2.2.2.2.symm hymy'
  have hsame : (md'.a = md.mx ∧ md'.b = md.my) ∨ (md'.a = md.my ∧ md'.b = md.mx) := by
    have h1 : md'.x ∈ ({md.x, md.y} : Finset V) := by
      rw [← hnb_r', SimpleGraph.mem_neighborFinset]; exact md'.hmid.2.2.2.2.2.2.2.1.symm
    have h2 : md'.y ∈ ({md.x, md.y} : Finset V) := by
      rw [← hnb_r', SimpleGraph.mem_neighborFinset]; exact md'.hmid.2.2.2.2.2.2.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hget : ∀ (arm ext_v : V), F'.neighborFinset arm = {r, ext_v} →
        ∀ v : V, v ≠ r → F'.Adj arm v → v = ext_v := by
      intro arm ext_v hnb v hvr hadj
      have hv : v ∈ ({r, ext_v} : Finset V) := by
        rw [← hnb, SimpleGraph.mem_neighborFinset]; exact hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (hvr rfl).elim
      · rfl
    rcases h1 with hx1 | hx1 <;> rcases h2 with hy1 | hy1
    · exact (md'.hmid.1 (hx1.trans hy1.symm)).elim
    · exact Or.inl ⟨hget md.x md.mx hnb_x' md'.a md'.har (by have h := md'.hxa; rw [hx1] at h; exact h),
        hget md.y md.my hnb_y' md'.b md'.hbr (by have h := md'.hyb; rw [hy1] at h; exact h)⟩
    · exact Or.inr ⟨hget md.y md.my hnb_y' md'.a md'.har (by have h := md'.hxa; rw [hx1] at h; exact h),
        hget md.x md.mx hnb_x' md'.b md'.hbr (by have h := md'.hyb; rw [hy1] at h; exact h)⟩
    · exact (md'.hmid.1 (hx1.trans hy1.symm)).elim
  have hex : ∃ Z : V, F'.degree Z = 3 ∧ F'.Adj md'.a Z ∧ F'.Adj md'.b Z := by
    rcases singleton_ext_pair_structure ctx hsing' md' with
      ⟨Z, _, _, hZ3, _, haZ, hbZ, _, _⟩ | ⟨Z, _, _, hZ3, haZ, hbZ, _, _, _, _, _, _, _, _⟩
    · exact ⟨Z, hZ3, haZ, hbZ⟩
    · exact ⟨Z, hZ3, haZ, hbZ⟩
  obtain ⟨Z, hZ3, haZ, hbZ⟩ := hex
  rcases hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨Z, hZ3, ha ▸ haZ, hb ▸ hbZ⟩
  · exact ⟨Z, hZ3, hb ▸ hbZ, ha ▸ haZ⟩

private structure TwinConnector {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (r₁ x₁ y₁ r₂ x₂ y₂ : V) where
  a : V
  b : V
  U : V
  V' : V
  hab : a ≠ b
  hUV : U ≠ V'
  haU : H.Adj a U
  hbU : H.Adj b U
  haV : H.Adj a V'
  hbV : H.Adj b V'
  hxa : H.Adj x₁ a
  hyb : H.Adj y₁ b
  hUh : H.Adj U x₂
  hVl : H.Adj V' y₂
  hr₁x : H.Adj r₁ x₁
  hr₁y : H.Adj r₁ y₁
  hr₂x : H.Adj r₂ x₂
  hr₂y : H.Adj r₂ y₂
  ha3 : H.degree a = 3
  hb3 : H.degree b = 3
  hU3 : H.degree U = 3
  hV3 : H.degree V' = 3
  hx₁3 : H.degree x₁ = 3
  hy₁3 : H.degree y₁ = 3
  hx₂3 : H.degree x₂ = 3
  hy₂3 : H.degree y₂ = 3
  hr₁2 : H.degree r₁ = 2
  hr₂2 : H.degree r₂ = 2
  hnb_a : H.neighborFinset a = {x₁, U, V'}
  hnb_b : H.neighborFinset b = {y₁, U, V'}
  hnb_U : H.neighborFinset U = {a, b, x₂}
  hnb_V : H.neighborFinset V' = {a, b, y₂}

private def TwinConnector.swapRight {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {r₁ x₁ y₁ r₂ x₂ y₂ : V}
    (tc : TwinConnector H r₁ x₁ y₁ r₂ x₂ y₂) : TwinConnector H r₁ x₁ y₁ r₂ y₂ x₂ :=
  { a := tc.a
    b := tc.b
    U := tc.V'
    V' := tc.U
    hab := tc.hab
    hUV := tc.hUV.symm
    haU := tc.haV
    hbU := tc.hbV
    haV := tc.haU
    hbV := tc.hbU
    hxa := tc.hxa
    hyb := tc.hyb
    hUh := tc.hVl
    hVl := tc.hUh
    hr₁x := tc.hr₁x
    hr₁y := tc.hr₁y
    hr₂x := tc.hr₂y
    hr₂y := tc.hr₂x
    ha3 := tc.ha3
    hb3 := tc.hb3
    hU3 := tc.hV3
    hV3 := tc.hU3
    hx₁3 := tc.hx₁3
    hy₁3 := tc.hy₁3
    hx₂3 := tc.hy₂3
    hy₂3 := tc.hx₂3
    hr₁2 := tc.hr₁2
    hr₂2 := tc.hr₂2
    hnb_a := by rw [tc.hnb_a]; ext z; simp [or_comm]
    hnb_b := by rw [tc.hnb_b]; ext z; simp [or_comm]
    hnb_U := tc.hnb_V
    hnb_V := tc.hnb_U }

private lemma switch_twin_basic {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} (hmax : IsMaxCut H c) {r : V} (md : MiddleData H c r)
    {U V' : V} (hUV : U ≠ V')
    (hUF : (crossingGraph H c).degree U = 3) (hVF : (crossingGraph H c).degree V' = 3)
    (haU : (crossingGraph H c).Adj md.a U) (hbU : (crossingGraph H c).Adj md.b U)
    (haV : (crossingGraph H c).Adj md.a V') (hbV : (crossingGraph H c).Adj md.b V') :
    let S : Finset V := {md.x, r, md.y, md.a, md.b, U, V'}
    let c' := switchCut c S
    let F' := crossingGraph H c'
    let N' := noncrossingGraph H c'
    ∃ h l : V, h ≠ l ∧ h ∉ S ∧ l ∉ S ∧
      (crossingGraph H c).Adj U h ∧ (crossingGraph H c).Adj V' l ∧
      (crossingGraph H c).degree h = 3 ∧ (crossingGraph H c).degree l = 3 ∧
      c h = c r ∧ c l = c r ∧
      H.neighborFinset md.a = {md.x, U, V'} ∧
      H.neighborFinset md.b = {md.y, U, V'} ∧
      H.neighborFinset U = {md.a, md.b, h} ∧
      H.neighborFinset V' = {md.a, md.b, l} ∧
      IsMaxCut H c' ∧
      F'.degree md.x = 3 ∧ F'.degree md.y = 3 ∧
      F'.degree md.a = 3 ∧ F'.degree md.b = 3 ∧
      F'.degree r = 2 ∧ F'.degree U = 2 ∧ F'.degree V' = 2 ∧
      F'.neighborFinset r = {md.x, md.y} ∧
      F'.neighborFinset U = {md.a, md.b} ∧
      F'.neighborFinset V' = {md.a, md.b} ∧
      F'.degree h = 2 ∧ F'.degree l = 2 ∧
      N'.Adj U h ∧ N'.Adj V' l ∧
      F'.degree md.mx = 3 ∧ F'.degree md.my = 3 ∧
      (∀ v : V, v ∉ S → F'.degree v = 2 → (crossingGraph H c).degree v ≠ 2 → v = h ∨ v = l) := by
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  let S : Finset V := {md.x, r, md.y, md.a, md.b, U, V'}
  let c' := switchCut c S
  let F' := crossingGraph H c'
  let N' := noncrossingGraph H c'
  have hxr := md.hmid.2.2.2.2.2.2.2.1
  have hry := md.hmid.2.2.2.2.2.2.2.2
  have hxy : md.x ≠ md.y := md.hmid.1
  have hxr_ne : md.x ≠ r := F.ne_of_adj hxr
  have hry_ne : r ≠ md.y := F.ne_of_adj hry
  have hxa_ne : md.x ≠ md.a := F.ne_of_adj md.hxa
  have hxb_ne : md.x ≠ md.b := fun h => md.hcol_xr (h ▸ md.hcol_br)
  have hya_ne : md.y ≠ md.a := fun h => md.hcol_xr (md.hcol_xy.trans (h ▸ md.hcol_ar))
  have hyb_ne : md.y ≠ md.b := F.ne_of_adj md.hyb
  have hcol_U : c U = c md.x := bool_eq_of_ne_ne haU.2.symm (md.hcol_ar ▸ md.hcol_xr.symm)
  have hcol_V : c V' = c md.x := bool_eq_of_ne_ne haV.2.symm (md.hcol_ar ▸ md.hcol_xr.symm)
  have hUx : U ≠ md.x := fun h => by have h1 : (crossingGraph H c).degree md.x = 2 := md.hmid.2.2.2.2.1; rw [h] at hUF; omega
  have hUy : U ≠ md.y := fun h => by have h1 : (crossingGraph H c).degree md.y = 2 := md.hmid.2.2.2.2.2.2.1; rw [h] at hUF; omega
  have hUr : U ≠ r := fun h => md.hcol_xr (hcol_U.symm.trans (h ▸ rfl))
  have hUa : U ≠ md.a := F.ne_of_adj haU.symm
  have hUb : U ≠ md.b := F.ne_of_adj hbU.symm
  have hVx : V' ≠ md.x := fun h => by have h1 : (crossingGraph H c).degree md.x = 2 := md.hmid.2.2.2.2.1; rw [h] at hVF; omega
  have hVy : V' ≠ md.y := fun h => by have h1 : (crossingGraph H c).degree md.y = 2 := md.hmid.2.2.2.2.2.2.1; rw [h] at hVF; omega
  have hVr : V' ≠ r := fun h => md.hcol_xr (hcol_V.symm.trans (h ▸ rfl))
  have hVa : V' ≠ md.a := F.ne_of_adj haV.symm
  have hVb : V' ≠ md.b := F.ne_of_adj hbV.symm
  have hnb_aF : F.neighborFinset md.a = {md.x, U, V'} :=
    neighborFinset_eq_triple md.ha_hi hUx.symm hVx.symm hUV md.hxa.symm haU haV
  have hnb_bF : F.neighborFinset md.b = {md.y, U, V'} :=
    neighborFinset_eq_triple md.hb_hi hUy.symm hVy.symm hUV md.hyb.symm hbU hbV
  have hnb_aH : H.neighborFinset md.a = {md.x, U, V'} :=
    (high_neighborFinset_eq ctx md.ha_hi).trans hnb_aF
  have hnb_bH : H.neighborFinset md.b = {md.y, U, V'} :=
    (high_neighborFinset_eq ctx md.hb_hi).trans hnb_bF
  obtain ⟨h, hha, hhb, hUh, hnb_UF⟩ :=
    exists_third_neighbor_of_deg_three hUF md.hab haU.symm hbU.symm
  obtain ⟨l, hla, hlb, hVl, hnb_VF⟩ :=
    exists_third_neighbor_of_deg_three hVF md.hab haV.symm hbV.symm
  have hnb_UH : H.neighborFinset U = {md.a, md.b, h} :=
    (high_neighborFinset_eq ctx hUF).trans hnb_UF
  have hnb_VH : H.neighborFinset V' = {md.a, md.b, l} :=
    (high_neighborFinset_eq ctx hVF).trans hnb_VF
  have hcol_h : c h = c r := bool_eq_of_ne_ne hUh.2.symm (hcol_U ▸ md.hcol_xr)
  have hcol_l : c l = c r := bool_eq_of_ne_ne hVl.2.symm (hcol_V ▸ md.hcol_xr)
  have hsum_sl : ∑ v ∈ S, switchSlack H c v = 16 := by
    rw [Finset.sum_insert (by simp [hxr_ne, hxy, hxa_ne, hxb_ne, hUx.symm, hVx.symm]),
      Finset.sum_insert (by simp [hry_ne, md.har.symm, md.hbr.symm, hUr.symm, hVr.symm]),
      Finset.sum_insert (by simp [hya_ne, hyb_ne, hUy.symm, hVy.symm]),
      Finset.sum_insert (by simp [md.hab, hUa.symm, hVa.symm]),
      Finset.sum_insert (by simp [hUb.symm, hVb.symm]),
      Finset.sum_pair hUV]
    have s1 := (low_cubic_Ndeg md.hmid.2.2.1 md.hmid.2.2.2.2.1).2
    have s2 := (port_Fdeg_Ndeg ctx hmax md.hmid.2.1).2.2
    have s3 := (low_cubic_Ndeg md.hmid.2.2.2.1 md.hmid.2.2.2.2.2.2.1).2
    have s4 := (high_is_cubic ctx md.ha_hi).2.2
    have s5 := (high_is_cubic ctx md.hb_hi).2.2
    have s6 := (high_is_cubic ctx hUF).2.2
    have s7 := (high_is_cubic ctx hVF).2.2
    omega
  have hF_ge : 16 ≤ 2 * edgeCountIn (crossingGraph H c) S := by
    rw [two_mul_edgeCountIn (crossingGraph H c) S]
    rw [Finset.sum_insert (by simp [hxr_ne, hxy, hxa_ne, hxb_ne, hUx.symm, hVx.symm]),
      Finset.sum_insert (by simp [hry_ne, md.har.symm, md.hbr.symm, hUr.symm, hVr.symm]),
      Finset.sum_insert (by simp [hya_ne, hyb_ne, hUy.symm, hVy.symm]),
      Finset.sum_insert (by simp [md.hab, hUa.symm, hVa.symm]),
      Finset.sum_insert (by simp [hUb.symm, hVb.symm]),
      Finset.sum_pair hUV]
    have hpair : ∀ (v w₁ w₂ : V), w₁ ≠ w₂ → F.Adj v w₁ → F.Adj v w₂ →
        w₁ ∈ S → w₂ ∈ S → 2 ≤ ((crossingGraph H c).neighborFinset v ∩ S).card := by
      intro v w₁ w₂ hne h1 h2 hm1 hm2
      calc 2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ ((crossingGraph H c).neighborFinset v ∩ S).card := card_inter_ge_of_subset
            (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption)
            (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption)
    have htri : ∀ (v w₁ w₂ w₃ : V), w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
        F.Adj v w₁ → F.Adj v w₂ → F.Adj v w₃ →
        w₁ ∈ S → w₂ ∈ S → w₃ ∈ S → 3 ≤ ((crossingGraph H c).neighborFinset v ∩ S).card := by
      intro v w₁ w₂ w₃ h12 h13 h23 h1 h2 h3 hm1 hm2 hm3
      have h3c : ({w₁, w₂, w₃} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      calc 3 = ({w₁, w₂, w₃} : Finset V).card := h3c.symm
        _ ≤ ((crossingGraph H c).neighborFinset v ∩ S).card := card_inter_ge_of_subset
            (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl | rfl <;> assumption)
            (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;> assumption)
    have hxS : md.x ∈ S := by simp [S]
    have hrS : r ∈ S := by simp [S]
    have hyS : md.y ∈ S := by simp [S]
    have haS : md.a ∈ S := by simp [S]
    have hbS : md.b ∈ S := by simp [S]
    have hUS : U ∈ S := by simp [S]
    have hVS : V' ∈ S := by simp [S]
    have cx := hpair md.x r md.a md.har.symm hxr md.hxa hrS haS
    have cr := hpair r md.x md.y hxy hxr.symm hry hxS hyS
    have cy := hpair md.y r md.b md.hbr.symm hry.symm md.hyb hrS hbS
    have ca := htri md.a md.x U V' hUx.symm hVx.symm hUV md.hxa.symm haU haV hxS hUS hVS
    have cb := htri md.b md.y U V' hUy.symm hVy.symm hUV md.hyb.symm hbU hbV hyS hUS hVS
    have cU := hpair U md.a md.b md.hab haU.symm hbU.symm haS hbS
    have cV := hpair V' md.a md.b md.hab haV.symm hbV.symm haS hbS
    omega
  have hN0 : edgeCountIn (noncrossingGraph H c) S = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    have hnotxy : ¬ H.Adj md.x md.y := not_adj_of_cliqueFree_three ctx.htf hxr.1 hry.1
    have hred : ∀ {u v : V}, u ∈ S → (noncrossingGraph H c).Adj u v → u = md.x ∨ u = md.y := by
      intro u v hu hadj
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (port_no_N_adj ctx hmax md.hmid.2.1 hadj).elim
      · exact Or.inr rfl
      · exact (high_no_N_adj ctx md.ha_hi hadj).elim
      · exact (high_no_N_adj ctx md.hb_hi hadj).elim
      · exact (high_no_N_adj ctx hUF hadj).elim
      · exact (high_no_N_adj ctx hVF hadj).elim
    intro u hu v hv hadj
    rcases hred hu hadj with rfl | rfl <;> rcases hred hv hadj.symm with rfl | rfl
    · exact N.loopless.irrefl _ hadj
    · exact hnotxy hadj.1
    · exact hnotxy hadj.1.symm
    · exact N.loopless.irrefl _ hadj
  have hmax' : IsMaxCut H c' := isMaxCut_switchCut_of_loss_le_zero hmax (by omega)
  have hh_notS : h ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun heq => md.hcol_xr (heq ▸ hcol_h), fun heq => ?_,
      fun heq => md.hcol_xr (md.hcol_xy.trans (heq ▸ hcol_h)), hha, hhb,
      fun heq => md.hcol_xr (hcol_U.symm.trans (heq ▸ hcol_h)),
      fun heq => md.hcol_xr (hcol_V.symm.trans (heq ▸ hcol_h))⟩
    have hU_mem : U ∈ H.neighborFinset r := (SimpleGraph.mem_neighborFinset H r U).mpr (heq ▸ hUh.1.symm)
    rw [md.hnb_rH] at hU_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hU_mem
    rcases hU_mem with h1 | h1
    · exact hUx h1
    · exact hUy h1
  have hl_notS : l ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun heq => md.hcol_xr (heq ▸ hcol_l), fun heq => ?_,
      fun heq => md.hcol_xr (md.hcol_xy.trans (heq ▸ hcol_l)), hla, hlb,
      fun heq => md.hcol_xr (hcol_U.symm.trans (heq ▸ hcol_l)),
      fun heq => md.hcol_xr (hcol_V.symm.trans (heq ▸ hcol_l))⟩
    have hV_mem : V' ∈ H.neighborFinset r := (SimpleGraph.mem_neighborFinset H r V').mpr (heq ▸ hVl.1.symm)
    rw [md.hnb_rH] at hV_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hV_mem
    rcases hV_mem with h1 | h1
    · exact hVx h1
    · exact hVy h1
  have hnoN_to_S : ∀ v : V, c v = c r → N.neighborFinset v ∩ S = ∅ := by
    intro v hcv
    ext z
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
    intro hadj hzS
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact md.hcol_xr (hadj.2.symm.trans hcv)
    · exact port_no_N_adj ctx hmax md.hmid.2.1 hadj.symm
    · exact md.hcol_xr (md.hcol_xy.trans (hadj.2.symm.trans hcv))
    · exact high_no_N_adj ctx md.ha_hi hadj.symm
    · exact high_no_N_adj ctx md.hb_hi hadj.symm
    · exact high_no_N_adj ctx hUF hadj.symm
    · exact high_no_N_adj ctx hVF hadj.symm
  have hhl : h ≠ l := by
    intro heq
    have hdeg := switchCut_F_degree_notMem H c S hh_notS
    have hNempty : (noncrossingGraph H c).neighborFinset h ∩ S = ∅ := hnoN_to_S h hcol_h
    rw [hNempty, Finset.card_empty, add_zero] at hdeg
    have hsub : ({U, V'} : Finset V) ⊆ F.neighborFinset h ∩ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ⟨hUh.symm, by simp [S]⟩
      · exact ⟨heq ▸ hVl.symm, by simp [S]⟩
    have h2le : 2 ≤ (F.neighborFinset h ∩ S).card := by
      calc 2 = ({U, V'} : Finset V).card := (Finset.card_pair hUV).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hsum : (F.neighborFinset h \ S).card + (F.neighborFinset h ∩ S).card = F.degree h := by
      rw [Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree]
    have hle3 : F.degree h ≤ 3 := by
      have h1 : F.degree h + N.degree h = H.degree h := degree_crossing_add_noncrossing H c h
      have := ctx.hsub h; omega
    have hge2 : 2 ≤ F'.degree h := ctx.hnoleaf c' hmax' h
    change F'.degree h = (F.neighborFinset h \ S).card at hdeg
    omega
  have hdrop : ∀ (z W : V), z ∉ S → W ∈ S → c z = c r → F.Adj W z →
      F.degree z = 3 ∧ F'.degree z = 2 ∧ N'.Adj W z := by
    intro z W hzS hWS hcz hWz
    have hdeg := switchCut_F_degree_notMem H c S hzS
    have hNempty : (noncrossingGraph H c).neighborFinset z ∩ S = ∅ := hnoN_to_S z hcz
    rw [hNempty, Finset.card_empty, add_zero] at hdeg
    have h1le : 1 ≤ (F.neighborFinset z ∩ S).card :=
      Finset.card_pos.mpr ⟨W, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr hWz.symm, hWS⟩⟩
    have hsum : (F.neighborFinset z \ S).card + (F.neighborFinset z ∩ S).card = F.degree z := by
      rw [Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree]
    have hle3 : F.degree z ≤ 3 := by
      have h1 : F.degree z + N.degree z = H.degree z := degree_crossing_add_noncrossing H c z
      have := ctx.hsub z; omega
    have hge2 : 2 ≤ F'.degree z := ctx.hnoleaf c' hmax' z
    change F'.degree z = (F.neighborFinset z \ S).card at hdeg
    refine ⟨by omega, by omega, (switchCut_N_adj_of_mem_notMem hWS hzS).mpr hWz⟩
  obtain ⟨hhF, hhF', hUhN'⟩ := hdrop h U hh_notS (by simp [S]) hcol_h hUh
  obtain ⟨hlF, hlF', hVlN'⟩ := hdrop l V' hl_notS (by simp [S]) hcol_l hVl
  have hmx_notS : md.mx ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    have hmxF := (N_adj_props ctx hmax md.hmx).2.2.2.1
    refine ⟨N.ne_of_adj md.hmx.symm, fun h => md.hcol_xr (md.hcol_mx.symm.trans (congrArg c h)),
      fun h => not_adj_of_cliqueFree_three ctx.htf hxr.1 hry.1 (h ▸ md.hmx.1),
      fun h => md.hcol_xr (md.hcol_mx.symm.trans (h ▸ md.hcol_ar)),
      fun h => md.hcol_xr (md.hcol_mx.symm.trans (h ▸ md.hcol_br)),
      fun h => by rw [h] at hmxF; omega,
      fun h => by rw [h] at hmxF; omega⟩
  have hmy_notS : md.my ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    have hmyF := (N_adj_props ctx hmax md.hmy).2.2.2.1
    refine ⟨fun h => not_adj_of_cliqueFree_three ctx.htf hxr.1 hry.1 (h ▸ md.hmy.1).symm,
      fun h => md.hcol_xr (md.hcol_my.symm.trans (congrArg c h)), N.ne_of_adj md.hmy.symm,
      fun h => md.hcol_xr (md.hcol_my.symm.trans (h ▸ md.hcol_ar)),
      fun h => md.hcol_xr (md.hcol_my.symm.trans (h ▸ md.hcol_br)),
      fun h => by rw [h] at hmyF; omega,
      fun h => by rw [h] at hmyF; omega⟩
  have hxF' : F'.degree md.x = 3 := by
    have hdeg := switchCut_F_degree_mem H c S (by simp [S] : md.x ∈ S)
    have hFsub : F.neighborFinset md.x ∩ S = {r, md.a} := by
      rw [md.hnb_xF]; ext z; simp [S]
    have hNsub : N.neighborFinset md.x \ S = {md.mx} := by
      have hNeq : N.neighborFinset md.x = {md.mx} := by
        obtain ⟨z, hz, hzeq⟩ :=
          exists_unique_neighbor_of_deg_one (low_cubic_Ndeg md.hmid.2.2.1 md.hmid.2.2.2.2.1).1
        have : z = md.mx := maxCut_noncrossing_matching ctx.hsub hmax hz md.hmx
        exact this ▸ hzeq
      rw [hNeq]; ext z; simp; intro hz; subst hz; exact hmx_notS
    change F'.degree md.x = (F.neighborFinset md.x ∩ S).card + (N.neighborFinset md.x \ S).card at hdeg
    rw [hdeg, hFsub, hNsub, Finset.card_pair md.har.symm, Finset.card_singleton]
  have hyF' : F'.degree md.y = 3 := by
    have hdeg := switchCut_F_degree_mem H c S (by simp [S] : md.y ∈ S)
    have hFsub : F.neighborFinset md.y ∩ S = {r, md.b} := by
      rw [md.hnb_yF]; ext z; simp [S]
    have hNsub : N.neighborFinset md.y \ S = {md.my} := by
      have hNeq : N.neighborFinset md.y = {md.my} := by
        obtain ⟨z, hz, hzeq⟩ :=
          exists_unique_neighbor_of_deg_one (low_cubic_Ndeg md.hmid.2.2.2.1 md.hmid.2.2.2.2.2.2.1).1
        have : z = md.my := maxCut_noncrossing_matching ctx.hsub hmax hz md.hmy
        exact this ▸ hzeq
      rw [hNeq]; ext z; simp; intro hz; subst hz; exact hmy_notS
    change F'.degree md.y = (F.neighborFinset md.y ∩ S).card + (N.neighborFinset md.y \ S).card at hdeg
    rw [hdeg, hFsub, hNsub, Finset.card_pair md.hbr.symm, Finset.card_singleton]
  have haF' : F'.degree md.a = 3 := by
    have hdeg := switchCut_F_degree_mem H c S (by simp [S] : md.a ∈ S)
    have hFsub : F.neighborFinset md.a ∩ S = {md.x, U, V'} := by
      rw [hnb_aF]; ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl | rfl <;> simp [S]⟩⟩
    have hN0a : N.neighborFinset md.a = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz; exact high_no_N_adj ctx md.ha_hi ((SimpleGraph.mem_neighborFinset N _ _).mp hz)
    change F'.degree md.a = (F.neighborFinset md.a ∩ S).card + (N.neighborFinset md.a \ S).card at hdeg
    rw [hdeg, hFsub, hN0a, Finset.empty_sdiff, Finset.card_empty, add_zero,
      Finset.card_insert_of_notMem (by simp [hUx.symm, hVx.symm]), Finset.card_pair hUV]
  have hbF' : F'.degree md.b = 3 := by
    have hdeg := switchCut_F_degree_mem H c S (by simp [S] : md.b ∈ S)
    have hFsub : F.neighborFinset md.b ∩ S = {md.y, U, V'} := by
      rw [hnb_bF]; ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl | rfl <;> simp [S]⟩⟩
    have hN0b : N.neighborFinset md.b = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz; exact high_no_N_adj ctx md.hb_hi ((SimpleGraph.mem_neighborFinset N _ _).mp hz)
    change F'.degree md.b = (F.neighborFinset md.b ∩ S).card + (N.neighborFinset md.b \ S).card at hdeg
    rw [hdeg, hFsub, hN0b, Finset.empty_sdiff, Finset.card_empty, add_zero,
      Finset.card_insert_of_notMem (by simp [hUy.symm, hVy.symm]), Finset.card_pair hUV]
  have hr_nb' : F'.neighborFinset r = {md.x, md.y} := by
    obtain ⟨heq, _⟩ := switchCut_F_neighborFinset_mem H c S (by simp [S] : r ∈ S)
    have hN0r : N.neighborFinset r = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz; exact port_no_N_adj ctx hmax md.hmid.2.1 ((SimpleGraph.mem_neighborFinset N _ _).mp hz)
    change F'.neighborFinset r = (F.neighborFinset r ∩ S) ∪ (N.neighborFinset r \ S) at heq
    rw [heq, hN0r, Finset.empty_sdiff, Finset.union_empty, md.hnb_rF]
    ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> simp [S]⟩⟩
  have hrF' : F'.degree r = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hr_nb', Finset.card_pair hxy]
  have hU_nb' : F'.neighborFinset U = {md.a, md.b} := by
    obtain ⟨heq, _⟩ := switchCut_F_neighborFinset_mem H c S (by simp [S] : U ∈ S)
    have hN0U : N.neighborFinset U = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz; exact high_no_N_adj ctx hUF ((SimpleGraph.mem_neighborFinset N _ _).mp hz)
    change F'.neighborFinset U = (F.neighborFinset U ∩ S) ∪ (N.neighborFinset U \ S) at heq
    rw [heq, hN0U, Finset.empty_sdiff, Finset.union_empty, hnb_UF]
    ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hzS⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hh_notS hzS).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by simp [S]⟩
      · exact ⟨Or.inr (Or.inl rfl), by simp [S]⟩
  have hUF' : F'.degree U = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hU_nb', Finset.card_pair md.hab]
  have hV_nb' : F'.neighborFinset V' = {md.a, md.b} := by
    obtain ⟨heq, _⟩ := switchCut_F_neighborFinset_mem H c S (by simp [S] : V' ∈ S)
    have hN0V : N.neighborFinset V' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz; exact high_no_N_adj ctx hVF ((SimpleGraph.mem_neighborFinset N _ _).mp hz)
    change F'.neighborFinset V' = (F.neighborFinset V' ∩ S) ∪ (N.neighborFinset V' \ S) at heq
    rw [heq, hN0V, Finset.empty_sdiff, Finset.union_empty, hnb_VF]
    ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hzS⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hl_notS hzS).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by simp [S]⟩
      · exact ⟨Or.inr (Or.inl rfl), by simp [S]⟩
  have hVF' : F'.degree V' = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hV_nb', Finset.card_pair md.hab]
  have hmate_hi : ∀ (m arm : V), m ∉ S → arm ∈ S → N.Adj arm m →
      (∀ z ∈ S, ¬ F.Adj m z) → F'.degree m = 3 := by
    intro m arm hmS harmS hNm hnoF
    have hdeg := switchCut_F_degree_notMem H c S hmS
    have hmF : F.degree m = 2 := (N_adj_props ctx hmax hNm).2.2.2.1
    have hFdisj : F.neighborFinset m \ S = F.neighborFinset m := by
      ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
      intro hmz hzS; exact hnoF z hzS hmz
    have hN1 : (N.neighborFinset m ∩ S).card = 1 := by
      have hNeq : N.neighborFinset m = {arm} := by
        obtain ⟨z, hz, hzeq⟩ := exists_unique_neighbor_of_deg_one (N_adj_props ctx hmax hNm).2.2.2.2.2.1
        have : z = arm := maxCut_noncrossing_matching ctx.hsub hmax hz hNm.symm
        exact this ▸ hzeq
      rw [hNeq]; have : ({arm} : Finset V) ∩ S = {arm} := by ext z; simp [harmS]
      rw [this, Finset.card_singleton]
    change F'.degree m = (F.neighborFinset m \ S).card + (N.neighborFinset m ∩ S).card at hdeg
    rw [hdeg, hFdisj, SimpleGraph.card_neighborFinset_eq_degree, hmF, hN1]
  have hnoF_mx : ∀ z ∈ S, ¬ F.Adj md.mx z := by
    intro z hzS hmz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with rfl | hz | rfl | rfl | rfl | rfl | rfl
    · exact hmz.2 md.hcol_mx
    · rw [hz] at hmz
      have hm : md.mx ∈ H.neighborFinset r := (SimpleGraph.mem_neighborFinset H r _).mpr hmz.1.symm
      rw [md.hnb_rH] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 <;> exact hmx_notS (by simp [S, h1])
    · exact hmz.2 (md.hcol_mx.trans md.hcol_xy)
    · exact not_adj_of_cliqueFree_three ctx.htf md.hmx.1 hmz.1 md.hxa.1
    · have hm : md.mx ∈ H.neighborFinset md.b := (SimpleGraph.mem_neighborFinset H md.b _).mpr hmz.1.symm
      rw [hnb_bH] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1 <;> exact hmx_notS (by simp [S, h1])
    · exact hmz.2 (md.hcol_mx.trans hcol_U.symm)
    · exact hmz.2 (md.hcol_mx.trans hcol_V.symm)
  have hnoF_my : ∀ z ∈ S, ¬ F.Adj md.my z := by
    intro z hzS hmz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with rfl | hz | rfl | rfl | rfl | rfl | rfl
    · exact hmz.2 md.hcol_my
    · rw [hz] at hmz
      have hm : md.my ∈ H.neighborFinset r := (SimpleGraph.mem_neighborFinset H r _).mpr hmz.1.symm
      rw [md.hnb_rH] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 <;> exact hmy_notS (by simp [S, h1])
    · exact hmz.2 (md.hcol_my.trans md.hcol_xy)
    · have hm : md.my ∈ H.neighborFinset md.a := (SimpleGraph.mem_neighborFinset H md.a _).mpr hmz.1.symm
      rw [hnb_aH] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h1 | h1 <;> exact hmy_notS (by simp [S, h1])
    · exact not_adj_of_cliqueFree_three ctx.htf md.hmy.1 hmz.1 md.hyb.1
    · exact hmz.2 (md.hcol_my.trans hcol_U.symm)
    · exact hmz.2 (md.hcol_my.trans hcol_V.symm)
  have hmxF' : F'.degree md.mx = 3 := hmate_hi md.mx md.x hmx_notS (by simp [S]) md.hmx hnoF_mx
  have hmyF' : F'.degree md.my = 3 := hmate_hi md.my md.y hmy_notS (by simp [S]) md.hmy hnoF_my
  have hnew_low : ∀ v : V, v ∉ S → F'.degree v = 2 → F.degree v ≠ 2 → v = h ∨ v = l := by
    intro v hvS hvF' hvF
    by_contra hnot
    push Not at hnot
    have hnoH : ∀ u ∈ S, ¬ H.Adj v u := by
      intro u huS hvu
      have hv_in : v ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u v).mpr hvu.symm
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [md.hnb_xH] at hv_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with rfl | rfl | rfl
        · exact hvS (by simp [S])
        · exact hvS (by simp [S])
        · omega
      · rw [md.hnb_rH] at hv_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with rfl | rfl <;> exact hvS (by simp [S])
      · rw [md.hnb_yH] at hv_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with rfl | rfl | rfl
        · exact hvS (by simp [S])
        · exact hvS (by simp [S])
        · omega
      · rw [hnb_aH] at hv_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with rfl | rfl | rfl <;> exact hvS (by simp [S])
      · rw [hnb_bH] at hv_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with rfl | rfl | rfl <;> exact hvS (by simp [S])
      · rw [hnb_UH] at hv_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with rfl | rfl | rfl
        · exact hvS (by simp [S])
        · exact hvS (by simp [S])
        · exact hnot.1 rfl
      · rw [hnb_VH] at hv_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
        rcases hv_in with rfl | rfl | rfl
        · exact hvS (by simp [S])
        · exact hvS (by simp [S])
        · exact hnot.2 rfl
    have heq : F'.degree v = F.degree v := (switchCut_F_degree_unchanged hvS hnoH).2
    omega
  exact ⟨h, l, hhl, hh_notS, hl_notS, hUh, hVl, hhF, hlF, hcol_h, hcol_l,
    hnb_aH, hnb_bH, hnb_UH, hnb_VH, hmax', hxF', hyF', haF', hbF', hrF', hUF', hVF',
    hr_nb', hU_nb', hV_nb', hhF', hlF', hUhN', hVlN', hmxF', hmyF', hnew_low⟩

/-- Step 2A(i): In the Twin case, the two spare ports cannot both share color `c r`. -/
private lemma twin_same_spare_colors_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} {r s t : V} (hsing : IsSingleton H c r) (md : MiddleData H c r)
    (hrs : r ≠ s) (hrt : r ≠ t)
    (hall_ports : ∀ p : V, H.degree p = 2 → p = r ∨ p = s ∨ p = t)
    (hcs : c s = c r) (hct : c t = c r)
    {U V' : V} (hUV : U ≠ V')
    (hUF : (crossingGraph H c).degree U = 3) (hVF : (crossingGraph H c).degree V' = 3)
    (haU : (crossingGraph H c).Adj md.a U) (hbU : (crossingGraph H c).Adj md.b U)
    (haV : (crossingGraph H c).Adj md.a V') (hbV : (crossingGraph H c).Adj md.b V') :
    False := by
  let F := crossingGraph H c
  let S : Finset V := {md.x, r, md.y, md.a, md.b, U, V'}
  let c' := switchCut c S
  let F' := crossingGraph H c'
  obtain ⟨h, l, _, hh_notS, hl_notS, _, _, _, _, hcol_h, hcol_l, _, _, _, _, hmax',
    hxF', hyF', haF', hbF', _, _, _, hr_nb', hU_nb', hV_nb', _, _, _, _, _, _, hnew_low⟩ :=
    switch_twin_basic ctx hsing.1 md hUV hUF hVF haU hbU haV hbV
  change F'.degree md.x = 3 at hxF'
  change F'.degree md.y = 3 at hyF'
  change F'.degree md.a = 3 at haF'
  change F'.degree md.b = 3 at hbF'
  have hport_notS : ∀ p : V, H.degree p = 2 → p ≠ r → p ∉ S := by
    intro p hp2 hpr hpS
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := md.hmid.2.2.1; omega
    · exact hpr rfl
    · have := md.hmid.2.2.2.1; omega
    · have := md.ha_cub; omega
    · have := md.hb_cub; omega
    · have := (high_is_cubic ctx hUF).1; omega
    · have := (high_is_cubic ctx hVF).1; omega
  have hcub_low_notS : ∀ (p u : V), H.degree p = 2 → p ≠ r → H.degree u = 3 →
      F'.degree u = 2 → F'.Adj p u → u ∉ S := by
    intro p u hp2 hpr hu3 huF' hpu huS
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
    rcases huS with rfl | rfl | rfl | rfl | rfl | hu | hu
    · omega
    · have := md.hmid.2.1; omega
    · omega
    · omega
    · omega
    · rw [hu] at hpu
      have hp_in : p ∈ F'.neighborFinset U := (SimpleGraph.mem_neighborFinset F' U p).mpr hpu.symm
      rw [hU_nb'] at hp_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
      rcases hp_in with rfl | rfl
      · have := md.ha_cub; omega
      · have := md.hb_cub; omega
    · rw [hu] at hpu
      have hp_in : p ∈ F'.neighborFinset V' := (SimpleGraph.mem_neighborFinset F' V' p).mpr hpu.symm
      rw [hV_nb'] at hp_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
      rcases hp_in with rfl | rfl
      · have := md.ha_cub; omega
      · have := md.hb_cub; omega
  have hr_low_absurd : ∀ u : V, F'.degree u = 2 → F'.Adj r u → False := by
    intro u huF' hru
    have hu_in : u ∈ F'.neighborFinset r := (SimpleGraph.mem_neighborFinset F' r u).mpr hru
    rw [hr_nb'] at hu_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
    rcases hu_in with rfl | rfl <;> omega
  have hcol_spare : ∀ p : V, H.degree p = 2 → p ≠ r → c' p = c r := by
    intro p hp2 hpr
    have hpS := hport_notS p hp2 hpr
    have heq : c' p = c p := by simp [c', switchCut, hpS]
    rw [heq]
    rcases hall_ports p hp2 with rfl | rfl | rfl
    · exact (hpr rfl).elim
    · exact hcs
    · exact hct
  have hcol_hl : ∀ u : V, (u = h ∨ u = l) → c' u = c r := by
    rintro u (rfl | rfl)
    · dsimp only [c', switchCut, S]; rw [if_neg hh_notS, hcol_h]
    · dsimp only [c', switchCut, S]; rw [if_neg hl_notS, hcol_l]
  have hnoend' : ¬ HasEndport H c' := by
    rintro ⟨p, u, q, hpq, hp2, hu3, hq2, hpF', huF', hqF', hpu', huq'⟩
    have hpr : p ≠ r := fun heq => hr_low_absurd u huF' (heq ▸ hpu')
    have hqr : q ≠ r := fun heq => hr_low_absurd u huF' (heq ▸ huq'.symm)
    have hpS := hport_notS p hp2 hpr
    have hqS := hport_notS q hq2 hqr
    have huS := hcub_low_notS p u hp2 hpr hu3 huF' hpu'
    have huF2 : F.degree u = 2 := by
      by_contra hne
      exact hpu'.2 ((hcol_spare p hp2 hpr).trans (hcol_hl u (hnew_low u huS huF' hne)).symm)
    exact hsing.2.1 ⟨p, u, q, hpq, hp2, hu3, hq2,
      (port_Fdeg_Ndeg ctx hsing.1 hp2).1, huF2, (port_Fdeg_Ndeg ctx hsing.1 hq2).1,
      (switchCut_F_adj_of_both_notMem hpS huS).mp hpu',
      (switchCut_F_adj_of_both_notMem huS hqS).mp huq'⟩
  obtain ⟨X, w, Y, hXY, hw2, hX3, hY3, hXF', _, hYF', hXw', hwY'⟩ :=
    ctx.hmin_mu1 c' hmax' hnoend'
  have hwr : w ≠ r := fun heq => hr_low_absurd X hXF' (heq ▸ hXw'.symm)
  have hwS := hport_notS w hw2 hwr
  have hXS := hcub_low_notS w X hw2 hwr hX3 hXF' hXw'.symm
  have hYS := hcub_low_notS w Y hw2 hwr hY3 hYF' hwY'
  have hXF2 : F.degree X = 2 := by
    by_contra hne
    exact hXw'.2 ((hcol_hl X (hnew_low X hXS hXF' hne)).trans (hcol_spare w hw2 hwr).symm)
  have hYF2 : F.degree Y = 2 := by
    by_contra hne
    exact hwY'.2 ((hcol_spare w hw2 hwr).trans (hcol_hl Y (hnew_low Y hYS hYF' hne)).symm)
  exact hsing.2.2.2 w hw2 hwr ⟨hw2, X, Y, hXY, hw2, hX3, hY3, hXF2,
    (port_Fdeg_Ndeg ctx hsing.1 hw2).1, hYF2,
    (switchCut_F_adj_of_both_notMem hXS hwS).mp hXw',
    (switchCut_F_adj_of_both_notMem hwS hYS).mp hwY'⟩

/-- Step 2A(ii): Twin transfer — when `c s ≠ c r` and `c t = c r`, switching the twin
configuration yields a `TwinConnector` from `r` to `s` and a new singleton `(c', s)`
already oriented with `c' s = c' r ≠ c' t`. -/
private lemma twin_transfer {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} {r s t : V} (hsing : IsSingleton H c r) (md : MiddleData H c r)
    (hs2 : H.degree s = 2) (ht2 : H.degree t = 2)
    (hrs : r ≠ s) (hrt : r ≠ t)
    (hall_ports : ∀ p : V, H.degree p = 2 → p = r ∨ p = s ∨ p = t)
    (hcs : c s ≠ c r) (hct : c t = c r)
    {U V' : V} (hUV : U ≠ V')
    (hUF : (crossingGraph H c).degree U = 3) (hVF : (crossingGraph H c).degree V' = 3)
    (haU : (crossingGraph H c).Adj md.a U) (hbU : (crossingGraph H c).Adj md.b U)
    (haV : (crossingGraph H c).Adj md.a V') (hbV : (crossingGraph H c).Adj md.b V') :
    ∃ (c' : V → Bool) (x₂ y₂ : V),
      IsSingleton H c' s ∧
      IsMiddle H c' x₂ s y₂ ∧
      c' s = c' r ∧ c' t ≠ c' s ∧
      Nonempty (TwinConnector H r md.x md.y s x₂ y₂) := by
  let F := crossingGraph H c
  let S : Finset V := {md.x, r, md.y, md.a, md.b, U, V'}
  let c' := switchCut c S
  let F' := crossingGraph H c'
  let N' := noncrossingGraph H c'
  obtain ⟨h, l, hhl, hh_notS, hl_notS, hUh, hVl, hhF, hlF, hcol_h, hcol_l,
    hnb_aH, hnb_bH, hnb_UH, hnb_VH, hmax',
    hxF', hyF', haF', hbF', _, _, _, hr_nb', hU_nb', hV_nb', hhF', hlF', hUhN', hVlN', _, _, hnew_low⟩ :=
    switch_twin_basic ctx hsing.1 md hUV hUF hVF haU hbU haV hbV
  change F'.degree md.x = 3 at hxF'
  change F'.degree md.y = 3 at hyF'
  change F'.degree md.a = 3 at haF'
  change F'.degree md.b = 3 at hbF'
  have hport_notS : ∀ p : V, H.degree p = 2 → p ≠ r → p ∉ S := by
    intro p hp2 hpr hpS
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := md.hmid.2.2.1; omega
    · exact hpr rfl
    · have := md.hmid.2.2.2.1; omega
    · have := md.ha_cub; omega
    · have := md.hb_cub; omega
    · have := (high_is_cubic ctx hUF).1; omega
    · have := (high_is_cubic ctx hVF).1; omega
  have hs_notS : s ∉ S := hport_notS s hs2 hrs.symm
  have ht_notS : t ∉ S := hport_notS t ht2 hrt.symm
  have hcol_s' : c' s = c s := by simp [c', switchCut, hs_notS]
  have hcol_t' : c' t = c r := by simp [c', switchCut, ht_notS, hct]
  have hcol_r' : c' r = !c r := by simp [c', switchCut, S]
  have hcol_sr' : c' s = c' r := by
    rw [hcol_s', hcol_r']; cases h1 : c s <;> cases h2 : c r <;> simp_all
  have hcol_ts' : c' t ≠ c' s := by rw [hcol_t', hcol_s']; exact hcs.symm
  have hcol_hl' : ∀ u : V, (u = h ∨ u = l) → c' u = c r := by
    rintro u (rfl | rfl)
    · dsimp only [c', switchCut, S]; rw [if_neg hh_notS, hcol_h]
    · dsimp only [c', switchCut, S]; rw [if_neg hl_notS, hcol_l]
  have hcub_low_notS : ∀ (p u : V), H.degree p = 2 → p ≠ r → H.degree u = 3 →
      F'.degree u = 2 → F'.Adj p u → u ∉ S := by
    intro p u hp2 hpr hu3 huF' hpu huS
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
    rcases huS with rfl | rfl | rfl | rfl | rfl | hu | hu
    · omega
    · have := md.hmid.2.1; omega
    · omega
    · omega
    · omega
    · rw [hu] at hpu
      have hp_in : p ∈ F'.neighborFinset U := (SimpleGraph.mem_neighborFinset F' U p).mpr hpu.symm
      rw [hU_nb'] at hp_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
      rcases hp_in with rfl | rfl
      · have := md.ha_cub; omega
      · have := md.hb_cub; omega
    · rw [hu] at hpu
      have hp_in : p ∈ F'.neighborFinset V' := (SimpleGraph.mem_neighborFinset F' V' p).mpr hpu.symm
      rw [hV_nb'] at hp_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
      rcases hp_in with rfl | rfl
      · have := md.ha_cub; omega
      · have := md.hb_cub; omega
  have hr_low_absurd : ∀ u : V, F'.degree u = 2 → F'.Adj r u → False := by
    intro u huF' hru
    have hu_in : u ∈ F'.neighborFinset r := (SimpleGraph.mem_neighborFinset F' r u).mpr hru
    rw [hr_nb'] at hu_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
    rcases hu_in with rfl | rfl <;> omega
  have hnoend' : ¬ HasEndport H c' := by
    rintro ⟨p, u, q, hpq, hp2, hu3, hq2, hpF', huF', hqF', hpu', huq'⟩
    have hpr : p ≠ r := fun heq => hr_low_absurd u huF' (heq ▸ hpu')
    have hqr : q ≠ r := fun heq => hr_low_absurd u huF' (heq ▸ huq'.symm)
    have hpS := hport_notS p hp2 hpr
    have hqS := hport_notS q hq2 hqr
    have huS := hcub_low_notS p u hp2 hpr hu3 huF' hpu'
    have ht_adj_u : F'.Adj t u := by
      rcases hall_ports p hp2 with rfl | rfl | rfl
      · exact (hpr rfl).elim
      · rcases hall_ports q hq2 with rfl | rfl | rfl
        · exact (hqr rfl).elim
        · exact (hpq rfl).elim
        · exact huq'.symm
      · exact hpu'
    have huF2 : F.degree u = 2 := by
      by_contra hne
      exact ht_adj_u.2 (hcol_t'.trans (hcol_hl' u (hnew_low u huS huF' hne)).symm)
    exact hsing.2.1 ⟨p, u, q, hpq, hp2, hu3, hq2,
      (port_Fdeg_Ndeg ctx hsing.1 hp2).1, huF2, (port_Fdeg_Ndeg ctx hsing.1 hq2).1,
      (switchCut_F_adj_of_both_notMem hpS huS).mp hpu',
      (switchCut_F_adj_of_both_notMem huS hqS).mp huq'⟩
  have hno_mid_r : ¬ HasMiddleAt H c' r := by
    rintro ⟨_, X, _, _, _, _, _, hXF', _, _, hXr', _⟩
    exact hr_low_absurd X hXF' hXr'.symm
  have hno_mid_t : ¬ HasMiddleAt H c' t := by
    rintro ⟨_, X, Y, hXY, _, hX3, hY3, hXF', _, hYF', hXt', htY'⟩
    have hXS := hcub_low_notS t X ht2 hrt.symm hX3 hXF' hXt'.symm
    have hYS := hcub_low_notS t Y ht2 hrt.symm hY3 hYF' htY'
    have hXF2 : F.degree X = 2 := by
      by_contra hne
      exact hXt'.2 ((hcol_hl' X (hnew_low X hXS hXF' hne)).trans hcol_t'.symm)
    have hYF2 : F.degree Y = 2 := by
      by_contra hne
      exact htY'.2 (hcol_t'.trans (hcol_hl' Y (hnew_low Y hYS hYF' hne)).symm)
    exact hsing.2.2.2 t ht2 hrt.symm ⟨ht2, X, Y, hXY, ht2, hX3, hY3, hXF2,
      (port_Fdeg_Ndeg ctx hsing.1 ht2).1, hYF2,
      (switchCut_F_adj_of_both_notMem hXS ht_notS).mp hXt',
      (switchCut_F_adj_of_both_notMem ht_notS hYS).mp htY'⟩
  have huniq' : ∀ p : V, H.degree p = 2 → p ≠ s → ¬ HasMiddleAt H c' p := by
    intro p hp2 hps
    rcases hall_ports p hp2 with rfl | rfl | rfl
    · exact hno_mid_r
    · exact (hps rfl).elim
    · exact hno_mid_t
  obtain ⟨X₀, w₀, Y₀, hmid0⟩ := ctx.hmin_mu1 c' hmax' hnoend'
  have hw0s : w₀ = s := by
    by_contra hne
    exact huniq' w₀ hmid0.2.1 hne ⟨hmid0.2.1, X₀, Y₀, hmid0⟩
  have hsing' : IsSingleton H c' s := ⟨hmax', hnoend', ⟨hs2, X₀, Y₀, hw0s ▸ hmid0⟩, huniq'⟩
  obtain ⟨ms⟩ := exists_middleData_of_hasMiddleAt ctx hmax' hsing'.2.2.1
  have hms_uses_hl : ms.x = h ∨ ms.x = l ∨ ms.y = h ∨ ms.y = l := by
    have hXS := hcub_low_notS s ms.x hs2 hrs.symm ms.hmid.2.2.1 ms.hmid.2.2.2.2.1
      ms.hmid.2.2.2.2.2.2.2.1.symm
    have hYS := hcub_low_notS s ms.y hs2 hrs.symm ms.hmid.2.2.2.1 ms.hmid.2.2.2.2.2.2.1
      ms.hmid.2.2.2.2.2.2.2.2
    by_cases hx2 : F.degree ms.x = 2
    · by_cases hy2 : F.degree ms.y = 2
      · exfalso
        exact hsing.2.2.2 s hs2 hrs.symm ⟨hs2, ms.x, ms.y, ms.hmid.1, hs2,
          ms.hmid.2.2.1, ms.hmid.2.2.2.1, hx2, (port_Fdeg_Ndeg ctx hsing.1 hs2).1, hy2,
          (switchCut_F_adj_of_both_notMem hXS hs_notS).mp ms.hmid.2.2.2.2.2.2.2.1,
          (switchCut_F_adj_of_both_notMem hs_notS hYS).mp ms.hmid.2.2.2.2.2.2.2.2⟩
      · rcases hnew_low ms.y hYS ms.hmid.2.2.2.2.2.2.1 hy2 with h1 | h1
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr h1))
    · rcases hnew_low ms.x hXS ms.hmid.2.2.2.2.1 hx2 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
  -- Show `{ms.x, ms.y} = {h, l}` by flipping `{ms.x, s, ms.y}`
  have hforce : ∀ (mp : MiddleData H c' s) (W₁ u₁ W₂ u₂ : V),
      mp.x = u₁ → N'.Adj W₁ u₁ → N'.Adj W₂ u₂ →
      H.neighborFinset W₁ = {md.a, md.b, u₁} →
      (U = W₁ ∨ U = W₂) → (V' = W₁ ∨ V' = W₂) →
      mp.y = u₂ := by
    intro mp W₁ u₁ W₂ u₂ hmx_eq hW1u1 hW2u2 hnb_W1 hUW hVW
    have hmx_W1 : mp.mx = W₁ :=
      maxCut_noncrossing_matching ctx.hsub hmax' mp.hmx (hmx_eq ▸ hW1u1.symm)
    obtain ⟨Z, hZ3, hmxZ, hmyZ⟩ := singleton_flip_common_high ctx hsing' mp
    obtain ⟨_, hmid2, _, _, _, _, _, _, _, _, _⟩ := switch_middle_basic ctx hmax' mp
    rw [hmx_W1] at hmxZ
    have hZ_in : Z ∈ H.neighborFinset W₁ := (SimpleGraph.mem_neighborFinset H W₁ Z).mpr hmxZ.1
    rw [hnb_W1] at hZ_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ_in
    have hmy_F'2 : F'.degree mp.my = 2 := (N_adj_props ctx hmax' mp.hmy).2.2.2.1
    have hmy_in_UV : mp.my = U ∨ mp.my = V' := by
      rcases hZ_in with rfl | rfl | rfl
      · have hm : mp.my ∈ H.neighborFinset md.a :=
          (SimpleGraph.mem_neighborFinset H md.a _).mpr hmyZ.1.symm
        rw [hnb_aH] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with heq | heq | heq
        · rw [heq] at hmy_F'2; omega
        · exact Or.inl heq
        · exact Or.inr heq
      · have hm : mp.my ∈ H.neighborFinset md.b :=
          (SimpleGraph.mem_neighborFinset H md.b _).mpr hmyZ.1.symm
        rw [hnb_bH] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with heq | heq | heq
        · rw [heq] at hmy_F'2; omega
        · exact Or.inl heq
        · exact Or.inr heq
      · have h1 : (crossingGraph H (switchCut c' {mp.x, s, mp.y})).degree mp.x = 2 := hmid2.2.2.2.2.1; rw [hmx_eq] at h1 hZ3; omega
    have hmy_W2 : mp.my = W₂ := by
      rcases hmy_in_UV with heq | heq
      · rcases hUW with h1 | h1
        · exact (mp.hmxmy (hmx_W1.trans (h1.symm.trans heq.symm))).elim
        · exact heq.trans h1
      · rcases hVW with h1 | h1
        · exact (mp.hmxmy (hmx_W1.trans (h1.symm.trans heq.symm))).elim
        · exact heq.trans h1
    exact maxCut_noncrossing_matching ctx.hsub hmax' (hmy_W2 ▸ mp.hmy.symm) hW2u2
  have hmid_hl : IsMiddle H c' h s l := by
    have hswap_mid : ∀ {u v : V}, IsMiddle H c' u s v → IsMiddle H c' v s u := fun hm =>
      ⟨hm.1.symm, hm.2.1, hm.2.2.2.1, hm.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.1,
        hm.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.symm, hm.2.2.2.2.2.2.2.1.symm⟩
    rcases hms_uses_hl with h1 | h1 | h1 | h1
    · have h2 : ms.y = l :=
        hforce ms U h V' l h1 hUhN' hVlN' hnb_UH (Or.inl rfl) (Or.inr rfl)
      exact h1 ▸ h2 ▸ ms.hmid
    · have h2 : ms.y = h :=
        hforce ms V' l U h h1 hVlN' hUhN' hnb_VH (Or.inr rfl) (Or.inl rfl)
      exact hswap_mid (h1 ▸ h2 ▸ ms.hmid)
    · have h2 : ms.swap.y = l :=
        hforce ms.swap U h V' l h1 hUhN' hVlN' hnb_UH (Or.inl rfl) (Or.inr rfl)
      exact h1 ▸ h2 ▸ ms.swap.hmid
    · have h2 : ms.swap.y = h :=
        hforce ms.swap V' l U h h1 hVlN' hUhN' hnb_VH (Or.inr rfl) (Or.inl rfl)
      exact hswap_mid (h1 ▸ h2 ▸ ms.swap.hmid)
  refine ⟨c', h, l, hsing', hmid_hl, hcol_sr', hcol_ts', ⟨⟨md.a, md.b, U, V',
    md.hab, hUV, haU.1, hbU.1, haV.1, hbV.1, md.hxa.1, md.hyb.1, hUh.1, hVl.1,
    md.hmid.2.2.2.2.2.2.2.1.1.symm, md.hmid.2.2.2.2.2.2.2.2.1,
    hmid_hl.2.2.2.2.2.2.2.1.1.symm, hmid_hl.2.2.2.2.2.2.2.2.1,
    md.ha_cub, md.hb_cub, (high_is_cubic ctx hUF).1, (high_is_cubic ctx hVF).1,
    md.hmid.2.2.1, md.hmid.2.2.2.1, (high_is_cubic ctx hhF).1, (high_is_cubic ctx hlF).1,
    md.hmid.2.1, hs2, hnb_aH, hnb_bH, hnb_UH, hnb_VH⟩⟩⟩

/-- Step 2B: Ordinary-tail exclusion — a tail `U - w - j` with `H.degree w = 3` is impossible
whenever either (i) at least one spare port shares color `c r`, or (ii) the two spare ports
share no `H`-neighbor and one of them has both `F`-neighbors high. -/
private lemma ordinary_tail_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} {r s t : V} (hsing : IsSingleton H c r) (md : MiddleData H c r)
    (hs2 : H.degree s = 2) (ht2 : H.degree t = 2)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hall_ports : ∀ p : V, H.degree p = 2 → p = r ∨ p = s ∨ p = t)
    {U w j : V}
    (hUF : (crossingGraph H c).degree U = 3)
    (haU : (crossingGraph H c).Adj md.a U) (hbU : (crossingGraph H c).Adj md.b U)
    (hUw : (crossingGraph H c).Adj U w) (hwj : (crossingGraph H c).Adj w j)
    (hUj : U ≠ j)
    (hwF : (crossingGraph H c).degree w = 2) (hjF : (crossingGraph H c).degree j = 2)
    (hw_not5 : w ∉ ({md.x, r, md.y, md.a, md.b} : Finset V))
    (hj_not5 : j ∉ ({md.x, r, md.y, md.a, md.b} : Finset V))
    (hw3 : H.degree w = 3)
    (hcond : (c s = c r ∨ c t = c r) ∨
      ((∀ z : V, H.Adj s z → ¬ H.Adj t z) ∧
        ∀ z : V, (crossingGraph H c).Adj t z → (crossingGraph H c).degree z = 3)) :
    False := by
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have hmax := hsing.1
  have hxr := md.hmid.2.2.2.2.2.2.2.1
  have hry := md.hmid.2.2.2.2.2.2.2.2
  have hxy : md.x ≠ md.y := md.hmid.1
  have hxr_ne : md.x ≠ r := F.ne_of_adj hxr
  have hry_ne : r ≠ md.y := F.ne_of_adj hry
  have hxa_ne : md.x ≠ md.a := F.ne_of_adj md.hxa
  have hxb_ne : md.x ≠ md.b := fun h => md.hcol_xr (h ▸ md.hcol_br)
  have hya_ne : md.y ≠ md.a := fun h => md.hcol_xr (md.hcol_xy.trans (h ▸ md.hcol_ar))
  have hyb_ne : md.y ≠ md.b := F.ne_of_adj md.hyb
  have hcol_U : c U = c md.x := bool_eq_of_ne_ne haU.2.symm (md.hcol_ar ▸ md.hcol_xr.symm)
  have hcol_w : c w = c r := bool_eq_of_ne_ne hUw.2.symm (hcol_U ▸ md.hcol_xr)
  have hcol_j : c j = c md.x := bool_eq_of_ne_ne hwj.2.symm (hcol_w ▸ md.hcol_xr.symm)
  have hUx : U ≠ md.x := fun h => by have h1 : (crossingGraph H c).degree md.x = 2 := md.hmid.2.2.2.2.1; rw [h] at hUF; omega
  have hUy : U ≠ md.y := fun h => by have h1 : (crossingGraph H c).degree md.y = 2 := md.hmid.2.2.2.2.2.2.1; rw [h] at hUF; omega
  have hUr : U ≠ r := fun h => md.hcol_xr (hcol_U.symm.trans (h ▸ rfl))
  have hUa : U ≠ md.a := F.ne_of_adj haU.symm
  have hUb : U ≠ md.b := F.ne_of_adj hbU.symm
  have hwU : w ≠ U := F.ne_of_adj hUw.symm
  have hwj_ne : w ≠ j := F.ne_of_adj hwj
  have hw_not5' := hw_not5
  have hj_not5' := hj_not5
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not5' hj_not5'
  have hwx : w ≠ md.x := hw_not5'.1
  have hwr : w ≠ r := hw_not5'.2.1
  have hwy : w ≠ md.y := hw_not5'.2.2.1
  have hwa : w ≠ md.a := hw_not5'.2.2.2.1
  have hwb : w ≠ md.b := hw_not5'.2.2.2.2
  have hnb_UF : F.neighborFinset U = {md.a, md.b, w} :=
    neighborFinset_eq_triple hUF md.hab hwa.symm hwb.symm
      haU.symm hbU.symm hUw
  have hnb_UH : H.neighborFinset U = {md.a, md.b, w} :=
    (high_neighborFinset_eq ctx hUF).trans hnb_UF
  -- Step 2B.1: `H.degree j = 3`
  have hj3 : H.degree j = 3 := by
    rcases ctx.hdeg j with hj2 | hj3
    · exfalso
      let S7 : Finset V := {md.x, r, md.y, md.a, md.b, U, w}
      have hsum_sl : ∑ v ∈ S7, switchSlack H c v = 14 := by
        rw [Finset.sum_insert (by simp [hxr_ne, hxy, hxa_ne, hxb_ne, hUx.symm, hwx.symm]),
          Finset.sum_insert (by simp [hry_ne, md.har.symm, md.hbr.symm, hUr.symm, hwr.symm]),
          Finset.sum_insert (by simp [hya_ne, hyb_ne, hUy.symm, hwy.symm]),
          Finset.sum_insert (by simp [md.hab, hUa.symm, hwa.symm]),
          Finset.sum_insert (by simp [hUb.symm, hwb.symm]),
          Finset.sum_pair hwU.symm]
        have s1 := (low_cubic_Ndeg md.hmid.2.2.1 md.hmid.2.2.2.2.1).2
        have s2 := (port_Fdeg_Ndeg ctx hmax md.hmid.2.1).2.2
        have s3 := (low_cubic_Ndeg md.hmid.2.2.2.1 md.hmid.2.2.2.2.2.2.1).2
        have s4 := (high_is_cubic ctx md.ha_hi).2.2
        have s5 := (high_is_cubic ctx md.hb_hi).2.2
        have s6 := (high_is_cubic ctx hUF).2.2
        have s7 := (low_cubic_Ndeg hw3 hwF).2
        omega
      have hF_ge : 14 ≤ 2 * edgeCountIn (crossingGraph H c) S7 := by
        rw [two_mul_edgeCountIn (crossingGraph H c) S7]
        rw [Finset.sum_insert (by simp [hxr_ne, hxy, hxa_ne, hxb_ne, hUx.symm, hwx.symm]),
          Finset.sum_insert (by simp [hry_ne, md.har.symm, md.hbr.symm, hUr.symm, hwr.symm]),
          Finset.sum_insert (by simp [hya_ne, hyb_ne, hUy.symm, hwy.symm]),
          Finset.sum_insert (by simp [md.hab, hUa.symm, hwa.symm]),
          Finset.sum_insert (by simp [hUb.symm, hwb.symm]),
          Finset.sum_pair hwU.symm]
        have hpair : ∀ (v w₁ w₂ : V), w₁ ≠ w₂ → F.Adj v w₁ → F.Adj v w₂ →
            w₁ ∈ S7 → w₂ ∈ S7 → 2 ≤ ((crossingGraph H c).neighborFinset v ∩ S7).card := by
          intro v w₁ w₂ hne h1 h2 hm1 hm2
          calc 2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hne).symm
            _ ≤ ((crossingGraph H c).neighborFinset v ∩ S7).card := card_inter_ge_of_subset
                (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption)
                (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl <;> assumption)
        have htri : ∀ (v w₁ w₂ w₃ : V), w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
            F.Adj v w₁ → F.Adj v w₂ → F.Adj v w₃ →
            w₁ ∈ S7 → w₂ ∈ S7 → w₃ ∈ S7 → 3 ≤ ((crossingGraph H c).neighborFinset v ∩ S7).card := by
          intro v w₁ w₂ w₃ h12 h13 h23 h1 h2 h3 hm1 hm2 hm3
          have h3c : ({w₁, w₂, w₃} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
          calc 3 = ({w₁, w₂, w₃} : Finset V).card := h3c.symm
            _ ≤ ((crossingGraph H c).neighborFinset v ∩ S7).card := card_inter_ge_of_subset
                (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl | rfl <;> assumption)
                (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl <;> assumption)
        have hxS : md.x ∈ S7 := by simp [S7]
        have hrS : r ∈ S7 := by simp [S7]
        have hyS : md.y ∈ S7 := by simp [S7]
        have haS : md.a ∈ S7 := by simp [S7]
        have hbS : md.b ∈ S7 := by simp [S7]
        have hUS : U ∈ S7 := by simp [S7]
        have hwS : w ∈ S7 := by simp [S7]
        have cx := hpair md.x r md.a md.har.symm hxr md.hxa hrS haS
        have cr := hpair r md.x md.y hxy hxr.symm hry hxS hyS
        have cy := hpair md.y r md.b md.hbr.symm hry.symm md.hyb hrS hbS
        have ca := hpair md.a md.x U hUx.symm md.hxa.symm haU hxS hUS
        have cb := hpair md.b md.y U hUy.symm md.hyb.symm hbU hyS hUS
        have cU := htri U md.a md.b w md.hab hwa.symm hwb.symm
          haU.symm hbU.symm hUw haS hbS hwS
        have cw : 1 ≤ ((crossingGraph H c).neighborFinset w ∩ S7).card :=
          Finset.card_pos.mpr ⟨U, Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr hUw.symm, hUS⟩⟩
        omega
      have hN0 : edgeCountIn (noncrossingGraph H c) S7 = 0 := by
        apply edgeCountIn_eq_zero_of_indep
        have hnotxy : ¬ H.Adj md.x md.y := not_adj_of_cliqueFree_three ctx.htf hxr.1 hry.1
        have hred : ∀ {u v : V}, u ∈ S7 → (noncrossingGraph H c).Adj u v →
            u = md.x ∨ u = md.y ∨ u = w := by
          intro u v hu hadj
          simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (port_no_N_adj ctx hmax md.hmid.2.1 hadj).elim
          · exact Or.inr (Or.inl rfl)
          · exact (high_no_N_adj ctx md.ha_hi hadj).elim
          · exact (high_no_N_adj ctx md.hb_hi hadj).elim
          · exact (high_no_N_adj ctx hUF hadj).elim
          · exact Or.inr (Or.inr rfl)
        intro u hu v hv hadj
        rcases hred hu hadj with rfl | rfl | rfl <;> rcases hred hv hadj.symm with rfl | rfl | rfl
        · exact N.loopless.irrefl _ hadj
        · exact hnotxy hadj.1
        · exact md.hcol_xr (hadj.2.trans hcol_w)
        · exact hnotxy hadj.1.symm
        · exact N.loopless.irrefl _ hadj
        · exact md.hcol_xr (md.hcol_xy.trans (hadj.2.trans hcol_w))
        · exact md.hcol_xr (hadj.2.symm.trans hcol_w)
        · exact md.hcol_xr (md.hcol_xy.trans (hadj.2.symm.trans hcol_w))
        · exact N.loopless.irrefl _ hadj
      have hmax7 : IsMaxCut H (switchCut c S7) := isMaxCut_switchCut_of_loss_le_zero hmax (by omega)
      have hj_notS7 : j ∉ S7 := by
        simp only [S7, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hj_not5'.1, hj_not5'.2.1, hj_not5'.2.2.1, hj_not5'.2.2.2.1, hj_not5'.2.2.2.2,
          hUj.symm, hwj_ne.symm⟩
      have hdegj := switchCut_F_degree_notMem H c S7 hj_notS7
      have hNj0 : N.neighborFinset j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz; exact port_no_N_adj ctx hmax hj2 ((SimpleGraph.mem_neighborFinset N _ _).mp hz)
      have hNj_inter : N.neighborFinset j ∩ S7 = ∅ := by rw [hNj0, Finset.empty_inter]
      rw [hNj_inter, Finset.card_empty, add_zero] at hdegj
      have h1le : 1 ≤ (F.neighborFinset j ∩ S7).card :=
        Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr hwj.symm, by simp [S7]⟩⟩
      have hsum : (F.neighborFinset j \ S7).card + (F.neighborFinset j ∩ S7).card = F.degree j := by
        rw [Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree]
      have hge2 := ctx.hnoleaf (switchCut c S7) hmax7 j
      dsimp only [F] at hjF hsum h1le
      omega
    · exact hj3
  -- Switching `{w, j}` is always a max cut `c₁`
  let P2 : Finset V := {w, j}
  let c₁ := switchCut c P2
  let F₁ := crossingGraph H c₁
  let N₁ := noncrossingGraph H c₁
  have hmax₁ : IsMaxCut H c₁ := by
    apply isMaxCut_switchCut_of_loss_le_zero hmax
    have hsum_sl : ∑ v ∈ P2, switchSlack H c v = 2 := by
      rw [Finset.sum_pair hwj_ne]
      have s1 := (low_cubic_Ndeg hw3 hwF).2
      have s2 := (low_cubic_Ndeg hj3 hjF).2
      omega
    have hF_ge : 2 ≤ 2 * edgeCountIn (crossingGraph H c) P2 := by
      rw [two_mul_edgeCountIn (crossingGraph H c) P2, Finset.sum_pair hwj_ne]
      have c1 : 1 ≤ (F.neighborFinset w ∩ P2).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr hwj, by simp [P2]⟩⟩
      have c2 : 1 ≤ (F.neighborFinset j ∩ P2).card :=
        Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr hwj.symm, by simp [P2]⟩⟩
      dsimp only [F] at c1 c2
      omega
    have hN0 : edgeCountIn (noncrossingGraph H c) P2 = 0 := by
      apply edgeCountIn_eq_zero_of_indep
      intro u hu v hv hadj
      simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact N.loopless.irrefl _ hadj
      · exact hwj.2 hadj.2
      · exact hwj.2 hadj.2.symm
      · exact N.loopless.irrefl _ hadj
    omega
  -- Step 2B.2: `j = md.mx ∨ j = md.my`
  have hj_mate : j = md.mx ∨ j = md.my := by
    by_contra hnot
    push Not at hnot
    let S6 : Finset V := {md.x, r, md.y, md.a, md.b, U}
    have hdisj_S6 : ∀ v ∈ S6, v ∉ P2 := by
      intro v hv hvP
      simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hvP
      simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hvP with rfl | rfl
      · rcases hv with h | h | h | h | h | h
        · exact hw_not5'.1 h
        · exact hw_not5'.2.1 h
        · exact hw_not5'.2.2.1 h
        · exact hw_not5'.2.2.2.1 h
        · exact hw_not5'.2.2.2.2 h
        · exact hwU h
      · rcases hv with h | h | h | h | h | h
        · exact hj_not5'.1 h
        · exact hj_not5'.2.1 h
        · exact hj_not5'.2.2.1 h
        · exact hj_not5'.2.2.2.1 h
        · exact hj_not5'.2.2.2.2 h
        · exact hUj.symm h
    have hx_deg1 : F₁.degree md.x = 2 := by
      have hnoH : ∀ u ∈ P2, ¬ H.Adj md.x u := by
        intro u huP hxu
        have hu_in : u ∈ H.neighborFinset md.x := (SimpleGraph.mem_neighborFinset H md.x u).mpr hxu
        rw [md.hnb_xH] at hu_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
        simp only [P2, Finset.mem_insert, Finset.mem_singleton] at huP
        rcases huP with rfl | rfl
        · rcases hu_in with h | h | h
          · exact hw_not5'.2.1 h
          · exact hw_not5'.2.2.2.1 h
          · exact md.hcol_xr (md.hcol_mx.symm.trans (h ▸ hcol_w))
        · rcases hu_in with h | h | h
          · exact hj_not5'.2.1 h
          · exact hj_not5'.2.2.2.1 h
          · exact hnot.1 h
      exact (switchCut_F_degree_unchanged (hdisj_S6 md.x (by simp [S6])) hnoH).2.trans
        md.hmid.2.2.2.2.1
    have hy_deg1 : F₁.degree md.y = 2 := by
      have hnoH : ∀ u ∈ P2, ¬ H.Adj md.y u := by
        intro u huP hyu
        have hu_in : u ∈ H.neighborFinset md.y := (SimpleGraph.mem_neighborFinset H md.y u).mpr hyu
        rw [md.hnb_yH] at hu_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
        simp only [P2, Finset.mem_insert, Finset.mem_singleton] at huP
        rcases huP with rfl | rfl
        · rcases hu_in with h | h | h
          · exact hw_not5'.2.1 h
          · exact hw_not5'.2.2.2.2 h
          · exact md.hcol_xr (md.hcol_my.symm.trans (h ▸ hcol_w))
        · rcases hu_in with h | h | h
          · exact hj_not5'.2.1 h
          · exact hj_not5'.2.2.2.2 h
          · exact hnot.2 h
      exact (switchCut_F_degree_unchanged (hdisj_S6 md.y (by simp [S6])) hnoH).2.trans
        md.hmid.2.2.2.2.2.2.1
    have hU_deg1 : F₁.degree U = 2 := by
      have hdeg := switchCut_F_degree_notMem H c P2 (hdisj_S6 U (by simp [S6]))
      have hN0U : N.neighborFinset U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz; exact high_no_N_adj ctx hUF ((SimpleGraph.mem_neighborFinset N _ _).mp hz)
      have hFU_sdiff : F.neighborFinset U \ P2 = {md.a, md.b} := by
        rw [hnb_UF]; ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hzP⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hzP (by simp [P2])).elim
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hdisj_S6 md.a (by simp [S6])⟩
          · exact ⟨Or.inr (Or.inl rfl), hdisj_S6 md.b (by simp [S6])⟩
      change F₁.degree U = (F.neighborFinset U \ P2).card + (N.neighborFinset U ∩ P2).card at hdeg
      rw [hdeg, hFU_sdiff, hN0U, Finset.empty_inter, Finset.card_empty, add_zero,
        Finset.card_pair md.hab]
    have hsum_sl : ∑ v ∈ S6, switchSlack H c₁ v ≤ 11 := by
      rw [Finset.sum_insert (by simp [hxr_ne, hxy, hxa_ne, hxb_ne, hUx.symm]),
        Finset.sum_insert (by simp [hry_ne, md.har.symm, md.hbr.symm, hUr.symm]),
        Finset.sum_insert (by simp [hya_ne, hyb_ne, hUy.symm]),
        Finset.sum_insert (by simp [md.hab, hUa.symm]),
        Finset.sum_pair hUb.symm]
      have s1 := (low_cubic_Ndeg md.hmid.2.2.1 hx_deg1).2
      have s2 := (port_Fdeg_Ndeg ctx hmax₁ md.hmid.2.1).2.2
      have s3 := (low_cubic_Ndeg md.hmid.2.2.2.1 hy_deg1).2
      have s4 := switchSlack_le_three ctx c₁ md.a
      have s5 := switchSlack_le_three ctx c₁ md.b
      have s6 := (low_cubic_Ndeg (high_is_cubic ctx hUF).1 hU_deg1).2
      omega
    have hF_ge : 12 ≤ 2 * edgeCountIn (crossingGraph H c₁) S6 := by
      rw [two_mul_edgeCountIn (crossingGraph H c₁) S6]
      rw [Finset.sum_insert (by simp [hxr_ne, hxy, hxa_ne, hxb_ne, hUx.symm]),
        Finset.sum_insert (by simp [hry_ne, md.har.symm, md.hbr.symm, hUr.symm]),
        Finset.sum_insert (by simp [hya_ne, hyb_ne, hUy.symm]),
        Finset.sum_insert (by simp [md.hab, hUa.symm]),
        Finset.sum_pair hUb.symm]
      have hpair : ∀ (v w₁ w₂ : V), v ∈ S6 → w₁ ≠ w₂ → F.Adj v w₁ → F.Adj v w₂ →
          w₁ ∈ S6 → w₂ ∈ S6 → 2 ≤ ((crossingGraph H c₁).neighborFinset v ∩ S6).card := by
        intro v w₁ w₂ hvS hne h1 h2 hm1 hm2
        have h1' : F₁.Adj v w₁ := (switchCut_F_adj_of_both_notMem (hdisj_S6 v hvS) (hdisj_S6 w₁ hm1)).mpr h1
        have h2' : F₁.Adj v w₂ := (switchCut_F_adj_of_both_notMem (hdisj_S6 v hvS) (hdisj_S6 w₂ hm2)).mpr h2
        calc 2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hne).symm
          _ ≤ ((crossingGraph H c₁).neighborFinset v ∩ S6).card := card_inter_ge_of_subset
              (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption)
              (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption)
      have hxS : md.x ∈ S6 := by simp [S6]
      have hrS : r ∈ S6 := by simp [S6]
      have hyS : md.y ∈ S6 := by simp [S6]
      have haS : md.a ∈ S6 := by simp [S6]
      have hbS : md.b ∈ S6 := by simp [S6]
      have hUS : U ∈ S6 := by simp [S6]
      have cx := hpair md.x r md.a hxS md.har.symm hxr md.hxa hrS haS
      have cr := hpair r md.x md.y hrS hxy hxr.symm hry hxS hyS
      have cy := hpair md.y r md.b hyS md.hbr.symm hry.symm md.hyb hrS hbS
      have ca := hpair md.a md.x U haS hUx.symm md.hxa.symm haU hxS hUS
      have cb := hpair md.b md.y U hbS hUy.symm md.hyb.symm hbU hyS hUS
      have cU := hpair U md.a md.b hUS md.hab haU.symm hbU.symm haS hbS
      omega
    have hN0 : edgeCountIn (noncrossingGraph H c₁) S6 = 0 := by
      apply edgeCountIn_eq_zero_of_indep
      have hnotxy : ¬ H.Adj md.x md.y := not_adj_of_cliqueFree_three ctx.htf hxr.1 hry.1
      intro u hu v hv hadj1
      have hadj : N.Adj u v :=
        (switchCut_N_adj_of_both_notMem (hdisj_S6 u hu) (hdisj_S6 v hv)).mp hadj1
      have hred : ∀ {z₁ z₂ : V}, z₁ ∈ S6 → N.Adj z₁ z₂ → z₁ = md.x ∨ z₁ = md.y := by
        intro z₁ z₂ hz₁ hN
        simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hz₁
        rcases hz₁ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (port_no_N_adj ctx hmax md.hmid.2.1 hN).elim
        · exact Or.inr rfl
        · exact (high_no_N_adj ctx md.ha_hi hN).elim
        · exact (high_no_N_adj ctx md.hb_hi hN).elim
        · exact (high_no_N_adj ctx hUF hN).elim
      rcases hred hu hadj with rfl | rfl <;> rcases hred hv hadj.symm with rfl | rfl
      · exact N.loopless.irrefl _ hadj
      · exact hnotxy hadj.1
      · exact hnotxy hadj.1.symm
      · exact N.loopless.irrefl _ hadj
    have hloss := isMaxCut_switchLoss_nonneg hmax₁ S6
    rw [hN0] at hloss
    omega
  -- Step 2B.3: Wlog `j = md.mx` (handle symmetrically via `hmain`)
  have hmain : ∀ (m : MiddleData H c r),
      F.Adj m.a U → F.Adj m.b U →
      H.neighborFinset U = {m.a, m.b, w} →
      w ∉ ({m.x, r, m.y, m.a, m.b} : Finset V) →
      j ∉ ({m.x, r, m.y, m.a, m.b} : Finset V) →
      j = m.mx → False := by
    intro m hmaU hmbU hmnb_UH hmw5 hmj5 hjmx
    have hmw5' := hmw5
    have hmj5' := hmj5
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmw5' hmj5'
    have hmwx : w ≠ m.x := hmw5'.1
    have hmwr : w ≠ r := hmw5'.2.1
    have hmwy : w ≠ m.y := hmw5'.2.2.1
    have hmwa : w ≠ m.a := hmw5'.2.2.2.1
    have hmwb : w ≠ m.b := hmw5'.2.2.2.2
    have hmjx : j ≠ m.x := hmj5'.1
    have hmjr : j ≠ r := hmj5'.2.1
    have hmjy : j ≠ m.y := hmj5'.2.2.1
    have hmja : j ≠ m.a := hmj5'.2.2.2.1
    have hmjb : j ≠ m.b := hmj5'.2.2.2.2
    have hU_notP : U ∉ P2 := by simp [P2, hwU.symm, hUj]
    have hx_notP : m.x ∉ P2 := by simp [P2, hmwx.symm, hmjx.symm]
    have hr_notP : r ∉ P2 := by simp [P2, hmwr.symm, hmjr.symm]
    have hy_notP : m.y ∉ P2 := by simp [P2, hmwy.symm, hmjy.symm]
    have ha_notP : m.a ∉ P2 := by simp [P2, hmwa.symm, hmja.symm]
    have hb_notP : m.b ∉ P2 := by simp [P2, hmwb.symm, hmjb.symm]
    obtain ⟨mw, hmw, hnb_wN⟩ := exists_unique_neighbor_of_deg_one (low_cubic_Ndeg hw3 hwF).1
    obtain ⟨h, hhw, hjh, hnb_jF⟩ := exists_other_neighbor_of_deg_two hjF hwj.symm
    have hcol_h : c h = c r := bool_eq_of_ne_ne hjh.2.symm (hcol_j ▸ md.hcol_xr)
    have hmw_ne_j : mw ≠ j := fun heq => hwj.2 (hmw.2.trans (heq ▸ rfl))
    have hmw_notP : mw ∉ P2 := by simp [P2, N.ne_of_adj hmw.symm, hmw_ne_j]
    have hh_notP : h ∉ P2 := by simp [P2, hhw, F.ne_of_adj hjh.symm]
    have hnb_wF : F.neighborFinset w = {U, j} := neighborFinset_eq_pair hwF hUj hUw.symm hwj
    have hmw_ne_U : mw ≠ U := fun heq => md.hcol_xr (hcol_U.symm.trans (heq ▸ hmw.2.symm.trans hcol_w))
    have hnb_wH : H.neighborFinset w = {U, j, mw} :=
      neighborFinset_eq_triple hw3 hUj hmw_ne_U.symm hmw_ne_j.symm hUw.1.symm hwj.1 hmw.1
    have hnb_jH : H.neighborFinset j = {w, h, m.x} :=
      neighborFinset_eq_triple hj3 hhw.symm hmwx
        (fun heq => m.hcol_xr (by rw [← heq]; exact hcol_h))
        hwj.1.symm hjh.1 (hjmx ▸ m.hmx.1.symm)
    -- `h ≠ mw` (triangle `w-j-mw`), `h ≠ m.a` (triangle `x-a-j`)
    have hh_ne_mw : h ≠ mw := fun heq =>
      not_adj_of_cliqueFree_three ctx.htf hwj.1.symm hmw.1 (heq ▸ hjh.1)
    have hh_ne_a : h ≠ m.a := fun heq =>
      not_adj_of_cliqueFree_three ctx.htf m.hxa.1.symm (hjmx ▸ m.hmx.1) (heq ▸ hjh.1.symm)
    -- `F.degree h = 3`, `F₁.degree h = 2`, `N₁.Adj j h`
    have hdeg_h1 : F.degree h = 3 ∧ F₁.degree h = 2 ∧ N₁.Adj j h := by
      have hdeg := switchCut_F_degree_notMem H c P2 hh_notP
      have hNh_empty : N.neighborFinset h ∩ P2 = ∅ := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
          iff_false, not_and]
        intro hhz hzP
        simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hzP
        rcases hzP with rfl | rfl
        · exact hh_ne_mw (maxCut_noncrossing_matching ctx.hsub hmax hhz.symm hmw)
        · exact hjh.2 (hhz.2.symm)
      rw [hNh_empty, Finset.card_empty, add_zero] at hdeg
      have h1le : 1 ≤ (F.neighborFinset h ∩ P2).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr hjh.symm, by simp [P2]⟩⟩
      have hsum : (F.neighborFinset h \ P2).card + (F.neighborFinset h ∩ P2).card = F.degree h := by
        rw [Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree]
      have hle3 : F.degree h ≤ 3 := by
        have h1 : F.degree h + N.degree h = H.degree h := degree_crossing_add_noncrossing H c h
        have := ctx.hsub h; omega
      have hge2 : 2 ≤ F₁.degree h := ctx.hnoleaf c₁ hmax₁ h
      change F₁.degree h = (F.neighborFinset h \ P2).card at hdeg
      exact ⟨by omega, by omega, (switchCut_N_adj_of_mem_notMem (by simp [P2]) hh_notP).mpr hjh⟩
    obtain ⟨hhF, hhF₁, hjhN₁⟩ := hdeg_h1
    -- `h ≠ m.b` (else `r - m.y - m.b` is a `2-3-3` low triple in `F₁`!)
    have hh_ne_b : h ≠ m.b := by
      intro heq
      have hrF₁ : F₁.degree r = 2 := (port_Fdeg_Ndeg ctx hmax₁ m.hmid.2.1).1
      have hy_noP : ∀ u ∈ P2, ¬ H.Adj m.y u := by
        intro u huP hyu
        have hu_in : u ∈ H.neighborFinset m.y := (SimpleGraph.mem_neighborFinset H m.y u).mpr hyu
        rw [m.hnb_yH] at hu_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
        simp only [P2, Finset.mem_insert, Finset.mem_singleton] at huP
        rcases huP with rfl | rfl
        · rcases hu_in with h1 | h1 | h1
          · exact hmw5'.2.1 h1
          · exact hmw5'.2.2.2.2 h1
          · exact m.hcol_xr (m.hcol_my.symm.trans (h1 ▸ hcol_w))
        · rcases hu_in with h1 | h1 | h1
          · exact hmj5'.2.1 h1
          · exact hmj5'.2.2.2.2 h1
          · exact m.hmxmy (hjmx.symm.trans h1)
      have hyF₁ : F₁.degree m.y = 2 :=
        (switchCut_F_degree_unchanged hy_notP hy_noP).2.trans m.hmid.2.2.2.2.2.2.1
      have hbF₁ : F₁.degree m.b = 2 := heq ▸ hhF₁
      have hry₁ : F₁.Adj r m.y :=
        (switchCut_F_adj_of_both_notMem hr_notP hy_notP).mpr m.hmid.2.2.2.2.2.2.2.2
      have hyb₁ : F₁.Adj m.y m.b :=
        (switchCut_F_adj_of_both_notMem hy_notP hb_notP).mpr m.hyb
      have htp := maxCut_noleaf_triple_type ctx.htf ctx.hdeg ctx.hports_indep' ctx.hnoleaf hmax₁
        m.hbr.symm hry₁ hyb₁ hrF₁ hyF₁ hbF₁
      have h1 := m.hmid.2.1; have h2 := m.hmid.2.2.2.1; have h3 := m.hb_cub
      rcases htp with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
    -- Compute `F₁`-neighborhoods and degrees of `w, j, U, m.x, mw, m.a, m.b`
    have hw_nb₁ : F₁.neighborFinset w = {j, mw} := by
      obtain ⟨heq, _⟩ := switchCut_F_neighborFinset_mem H c P2 (by simp [P2] : w ∈ P2)
      change F₁.neighborFinset w = (F.neighborFinset w ∩ P2) ∪ (N.neighborFinset w \ P2) at heq
      rw [heq, hnb_wF, hnb_wN]
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (⟨rfl | rfl, hzP⟩ | ⟨rfl, _⟩)
        · exact (hU_notP hzP).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl ⟨Or.inr rfl, by simp [P2]⟩
        · exact Or.inr ⟨rfl, hmw_notP⟩
    have hj_nb₁ : F₁.neighborFinset j = {w, m.x} := by
      obtain ⟨heq, _⟩ := switchCut_F_neighborFinset_mem H c P2 (by simp [P2] : j ∈ P2)
      have hNj : N.neighborFinset j = {m.x} := by
        obtain ⟨z, hz, hzeq⟩ := exists_unique_neighbor_of_deg_one (low_cubic_Ndeg hj3 hjF).1
        have : z = m.x := maxCut_noncrossing_matching ctx.hsub hmax hz (hjmx ▸ m.hmx.symm)
        exact this ▸ hzeq
      change F₁.neighborFinset j = (F.neighborFinset j ∩ P2) ∪ (N.neighborFinset j \ P2) at heq
      rw [heq, hnb_jF, hNj]
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (⟨rfl | rfl, hzP⟩ | ⟨rfl, _⟩)
        · exact Or.inl rfl
        · exact (hh_notP hzP).elim
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl ⟨Or.inl rfl, by simp [P2]⟩
        · exact Or.inr ⟨rfl, hx_notP⟩
    have hU_nb₁ : F₁.neighborFinset U = {m.a, m.b} := by
      obtain ⟨heq, _⟩ := switchCut_F_neighborFinset_notMem H c P2 hU_notP
      have hN0U : N.neighborFinset U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz; exact high_no_N_adj ctx hUF ((SimpleGraph.mem_neighborFinset N _ _).mp hz)
      have hmnb_UF : F.neighborFinset U = {m.a, m.b, w} :=
        (high_neighborFinset_eq ctx hUF).symm.trans hmnb_UH
      change F₁.neighborFinset U = (F.neighborFinset U \ P2) ∪ (N.neighborFinset U ∩ P2) at heq
      rw [heq, hN0U, Finset.empty_inter, Finset.union_empty, hmnb_UF]
      ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hzP⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hzP (by simp [P2])).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, ha_notP⟩
        · exact ⟨Or.inr (Or.inl rfl), hb_notP⟩
    have hxF₁ : F₁.degree m.x = 3 := by
      have hdeg := switchCut_F_degree_notMem H c P2 hx_notP
      have hFx_sdiff : F.neighborFinset m.x \ P2 = {r, m.a} := by
        rw [m.hnb_xF]; ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, _⟩; exact h1
        · rintro (rfl | rfl); exact ⟨Or.inl rfl, hr_notP⟩; exact ⟨Or.inr rfl, ha_notP⟩
      have hNx_inter : N.neighborFinset m.x ∩ P2 = {j} := by
        have hNx : N.neighborFinset m.x = {j} := by
          obtain ⟨z, hz, hzeq⟩ :=
            exists_unique_neighbor_of_deg_one (low_cubic_Ndeg m.hmid.2.2.1 m.hmid.2.2.2.2.1).1
          have : z = j := (maxCut_noncrossing_matching ctx.hsub hmax hz m.hmx).trans hjmx.symm
          exact this ▸ hzeq
        rw [hNx]; ext z; simp [P2]
      change F₁.degree m.x = (F.neighborFinset m.x \ P2).card + (N.neighborFinset m.x ∩ P2).card at hdeg
      rw [hdeg, hFx_sdiff, hNx_inter, Finset.card_pair m.har.symm, Finset.card_singleton]
    have hmwF₁ : F₁.degree mw = 3 := by
      have hdeg := switchCut_F_degree_notMem H c P2 hmw_notP
      have hmwF : F.degree mw = 2 := (N_adj_props ctx hmax hmw).2.2.2.1
      have hFmw_sdiff : F.neighborFinset mw \ P2 = F.neighborFinset mw := by
        ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
        intro hmz hzP
        simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hzP
        rcases hzP with rfl | rfl
        · exact hmz.2 hmw.2.symm
        · exact not_adj_of_cliqueFree_three ctx.htf hmw.1.symm hwj.1 hmz.1
      have hNmw_inter : N.neighborFinset mw ∩ P2 = {w} := by
        have hNmw : N.neighborFinset mw = {w} := by
          obtain ⟨z, hz, hzeq⟩ := exists_unique_neighbor_of_deg_one (N_adj_props ctx hmax hmw).2.2.2.2.2.1
          have : z = w := maxCut_noncrossing_matching ctx.hsub hmax hz hmw.symm
          exact this ▸ hzeq
        rw [hNmw]; ext z; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert, P2]; exact ⟨fun h => h.1, fun h => ⟨h, Or.inl h⟩⟩
      change F₁.degree mw = (F.neighborFinset mw \ P2).card + (N.neighborFinset mw ∩ P2).card at hdeg
      rw [hdeg, hFmw_sdiff, SimpleGraph.card_neighborFinset_eq_degree, hmwF, hNmw_inter,
        Finset.card_singleton]
    have haF₁ : F₁.degree m.a = 3 := by
      have hnoH : ∀ u ∈ P2, ¬ H.Adj m.a u := by
        intro u huP hau
        simp only [P2, Finset.mem_insert, Finset.mem_singleton] at huP
        rcases huP with rfl | rfl
        · exact not_adj_of_cliqueFree_three ctx.htf hmaU.1 hUw.1 hau
        · exact not_adj_of_cliqueFree_three ctx.htf m.hxa.1.symm (hjmx ▸ m.hmx.1) hau
      exact (switchCut_F_degree_unchanged ha_notP hnoH).2.trans m.ha_hi
    have hnew_low₁ : ∀ v : V, v ∉ P2 → F₁.degree v = 2 → F.degree v ≠ 2 → v = U ∨ v = h := by
      intro v hvP hvF₁ hvF
      by_contra hnot
      push Not at hnot
      have hnoH : ∀ u ∈ P2, ¬ H.Adj v u := by
        intro u huP hvu
        have hv_in : v ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u v).mpr hvu.symm
        simp only [P2, Finset.mem_insert, Finset.mem_singleton] at huP
        rcases huP with rfl | rfl
        · rw [hnb_wH] at hv_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
          rcases hv_in with rfl | rfl | rfl
          · exact hnot.1 rfl
          · exact hvP (by simp [P2])
          · omega
        · rw [hnb_jH] at hv_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
          rcases hv_in with rfl | rfl | rfl
          · exact hvP (by simp [P2])
          · exact hnot.2 rfl
          · omega
      have heq : F₁.degree v = F.degree v := (switchCut_F_degree_unchanged hvP hnoH).2
      omega
    -- Any cubic neighbor of a port in `F₁` is not in `{w, j, U}`
    have hnot_wjU : ∀ (p u : V), H.degree p = 2 → F₁.Adj p u → u ∉ ({w, j, U} : Finset V) := by
      intro p u hp2 hpu hu3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu3
      rcases hu3 with hu | hu | hu
      · rw [hu] at hpu
        have hp_in : p ∈ F₁.neighborFinset w := (SimpleGraph.mem_neighborFinset F₁ w p).mpr hpu.symm
        rw [hw_nb₁] at hp_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
        rcases hp_in with rfl | rfl
        · omega
        · have := (N_adj_props ctx hmax hmw).2.1; omega
      · rw [hu] at hpu
        have hp_in : p ∈ F₁.neighborFinset j := (SimpleGraph.mem_neighborFinset F₁ j p).mpr hpu.symm
        rw [hj_nb₁] at hp_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
        rcases hp_in with rfl | rfl
        · omega
        · have := m.hmid.2.2.1; omega
      · rw [hu] at hpu
        have hp_in : p ∈ F₁.neighborFinset U := (SimpleGraph.mem_neighborFinset F₁ U p).mpr hpu.symm
        rw [hU_nb₁] at hp_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
        rcases hp_in with rfl | rfl
        · have := m.ha_cub; omega
        · have := m.hb_cub; omega
    -- All ports are outside `P2`
    have hport_notP : ∀ p : V, H.degree p = 2 → p ∉ P2 := by
      intro p hp2 hpP
      simp only [P2, Finset.mem_insert, Finset.mem_singleton] at hpP
      rcases hpP with rfl | rfl <;> omega
    -- `r` is not a middle in `c₁`
    have hno_mid_r₁ : ¬ HasMiddleAt H c₁ r := by
      rintro ⟨_, X, Y, hXY, _, _, _, hXF₁, _, hYF₁, hXr₁, hrY₁⟩
      have hx_in : m.x ∈ F₁.neighborFinset r :=
        (SimpleGraph.mem_neighborFinset F₁ r m.x).mpr
          ((switchCut_F_adj_of_both_notMem hr_notP hx_notP).mpr m.hmid.2.2.2.2.2.2.2.1.symm)
      have hnb_r₁ : F₁.neighborFinset r = {X, Y} :=
        neighborFinset_eq_pair (port_Fdeg_Ndeg ctx hmax₁ m.hmid.2.1).1 hXY hXr₁.symm hrY₁
      rw [hnb_r₁] at hx_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
      change F₁.degree X = 2 at hXF₁; change F₁.degree Y = 2 at hYF₁
      rcases hx_in with heq | heq <;> rw [heq] at hxF₁ <;> omega
    -- Show `∃ p₀, H.degree p₀ = 2 ∧ p₀ ≠ r ∧ IsSingleton H c₁ p₀`
    have hcol_h₁ : c₁ h = c r := by simp [c₁, switchCut, hh_notP, hcol_h]
    have hex_sing₁ : ∃ p₀ : V, H.degree p₀ = 2 ∧ p₀ ≠ r ∧ IsSingleton H c₁ p₀ := by
      have hfrom_oriented : ∀ (s' t' : V), H.degree s' = 2 → H.degree t' = 2 →
          r ≠ s' → r ≠ t' → s' ≠ t' →
          (∀ p : V, H.degree p = 2 → p = r ∨ p = s' ∨ p = t') →
          (c t' = c r ∨ ((∀ z : V, H.Adj s' z → ¬ H.Adj t' z) ∧
            ∀ z : V, F.Adj t' z → F.degree z = 3)) →
          IsSingleton H c₁ s' := by
        intro s' t' hs'2 ht'2 hrs' hrt' hst' hall' hcond'
        have ht'_notP := hport_notP t' ht'2
        have hnoend₁ : ¬ HasEndport H c₁ := by
          rintro ⟨p, u, q, hpq, hp2, hu3, hq2, _, huF₁, _, hpu₁, huq₁⟩
          have hpr : p ≠ r := fun heq =>
            middle_port_no_shared_neighbor ctx hmax hsing.2.2.1 hq2 (heq ▸ hpq.symm)
              (heq ▸ hpu₁.1) huq₁.1.symm
          have hqr : q ≠ r := fun heq =>
            middle_port_no_shared_neighbor ctx hmax hsing.2.2.1 hp2 (heq ▸ hpq)
              (heq ▸ huq₁.1.symm) hpu₁.1
          have hst_adj : H.Adj s' u ∧ H.Adj t' u := by
            rcases hall' p hp2 with rfl | rfl | rfl
            · exact (hpr rfl).elim
            · rcases hall' q hq2 with rfl | rfl | rfl
              · exact (hqr rfl).elim
              · exact (hpq rfl).elim
              · exact ⟨hpu₁.1, huq₁.1.symm⟩
            · rcases hall' q hq2 with rfl | rfl | rfl
              · exact (hqr rfl).elim
              · exact ⟨huq₁.1.symm, hpu₁.1⟩
              · exact (hpq rfl).elim
          rcases hcond' with hct' | ⟨hdisj_st, _⟩
          · have hu_not3 := hnot_wjU p u hp2 hpu₁
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not3
            have hu_notP : u ∉ P2 := by simp [P2, hu_not3.1, hu_not3.2.1]
            have huF2 : F.degree u = 2 := by
              by_contra hne
              rcases hnew_low₁ u hu_notP huF₁ hne with hu | hu
              · exact hu_not3.2.2 hu
              · rw [hu] at hpu₁ huq₁
                have ht'u₁ : F₁.Adj t' h := by
                  rcases hall' p hp2 with rfl | rfl | rfl
                  · exact (hpr rfl).elim
                  · rcases hall' q hq2 with rfl | rfl | rfl
                    · exact (hqr rfl).elim
                    · exact (hpq rfl).elim
                    · exact huq₁.symm
                  · exact hpu₁
                have hct'₁ : c₁ t' = c r := by simp [c₁, switchCut, ht'_notP, hct']
                exact ht'u₁.2 (hct'₁.trans hcol_h₁.symm)
            exact hsing.2.1 ⟨p, u, q, hpq, hp2, hu3, hq2,
              (port_Fdeg_Ndeg ctx hmax hp2).1, huF2, (port_Fdeg_Ndeg ctx hmax hq2).1,
              (switchCut_F_adj_of_both_notMem (hport_notP p hp2) hu_notP).mp hpu₁,
              (switchCut_F_adj_of_both_notMem hu_notP (hport_notP q hq2)).mp huq₁⟩
          · exact hdisj_st u hst_adj.1 hst_adj.2
        have hno_mid_t'₁ : ¬ HasMiddleAt H c₁ t' := by
          rintro ⟨_, X, Y, hXY, _, hX3, hY3, hXF₁, _, hYF₁, hXt₁, htY₁⟩
          have hX_not3 := hnot_wjU t' X ht'2 hXt₁.symm
          have hY_not3 := hnot_wjU t' Y ht'2 htY₁
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hX_not3 hY_not3
          have hX_notP : X ∉ P2 := by simp [P2, hX_not3.1, hX_not3.2.1]
          have hY_notP : Y ∉ P2 := by simp [P2, hY_not3.1, hY_not3.2.1]
          have hXt : F.Adj X t' := (switchCut_F_adj_of_both_notMem hX_notP ht'_notP).mp hXt₁
          have htY : F.Adj t' Y := (switchCut_F_adj_of_both_notMem ht'_notP hY_notP).mp htY₁
          rcases hcond' with hct' | ⟨_, ht'_hi⟩
          · have hct'₁ : c₁ t' = c r := by simp [c₁, switchCut, ht'_notP, hct']
            have hXF2 : F.degree X = 2 := by
              by_contra hne
              rcases hnew_low₁ X hX_notP hXF₁ hne with rfl | rfl
              · exact hX_not3.2.2 rfl
              · exact hXt₁.2 (hcol_h₁.trans hct'₁.symm)
            have hYF2 : F.degree Y = 2 := by
              by_contra hne
              rcases hnew_low₁ Y hY_notP hYF₁ hne with rfl | rfl
              · exact hY_not3.2.2 rfl
              · exact htY₁.2 (hct'₁.trans hcol_h₁.symm)
            exact hsing.2.2.2 t' ht'2 hrt'.symm ⟨ht'2, X, Y, hXY, ht'2, hX3, hY3, hXF2,
              (port_Fdeg_Ndeg ctx hmax ht'2).1, hYF2, hXt, htY⟩
          · have hX_hi : F.degree X = 3 := ht'_hi X hXt.symm
            have hY_hi : F.degree Y = 3 := ht'_hi Y htY
            have hXh : X = h := by
              rcases hnew_low₁ X hX_notP hXF₁ (by omega) with rfl | rfl
              · exact (hX_not3.2.2 rfl).elim
              · rfl
            have hYh : Y = h := by
              rcases hnew_low₁ Y hY_notP hYF₁ (by omega) with rfl | rfl
              · exact (hY_not3.2.2 rfl).elim
              · rfl
            exact hXY (hXh.trans hYh.symm)
        have huniq₁ : ∀ p : V, H.degree p = 2 → p ≠ s' → ¬ HasMiddleAt H c₁ p := by
          intro p hp2 hps'
          rcases hall' p hp2 with rfl | rfl | rfl
          · exact hno_mid_r₁
          · exact (hps' rfl).elim
          · exact hno_mid_t'₁
        obtain ⟨X₀, w₀, Y₀, hmid0⟩ := ctx.hmin_mu1 c₁ hmax₁ hnoend₁
        have hw0s : w₀ = s' := by
          by_contra hne
          exact huniq₁ w₀ hmid0.2.1 hne ⟨hmid0.2.1, X₀, Y₀, hmid0⟩
        exact ⟨hmax₁, hnoend₁, ⟨hs'2, X₀, Y₀, hw0s ▸ hmid0⟩, huniq₁⟩
      rcases hcond with (hcs | hct) | hcond2
      · exact ⟨t, ht2, hrt.symm, hfrom_oriented t s ht2 hs2 hrt hrs hst.symm
          (fun p hp => by rcases hall_ports p hp with h1 | h1 | h1; exact Or.inl h1; exact Or.inr (Or.inr h1); exact Or.inr (Or.inl h1)) (Or.inl hcs)⟩
      · exact ⟨s, hs2, hrs.symm, hfrom_oriented s t hs2 ht2 hrs hrt hst hall_ports (Or.inl hct)⟩
      · exact ⟨s, hs2, hrs.symm, hfrom_oriented s t hs2 ht2 hrs hrt hst hall_ports (Or.inr hcond2)⟩
    obtain ⟨p₀, hp₀2, hp₀r, hsing₁⟩ := hex_sing₁
    obtain ⟨mp⟩ := exists_middleData_of_hasMiddleAt ctx hmax₁ hsing₁.2.2.1
    -- Normalize so `mp'.x = h`
    have hmp_uses_h : mp.x = h ∨ mp.y = h := by
      have hX_not3 := hnot_wjU p₀ mp.x hp₀2 mp.hmid.2.2.2.2.2.2.2.1.symm
      have hY_not3 := hnot_wjU p₀ mp.y hp₀2 mp.hmid.2.2.2.2.2.2.2.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hX_not3 hY_not3
      have hX_notP : mp.x ∉ P2 := by simp [P2, hX_not3.1, hX_not3.2.1]
      have hY_notP : mp.y ∉ P2 := by simp [P2, hY_not3.1, hY_not3.2.1]
      by_cases hx2 : F.degree mp.x = 2
      · by_cases hy2 : F.degree mp.y = 2
        · exfalso
          exact hsing.2.2.2 p₀ hp₀2 hp₀r ⟨hp₀2, mp.x, mp.y, mp.hmid.1, hp₀2,
            mp.hmid.2.2.1, mp.hmid.2.2.2.1, hx2, (port_Fdeg_Ndeg ctx hmax hp₀2).1, hy2,
            (switchCut_F_adj_of_both_notMem hX_notP (hport_notP p₀ hp₀2)).mp mp.hmid.2.2.2.2.2.2.2.1,
            (switchCut_F_adj_of_both_notMem (hport_notP p₀ hp₀2) hY_notP).mp mp.hmid.2.2.2.2.2.2.2.2⟩
        · rcases hnew_low₁ mp.y hY_notP mp.hmid.2.2.2.2.2.2.1 hy2 with h1 | h1
          · exact (hY_not3.2.2 h1).elim
          · exact Or.inr h1
      · rcases hnew_low₁ mp.x hX_notP mp.hmid.2.2.2.2.1 hx2 with h1 | h1
        · exact (hX_not3.2.2 h1).elim
        · exact Or.inl h1
    have hmp_h : ∃ mp' : MiddleData H c₁ p₀, mp'.x = h := by
      rcases hmp_uses_h with h1 | h1
      · exact ⟨mp, h1⟩
      · exact ⟨mp.swap, h1⟩
    obtain ⟨mp', hmp'x⟩ := hmp_h
    have hmp'_mx : mp'.mx = j :=
      maxCut_noncrossing_matching ctx.hsub hmax₁ mp'.hmx (hmp'x ▸ hjhN₁.symm)
    -- Flip `{mp'.x, p₀, mp'.y}` in `c₁` -> common high neighbor `Z` of `{j, mp'.my}` in `F₂`
    obtain ⟨Z, hZ3, hjZ, hmyZ⟩ := singleton_flip_common_high ctx hsing₁ mp'
    obtain ⟨_, hmid₂, _, _, _, _, _, _, _, _, _⟩ := switch_middle_basic ctx hmax₁ mp'
    rw [hmp'_mx] at hjZ
    have hZ_in : Z ∈ H.neighborFinset j := (SimpleGraph.mem_neighborFinset H j Z).mpr hjZ.1
    rw [hnb_jH] at hZ_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ_in
    rcases hZ_in with hZw | rfl | rfl
    · -- `Z = w`: impossible since `w`'s unique `N₁`-mate is `U ∉ {mp'.x, p₀, mp'.y}`, so `F₂.degree w ≤ 2`
      rw [hZw] at hZ3
      let W₁ : Finset V := {mp'.x, p₀, mp'.y}
      have hw_notW₁ : w ∉ W₁ := by
        simp only [W₁, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hmp'x.symm ▸ hhw.symm, fun heq => by rw [heq] at hw3; omega, fun heq => ?_⟩
        have h1 := hnot_wjU p₀ mp'.y hp₀2 mp'.hmid.2.2.2.2.2.2.2.2
        exact h1 (by simp [heq])
      have hU_notW₁ : U ∉ W₁ := by
        simp only [W₁, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hmp'x.symm ▸ fun heq => md.hcol_xr (hcol_U.symm.trans (heq ▸ hcol_h)),
          fun heq => by have := (high_is_cubic ctx hUF).1; rw [heq] at this; omega, fun heq => ?_⟩
        have h1 := hnot_wjU p₀ mp'.y hp₀2 mp'.hmid.2.2.2.2.2.2.2.2
        exact h1 (by simp [heq])
      have hwF₁ : F₁.degree w = 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hw_nb₁, Finset.card_pair hmw_ne_j.symm]
      have hwU_N₁ : N₁.Adj w U := (switchCut_N_adj_of_mem_notMem (by simp [P2]) hU_notP).mpr hUw.symm
      have hNw₁ : N₁.neighborFinset w = {U} := by
        obtain ⟨z, hz, hzeq⟩ := exists_unique_neighbor_of_deg_one (low_cubic_Ndeg hw3 hwF₁).1
        have : z = U := maxCut_noncrossing_matching ctx.hsub hmax₁ hz hwU_N₁
        exact this ▸ hzeq
      have hNw_inter : N₁.neighborFinset w ∩ W₁ = ∅ := by
        rw [hNw₁]; ext z; simp; intro rfl; exact hU_notW₁
      have hdeg_w₂ := switchCut_F_degree_notMem H c₁ W₁ hw_notW₁
      change (crossingGraph H (switchCut c₁ W₁)).degree w =
        (F₁.neighborFinset w \ W₁).card + (N₁.neighborFinset w ∩ W₁).card at hdeg_w₂
      rw [hNw_inter, Finset.card_empty, add_zero] at hdeg_w₂
      have hle2 : (F₁.neighborFinset w \ W₁).card ≤ 2 := by
        calc (F₁.neighborFinset w \ W₁).card ≤ (F₁.neighborFinset w).card :=
              Finset.card_le_card Finset.sdiff_subset
          _ = 2 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hwF₁]
      change (crossingGraph H (switchCut c₁ W₁)).degree w = 3 at hZ3
      omega
    · -- `Z = h = mp'.x`: impossible since `F₂.degree mp'.x = 2`
      have h1 := hmid₂.2.2.2.2.1; rw [hmp'x] at h1 hZ3; omega
    · -- `Z = m.x`: `mp'.my ∈ H.neighborFinset m.x = {r, m.a, j}` — all three impossible!
      have hmy_in : mp'.my ∈ H.neighborFinset m.x :=
        (SimpleGraph.mem_neighborFinset H m.x _).mpr hmyZ.1.symm
      rw [m.hnb_xH] at hmy_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hmy_in
      have hmy_props := N_adj_props ctx hmax₁ mp'.hmy
      rcases hmy_in with heq | heq | heq
      · have h1 := hmy_props.2.1; have h2 := m.hmid.2.1; rw [heq] at h1; omega
      · have h1 : F₁.degree mp'.my = 2 := hmy_props.2.2.2.1; rw [heq] at h1; omega
      · exact mp'.hmxmy (hmp'_mx.trans (hjmx.trans heq.symm))
  rcases hj_mate with h1 | h1
  · exact hmain md haU hbU hnb_UH hw_not5 hj_not5 h1
  · exact hmain md.swap hbU haU
      (by
        rw [hnb_UH]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl),
               fun h => by rcases h with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)⟩)
      (by
        simp only [MiddleData.swap, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hw_not5'.2.2.1, hw_not5'.2.1, hw_not5'.1, hw_not5'.2.2.2.2, hw_not5'.2.2.2.1⟩)
      (by
        simp only [MiddleData.swap, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hj_not5'.2.2.1, hj_not5'.2.1, hj_not5'.1, hj_not5'.2.2.2.2, hj_not5'.2.2.2.1⟩)
      h1

/-! ## Section 4: Step 3 — Port-tail exclusion (`P₁₁` patch and double triple quotient) -/

set_option maxHeartbeats 400000 in
/-- Step 3A: Port-tail nonmate exclusion — in a singleton `(c, r)` with port tail `U - t - j`
(`H.degree t = 2`), `j` cannot avoid both mates `md.mx, md.my`. -/
private lemma port_tail_nonmate_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} {r : V} (hsing : IsSingleton H c r) (md : MiddleData H c r)
    {U t j : V}
    (hUF : (crossingGraph H c).degree U = 3)
    (haU : (crossingGraph H c).Adj md.a U) (hbU : (crossingGraph H c).Adj md.b U)
    (hU_uniq : ∀ z : V, (crossingGraph H c).Adj md.a z → (crossingGraph H c).Adj md.b z → z = U)
    (hUt : (crossingGraph H c).Adj U t) (htj : (crossingGraph H c).Adj t j)
    (hUj : U ≠ j)
    (htF : (crossingGraph H c).degree t = 2) (hjF : (crossingGraph H c).degree j = 2)
    (ht_not5 : t ∉ ({md.x, r, md.y, md.a, md.b} : Finset V))
    (hj_not5 : j ∉ ({md.x, r, md.y, md.a, md.b} : Finset V))
    (ht2 : H.degree t = 2)
    (hj_nmx : j ≠ md.mx) (hj_nmy : j ≠ md.my) :
    False := by
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have hmax := hsing.1
  have hnoend := hsing.2.1
  have huniq := hsing.2.2.2
  have hbip : ∀ u v, F.Adj u v → c u ≠ c v := fun _ _ h => h.2
  have hxr := md.hmid.2.2.2.2.2.2.2.1
  have hry := md.hmid.2.2.2.2.2.2.2.2
  have hxy : md.x ≠ md.y := md.hmid.1
  have hxr_ne : md.x ≠ r := F.ne_of_adj hxr
  have hry_ne : r ≠ md.y := F.ne_of_adj hry
  have hxa_ne : md.x ≠ md.a := F.ne_of_adj md.hxa
  have hxb_ne : md.x ≠ md.b := fun h => md.hcol_xr (h ▸ md.hcol_br)
  have hya_ne : md.y ≠ md.a := fun h => md.hcol_xr (md.hcol_xy.trans (h ▸ md.hcol_ar))
  have hyb_ne : md.y ≠ md.b := F.ne_of_adj md.hyb
  have hcol_U : c U = c md.x := bool_eq_of_ne_ne haU.2.symm (md.hcol_ar ▸ md.hcol_xr.symm)
  have hcol_t : c t = c r := bool_eq_of_ne_ne hUt.2.symm (hcol_U ▸ md.hcol_xr)
  have hcol_j : c j = c md.x := bool_eq_of_ne_ne htj.2.symm (hcol_t ▸ md.hcol_xr.symm)
  have hUx : U ≠ md.x := fun h => by
    have h1 : (crossingGraph H c).degree md.x = 2 := md.hmid.2.2.2.2.1; rw [h] at hUF; omega
  have hUy : U ≠ md.y := fun h => by
    have h1 : (crossingGraph H c).degree md.y = 2 := md.hmid.2.2.2.2.2.2.1; rw [h] at hUF; omega
  have hUr : U ≠ r := fun h => md.hcol_xr (hcol_U.symm.trans (congrArg c h))
  have hUa : U ≠ md.a := F.ne_of_adj haU.symm
  have hUb : U ≠ md.b := F.ne_of_adj hbU.symm
  have htU : t ≠ U := F.ne_of_adj hUt.symm
  have htj_ne : t ≠ j := F.ne_of_adj htj
  have ht_not5' := ht_not5
  have hj_not5' := hj_not5
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht_not5' hj_not5'
  have htx : t ≠ md.x := ht_not5'.1
  have htr : t ≠ r := ht_not5'.2.1
  have hty : t ≠ md.y := ht_not5'.2.2.1
  have hta : t ≠ md.a := ht_not5'.2.2.2.1
  have htb : t ≠ md.b := ht_not5'.2.2.2.2
  have hjx : j ≠ md.x := hj_not5'.1
  have hjr : j ≠ r := hj_not5'.2.1
  have hjy : j ≠ md.y := hj_not5'.2.2.1
  have hja : j ≠ md.a := hj_not5'.2.2.2.1
  have hjb : j ≠ md.b := hj_not5'.2.2.2.2
  have hj3 : H.degree j = 3 := by
    rcases ctx.hdeg j with hj2 | hj3
    · exact (ctx.hports_indep' t j ht2 hj2 htj.1).elim
    · exact hj3
  have hnb_UF : F.neighborFinset U = {md.a, md.b, t} :=
    neighborFinset_eq_triple hUF md.hab hta.symm htb.symm haU.symm hbU.symm hUt
  have hnb_UH : H.neighborFinset U = {md.a, md.b, t} :=
    (high_neighborFinset_eq ctx hUF).trans hnb_UF
  have hnb_tF : F.neighborFinset t = {U, j} :=
    neighborFinset_eq_pair htF hUj hUt.symm htj
  have hnb_tH : H.neighborFinset t = {U, j} :=
    (port_neighborFinset_eq ctx hmax ht2).trans hnb_tF
  obtain ⟨h, hht, hjh, hnb_jF⟩ := exists_other_neighbor_of_deg_two hjF htj.symm
  have hcol_h : c h = c r := bool_eq_of_ne_ne hjh.2.symm (hcol_j ▸ md.hcol_xr)
  have hhF : F.degree h = 3 := by
    rcases Fdeg_two_or_three ctx hmax h with hh2 | hh3
    · exfalso
      have htp := maxCut_noleaf_triple_type ctx.htf ctx.hdeg ctx.hports_indep' ctx.hnoleaf hmax
        hht.symm htj hjh htF hjF hh2
      rcases htp with ⟨_, _, _⟩ | ⟨_, _, hh_port⟩
      · omega
      · exact hnoend ⟨t, j, h, hht.symm, ht2, hj3, hh_port, htF, hjF, hh2, htj, hjh⟩
    · exact hh3
  have hh3 : H.degree h = 3 := (high_is_cubic ctx hhF).1
  -- Switch `S8 := {x, r, y, a, b, U, t, j}`
  let S8 : Finset V := {md.x, r, md.y, md.a, md.b, U, t, j}
  let c8 := switchCut c S8
  let F8 := crossingGraph H c8
  have hsum_sl8 : ∑ v ∈ S8, switchSlack H c v = 16 := by
    rw [Finset.sum_insert (by simp [hxr_ne, hxy, hxa_ne, hxb_ne, hUx.symm, htx.symm, hjx.symm]),
      Finset.sum_insert (by simp [hry_ne, md.har.symm, md.hbr.symm, hUr.symm, htr.symm, hjr.symm]),
      Finset.sum_insert (by simp [hya_ne, hyb_ne, hUy.symm, hty.symm, hjy.symm]),
      Finset.sum_insert (by simp [md.hab, hUa.symm, hta.symm, hja.symm]),
      Finset.sum_insert (by simp [hUb.symm, htb.symm, hjb.symm]),
      Finset.sum_insert (by simp [htU.symm, hUj]),
      Finset.sum_pair htj_ne]
    have s1 := (low_cubic_Ndeg md.hmid.2.2.1 md.hmid.2.2.2.2.1).2
    have s2 := (port_Fdeg_Ndeg ctx hmax md.hmid.2.1).2.2
    have s3 := (low_cubic_Ndeg md.hmid.2.2.2.1 md.hmid.2.2.2.2.2.2.1).2
    have s4 := (high_is_cubic ctx md.ha_hi).2.2
    have s5 := (high_is_cubic ctx md.hb_hi).2.2
    have s6 := (high_is_cubic ctx hUF).2.2
    have s7 := (port_Fdeg_Ndeg ctx hmax ht2).2.2
    have s8 := (low_cubic_Ndeg hj3 hjF).2
    omega
  have hpair8 : ∀ (v w₁ w₂ : V), w₁ ≠ w₂ → F.Adj v w₁ → F.Adj v w₂ →
      w₁ ∈ S8 → w₂ ∈ S8 → 2 ≤ ((crossingGraph H c).neighborFinset v ∩ S8).card := by
    intro v w₁ w₂ hne h1 h2 hm1 hm2
    calc 2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hne).symm
      _ ≤ ((crossingGraph H c).neighborFinset v ∩ S8).card := card_inter_ge_of_subset
          (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption)
          (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption)
  have htri8 : ∀ (v w₁ w₂ w₃ : V), w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
      F.Adj v w₁ → F.Adj v w₂ → F.Adj v w₃ →
      w₁ ∈ S8 → w₂ ∈ S8 → w₃ ∈ S8 → 3 ≤ ((crossingGraph H c).neighborFinset v ∩ S8).card := by
    intro v w₁ w₂ w₃ h12 h13 h23 h1 h2 h3 hm1 hm2 hm3
    have h3c : ({w₁, w₂, w₃} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    calc 3 = ({w₁, w₂, w₃} : Finset V).card := h3c.symm
      _ ≤ ((crossingGraph H c).neighborFinset v ∩ S8).card := card_inter_ge_of_subset
          (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl | rfl <;> assumption)
          (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption)
  have hxS8 : md.x ∈ S8 := by simp [S8]
  have hrS8 : r ∈ S8 := by simp [S8]
  have hyS8 : md.y ∈ S8 := by simp [S8]
  have haS8 : md.a ∈ S8 := by simp [S8]
  have hbS8 : md.b ∈ S8 := by simp [S8]
  have hUS8 : U ∈ S8 := by simp [S8]
  have htS8 : t ∈ S8 := by simp [S8]
  have hjS8 : j ∈ S8 := by simp [S8]
  have hF8_sum : 2 * edgeCountIn (crossingGraph H c) S8 =
      ((crossingGraph H c).neighborFinset md.x ∩ S8).card +
      ((crossingGraph H c).neighborFinset r ∩ S8).card +
      ((crossingGraph H c).neighborFinset md.y ∩ S8).card +
      ((crossingGraph H c).neighborFinset md.a ∩ S8).card +
      ((crossingGraph H c).neighborFinset md.b ∩ S8).card +
      ((crossingGraph H c).neighborFinset U ∩ S8).card +
      ((crossingGraph H c).neighborFinset t ∩ S8).card +
      ((crossingGraph H c).neighborFinset j ∩ S8).card := by
    rw [two_mul_edgeCountIn (crossingGraph H c) S8]
    rw [Finset.sum_insert (by simp [hxr_ne, hxy, hxa_ne, hxb_ne, hUx.symm, htx.symm, hjx.symm]),
      Finset.sum_insert (by simp [hry_ne, md.har.symm, md.hbr.symm, hUr.symm, htr.symm, hjr.symm]),
      Finset.sum_insert (by simp [hya_ne, hyb_ne, hUy.symm, hty.symm, hjy.symm]),
      Finset.sum_insert (by simp [md.hab, hUa.symm, hta.symm, hja.symm]),
      Finset.sum_insert (by simp [hUb.symm, htb.symm, hjb.symm]),
      Finset.sum_insert (by simp [htU.symm, hUj]),
      Finset.sum_pair htj_ne]
    omega
  have cx8 := hpair8 md.x r md.a md.har.symm hxr md.hxa hrS8 haS8
  have cr8 := hpair8 r md.x md.y hxy hxr.symm hry hxS8 hyS8
  have cy8 := hpair8 md.y r md.b md.hbr.symm hry.symm md.hyb hrS8 hbS8
  have ca8 := hpair8 md.a md.x U hUx.symm md.hxa.symm haU hxS8 hUS8
  have cb8 := hpair8 md.b md.y U hUy.symm md.hyb.symm hbU hyS8 hUS8
  have cU8 := htri8 U md.a md.b t md.hab hta.symm htb.symm haU.symm hbU.symm hUt haS8 hbS8 htS8
  have ct8 := hpair8 t U j hUj hUt.symm htj hUS8 hjS8
  have cj8 : 1 ≤ ((crossingGraph H c).neighborFinset j ∩ S8).card :=
    Finset.card_pos.mpr ⟨t, Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr htj.symm, htS8⟩⟩
  have hF8_ge : 16 ≤ 2 * edgeCountIn (crossingGraph H c) S8 := by omega
  have hN8_0 : edgeCountIn (noncrossingGraph H c) S8 = 0 := by
    apply edgeCountIn_eq_zero_of_indep
    have hnotxy : ¬ H.Adj md.x md.y := not_adj_of_cliqueFree_three ctx.htf hxr.1 hry.1
    have hred : ∀ {u v : V}, u ∈ S8 → (noncrossingGraph H c).Adj u v →
        u = md.x ∨ u = md.y ∨ u = j := by
      intro u v hu hadj
      simp only [S8, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (port_no_N_adj ctx hmax md.hmid.2.1 hadj).elim
      · exact Or.inr (Or.inl rfl)
      · exact (high_no_N_adj ctx md.ha_hi hadj).elim
      · exact (high_no_N_adj ctx md.hb_hi hadj).elim
      · exact (high_no_N_adj ctx hUF hadj).elim
      · exact (port_no_N_adj ctx hmax ht2 hadj).elim
      · exact Or.inr (Or.inr rfl)
    intro u hu v hv hadj
    rcases hred hu hadj with rfl | rfl | rfl <;> rcases hred hv hadj.symm with rfl | rfl | rfl
    · exact N.loopless.irrefl _ hadj
    · exact hnotxy hadj.1
    · exact hj_nmx (maxCut_noncrossing_matching ctx.hsub hmax hadj md.hmx)
    · exact hnotxy hadj.1.symm
    · exact N.loopless.irrefl _ hadj
    · exact hj_nmy (maxCut_noncrossing_matching ctx.hsub hmax hadj md.hmy)
    · exact hj_nmx (maxCut_noncrossing_matching ctx.hsub hmax hadj.symm md.hmx)
    · exact hj_nmy (maxCut_noncrossing_matching ctx.hsub hmax hadj.symm md.hmy)
    · exact N.loopless.irrefl _ hadj
  have hmax8 : IsMaxCut H c8 := isMaxCut_switchCut_of_loss_le_zero hmax (by omega)
  have hloss8 := isMaxCut_switchLoss_nonneg hmax S8
  -- `h ∉ S8` (in particular `h ≠ md.a` and `h ≠ md.b` since an extra edge in `S8` violates max-cut)
  have hh_notS8 : h ∉ S8 := by
    simp only [S8, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun heq => md.hcol_xr (heq ▸ hcol_h), fun heq => ?_,
      fun heq => md.hcol_xr (md.hcol_xy.trans (heq ▸ hcol_h)), fun heq => ?_, fun heq => ?_,
      fun heq => md.hcol_xr (hcol_U.symm.trans (heq ▸ hcol_h)), hht,
      fun heq => md.hcol_xr (hcol_j.symm.trans (heq ▸ hcol_h))⟩
    · have hj_in : j ∈ H.neighborFinset r := (SimpleGraph.mem_neighborFinset H r j).mpr (heq ▸ hjh.1.symm)
      rw [md.hnb_rH] at hj_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hj_in
      rcases hj_in with h1 | h1
      · exact hjx h1
      · exact hjy h1
    · have ca' := htri8 md.a md.x U j hUx.symm hjx.symm hUj md.hxa.symm haU (heq ▸ hjh.symm)
        hxS8 hUS8 hjS8
      have cj' := hpair8 j t md.a hta htj.symm (heq ▸ hjh) htS8 haS8
      rw [hsum_sl8, hN8_0] at hloss8; omega
    · have cb' := htri8 md.b md.y U j hUy.symm hjy.symm hUj md.hyb.symm hbU (heq ▸ hjh.symm)
        hyS8 hUS8 hjS8
      have cj' := hpair8 j t md.b htb htj.symm (heq ▸ hjh) htS8 hbS8
      rw [hsum_sl8, hN8_0] at hloss8; omega
  have hh_notS8' := hh_notS8
  simp only [S8, Finset.mem_insert, Finset.mem_singleton, not_or] at hh_notS8'
  have hha : h ≠ md.a := hh_notS8'.2.2.2.1
  have hhb : h ≠ md.b := hh_notS8'.2.2.2.2.1
  have hhU : h ≠ U := hh_notS8'.2.2.2.2.2.1
  have hhj : h ≠ j := F.ne_of_adj hjh.symm
  have hhr : h ≠ r := hh_notS8'.2.1
  -- `3 ≤ ctx.k` since `S8 ∪ {h}` has 9 distinct vertices
  have hk3 : 3 ≤ ctx.k := by
    have hcard8 : S8.card = 8 := by
      rw [Finset.card_insert_of_notMem (by simp [hxr_ne, hxy, hxa_ne, hxb_ne, hUx.symm, htx.symm, hjx.symm]),
        Finset.card_insert_of_notMem (by simp [hry_ne, md.har.symm, md.hbr.symm, hUr.symm, htr.symm, hjr.symm]),
        Finset.card_insert_of_notMem (by simp [hya_ne, hyb_ne, hUy.symm, hty.symm, hjy.symm]),
        Finset.card_insert_of_notMem (by simp [md.hab, hUa.symm, hta.symm, hja.symm]),
        Finset.card_insert_of_notMem (by simp [hUb.symm, htb.symm, hjb.symm]),
        Finset.card_insert_of_notMem (by simp [htU.symm, hUj]),
        Finset.card_pair htj_ne]
    have hcard9 : (insert h S8).card = 9 := by
      rw [Finset.card_insert_of_notMem hh_notS8, hcard8]
    have hle : (insert h S8).card ≤ Fintype.card V := Finset.card_le_univ _
    have hc := ctx.hcard
    omega
  -- `F8.degree h = 2`
  have hhF8 : F8.degree h = 2 := by
    have hdeg := switchCut_F_degree_notMem H c S8 hh_notS8
    have hNh0 : N.neighborFinset h = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz; exact high_no_N_adj ctx hhF ((SimpleGraph.mem_neighborFinset N _ _).mp hz)
    have h1le : 1 ≤ (F.neighborFinset h ∩ S8).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr hjh.symm, hjS8⟩⟩
    have hsum : (F.neighborFinset h \ S8).card + (F.neighborFinset h ∩ S8).card = F.degree h := by
      rw [Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree]
    have hge2 : 2 ≤ F8.degree h := ctx.hnoleaf c8 hmax8 h
    change F8.degree h = (F.neighborFinset h \ S8).card + (N.neighborFinset h ∩ S8).card at hdeg
    rw [hNh0, Finset.empty_inter, Finset.card_empty, add_zero] at hdeg
    omega
  -- Build first quotient `J₁` (contracting `x - r - y` and merging `a, b` into `q₁`)
  have haMem := tripleQuotient_a_notMem hbip hxr hry md.hxa md.hyb md.har md.hab
  let V₁ := {v : V // v ∉ ({md.x, r, md.y, md.b} : Finset V)}
  let J₁ := tripleQuotientGraph F md.x r md.y md.a md.b
  let q₁ : V₁ := ⟨md.a, haMem⟩
  let U₁ : V₁ := ⟨U, by simp [hUx, hUr, hUy, hUb]⟩
  let t₁ : V₁ := ⟨t, by simp [htx, htr, hty, htb]⟩
  let j₁ : V₁ := ⟨j, by simp [hjx, hjr, hjy, hjb]⟩
  let h₁ : V₁ := ⟨h, by simp [hh_notS8'.1, hhr, hh_notS8'.2.2.1, hhb]⟩
  have hcard_J₁ : Fintype.card V₁ = 4 * ctx.k - 5 := by
    have h4 : Fintype.card V₁ + 4 = Fintype.card V :=
      tripleQuotientGraph_card hbip hxr hry hxy md.hxa md.hyb md.har md.hbr md.hab
    have hc := ctx.hcard; omega
  have hconn_J₁ : J₁.Connected := tripleQuotientGraph_connected hbip
    ((maxCut_connected_iff hmax).mp ctx.hconn)
    hxr hry hxy md.hmid.2.2.2.2.1 md.hmid.2.2.2.2.2.1 md.hmid.2.2.2.2.2.2.1
    md.hxa md.hyb md.har md.hbr md.hab
  have hcab : c md.a = c md.b := md.hcol_ar.trans md.hcol_br.symm
  have hbip_J₁ : ∀ u v : V₁, J₁.Adj u v → c u.1 ≠ c v.1 := fun _ _ h =>
    tripleQuotientGraph_bipartite hbip hcab h
  have hdeg_q₁_eq := tripleQuotient_degree_q hbip hxr hry hxy
    md.hmid.2.2.2.2.1 md.hmid.2.2.2.2.2.1 md.hmid.2.2.2.2.2.2.1 md.hxa md.hyb
    md.har md.hbr md.hab
  have hdeg_ne₁ := tripleQuotient_degree_ne_q hbip hxr hry hxy
    md.hmid.2.2.2.2.1 md.hmid.2.2.2.2.2.1 md.hmid.2.2.2.2.2.2.1 md.hxa md.hyb
    md.har md.hbr md.hab
  have hcomm₁ : F.neighborFinset md.a ∩ F.neighborFinset md.b = {U} := by
    ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun ⟨ha, hb⟩ => hU_uniq z ha hb, fun hz => hz ▸ ⟨haU, hbU⟩⟩
  have hdeg_q₁ : J₁.degree q₁ = 3 := by
    have h1 : J₁.degree q₁ + (F.neighborFinset md.a ∩ F.neighborFinset md.b).card =
        (F.degree md.a - 1) + (F.degree md.b - 1) := hdeg_q₁_eq
    rw [hcomm₁, Finset.card_singleton] at h1
    have ha3 : F.degree md.a = 3 := md.ha_hi
    have hb3 : F.degree md.b = 3 := md.hb_hi
    omega
  have hdeg_U₁ : J₁.degree U₁ = 2 := by
    have h1 : J₁.degree U₁ + 1 = (crossingGraph H c).degree U := (hdeg_ne₁ U₁ hUa).1 ⟨haU.symm, hbU.symm⟩
    omega
  have hdeg_other₁ : ∀ u : V₁, u ≠ q₁ → u ≠ U₁ → J₁.degree u = F.degree u.1 := by
    intro u huq huU
    have hua : u.1 ≠ md.a := fun h => huq (Subtype.ext h)
    refine (hdeg_ne₁ u hua).2 ?_
    rintro ⟨ha, hb⟩
    exact huU (Subtype.ext (hU_uniq u.1 ha.symm hb.symm))
  have hdeg_t₁ : J₁.degree t₁ = 2 := by
    rw [hdeg_other₁ t₁ (fun h => hta (congrArg Subtype.val h)) (fun h => htU (congrArg Subtype.val h))]
    exact htF
  have hdeg_j₁ : J₁.degree j₁ = 2 := by
    rw [hdeg_other₁ j₁ (fun h => hja (congrArg Subtype.val h)) (fun h => hUj.symm (congrArg Subtype.val h))]
    exact hjF
  have hdeg_h₁ : J₁.degree h₁ = 3 := by
    rw [hdeg_other₁ h₁ (fun h => hha (congrArg Subtype.val h)) (fun h => hhU (congrArg Subtype.val h))]
    exact hhF
  have hJ₁_Ut : J₁.Adj U₁ t₁ := by
    refine ⟨fun heq => htU.symm (congrArg Subtype.val heq), ?_⟩
    simp only [U₁, t₁]; rw [if_neg hUa, if_neg hta]; exact hUt
  have hJ₁_tj : J₁.Adj t₁ j₁ := by
    refine ⟨fun heq => htj_ne (congrArg Subtype.val heq), ?_⟩
    simp only [t₁, j₁]; rw [if_neg hta, if_neg hja]; exact htj
  have hJ₁_Uq : J₁.Adj U₁ q₁ := by
    refine ⟨fun heq => hUa (congrArg Subtype.val heq), ?_⟩
    simp [U₁, q₁, hUa]; exact Or.inl haU.symm
  have hJ₁_jh : J₁.Adj j₁ h₁ := by
    refine ⟨fun heq => hhj.symm (congrArg Subtype.val heq), ?_⟩
    simp only [j₁, h₁]; rw [if_neg hja, if_neg hha]; exact hjh
  have hU₁j₁ : U₁ ≠ j₁ := fun heq => hUj (congrArg Subtype.val heq)
  have hq₁t₁ : q₁ ≠ t₁ := fun heq => hta.symm (congrArg Subtype.val heq)
  have hh₁t₁ : h₁ ≠ t₁ := fun heq => hht (congrArg Subtype.val heq)
  have hq₁h₁ : q₁ ≠ h₁ := fun heq => hha.symm (congrArg Subtype.val heq)
  -- Helper: any common `J₁`-neighbor `p` of `q₁, h₁` is outside `S8 ∪ {h}` and meets `a` or `b` and `h`
  have hcomm_props : ∀ p : V₁, J₁.Adj q₁ p → J₁.Adj h₁ p →
      p.1 ∉ S8 ∧ p.1 ≠ h ∧ (F.Adj md.a p.1 ∨ F.Adj md.b p.1) ∧ F.Adj h p.1 ∧ c p.1 = c md.x := by
    intro p hqp hhp
    have hpq : p.1 ≠ md.a := fun heq => J₁.ne_of_adj hqp (Subtype.ext heq).symm
    have hph : p.1 ≠ h := fun heq => J₁.ne_of_adj hhp (Subtype.ext heq).symm
    have hFab : F.Adj md.a p.1 ∨ F.Adj md.b p.1 := by
      have h1 := hqp.2; simp [q₁] at h1
      exact h1
    have hFh : F.Adj h p.1 := by
      have h1 := hhp.2; simp only [h₁] at h1; rw [if_neg hha, if_neg hpq] at h1
      exact h1
    have hcol_p : c p.1 = c md.x := bool_eq_of_ne_ne hFh.2.symm (hcol_h ▸ md.hcol_xr.symm)
    have hp_notS8 : p.1 ∉ S8 := by
      have hp_not4 := p.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp_not4
      simp only [S8, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hp_not4.1, hp_not4.2.1, hp_not4.2.2.1, hpq, hp_not4.2.2.2, fun heq => ?_,
        fun heq => md.hcol_xr (hcol_p.symm.trans (heq ▸ hcol_t)), fun heq => ?_⟩
      · have hh_in : h ∈ H.neighborFinset U := (SimpleGraph.mem_neighborFinset H U h).mpr (heq ▸ hFh.1.symm)
        rw [hnb_UH] at hh_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hh_in
        rcases hh_in with h1 | h1 | h1
        · exact hha h1
        · exact hhb h1
        · exact hht h1
      · rcases hFab with ha_j | hb_j
        · have ha_in : md.a ∈ F.neighborFinset j :=
            (SimpleGraph.mem_neighborFinset F j md.a).mpr (heq ▸ ha_j.symm)
          rw [hnb_jF] at ha_in; simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
          rcases ha_in with h1 | h1
          · exact hta.symm h1
          · exact hha.symm h1
        · have hb_in : md.b ∈ F.neighborFinset j :=
            (SimpleGraph.mem_neighborFinset F j md.b).mpr (heq ▸ hb_j.symm)
          rw [hnb_jF] at hb_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
          rcases hb_in with h1 | h1
          · exact htb.symm h1
          · exact hhb.symm h1
    exact ⟨hp_notS8, hph, hFab, hFh, hcol_p⟩
  -- Claim 4.1A: Every common `J₁`-neighbor `p` of `q₁, h₁` has `F.degree p.1 = 3`
  have hcomm_high : ∀ p : V₁, J₁.Adj q₁ p → J₁.Adj h₁ p → F.degree p.1 = 3 := by
    intro p hqp hhp
    obtain ⟨hp_notS8, hph, hFab, hFh, hcol_p⟩ := hcomm_props p hqp hhp
    rcases Fdeg_two_or_three ctx hmax p.1 with hp2 | hp3
    · exfalso
      -- `p.1` must have an `N`-neighbor in `S8`, else `F8.degree p.1 ≤ 1`
      have hexN : ∃ z ∈ S8, N.Adj p.1 z := by
        by_contra hnoN
        push Not at hnoN
        have hNp_empty : N.neighborFinset p.1 ∩ S8 = ∅ := by
          ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
            iff_false, not_and]
          intro h1 h2; exact hnoN z h2 h1
        have hdeg := switchCut_F_degree_notMem H c S8 hp_notS8
        change F8.degree p.1 = (F.neighborFinset p.1 \ S8).card + (N.neighborFinset p.1 ∩ S8).card at hdeg
        rw [hNp_empty, Finset.card_empty, add_zero] at hdeg
        have h1le : 1 ≤ (F.neighborFinset p.1 ∩ S8).card := by
          rcases hFab with ha | hb
          · exact Finset.card_pos.mpr ⟨md.a, Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr ha.symm, haS8⟩⟩
          · exact Finset.card_pos.mpr ⟨md.b, Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr hb.symm, hbS8⟩⟩
        have hsum : (F.neighborFinset p.1 \ S8).card + (F.neighborFinset p.1 ∩ S8).card = F.degree p.1 := by
          rw [Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree]
        have hge2 : 2 ≤ F8.degree p.1 := ctx.hnoleaf c8 hmax8 p.1
        have hp2' : F.degree p.1 = 2 := hp2
        omega
      obtain ⟨z, hzS8, hpz⟩ := hexN
      have hp_mate : p.1 = md.mx ∨ p.1 = md.my := by
        simp only [S8, Finset.mem_insert, Finset.mem_singleton] at hzS8
        rcases hzS8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (maxCut_noncrossing_matching ctx.hsub hmax hpz.symm md.hmx)
        · exact (port_no_N_adj ctx hmax md.hmid.2.1 hpz.symm).elim
        · exact Or.inr (maxCut_noncrossing_matching ctx.hsub hmax hpz.symm md.hmy)
        · exact (high_no_N_adj ctx md.ha_hi hpz.symm).elim
        · exact (high_no_N_adj ctx md.hb_hi hpz.symm).elim
        · exact (high_no_N_adj ctx hUF hpz.symm).elim
        · exact (port_no_N_adj ctx hmax ht2 hpz.symm).elim
        · exact (not_adj_of_cliqueFree_three ctx.htf hjh.1 hFh.1 hpz.1.symm).elim
      -- Symmetrize via `m : MiddleData H c r` with `p.1 = m.mx`, `F.Adj m.b p.1`
      have hsym : ∀ (m : MiddleData H c r),
          p.1 = m.mx → F.Adj m.b p.1 →
          j ≠ m.mx → j ≠ m.my →
          j ∉ ({m.x, r, m.y, m.a, m.b} : Finset V) →
          h ∉ ({m.x, r, m.y, m.a, m.b} : Finset V) →
          t ∉ ({m.x, r, m.y, m.a, m.b} : Finset V) → False := by
        intro m hpmx hmbp hjm1 hjm2 hj5 hh5 ht5
        have hpmx_cub : H.degree p.1 = 3 := (N_adj_props ctx hmax (hpmx ▸ m.hmx)).2.1
        have hnb_pH : H.neighborFinset p.1 = {m.b, h, m.x} := by
          have hmbh : m.b ≠ h := fun heq => hh5 (by simp [heq])
          have hmbx : m.b ≠ m.x := fun heq => m.hcol_xr (heq ▸ m.hcol_br)
          have hhmx : h ≠ m.x := fun heq => hh5 (by simp [heq])
          exact neighborFinset_eq_triple hpmx_cub hmbh hmbx hhmx hmbp.1.symm hFh.1.symm (hpmx ▸ m.hmx.1.symm)
        let W3 : Finset V := {m.x, r, m.y}
        let cf := switchCut c W3
        let Ff := crossingGraph H cf
        let Nf := noncrossingGraph H cf
        obtain ⟨hmaxf, hmidf, hxmx', hymy', hxaN', hybN', haF', hbF', hmxF', hmyF', hunch⟩ :=
          switch_middle_basic ctx hmax m
        obtain ⟨Z, hZf3, hmxZ, hmyZ⟩ := singleton_flip_common_high ctx hsing m
        rw [← hpmx] at hmxZ
        have hZ_in : Z ∈ H.neighborFinset p.1 := (SimpleGraph.mem_neighborFinset H p.1 Z).mpr hmxZ.1
        rw [hnb_pH] at hZ_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ_in
        have hZh : Z = h := by
          rcases hZ_in with rfl | rfl | rfl
          · exfalso; omega
          · rfl
          · exfalso; have h1 := hmidf.2.2.2.2.1; omega
        rw [hZh] at hmxZ hmyZ
        -- Switch `Sf := {m.x, r, m.y, m.mx, m.my, h, j}` in `cf`
        let Sf : Finset V := {m.x, r, m.y, m.mx, m.my, h, j}
        have hmxr : m.x ≠ r := F.ne_of_adj m.hmid.2.2.2.2.2.2.2.1
        have hmry : r ≠ m.y := F.ne_of_adj m.hmid.2.2.2.2.2.2.2.2
        have hmxy : m.x ≠ m.y := m.hmid.1
        have hmx_ne_x : m.mx ≠ m.x := N.ne_of_adj m.hmx.symm
        have hmy_ne_y : m.my ≠ m.y := N.ne_of_adj m.hmy.symm
        have hmx_ne_y : m.mx ≠ m.y := fun heq =>
          not_adj_of_cliqueFree_three ctx.htf m.hmid.2.2.2.2.2.2.2.1.1 m.hmid.2.2.2.2.2.2.2.2.1 (heq ▸ m.hmx.1)
        have hmy_ne_x : m.my ≠ m.x := fun heq =>
          not_adj_of_cliqueFree_three ctx.htf m.hmid.2.2.2.2.2.2.2.1.1 m.hmid.2.2.2.2.2.2.2.2.1 (heq ▸ m.hmy.1).symm
        have hmx_ne_r : m.mx ≠ r := fun heq => m.hcol_xr (m.hcol_mx.symm.trans (congrArg c heq))
        have hmy_ne_r : m.my ≠ r := fun heq => m.hcol_xr (m.hcol_my.symm.trans (congrArg c heq))
        have hh5' := hh5; have hj5' := hj5; have ht5' := ht5
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh5' hj5' ht5'
        have hh_mx : h ≠ m.mx := fun heq => m.hcol_xr (m.hcol_mx.symm.trans (heq ▸ hcol_h))
        have hh_my : h ≠ m.my := fun heq => m.hcol_xr (m.hcol_my.symm.trans (heq ▸ hcol_h))
        have hh_not7 : h ∉ ({m.x, r, m.y, m.a, m.b, m.mx, m.my} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hh5'.1, hh5'.2.1, hh5'.2.2.1, hh5'.2.2.2.1, hh5'.2.2.2.2, hh_mx, hh_my⟩
        have hj_not7 : j ∉ ({m.x, r, m.y, m.a, m.b, m.mx, m.my} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hj5'.1, hj5'.2.1, hj5'.2.2.1, hj5'.2.2.2.1, hj5'.2.2.2.2, hjm1, hjm2⟩
        have hhFf : Ff.degree h = 3 := (hunch h hh_not7).2.trans hhF
        have hjFf : Ff.degree j = 2 := (hunch j hj_not7).2.trans hjF
        have hj_notW3 : j ∉ W3 := by simp [W3, hj5'.1, hj5'.2.1, hj5'.2.2.1]
        have hh_notW3 : h ∉ W3 := by simp [W3, hh5'.1, hh5'.2.1, hh5'.2.2.1]
        have ht_notW3 : t ∉ W3 := by simp [W3, ht5'.1, ht5'.2.1, ht5'.2.2.1]
        have hjh_f : Ff.Adj j h := (switchCut_F_adj_of_both_notMem hj_notW3 hh_notW3).mpr hjh
        have htj_f : Ff.Adj t j := (switchCut_F_adj_of_both_notMem ht_notW3 hj_notW3).mpr htj
        have hsum_slf : ∑ v ∈ Sf, switchSlack H cf v = 14 := by
          rw [Finset.sum_insert (by simp [hmxr, hmxy, hmx_ne_x.symm, hmy_ne_x.symm, Ne.symm hh5'.1, Ne.symm hj5'.1]),
            Finset.sum_insert (by simp [hmry, hmx_ne_r.symm, hmy_ne_r.symm, Ne.symm hh5'.2.1, Ne.symm hj5'.2.1]),
            Finset.sum_insert (by simp [hmx_ne_y.symm, hmy_ne_y.symm, Ne.symm hh5'.2.2.1, Ne.symm hj5'.2.2.1]),
            Finset.sum_insert (by simp [m.hmxmy, hh_mx.symm, hjm1.symm]),
            Finset.sum_insert (by simp [hh_my.symm, hjm2.symm]),
            Finset.sum_pair hhj]
          have s1 : switchSlack H cf m.x = 1 := (low_cubic_Ndeg m.hmid.2.2.1 hmidf.2.2.2.2.1).2
          have s2 : switchSlack H cf r = 2 := (port_Fdeg_Ndeg ctx hmaxf m.hmid.2.1).2.2
          have s3 : switchSlack H cf m.y = 1 := (low_cubic_Ndeg m.hmid.2.2.2.1 hmidf.2.2.2.2.2.2.1).2
          have s4 : switchSlack H cf m.mx = 3 := (high_is_cubic ctx hmxF').2.2
          have s5 : switchSlack H cf m.my = 3 := (high_is_cubic ctx hmyF').2.2
          have s6 : switchSlack H cf h = 3 := (high_is_cubic ctx hhFf).2.2
          have s7 : switchSlack H cf j = 1 := (low_cubic_Ndeg hj3 hjFf).2
          omega
        have hFf_ge : 14 ≤ 2 * edgeCountIn (crossingGraph H cf) Sf := by
          rw [two_mul_edgeCountIn (crossingGraph H cf) Sf]
          rw [Finset.sum_insert (by simp [hmxr, hmxy, hmx_ne_x.symm, hmy_ne_x.symm, Ne.symm hh5'.1, Ne.symm hj5'.1]),
            Finset.sum_insert (by simp [hmry, hmx_ne_r.symm, hmy_ne_r.symm, Ne.symm hh5'.2.1, Ne.symm hj5'.2.1]),
            Finset.sum_insert (by simp [hmx_ne_y.symm, hmy_ne_y.symm, Ne.symm hh5'.2.2.1, Ne.symm hj5'.2.2.1]),
            Finset.sum_insert (by simp [m.hmxmy, hh_mx.symm, hjm1.symm]),
            Finset.sum_insert (by simp [hh_my.symm, hjm2.symm]),
            Finset.sum_pair hhj]
          have hpf : ∀ (v w₁ w₂ : V), w₁ ≠ w₂ → Ff.Adj v w₁ → Ff.Adj v w₂ →
              w₁ ∈ Sf → w₂ ∈ Sf → 2 ≤ ((crossingGraph H cf).neighborFinset v ∩ Sf).card := by
            intro v w₁ w₂ hne h1 h2 hm1 hm2
            calc 2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hne).symm
              _ ≤ ((crossingGraph H cf).neighborFinset v ∩ Sf).card := card_inter_ge_of_subset
                  (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl <;> assumption)
                  (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      rcases hz with rfl | rfl <;> assumption)
          have htf' : ∀ (v w₁ w₂ w₃ : V), w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
              Ff.Adj v w₁ → Ff.Adj v w₂ → Ff.Adj v w₃ →
              w₁ ∈ Sf → w₂ ∈ Sf → w₃ ∈ Sf → 3 ≤ ((crossingGraph H cf).neighborFinset v ∩ Sf).card := by
            intro v w₁ w₂ w₃ h12 h13 h23 h1 h2 h3 hm1 hm2 hm3
            have h3c : ({w₁, w₂, w₃} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
            calc 3 = ({w₁, w₂, w₃} : Finset V).card := h3c.symm
              _ ≤ ((crossingGraph H cf).neighborFinset v ∩ Sf).card := card_inter_ge_of_subset
                  (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      rw [SimpleGraph.mem_neighborFinset]; rcases hz with rfl | rfl | rfl <;> assumption)
                  (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      rcases hz with rfl | rfl | rfl <;> assumption)
          have cx := hpf m.x r m.mx hmx_ne_r.symm hmidf.2.2.2.2.2.2.2.1 hxmx' (by simp [Sf]) (by simp [Sf])
          have cr := hpf r m.x m.y hmxy hmidf.2.2.2.2.2.2.2.1.symm hmidf.2.2.2.2.2.2.2.2 (by simp [Sf]) (by simp [Sf])
          have cy := hpf m.y r m.my hmy_ne_r.symm hmidf.2.2.2.2.2.2.2.2.symm hymy' (by simp [Sf]) (by simp [Sf])
          have cmx := hpf m.mx m.x h (Ne.symm hh5'.1) hxmx'.symm (hpmx ▸ hmxZ) (by simp [Sf]) (by simp [Sf])
          have cmy := hpf m.my m.y h (Ne.symm hh5'.2.2.1) hymy'.symm hmyZ (by simp [Sf]) (by simp [Sf])
          have ch := htf' h m.mx m.my j m.hmxmy hjm1.symm hjm2.symm
            (hpmx ▸ hmxZ.symm) hmyZ.symm hjh_f.symm (by simp [Sf]) (by simp [Sf]) (by simp [Sf])
          have cj : 1 ≤ ((crossingGraph H cf).neighborFinset j ∩ Sf).card :=
            Finset.card_pos.mpr ⟨h, Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset Ff _ _).mpr hjh_f, by simp [Sf]⟩⟩
          omega
        have hNf0 : edgeCountIn (noncrossingGraph H cf) Sf = 0 := by
          apply edgeCountIn_eq_zero_of_indep
          have ha_notSf : m.a ∉ Sf := by
            simp only [Sf, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨F.ne_of_adj m.hxa.symm, m.har,
              fun heq => m.hcol_xr (m.hcol_xy.trans (heq ▸ m.hcol_ar)),
              fun heq => m.hcol_xr (m.hcol_mx.symm.trans (heq ▸ m.hcol_ar)),
              fun heq => m.hcol_xr (m.hcol_my.symm.trans (heq ▸ m.hcol_ar)),
              Ne.symm hh5'.2.2.2.1, Ne.symm hj5'.2.2.2.1⟩
          have hb_notSf : m.b ∉ Sf := by
            simp only [Sf, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun heq => m.hcol_xr (heq ▸ m.hcol_br), m.hbr, F.ne_of_adj m.hyb.symm,
              fun heq => m.hcol_xr (m.hcol_mx.symm.trans (heq ▸ m.hcol_br)),
              fun heq => m.hcol_xr (m.hcol_my.symm.trans (heq ▸ m.hcol_br)),
              Ne.symm hh5'.2.2.2.2, Ne.symm hj5'.2.2.2.2⟩
          have hred : ∀ {u v : V}, u ∈ Sf → Nf.Adj u v → u = m.x ∨ u = m.y ∨ u = j := by
            intro u v hu hadj
            simp only [Sf, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact (port_no_N_adj ctx hmaxf m.hmid.2.1 hadj).elim
            · exact Or.inr (Or.inl rfl)
            · exact (high_no_N_adj ctx hmxF' hadj).elim
            · exact (high_no_N_adj ctx hmyF' hadj).elim
            · exact (high_no_N_adj ctx hhFf hadj).elim
            · exact Or.inr (Or.inr rfl)
          intro u hu v hv hadj
          rcases hred hu hadj with rfl | rfl | rfl
          · exact ha_notSf (maxCut_noncrossing_matching ctx.hsub hmaxf hadj hxaN' ▸ hv)
          · exact hb_notSf (maxCut_noncrossing_matching ctx.hsub hmaxf hadj hybN' ▸ hv)
          · rcases hred hv hadj.symm with rfl | rfl | rfl
            · exact ha_notSf (maxCut_noncrossing_matching ctx.hsub hmaxf hadj.symm hxaN' ▸ hu)
            · exact hb_notSf (maxCut_noncrossing_matching ctx.hsub hmaxf hadj.symm hybN' ▸ hu)
            · exact Nf.loopless.irrefl _ hadj
        have hmaxf' : IsMaxCut H cf := hmaxf
        have hmax_f2 : IsMaxCut H (switchCut cf Sf) :=
          isMaxCut_switchCut_of_loss_le_zero hmaxf' (by omega)
        have ht_notSf : t ∉ Sf := by
          simp only [Sf, Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨ht5'.1, ht5'.2.1, ht5'.2.2.1, fun heq => ?_, fun heq => ?_, hht.symm, htj_ne⟩
          · have := (N_adj_props ctx hmax m.hmx).2.1; rw [← heq] at this; omega
          · have := (N_adj_props ctx hmax m.hmy).2.1; rw [← heq] at this; omega
        have hdegt := switchCut_F_degree_notMem H cf Sf ht_notSf
        have hNt0 : Nf.neighborFinset t = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz; exact port_no_N_adj ctx hmaxf ht2 ((SimpleGraph.mem_neighborFinset Nf _ _).mp hz)
        have h1le : 1 ≤ (Ff.neighborFinset t ∩ Sf).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset Ff _ _).mpr htj_f, by simp [Sf]⟩⟩
        have hsum : (Ff.neighborFinset t \ Sf).card + (Ff.neighborFinset t ∩ Sf).card = Ff.degree t := by
          rw [Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree]
        have htFf : Ff.degree t = 2 := (port_Fdeg_Ndeg ctx hmaxf ht2).1
        have hge2 : 2 ≤ (crossingGraph H (switchCut cf Sf)).degree t := ctx.hnoleaf _ hmax_f2 t
        change (crossingGraph H (switchCut cf Sf)).degree t =
          (Ff.neighborFinset t \ Sf).card + (Nf.neighborFinset t ∩ Sf).card at hdegt
        rw [hNt0, Finset.empty_inter, Finset.card_empty, add_zero] at hdegt
        omega
      have hh_not5 : h ∉ ({md.x, r, md.y, md.a, md.b} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hh_notS8'.1, hhr, hh_notS8'.2.2.1, hha, hhb⟩
      rcases hp_mate with hpmx | hpmy
      · have hmbp : F.Adj md.b p.1 := by
          rcases hFab with ha | hb
          · exact (not_adj_of_cliqueFree_three ctx.htf md.hxa.1 ha.1 (hpmx ▸ md.hmx.1)).elim
          · exact hb
        exact hsym md hpmx hmbp hj_nmx hj_nmy hj_not5 hh_not5 ht_not5
      · have hmap : F.Adj md.a p.1 := by
          rcases hFab with ha | hb
          · exact ha
          · exact (not_adj_of_cliqueFree_three ctx.htf md.hyb.1 hb.1 (hpmy ▸ md.hmy.1)).elim
        exact hsym md.swap hpmy hmap hj_nmy hj_nmx
          (by simp only [MiddleData.swap, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hjy, hjr, hjx, hjb, hja⟩)
          (by simp only [MiddleData.swap, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hh_notS8'.2.2.1, hhr, hh_notS8'.1, hhb, hha⟩)
          (by simp only [MiddleData.swap, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hty, htr, htx, htb, hta⟩)
    · exact hp3
  -- Claim 4.1B: Every common `J₁`-neighbor `p` of `q₁, h₁` has `F8.degree p.1 = 2` and `F8.Adj h p.1`
  have hcomm_F8 : ∀ p : V₁, J₁.Adj q₁ p → J₁.Adj h₁ p →
      F8.degree p.1 = 2 ∧ F8.Adj h p.1 := by
    intro p hqp hhp
    obtain ⟨hp_notS8, _, hFab, hFh, _⟩ := hcomm_props p hqp hhp
    have hpF3 : F.degree p.1 = 3 := hcomm_high p hqp hhp
    have hdeg := switchCut_F_degree_notMem H c S8 hp_notS8
    have hNp0 : N.neighborFinset p.1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz; exact high_no_N_adj ctx hpF3 ((SimpleGraph.mem_neighborFinset N _ _).mp hz)
    have h1le : 1 ≤ (F.neighborFinset p.1 ∩ S8).card := by
      rcases hFab with ha | hb
      · exact Finset.card_pos.mpr ⟨md.a, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr ha.symm, haS8⟩⟩
      · exact Finset.card_pos.mpr ⟨md.b, Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset F _ _).mpr hb.symm, hbS8⟩⟩
    have hsum : (F.neighborFinset p.1 \ S8).card + (F.neighborFinset p.1 ∩ S8).card = F.degree p.1 := by
      rw [Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree]
    have hge2 : 2 ≤ F8.degree p.1 := ctx.hnoleaf c8 hmax8 p.1
    change F8.degree p.1 = (F.neighborFinset p.1 \ S8).card + (N.neighborFinset p.1 ∩ S8).card at hdeg
    rw [hNp0, Finset.empty_inter, Finset.card_empty, add_zero] at hdeg
    exact ⟨by omega, (switchCut_F_adj_of_both_notMem hh_notS8 hp_notS8).mpr hFh⟩
  -- Claim 4.1C: At most one common `J₁`-neighbor of `q₁, h₁`
  have hcomm₂_le1 : (J₁.neighborFinset q₁ ∩ J₁.neighborFinset h₁).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p₁ hp₁ p₂ hp₂
    by_contra hne
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hp₁ hp₂
    obtain ⟨hp1_F8, hhp1_F8⟩ := hcomm_F8 p₁ hp₁.1 hp₁.2
    obtain ⟨hp2_F8, hhp2_F8⟩ := hcomm_F8 p₂ hp₂.1 hp₂.2
    have hp1_3 : H.degree p₁.1 = 3 := (high_is_cubic ctx (hcomm_high p₁ hp₁.1 hp₁.2)).1
    have hp2_3 : H.degree p₂.1 = 3 := (high_is_cubic ctx (hcomm_high p₂ hp₂.1 hp₂.2)).1
    have hne_val : p₁.1 ≠ p₂.1 := fun heq => hne (Subtype.ext heq)
    have htp := maxCut_noleaf_triple_type ctx.htf ctx.hdeg ctx.hports_indep' ctx.hnoleaf hmax8
      hne_val hhp1_F8.symm hhp2_F8 hp1_F8 hhF8 hp2_F8
    rcases htp with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  -- Build second quotient `J₂` (contracting `U₁ - t₁ - j₁` and merging `q₁, h₁` into `q₂`)
  have hq₁Mem := tripleQuotient_a_notMem hbip_J₁ hJ₁_Ut hJ₁_tj hJ₁_Uq hJ₁_jh hq₁t₁ hq₁h₁
  let V₂ := {v : V₁ // v ∉ ({U₁, t₁, j₁, h₁} : Finset V₁)}
  let J₂ := tripleQuotientGraph J₁ U₁ t₁ j₁ q₁ h₁
  let q₂ : V₂ := ⟨q₁, hq₁Mem⟩
  have hcard_J₂ : Fintype.card V₂ = 4 * ctx.k - 9 := by
    have h4 : Fintype.card V₂ + 4 = Fintype.card V₁ :=
      tripleQuotientGraph_card hbip_J₁ hJ₁_Ut hJ₁_tj hU₁j₁ hJ₁_Uq hJ₁_jh hq₁t₁ hh₁t₁ hq₁h₁
    omega
  have hconn_J₂ : J₂.Connected := tripleQuotientGraph_connected hbip_J₁ hconn_J₁
    hJ₁_Ut hJ₁_tj hU₁j₁ hdeg_U₁ hdeg_t₁ hdeg_j₁ hJ₁_Uq hJ₁_jh hq₁t₁ hh₁t₁ hq₁h₁
  have hcqh : c q₁.1 = c h₁.1 := md.hcol_ar.trans hcol_h.symm
  have hdeg_q₂_eq := tripleQuotient_degree_q hbip_J₁ hJ₁_Ut hJ₁_tj hU₁j₁
    hdeg_U₁ hdeg_t₁ hdeg_j₁ hJ₁_Uq hJ₁_jh hq₁t₁ hh₁t₁ hq₁h₁
  have hdeg_ne₂ := tripleQuotient_degree_ne_q hbip_J₁ hJ₁_Ut hJ₁_tj hU₁j₁
    hdeg_U₁ hdeg_t₁ hdeg_j₁ hJ₁_Uq hJ₁_jh hq₁t₁ hh₁t₁ hq₁h₁
  have hdeg_q₂_ge3 : 3 ≤ J₂.degree q₂ := by
    have h1 : J₂.degree q₂ + (J₁.neighborFinset q₁ ∩ J₁.neighborFinset h₁).card =
        (J₁.degree q₁ - 1) + (J₁.degree h₁ - 1) := hdeg_q₂_eq
    omega
  have hmin_J₂ : ∀ u : V₂, 2 ≤ J₂.degree u := by
    intro u
    by_cases huq : u.1 = q₁
    · have : u = q₂ := Subtype.ext huq
      rw [this]; omega
    · by_cases hboth : J₁.Adj u.1 q₁ ∧ J₁.Adj u.1 h₁
      · have hd2 : J₂.degree u + 1 = J₁.degree u.1 := (hdeg_ne₂ u huq).1 hboth
        have huU : u.1 ≠ U₁ := fun h => u.2 (by simp [h])
        have hd1 : J₁.degree u.1 = F.degree u.1.1 := hdeg_other₁ u.1 huq huU
        have hhi : F.degree u.1.1 = 3 := hcomm_high u.1 hboth.1.symm hboth.2.symm
        omega
      · have hd2 : J₂.degree u = J₁.degree u.1 := (hdeg_ne₂ u huq).2 hboth
        have huU : u.1 ≠ U₁ := fun h => u.2 (by simp [h])
        have hd1 : J₁.degree u.1 = F.degree u.1.1 := hdeg_other₁ u.1 huq huU
        have hge : 2 ≤ F.degree u.1.1 := ctx.hnoleaf c hmax u.1.1
        omega
  -- Claim 4.1D: `J₂` has no low triple
  have hno_triple_J₂ : ∀ v : V₂, J₂.degree v = 2 →
      ∀ u w : V₂, J₂.Adj v u → J₂.Adj v w → J₂.degree u = 2 → J₂.degree w = 2 → u = w := by
    intro v hv u w hvu hvw hdu hdw
    by_contra huw
    have hne_q₂ : ∀ z : V₂, J₂.degree z = 2 → z.1 ≠ q₁ := fun z hdz hzq => by
      have : z = q₂ := Subtype.ext hzq
      rw [this] at hdz; omega
    have hvq := hne_q₂ v hv
    have huq := hne_q₂ u hdu
    have hwq := hne_q₂ w hdw
    have hv_notS8 : v.1.1 ∉ S8 := by
      have h1 := v.1.2; have h2 := v.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
      simp only [S8, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h1.1, h1.2.1, h1.2.2.1, fun h => hvq (Subtype.ext h), h1.2.2.2,
        fun h => h2.1 (Subtype.ext h), fun h => h2.2.1 (Subtype.ext h),
        fun h => h2.2.2.1 (Subtype.ext h)⟩
    have hv_neh : v.1.1 ≠ h := fun heq => by
      have h2 := v.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
      exact h2.2.2.2 (Subtype.ext heq)
    -- `v.1` cannot be common to `q₁, h₁` (else `q₂` would be a 3rd `J₂`-neighbor of `v`)
    have hv_ncomm : ¬ (J₁.Adj v.1 q₁ ∧ J₁.Adj v.1 h₁) := by
      rintro ⟨hvq1, _⟩
      have hvq₂ : J₂.Adj v q₂ := by
        refine ⟨fun heq => hvq (congrArg Subtype.val heq), ?_⟩
        simp [q₂, hvq]; exact Or.inl hvq1
      have hnb_v : J₂.neighborFinset v = {u, w} := neighborFinset_eq_pair hv huw hvu hvw
      have hq_in : q₂ ∈ J₂.neighborFinset v := (SimpleGraph.mem_neighborFinset J₂ v q₂).mpr hvq₂
      rw [hnb_v] at hq_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hq_in
      rcases hq_in with heq | heq
      · exact huq (congrArg Subtype.val heq.symm)
      · exact hwq (congrArg Subtype.val heq.symm)
    have hvU : v.1 ≠ U₁ := fun h => v.2 (by simp [h])
    have hvF2 : F.degree v.1.1 = 2 := by
      have h1 : J₂.degree v = J₁.degree v.1 := (hdeg_ne₂ v hvq).2 hv_ncomm
      have h2 := hdeg_other₁ v.1 hvq hvU
      omega
    have hadj_F : ∀ {z₁ z₂ : V₂}, z₁.1 ≠ q₁ → z₂.1 ≠ q₁ → J₂.Adj z₁ z₂ → F.Adj z₁.1.1 z₂.1.1 := by
      intro z₁ z₂ h1 h2 hJ2
      have hJ1 : J₁.Adj z₁.1 z₂.1 := by
        have h := hJ2.2; rw [if_neg h1, if_neg h2] at h; exact h
      have h1a : z₁.1.1 ≠ md.a := fun heq => h1 (Subtype.ext heq)
      have h2a : z₂.1.1 ≠ md.a := fun heq => h2 (Subtype.ext heq)
      have h := hJ1.2; rw [if_neg h1a, if_neg h2a] at h; exact h
    have hFvu : F.Adj v.1.1 u.1.1 := hadj_F hvq huq hvu
    have hFvw : F.Adj v.1.1 w.1.1 := hadj_F hvq hwq hvw
    -- Common neighbor helper: if `z` (`u` or `w`) is common to `q₁, h₁`, then `h - z.1.1 - v.1.1` is a `3-3-*` low triple in `F8`!
    have hcomm_end_absurd : ∀ z : V₂, z.1 ≠ q₁ → J₂.Adj v z →
        J₁.Adj z.1 q₁ → J₁.Adj z.1 h₁ → False := by
      intro z hzq hvz hzq1 hzh1
      obtain ⟨hz_notS8, _, _, _, hcol_z⟩ := hcomm_props z.1 hzq1.symm hzh1.symm
      obtain ⟨hzF8, hhzF8⟩ := hcomm_F8 z.1 hzq1.symm hzh1.symm
      have hz3 : H.degree z.1.1 = 3 := (high_is_cubic ctx (hcomm_high z.1 hzq1.symm hzh1.symm)).1
      have hFzv : F.Adj z.1.1 v.1.1 := (hadj_F hvq hzq hvz).symm
      have hF8zv : F8.Adj z.1.1 v.1.1 := (switchCut_F_adj_of_both_notMem hz_notS8 hv_notS8).mpr hFzv
      have hcol_v : c v.1.1 = c r := bool_eq_of_ne_ne hFzv.2.symm (hcol_z ▸ md.hcol_xr)
      have hNv_empty : N.neighborFinset v.1.1 ∩ S8 = ∅ := by
        ext s; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
          iff_false, not_and]
        intro hvs hsS8
        simp only [S8, Finset.mem_insert, Finset.mem_singleton] at hsS8
        rcases hsS8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact md.hcol_xr (hvs.2.symm.trans hcol_v)
        · exact port_no_N_adj ctx hmax md.hmid.2.1 hvs.symm
        · exact md.hcol_xr (md.hcol_xy.trans (hvs.2.symm.trans hcol_v))
        · exact high_no_N_adj ctx md.ha_hi hvs.symm
        · exact high_no_N_adj ctx md.hb_hi hvs.symm
        · exact high_no_N_adj ctx hUF hvs.symm
        · exact port_no_N_adj ctx hmax ht2 hvs.symm
        · exact md.hcol_xr (hcol_j.symm.trans (hvs.2.symm.trans hcol_v))
      have hvF8 : F8.degree v.1.1 = 2 := by
        have hdeg := switchCut_F_degree_notMem H c S8 hv_notS8
        change F8.degree v.1.1 = (F.neighborFinset v.1.1 \ S8).card + (N.neighborFinset v.1.1 ∩ S8).card at hdeg
        rw [hNv_empty, Finset.card_empty, add_zero] at hdeg
        have hle2 : (F.neighborFinset v.1.1 \ S8).card ≤ 2 := by
          calc (F.neighborFinset v.1.1 \ S8).card ≤ (F.neighborFinset v.1.1).card :=
                Finset.card_le_card Finset.sdiff_subset
            _ = 2 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hvF2]
        have hge2 : 2 ≤ F8.degree v.1.1 := ctx.hnoleaf c8 hmax8 v.1.1
        omega
      have htp := maxCut_noleaf_triple_type ctx.htf ctx.hdeg ctx.hports_indep' ctx.hnoleaf hmax8
        hv_neh.symm hhzF8 hF8zv hhF8 hzF8 hvF8
      rcases htp with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
    by_cases hu_comm : J₁.Adj u.1 q₁ ∧ J₁.Adj u.1 h₁
    · exact hcomm_end_absurd u huq hvu hu_comm.1 hu_comm.2
    · by_cases hw_comm : J₁.Adj w.1 q₁ ∧ J₁.Adj w.1 h₁
      · exact hcomm_end_absurd w hwq hvw hw_comm.1 hw_comm.2
      · have huF2 : F.degree u.1.1 = 2 := by
          have h1 : J₂.degree u = J₁.degree u.1 := (hdeg_ne₂ u huq).2 hu_comm
          have h2 := hdeg_other₁ u.1 huq (fun h => u.2 (by simp [h]))
          omega
        have hwF2 : F.degree w.1.1 = 2 := by
          have h1 : J₂.degree w = J₁.degree w.1 := (hdeg_ne₂ w hwq).2 hw_comm
          have h2 := hdeg_other₁ w.1 hwq (fun h => w.2 (by simp [h]))
          omega
        have huw_val : u.1.1 ≠ w.1.1 := fun heq => huw (Subtype.ext (Subtype.ext heq))
        have htp := maxCut_noleaf_triple_type ctx.htf ctx.hdeg ctx.hports_indep' ctx.hnoleaf hmax
          huw_val hFvu.symm hFvw huF2 hvF2 hwF2
        rcases htp with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · have hvr : v.1.1 ≠ r := fun heq => hv_notS8 (by simp [S8, heq])
          exact huniq v.1.1 h2 hvr ⟨h2, u.1.1, w.1.1, huw_val, h2, h1, h3, huF2, hvF2, hwF2, hFvu.symm, hFvw⟩
        · exact hnoend ⟨u.1.1, v.1.1, w.1.1, huw_val, h1, h2, h3, huF2, hvF2, hwF2, hFvu.symm, hFvw⟩
  -- Apply Henning–Yeo to `J₂` and lift twice (`J₂ → J₁ → F`)!
  have hhy := ctx.apply_HY_no_low_triple J₂ hconn_J₂ hmin_J₂ ⟨q₂, hdeg_q₂_ge3⟩ hno_triple_J₂
  rw [hcard_J₂] at hhy
  have htd_le : totalDominationNumber J₂ ≤ 2 * ctx.k - 5 := by omega
  obtain ⟨D₂, hD₂_card, hD₂_tds⟩ :=
    exists_totalDominationNumber_card_eq (hasNoIsolated_of_two_le_degree hmin_J₂)
  obtain ⟨D₁, hD₁_tds, hD₁_card, _, _⟩ :=
    bipartite_triple_quotient_lift hbip_J₁ hJ₁_Ut hJ₁_tj hJ₁_Uq hJ₁_jh hq₁t₁ hq₁h₁ hD₂_tds
  obtain ⟨D_F, hDF_tds, hDF_card, _, _⟩ :=
    bipartite_triple_quotient_lift hbip hxr hry md.hxa md.hyb md.har md.hab hD₁_tds
  have hiso := two_mul_k12IsolationNumber_le_of_tds ctx.hsub hmax hDF_tds
  apply ctx.hgt
  omega

set_option maxHeartbeats 1200000 in
/-- Step 3B: Port-tail mate exclusion (`P₁₁` patch) — in a singleton `(c, r)` with port tail
`U - t - j` (`H.degree t = 2`) where `j = md.mx`, the flip at `{x, r, y}` forces an 11-vertex
patch `P₁₁`, yielding `ι₁(H) ≤ k - 1` directly (when `H = P₁₁`, `k = 3`) or via `hTwoPort` on
`H - P₁₁` (`4(k - 3)` vertices). -/
private lemma port_tail_mate_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} {r s t : V} (hsing : IsSingleton H c r) (md : MiddleData H c r)
    (hs2 : H.degree s = 2) (ht2 : H.degree t = 2)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hall_ports : ∀ p : V, H.degree p = 2 → p = r ∨ p = s ∨ p = t)
    {U j : V}
    (hUF : (crossingGraph H c).degree U = 3)
    (haU : (crossingGraph H c).Adj md.a U) (hbU : (crossingGraph H c).Adj md.b U)
    (hUt : (crossingGraph H c).Adj U t) (htj : (crossingGraph H c).Adj t j)
    (hUj : U ≠ j)
    (htF : (crossingGraph H c).degree t = 2) (hjF : (crossingGraph H c).degree j = 2)
    (ht_not5 : t ∉ ({md.x, r, md.y, md.a, md.b} : Finset V))
    (hj_not5 : j ∉ ({md.x, r, md.y, md.a, md.b} : Finset V))
    (hjmx : j = md.mx) :
    False := by
  let F := crossingGraph H c
  let N := noncrossingGraph H c
  have hmax := hsing.1
  have hnoend := hsing.2.1
  have hxr := md.hmid.2.2.2.2.2.2.2.1
  have hry := md.hmid.2.2.2.2.2.2.2.2
  have hxy : md.x ≠ md.y := md.hmid.1
  have hxr_ne : md.x ≠ r := F.ne_of_adj hxr
  have hry_ne : r ≠ md.y := F.ne_of_adj hry
  have hxa_ne : md.x ≠ md.a := F.ne_of_adj md.hxa
  have hxb_ne : md.x ≠ md.b := fun h => md.hcol_xr (h ▸ md.hcol_br)
  have hya_ne : md.y ≠ md.a := fun h => md.hcol_xr (md.hcol_xy.trans (h ▸ md.hcol_ar))
  have hyb_ne : md.y ≠ md.b := F.ne_of_adj md.hyb
  have hcol_U : c U = c md.x := bool_eq_of_ne_ne haU.2.symm (md.hcol_ar ▸ md.hcol_xr.symm)
  have hcol_t : c t = c r := bool_eq_of_ne_ne hUt.2.symm (hcol_U ▸ md.hcol_xr)
  have hcol_j : c j = c md.x := bool_eq_of_ne_ne htj.2.symm (hcol_t ▸ md.hcol_xr.symm)
  have hUx : U ≠ md.x := fun h => by
    have h1 : (crossingGraph H c).degree md.x = 2 := md.hmid.2.2.2.2.1; rw [h] at hUF; omega
  have hUy : U ≠ md.y := fun h => by
    have h1 : (crossingGraph H c).degree md.y = 2 := md.hmid.2.2.2.2.2.2.1; rw [h] at hUF; omega
  have hUr : U ≠ r := fun h => md.hcol_xr (hcol_U.symm.trans (congrArg c h))
  have hUa : U ≠ md.a := F.ne_of_adj haU.symm
  have hUb : U ≠ md.b := F.ne_of_adj hbU.symm
  have htU : t ≠ U := F.ne_of_adj hUt.symm
  have htj_ne : t ≠ j := F.ne_of_adj htj
  have ht_not5' := ht_not5
  have hj_not5' := hj_not5
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht_not5' hj_not5'
  have htx : t ≠ md.x := ht_not5'.1
  have hty : t ≠ md.y := ht_not5'.2.2.1
  have hta : t ≠ md.a := ht_not5'.2.2.2.1
  have htb : t ≠ md.b := ht_not5'.2.2.2.2
  have hjx : j ≠ md.x := hj_not5'.1
  have hjr : j ≠ r := hj_not5'.2.1
  have hjy : j ≠ md.y := hj_not5'.2.2.1
  have hja : j ≠ md.a := hj_not5'.2.2.2.1
  have hjb : j ≠ md.b := hj_not5'.2.2.2.2
  have hj3 : H.degree j = 3 := by
    rcases ctx.hdeg j with hj2 | hj3
    · exact (ctx.hports_indep' t j ht2 hj2 htj.1).elim
    · exact hj3
  have hnb_UF : F.neighborFinset U = {md.a, md.b, t} :=
    neighborFinset_eq_triple hUF md.hab hta.symm htb.symm haU.symm hbU.symm hUt
  have hnb_UH : H.neighborFinset U = {md.a, md.b, t} :=
    (high_neighborFinset_eq ctx hUF).trans hnb_UF
  have hnb_tF : F.neighborFinset t = {U, j} :=
    neighborFinset_eq_pair htF hUj hUt.symm htj
  have hnb_tH : H.neighborFinset t = {U, j} :=
    (port_neighborFinset_eq ctx hmax ht2).trans hnb_tF
  obtain ⟨h, hht, hjh, hnb_jF⟩ := exists_other_neighbor_of_deg_two hjF htj.symm
  have hcol_h : c h = c r := bool_eq_of_ne_ne hjh.2.symm (hcol_j ▸ md.hcol_xr)
  have hhF : F.degree h = 3 := by
    rcases Fdeg_two_or_three ctx hmax h with hh2 | hh3
    · exfalso
      have htp := maxCut_noleaf_triple_type ctx.htf ctx.hdeg ctx.hports_indep' ctx.hnoleaf hmax
        hht.symm htj hjh htF hjF hh2
      rcases htp with ⟨_, _, _⟩ | ⟨_, _, hh_port⟩
      · omega
      · exact hnoend ⟨t, j, h, hht.symm, ht2, hj3, hh_port, htF, hjF, hh2, htj, hjh⟩
    · exact hh3
  have hh3 : H.degree h = 3 := (high_is_cubic ctx hhF).1
  have hhx : h ≠ md.x := fun heq => md.hcol_xr (heq ▸ hcol_h)
  have hnb_jH : H.neighborFinset j = {t, h, md.x} :=
    neighborFinset_eq_triple hj3 hht.symm htx hhx htj.1.symm hjh.1 (hjmx ▸ md.hmx.1.symm)
  -- Flip `{md.x, r, md.y}` -> singleton `(c', r)`
  let W3 : Finset V := {md.x, r, md.y}
  let c' := switchCut c W3
  let F' := crossingGraph H c'
  let N' := noncrossingGraph H c'
  have hsing' : IsSingleton H c' r := singleton_flip_is_singleton ctx hsing md
  obtain ⟨hmax', hmid', hxmx', hymy', hxaN', hybN', haF', hbF', hmxF', hmyF', hunch⟩ :=
    switch_middle_basic ctx hmax md
  let d := md.my
  have hjd : j ≠ d := hjmx ▸ md.hmxmy
  have hdx : d ≠ md.x := fun heq => by
    change md.my = md.x at heq
    exact not_adj_of_cliqueFree_three ctx.htf hxr.1 hry.1 (heq ▸ md.hmy.1).symm
  have hdy : d ≠ md.y := N.ne_of_adj md.hmy.symm
  have hdr : d ≠ r := fun heq => md.hcol_xr (md.hcol_my.symm.trans (congrArg c heq))
  have hda : d ≠ md.a := fun heq => md.hcol_xr (md.hcol_my.symm.trans ((congrArg c heq).trans md.hcol_ar))
  have hdb : d ≠ md.b := fun heq => md.hcol_xr (md.hcol_my.symm.trans ((congrArg c heq).trans md.hcol_br))
  have hd3 : H.degree d = 3 := (N_adj_props ctx hmax md.hmy).2.1
  have hUd : U ≠ d := fun heq => by
    have h1 : (crossingGraph H c).degree d = 2 := (N_adj_props ctx hmax md.hmy).2.2.2.1
    rw [heq] at hUF; omega
  have hU_not7 : U ∉ ({md.x, r, md.y, md.a, md.b, md.mx, md.my} : Finset V) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hUx, hUr, hUy, hUa, hUb, hjmx ▸ hUj, hUd⟩
  have hUF' : F'.degree U = 3 := (hunch U hU_not7).2.trans hUF
  have hjF' : F'.degree j = 3 := hjmx ▸ hmxF'
  have hdF' : F'.degree d = 3 := hmyF'
  -- Build explicit `MiddleData H c' r` with `a := j, b := d, mx := md.a, my := md.b`
  have hcol_xr' : c' md.x ≠ c' r := hmid'.2.2.2.2.2.2.2.1.2
  have hcol_xy' : c' md.x = c' md.y :=
    bool_eq_of_ne_ne hcol_xr' hmid'.2.2.2.2.2.2.2.2.2
  have hcol_jr' : c' j = c' r := bool_eq_of_ne_ne (hjmx ▸ hxmx').2.symm hcol_xr'
  have hcol_dr' : c' d = c' r := bool_eq_of_ne_ne (show c' md.y ≠ c' d from hymy'.2).symm (by rw [← hcol_xy']; exact hcol_xr')
  have hnb_rF' : F'.neighborFinset r = {md.x, md.y} :=
    neighborFinset_eq_pair hmid'.2.2.2.2.2.1 hxy hmid'.2.2.2.2.2.2.2.1.symm hmid'.2.2.2.2.2.2.2.2
  have hnb_xF' : F'.neighborFinset md.x = {r, j} :=
    neighborFinset_eq_pair hmid'.2.2.2.2.1 hjr.symm hmid'.2.2.2.2.2.2.2.1 (hjmx ▸ hxmx')
  have hnb_yF' : F'.neighborFinset md.y = {r, d} :=
    neighborFinset_eq_pair hmid'.2.2.2.2.2.2.1 hdr.symm hmid'.2.2.2.2.2.2.2.2.symm hymy'
  let md' : MiddleData H c' r :=
    { x := md.x, y := md.y, a := j, b := d, mx := md.a, my := md.b
      hmid := hmid', hxa := hjmx ▸ hxmx', hyb := hymy', har := hjr, hbr := hdr, hab := hjd
      ha_hi := hjF', hb_hi := hdF', ha_cub := hj3, hb_cub := hd3
      hmx := hxaN', hmy := hybN', hmxmy := md.hab
      hnb_rF := hnb_rF', hnb_rH := md.hnb_rH
      hnb_xF := hnb_xF', hnb_yF := hnb_yF'
      hnb_xH := by
        rw [md.hnb_xH, ← hjmx]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl),
               fun h => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)⟩
      hnb_yH := by
        rw [md.hnb_yH]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl),
               fun h => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl rfl)⟩
      hcol_xy := hcol_xy', hcol_ar := hcol_jr', hcol_br := hcol_dr', hcol_xr := hcol_xr'
      hcol_mx := hxaN'.2.symm, hcol_my := hybN'.2.symm.trans hcol_xy'.symm }
  -- In `c'`, `j` and `d` share a unique common high `F'`-neighbor `V := h`
  obtain ⟨Z, hZF'3, hjZ', hdZ'⟩ := singleton_flip_common_high ctx hsing md
  rw [← hjmx] at hjZ'
  have hZ_in : Z ∈ H.neighborFinset j := (SimpleGraph.mem_neighborFinset H j Z).mpr hjZ'.1
  rw [hnb_jH] at hZ_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ_in
  have hZh : Z = h := by
    rcases hZ_in with rfl | rfl | rfl
    · exfalso; have h1 := (port_Fdeg_Ndeg ctx hmax' ht2).1; omega
    · rfl
    · exfalso; have h1 := hmid'.2.2.2.2.1; omega
  rw [hZh] at hZF'3 hjZ' hdZ'
  change F'.degree h = 3 at hZF'3
  change F'.Adj j h at hjZ'
  change F'.Adj d h at hdZ'
  change F'.degree md.a = 2 at haF'
  change F'.degree md.b = 2 at hbF'
  have hh_ne_a : h ≠ md.a := fun heq => by rw [heq] at hZF'3; omega
  have hh_ne_b : h ≠ md.b := fun heq => by rw [heq] at hZF'3; omega
  have htj' : F'.Adj t j :=
    (switchCut_F_adj_of_both_notMem (by simp [W3, htx, hrt.symm, hty]) (by simp [W3, hjx, hjr, hjy])).mpr htj
  have hnb_jF' : F'.neighborFinset j = {t, h, md.x} :=
    neighborFinset_eq_triple hjF' hht.symm htx hhx htj'.symm hjZ' (hjmx ▸ hxmx').symm
  -- Apply `singleton_ext_pair_structure` to `(c', r)`: Twin impossible since `h` is the ONLY high `F'`-neighbor of `j`!
  have hex_tail' : ∃ w₂ j₂ : V,
      F'.Adj h w₂ ∧ F'.Adj w₂ j₂ ∧ h ≠ j₂ ∧
      F'.degree w₂ = 2 ∧ F'.degree j₂ = 2 ∧
      w₂ ∉ ({md.x, r, md.y, j, d} : Finset V) ∧
      j₂ ∉ ({md.x, r, md.y, j, d} : Finset V) ∧
      (∀ z : V, F'.Adj j z → F'.Adj d z → z = h) := by
    have honly_h : ∀ z : V, F'.degree z = 3 → F'.Adj j z → z = h := by
      intro z hz3 hjz
      have hz_in : z ∈ F'.neighborFinset j := (SimpleGraph.mem_neighborFinset F' j z).mpr hjz
      rw [hnb_jF'] at hz_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
      rcases hz_in with hz | hz | hz
      · exfalso; rw [hz] at hz3; have h1 := (port_Fdeg_Ndeg ctx hmax' ht2).1; change F'.degree t = 2 at h1; omega
      · exact hz
      · exfalso; rw [hz] at hz3; have h1 := hmid'.2.2.2.2.1; change F'.degree md.x = 2 at h1; omega
    rcases singleton_ext_pair_structure ctx hsing' md' with
      ⟨U', V', hUV', hU'3, hV'3, hjU', _, hjV', _⟩ |
      ⟨V', w₂, j₂, hV'3, hjV', _, hV'_uniq, hV'w, hwj2, hVj2, hwF2, hj2F, hw_not5, hj2_not5⟩
    · exfalso
      exact hUV' ((honly_h U' hU'3 hjU').trans (honly_h V' hV'3 hjV').symm)
    · have hV'h : V' = h := honly_h V' hV'3 hjV'
      subst hV'h
      exact ⟨w₂, j₂, hV'w, hwj2, hVj2, hwF2, hj2F, hw_not5, hj2_not5, hV'_uniq⟩
  obtain ⟨w₂, j₂, hhw₂', hw₂j₂', hhj₂, hw₂F', hj₂F', hw₂_not5, hj₂_not5, hh_uniq'⟩ := hex_tail'
  -- Show `w₂ = s` via `ordinary_tail_absurd` Condition (ii)
  have hst_disj : ∀ z : V, H.Adj s z → ¬ H.Adj t z := by
    intro z hsz htz
    have hz_in : z ∈ H.neighborFinset t := (SimpleGraph.mem_neighborFinset H t z).mpr htz
    rw [hnb_tH] at hz_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
    rcases hz_in with hz | hz
    · rw [hz] at hsz
      have hs_in : s ∈ H.neighborFinset U := (SimpleGraph.mem_neighborFinset H U s).mpr hsz.symm
      rw [hnb_UH] at hs_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hs_in
      rcases hs_in with h1 | h1 | h1
      · have := md.ha_cub; rw [← h1] at this; omega
      · have := md.hb_cub; rw [← h1] at this; omega
      · exact hst h1
    · rw [hz] at hsz
      have hs_in : s ∈ H.neighborFinset j := (SimpleGraph.mem_neighborFinset H j s).mpr hsz.symm
      rw [hnb_jH] at hs_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hs_in
      rcases hs_in with h1 | h1 | h1
      · exact hst h1
      · rw [← h1] at hh3; omega
      · have := md.hmid.2.2.1; rw [← h1] at this; omega
  have ht_all_hi' : ∀ z : V, F'.Adj t z → F'.degree z = 3 := by
    intro z htz
    have hz_in : z ∈ H.neighborFinset t := (SimpleGraph.mem_neighborFinset H t z).mpr htz.1
    rw [hnb_tH] at hz_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
    rcases hz_in with rfl | rfl
    · exact hUF'
    · exact hjF'
  have hw₂_port : H.degree w₂ = 2 := by
    rcases ctx.hdeg w₂ with h2 | h3
    · exact h2
    · exact (ordinary_tail_absurd ctx hsing' md' hs2 ht2 hrs hrt hst hall_ports
        hZF'3 hjZ' hdZ' hhw₂' hw₂j₂' hhj₂ hw₂F' hj₂F' hw₂_not5 hj₂_not5 h3
        (Or.inr ⟨hst_disj, ht_all_hi'⟩)).elim
  have hw₂_eq_s : w₂ = s := by
    rcases hall_ports w₂ hw₂_port with hw | hw | hw
    · exact (hw₂_not5 (by simp [hw])).elim
    · exact hw
    · exfalso
      rw [hw] at hhw₂'
      have hh_in : h ∈ H.neighborFinset t := (SimpleGraph.mem_neighborFinset H t h).mpr hhw₂'.1.symm
      rw [hnb_tH] at hh_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hh_in
      rcases hh_in with h1 | h1
      · exact md.hcol_xr (hcol_U.symm.trans (h1 ▸ hcol_h))
      · exact F.ne_of_adj hjh.symm h1
  rw [hw₂_eq_s] at hhw₂' hw₂j₂' hw₂F' hw₂_not5
  -- By `port_tail_nonmate_absurd` on `(c', r)`, `j₂ ∈ {md.a, md.b}`!
  have hj₂_ab : j₂ = md.a ∨ j₂ = md.b := by
    by_contra hnot
    push Not at hnot
    exact port_tail_nonmate_absurd ctx hsing' md' hZF'3 hjZ' hdZ' hh_uniq'
      hhw₂' hw₂j₂' hhj₂ hw₂F' hj₂F' hw₂_not5 hj₂_not5 hs2 hnot.1 hnot.2
  -- Build the 11-vertex patch `P₁₁ := {x, r, y, a, b, j, d, U, t, h, s}`
  let P₁₁ : Finset V := {md.x, r, md.y, md.a, md.b, j, d, U, t, h, s}
  have hhs : h ≠ s := F'.ne_of_adj hhw₂'
  have hhy : h ≠ md.y := fun heq => md.hcol_xr (md.hcol_xy.trans (heq ▸ hcol_h))
  have hhr : h ≠ r := fun heq => by rw [heq] at hh3; have := md.hmid.2.1; omega
  have hhhU : h ≠ U := fun heq => md.hcol_xr (hcol_U.symm.trans (heq ▸ hcol_h))
  have hhj : h ≠ j := F.ne_of_adj hjh.symm
  have hhd : h ≠ d := fun heq => md.hcol_xr (md.hcol_my.symm.trans ((congrArg c heq).symm.trans hcol_h))
  have hs_ne_cub : ∀ z : V, H.degree z = 3 → s ≠ z := fun z hz heq => by rw [heq] at hs2; omega
  have ht_ne_cub : ∀ z : V, H.degree z = 3 → t ≠ z := fun z hz heq => by rw [heq] at ht2; omega
  have hcard_P₁₁ : P₁₁.card = 11 := by
    have hU3 : H.degree U = 3 := (high_is_cubic ctx hUF).1
    rw [Finset.card_insert_of_notMem (by simp [hxr_ne, hxy, hxa_ne, hxb_ne, hjx.symm, hdx.symm,
          hUx.symm, htx.symm, hhx.symm, (hs_ne_cub md.x md.hmid.2.2.1).symm]),
      Finset.card_insert_of_notMem (by simp [hry_ne, md.har.symm, md.hbr.symm, hjr.symm, hdr.symm,
          hUr.symm, hrt, hhr.symm, hrs]),
      Finset.card_insert_of_notMem (by simp [hya_ne, hyb_ne, hjy.symm, hdy.symm, hUy.symm,
          hty.symm, hhy.symm, (hs_ne_cub md.y md.hmid.2.2.2.1).symm]),
      Finset.card_insert_of_notMem (by simp [md.hab, hja.symm, hda.symm, hUa.symm, hta.symm,
          hh_ne_a.symm, (hs_ne_cub md.a md.ha_cub).symm]),
      Finset.card_insert_of_notMem (by simp [hjb.symm, hdb.symm, hUb.symm, htb.symm,
          hh_ne_b.symm, (hs_ne_cub md.b md.hb_cub).symm]),
      Finset.card_insert_of_notMem (by simp [hjd, hUj.symm, htj_ne.symm, hhj.symm,
          (hs_ne_cub j hj3).symm]),
      Finset.card_insert_of_notMem (by simp [hUd.symm, (ht_ne_cub d hd3).symm, hhd.symm,
          (hs_ne_cub d hd3).symm]),
      Finset.card_insert_of_notMem (by simp [htU.symm, hhhU.symm, (hs_ne_cub U hU3).symm]),
      Finset.card_insert_of_notMem (by simp [hht.symm, hst.symm]),
      Finset.card_pair hhs]
  have hnb_hF' : F'.neighborFinset h = {j, d, s} :=
    neighborFinset_eq_triple hZF'3 hjd (hs_ne_cub j hj3).symm (hs_ne_cub d hd3).symm
      hjZ'.symm hdZ'.symm hhw₂'
  have hnb_hH : H.neighborFinset h = {j, d, s} :=
    (high_neighborFinset_eq ctx hZF'3).trans hnb_hF'
  have hnb_sH : H.neighborFinset s = {h, j₂} :=
    (port_neighborFinset_eq ctx hmax' hs2).trans (neighborFinset_eq_pair hw₂F' hhj₂ hhw₂'.symm hw₂j₂')
  -- Identify `u_used = j₂`, `u_free` = the other of `{md.a, md.b}`
  let u_free := if j₂ = md.a then md.b else md.a
  let arm_free := if j₂ = md.a then md.y else md.x
  have huf_ab : (j₂ = md.a ∧ u_free = md.b ∧ arm_free = md.y) ∨
      (j₂ = md.b ∧ u_free = md.a ∧ arm_free = md.x) := by
    rcases hj₂_ab with h1 | h1
    · exact Or.inl ⟨h1, by simp [u_free, h1], by simp [arm_free, h1]⟩
    · exact Or.inr ⟨h1, by simp [u_free, h1, md.hab.symm], by simp [arm_free, h1, md.hab.symm]⟩
  have hnb_j₂H : H.neighborFinset j₂ = {if j₂ = md.a then md.x else md.y, U, s} := by
    rcases hj₂_ab with h1 | h1
    · rw [h1]; simp only [ite_true]
      exact neighborFinset_eq_triple md.ha_cub hUx.symm (hs_ne_cub md.x md.hmid.2.2.1).symm
        (hs_ne_cub U (high_is_cubic ctx hUF).1).symm md.hxa.1.symm haU.1 (h1 ▸ hw₂j₂'.1.symm)
    · rw [h1]; simp only [if_neg md.hab.symm]
      exact neighborFinset_eq_triple md.hb_cub hUy.symm (hs_ne_cub md.y md.hmid.2.2.2.1).symm
        (hs_ne_cub U (high_is_cubic ctx hUF).1).symm md.hyb.1.symm hbU.1 (h1 ▸ hw₂j₂'.1.symm)
  -- `u_free` has `F`-deg 3, `H`-neighbors `{arm_free, U, z₁}`; `d` has `F'`-deg 3, `H`-neighbors `{md.y, h, z₂}`
  have huf_F3 : F.degree u_free = 3 := by
    rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf]
    · exact md.hb_hi
    · exact md.ha_hi
  have huf_arm : F.Adj u_free arm_free := by
    rcases huf_ab with ⟨_, huf, harm⟩ | ⟨_, huf, harm⟩ <;> rw [huf, harm]
    · exact md.hyb.symm
    · exact md.hxa.symm
  have huf_U : F.Adj u_free U := by
    rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf]
    · exact hbU
    · exact haU
  have harm_ne_U : arm_free ≠ U := by
    rcases huf_ab with ⟨_, _, harm⟩ | ⟨_, _, harm⟩ <;> rw [harm]
    · exact hUy.symm
    · exact hUx.symm
  obtain ⟨z₁, hz₁_arm, hz₁_U, huf_z₁, hnb_ufF⟩ :=
    exists_third_neighbor_of_deg_three huf_F3 harm_ne_U huf_arm huf_U
  have hnb_ufH : H.neighborFinset u_free = {arm_free, U, z₁} :=
    (high_neighborFinset_eq ctx huf_F3).trans hnb_ufF
  have hcol_z₁ : c z₁ = c md.x := by
    have hcol_uf : c u_free = c r := by
      rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf]
      · exact md.hcol_br
      · exact md.hcol_ar
    exact bool_eq_of_ne_ne huf_z₁.2.symm (hcol_uf ▸ md.hcol_xr.symm)
  obtain ⟨z₂, hz₂_y, hz₂_h, hd_z₂', hnb_dF'⟩ :=
    exists_third_neighbor_of_deg_three hdF' hhy.symm hymy'.symm hdZ'
  have hnb_dH : H.neighborFinset d = {md.y, h, z₂} :=
    (high_neighborFinset_eq ctx hdF').trans hnb_dF'
  -- Every vertex in `P₁₁ \ {u_free, d}` has ALL its `H`-neighbors inside `P₁₁`!
  have hclosed_other : ∀ v ∈ P₁₁, v ≠ u_free → v ≠ d → ∀ w : V, H.Adj v w → w ∈ P₁₁ := by
    intro v hv hvu hvd w hvw
    have hw_in : w ∈ H.neighborFinset v := (SimpleGraph.mem_neighborFinset H v w).mpr hvw
    simp only [P₁₁, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [md.hnb_xH, ← hjmx] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl <;> simp [P₁₁]
    · rw [md.hnb_rH] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl <;> simp [P₁₁]
    · rw [md.hnb_yH] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl <;> simp [P₁₁, d]
    · have hja_eq : md.a = j₂ := by
        rcases huf_ab with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
        · exact h1.symm
        · exact (hvu h2.symm).elim
      rw [hja_eq, hnb_j₂H] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl
      · split_ifs <;> simp [P₁₁]
      · simp [P₁₁]
      · simp [P₁₁]
    · have hjb_eq : md.b = j₂ := by
        rcases huf_ab with ⟨_, h2, _⟩ | ⟨h1, _, _⟩
        · exact (hvu h2.symm).elim
        · exact h1.symm
      rw [hjb_eq, hnb_j₂H] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl
      · split_ifs <;> simp [P₁₁]
      · simp [P₁₁]
      · simp [P₁₁]
    · rw [hnb_jH] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl <;> simp [P₁₁]
    · exact (hvd rfl).elim
    · rw [hnb_UH] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl <;> simp [P₁₁]
    · rw [hnb_tH] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl <;> simp [P₁₁]
    · rw [hnb_hH] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl <;> simp [P₁₁]
    · rw [hnb_sH] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl
      · simp [P₁₁]
      · rcases hj₂_ab with h1 | h1 <;> simp [P₁₁, h1]
  -- Helper: any vertex of `P₁₁` outside `N_H[{md.x, md.y}]` is in `{U, t, h, s}`,
  -- and each of `{U, t, h, s}` has at most 1 neighbor outside `N_H[{md.x, md.y}]`!
  have hP₁₁_res : ∀ u ∈ P₁₁, (u ∉ ({md.x, md.y} : Finset V) ∧ ¬ H.Adj md.x u ∧ ¬ H.Adj md.y u) →
      u = U ∨ u = t ∨ u = h ∨ u = s := by
    intro u hu ⟨hun, hnx, hny⟩
    simp only [P₁₁, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hun (by simp)).elim
    · exact (hnx hxr.1).elim
    · exact (hun (by simp)).elim
    · exact (hnx md.hxa.1).elim
    · exact (hny md.hyb.1).elim
    · exact (hnx (hjmx ▸ md.hmx.1)).elim
    · exact (hny md.hmy.1).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hP₁₁_res_uniq : ∀ u v w : V,
      (u = U ∨ u = t ∨ u = h ∨ u = s) →
      (v ∉ ({md.x, md.y} : Finset V) ∧ ¬ H.Adj md.x v ∧ ¬ H.Adj md.y v) →
      (w ∉ ({md.x, md.y} : Finset V) ∧ ¬ H.Adj md.x w ∧ ¬ H.Adj md.y w) →
      H.Adj u v → H.Adj u w → v = w := by
    intro u v w hu ⟨_, hnxv, hnyv⟩ ⟨_, hnxw, hnyw⟩ huv huw
    have hv_in : v ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u v).mpr huv
    have hw_in : w ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u w).mpr huw
    rcases hu with rfl | rfl | rfl | rfl
    · rw [hnb_UH] at hv_in hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in hw_in
      have hv_t : v = t := by
        rcases hv_in with rfl | rfl | rfl
        · exact (hnxv md.hxa.1).elim
        · exact (hnyv md.hyb.1).elim
        · rfl
      have hw_t : w = t := by
        rcases hw_in with rfl | rfl | rfl
        · exact (hnxw md.hxa.1).elim
        · exact (hnyw md.hyb.1).elim
        · rfl
      exact hv_t.trans hw_t.symm
    · rw [hnb_tH] at hv_in hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in hw_in
      have hv_U : v = U := by
        rcases hv_in with rfl | rfl
        · rfl
        · exact (hnxv (hjmx ▸ md.hmx.1)).elim
      have hw_U : w = U := by
        rcases hw_in with rfl | rfl
        · rfl
        · exact (hnxw (hjmx ▸ md.hmx.1)).elim
      exact hv_U.trans hw_U.symm
    · rw [hnb_hH] at hv_in hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in hw_in
      have hv_s : v = s := by
        rcases hv_in with rfl | rfl | rfl
        · exact (hnxv (hjmx ▸ md.hmx.1)).elim
        · exact (hnyv md.hmy.1).elim
        · rfl
      have hw_s : w = s := by
        rcases hw_in with rfl | rfl | rfl
        · exact (hnxw (hjmx ▸ md.hmx.1)).elim
        · exact (hnyw md.hmy.1).elim
        · rfl
      exact hv_s.trans hw_s.symm
    · rw [hnb_sH] at hv_in hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in hw_in
      have hj₂_cov : H.Adj md.x j₂ ∨ H.Adj md.y j₂ := by
        rcases hj₂_ab with h1 | h1 <;> rw [h1]
        · exact Or.inl md.hxa.1
        · exact Or.inr md.hyb.1
      have hv_h : v = h := by
        rcases hv_in with rfl | rfl
        · rfl
        · rcases hj₂_cov with h1 | h1
          · exact (hnxv h1).elim
          · exact (hnyv h1).elim
      have hw_h : w = h := by
        rcases hw_in with rfl | rfl
        · rfl
        · rcases hj₂_cov with h1 | h1
          · exact (hnxw h1).elim
          · exact (hnyw h1).elim
      exact hv_h.trans hw_h.symm
  -- Split on whether `H.Adj u_free d` (Case 1: `H = P₁₁`; Case 2: two-port reduction on `H - P₁₁`)
  by_cases huf_d : H.Adj u_free d
  · -- Case 1: `H = P₁₁`, `k = 3`, `{md.x, md.y}` is a `K_{1,2}`-isolating set of size `2 = k - 1`
    have hz₁_d : z₁ = d := by
      have hd_in : d ∈ H.neighborFinset u_free := (SimpleGraph.mem_neighborFinset H u_free d).mpr huf_d
      rw [hnb_ufH] at hd_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hd_in
      rcases hd_in with h1 | h1 | h1
      · exfalso; rcases huf_ab with ⟨_, _, harm⟩ | ⟨_, _, harm⟩ <;> rw [harm] at h1
        · exact hdy h1
        · exact hdx h1
      · exact (hUd h1.symm).elim
      · exact h1.symm
    have hz₂_uf : z₂ = u_free := by
      have huf_in : u_free ∈ H.neighborFinset d := (SimpleGraph.mem_neighborFinset H d u_free).mpr huf_d.symm
      rw [hnb_dH] at huf_in; simp only [Finset.mem_insert, Finset.mem_singleton] at huf_in
      rcases huf_in with h1 | h1 | h1
      · exfalso; rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf] at h1
        · exact hyb_ne h1.symm
        · exact hya_ne h1.symm
      · exfalso; rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf] at h1
        · exact hh_ne_b h1.symm
        · exact hh_ne_a h1.symm
      · exact h1.symm
    have hP₁₁_univ : P₁₁ = Finset.univ := by
      apply eq_univ_of_closed_connected ctx.hconn ⟨r, by simp [P₁₁]⟩
      intro v hv w hvw
      by_cases hvu : v = u_free
      · rw [hvu] at hvw
        have hw_in : w ∈ H.neighborFinset u_free := (SimpleGraph.mem_neighborFinset H _ _).mpr hvw
        rw [hnb_ufH, hz₁_d] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with rfl | rfl | rfl
        · rcases huf_ab with ⟨_, _, harm⟩ | ⟨_, _, harm⟩ <;> rw [harm] <;> simp [P₁₁]
        · simp [P₁₁]
        · simp [P₁₁]
      · by_cases hvd : v = d
        · rw [hvd] at hvw
          have hw_in : w ∈ H.neighborFinset d := (SimpleGraph.mem_neighborFinset H _ _).mpr hvw
          rw [hnb_dH, hz₂_uf] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
          rcases hw_in with rfl | rfl | rfl
          · simp [P₁₁]
          · simp [P₁₁]
          · rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf] <;> simp [P₁₁]
        · exact hclosed_other v hv hvu hvd w hvw
    have hk3 : ctx.k = 3 := by
      have h1 : Fintype.card V = 11 := by rw [← Finset.card_univ, ← hP₁₁_univ, hcard_P₁₁]
      have h2 := ctx.hcard; omega
    have hiso : IsK12IsolatingSet H ({md.x, md.y} : Finset V) := by
      intro u hu v w hv hw huv huw
      have huP : u ∈ P₁₁ := by rw [hP₁₁_univ]; exact Finset.mem_univ u
      have hu4 := hP₁₁_res u huP ⟨hu.1, hu.2 md.x (by simp), hu.2 md.y (by simp)⟩
      exact hP₁₁_res_uniq u v w hu4
        ⟨hv.1, hv.2 md.x (by simp), hv.2 md.y (by simp)⟩
        ⟨hw.1, hw.2 md.x (by simp), hw.2 md.y (by simp)⟩ huv huw
    have hle := k12IsolationNumber_le hiso
    rw [Finset.card_pair hxy] at hle
    exact ctx.hgt (by omega)
  · -- Case 2: `¬ H.Adj u_free d`, so `z₁, z₂ ∉ P₁₁` and `z₁ ≠ z₂`; apply `hTwoPort` on `H - P₁₁`!
    have hz₁_notP : z₁ ∉ P₁₁ := by
      intro hz₁P
      have huf_P : u_free ∈ P₁₁ := by
        rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf] <;> simp [P₁₁]
      simp only [P₁₁, Finset.mem_insert, Finset.mem_singleton] at hz₁P
      rcases hz₁P with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
      · rcases huf_ab with ⟨_, huf, harm⟩ | ⟨_, _, harm⟩
        · have hx_in : md.b ∈ H.neighborFinset md.x :=
            (SimpleGraph.mem_neighborFinset H md.x _).mpr (hz ▸ huf ▸ huf_z₁.1.symm)
          rw [md.hnb_xH] at hx_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
          rcases hx_in with h1 | h1 | h1
          · exact md.hbr h1
          · exact md.hab h1.symm
          · exact hjb (hjmx.trans h1.symm)
        · exact hz₁_arm (hz.trans harm.symm)
      · exact md.hcol_xr ((hz ▸ hcol_z₁).symm)
      · rcases huf_ab with ⟨_, _, harm⟩ | ⟨_, huf, harm⟩
        · exact hz₁_arm (hz.trans harm.symm)
        · have hy_in : md.a ∈ H.neighborFinset md.y :=
            (SimpleGraph.mem_neighborFinset H md.y _).mpr (hz ▸ huf ▸ huf_z₁.1.symm)
          rw [md.hnb_yH] at hy_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
          rcases hy_in with h1 | h1 | h1
          · exact md.har h1
          · exact md.hab h1
          · exact hda h1.symm
      · exact md.hcol_xr ((hz ▸ hcol_z₁).symm.trans md.hcol_ar)
      · exact md.hcol_xr ((hz ▸ hcol_z₁).symm.trans md.hcol_br)
      · have hj_in : u_free ∈ H.neighborFinset j :=
          (SimpleGraph.mem_neighborFinset H j _).mpr (hz ▸ huf_z₁.1.symm)
        rw [hnb_jH] at hj_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hj_in
        rcases hj_in with h1 | h1 | h1
        · rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf] at h1
          · exact htb h1.symm
          · exact hta h1.symm
        · rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf] at h1
          · exact hh_ne_b h1.symm
          · exact hh_ne_a h1.symm
        · rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf] at h1
          · exact hxb_ne h1.symm
          · exact hxa_ne h1.symm
      · exact huf_d (hz ▸ huf_z₁.1)
      · exact hz₁_U hz
      · exact md.hcol_xr ((hz ▸ hcol_z₁).symm.trans hcol_t)
      · exact md.hcol_xr ((hz ▸ hcol_z₁).symm.trans hcol_h)
      · have hs_in : u_free ∈ H.neighborFinset s :=
          (SimpleGraph.mem_neighborFinset H s _).mpr (hz ▸ huf_z₁.1.symm)
        rw [hnb_sH] at hs_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hs_in
        rcases hs_in with h1 | h1
        · rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf] at h1
          · exact hh_ne_b h1.symm
          · exact hh_ne_a h1.symm
        · rcases huf_ab with ⟨h2, huf, _⟩ | ⟨h2, huf, _⟩ <;> rw [huf, h2] at h1
          · exact md.hab h1.symm
          · exact md.hab h1
    have hz₂_notP : z₂ ∉ P₁₁ := by
      intro hz₂P
      simp only [P₁₁, Finset.mem_insert, Finset.mem_singleton] at hz₂P
      rcases hz₂P with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
      · have hx_in : d ∈ H.neighborFinset md.x := (SimpleGraph.mem_neighborFinset H md.x d).mpr (hz ▸ hd_z₂'.1.symm)
        rw [md.hnb_xH, ← hjmx] at hx_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
        rcases hx_in with h1 | h1 | h1
        · exact hdr h1
        · exact hda h1
        · exact hjd h1.symm
      · have hr_in : d ∈ H.neighborFinset r := (SimpleGraph.mem_neighborFinset H r d).mpr (hz ▸ hd_z₂'.1.symm)
        rw [md.hnb_rH] at hr_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
        rcases hr_in with h1 | h1
        · exact hdx h1
        · exact hdy h1
      · exact hz₂_y hz
      · rcases huf_ab with ⟨h1, _, _⟩ | ⟨_, huf, _⟩
        · have ha_in : d ∈ H.neighborFinset j₂ :=
            (SimpleGraph.mem_neighborFinset H j₂ d).mpr (h1.symm ▸ hz ▸ hd_z₂'.1.symm)
          rw [hnb_j₂H] at ha_in; simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
          rcases ha_in with h2 | h2 | h2
          · rw [if_pos h1] at h2; exact hdx h2
          · exact hUd h2.symm
          · exact hs_ne_cub d hd3 h2.symm
        · exact huf_d (huf.symm ▸ hz ▸ hd_z₂'.1.symm)
      · rcases huf_ab with ⟨_, huf, _⟩ | ⟨h1, _, _⟩
        · exact huf_d (huf.symm ▸ hz ▸ hd_z₂'.1.symm)
        · have hb_in : d ∈ H.neighborFinset j₂ :=
            (SimpleGraph.mem_neighborFinset H j₂ d).mpr (h1.symm ▸ hz ▸ hd_z₂'.1.symm)
          rw [hnb_j₂H] at hb_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
          rcases hb_in with h2 | h2 | h2
          · rw [if_neg (fun heq => md.hab (heq.symm.trans h1))] at h2; exact hdy h2
          · exact hUd h2.symm
          · exact hs_ne_cub d hd3 h2.symm
      · have hj_in : d ∈ H.neighborFinset j := (SimpleGraph.mem_neighborFinset H j d).mpr (hz ▸ hd_z₂'.1.symm)
        rw [hnb_jH] at hj_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hj_in
        rcases hj_in with h1 | h1 | h1
        · exact ht_ne_cub d hd3 h1.symm
        · exact hhd h1.symm
        · exact hdx h1
      · exact H.loopless.irrefl d (hz ▸ hd_z₂'.1)
      · have hU_in : d ∈ H.neighborFinset U := (SimpleGraph.mem_neighborFinset H U d).mpr (hz ▸ hd_z₂'.1.symm)
        rw [hnb_UH] at hU_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hU_in
        rcases hU_in with h1 | h1 | h1
        · exact hda h1
        · exact hdb h1
        · exact ht_ne_cub d hd3 h1.symm
      · have ht_in : d ∈ H.neighborFinset t := (SimpleGraph.mem_neighborFinset H t d).mpr (hz ▸ hd_z₂'.1.symm)
        rw [hnb_tH] at ht_in; simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
        rcases ht_in with h1 | h1
        · exact hUd h1.symm
        · exact hjd h1.symm
      · exact hz₂_h hz
      · have hs_in : d ∈ H.neighborFinset s := (SimpleGraph.mem_neighborFinset H s d).mpr (hz ▸ hd_z₂'.1.symm)
        rw [hnb_sH] at hs_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hs_in
        rcases hs_in with h1 | h1
        · exact hhd h1.symm
        · rcases hj₂_ab with h2 | h2 <;> rw [h2] at h1
          · exact hda h1
          · exact hdb h1
    have hz₁_ne_z₂ : z₁ ≠ z₂ := by
      have hz₂_notW3 : z₂ ∉ W3 := by
        intro hmem; apply hz₂_notP
        simp only [W3, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl <;> simp [P₁₁]
      have hd_notW3 : d ∉ W3 := by simp [W3, hdx, hdr, hdy]
      have hcol_z₂ : c z₂ = c r := by
        have h1 : c' d = c d := by simp [c', switchCut, hd_notW3]
        have h2 : c' z₂ = c z₂ := by simp [c', switchCut, hz₂_notW3]
        have hne : c d ≠ c z₂ := by rw [← h1, ← h2]; exact hd_z₂'.2
        exact bool_eq_of_ne_ne hne.symm (md.hcol_my ▸ md.hcol_xr)
      intro heq
      exact md.hcol_xr (hcol_z₁.symm.trans (heq ▸ hcol_z₂))
    -- Induce `B` on `W := {v : V // v ∉ P₁₁}`
    let W := {v : V // v ∉ P₁₁}
    let B : SimpleGraph W :=
      { Adj := fun u v => H.Adj u.1 v.1
        symm := ⟨fun _ _ h => H.symm.symm _ _ h⟩
        loopless := ⟨fun _ h => H.loopless.irrefl _ h⟩ }
    let _ : DecidableRel B.Adj := fun u v => inferInstanceAs (Decidable (H.Adj u.1 v.1))
    have hcard_P₁₁_lt : P₁₁.card < Fintype.card V := by
      have hsub : P₁₁ ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr (fun heq => hz₁_notP (heq ▸ Finset.mem_univ z₁))
      have hlt := Finset.card_lt_card hsub
      rwa [Finset.card_univ] at hlt
    have hcard_W : Fintype.card W = 4 * (ctx.k - 3) := by
      have h1 : Fintype.card W = Fintype.card V - P₁₁.card := by
        simpa only [Fintype.card_coe] using Fintype.card_subtype_compl (p := (· ∈ P₁₁))
      rw [h1, hcard_P₁₁]
      have hc := ctx.hcard
      omega
    have hm1 : 1 ≤ ctx.k - 3 := by
      have hc := ctx.hcard
      omega
    have hB_tf : B.CliqueFree 3 := by
      intro s hs
      have hmap : H.IsNClique 3 (s.map ⟨Subtype.val, Subtype.val_injective⟩) := by
        refine ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_map] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        exact hs.1 ha' hb' (fun heq => hab (congrArg Subtype.val heq))
      exact ctx.htf _ hmap
    -- Classify ALL edges between `W` and `P₁₁`
    have hcross_W_P : ∀ (w : W) (v : V), v ∈ P₁₁ → H.Adj w.1 v →
        (w.1 = z₁ ∧ v = u_free) ∨ (w.1 = z₂ ∧ v = d) := by
      intro w v hv hlv
      by_cases hvu : v = u_free
      · rw [hvu] at hlv
        have hw_in : w.1 ∈ H.neighborFinset u_free := (SimpleGraph.mem_neighborFinset H _ _).mpr hlv.symm
        rw [hnb_ufH] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
        rcases hw_in with h1 | h1 | h1
        · exfalso; apply w.2; rw [h1]
          rcases huf_ab with ⟨_, _, harm⟩ | ⟨_, _, harm⟩ <;> rw [harm] <;> simp [P₁₁]
        · exact (w.2 (by rw [h1]; simp [P₁₁])).elim
        · exact Or.inl ⟨h1, hvu⟩
      · by_cases hvd : v = d
        · rw [hvd] at hlv
          have hw_in : w.1 ∈ H.neighborFinset d := (SimpleGraph.mem_neighborFinset H _ _).mpr hlv.symm
          rw [hnb_dH] at hw_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
          rcases hw_in with h1 | h1 | h1
          · exact (w.2 (by rw [h1]; simp [P₁₁])).elim
          · exact (w.2 (by rw [h1]; simp [P₁₁])).elim
          · exact Or.inr ⟨h1, hvd⟩
        · exact (w.2 (hclosed_other v hv hvu hvd w.1 hlv.symm)).elim
    have hW_deg : ∀ w : W, B.degree w + (H.neighborFinset w.1 ∩ P₁₁).card = 3 := by
      intro w
      have hw3 : H.degree w.1 = 3 := by
        rcases ctx.hdeg w.1 with hw2 | hw3
        · exfalso; apply w.2
          rcases hall_ports w.1 hw2 with h1 | h1 | h1 <;> rw [h1] <;> simp [P₁₁]
        · exact hw3
      have hbij : (B.neighborFinset w).card = (H.neighborFinset w.1 \ P₁₁).card := by
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv
          rw [SimpleGraph.mem_neighborFinset] at hv
          exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset H _ _).mpr hv, v.2⟩
        · intro v₁ _ v₂ _ heq; exact Subtype.ext heq
        · intro u hu
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hu
          exact ⟨⟨u, hu.2⟩, (SimpleGraph.mem_neighborFinset B _ _).mpr hu.1, rfl⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij,
        Finset.card_sdiff_add_card_inter, SimpleGraph.card_neighborFinset_eq_degree, hw3]
    let p_z1 : W := ⟨z₁, hz₁_notP⟩
    let p_z2 : W := ⟨z₂, hz₂_notP⟩
    have hpz_ne : p_z1 ≠ p_z2 := fun heq => hz₁_ne_z₂ (congrArg Subtype.val heq)
    have hdeg_z1 : B.degree p_z1 = 2 := by
      have h1 := hW_deg p_z1
      have hinter : H.neighborFinset z₁ ∩ P₁₁ = {u_free} := by
        ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro ⟨hadj, hvP⟩
          rcases hcross_W_P p_z1 v hvP hadj with ⟨_, rfl⟩ | ⟨heq, _⟩
          · rfl
          · exact (hz₁_ne_z₂ heq).elim
        · rintro rfl
          exact ⟨huf_z₁.1.symm, by rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf] <;> simp [P₁₁]⟩
      change B.degree p_z1 + (H.neighborFinset z₁ ∩ P₁₁).card = 3 at h1
      rw [hinter, Finset.card_singleton] at h1; omega
    have hdeg_z2 : B.degree p_z2 = 2 := by
      have h1 := hW_deg p_z2
      have hinter : H.neighborFinset z₂ ∩ P₁₁ = {d} := by
        ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · intro ⟨hadj, hvP⟩
          rcases hcross_W_P p_z2 v hvP hadj with ⟨heq, _⟩ | ⟨_, rfl⟩
          · exact (hz₁_ne_z₂ heq.symm).elim
          · rfl
        · rintro rfl
          exact ⟨hd_z₂'.1.symm, by simp [P₁₁]⟩
      change B.degree p_z2 + (H.neighborFinset z₂ ∩ P₁₁).card = 3 at h1
      rw [hinter, Finset.card_singleton] at h1; omega
    have hB_cub : ∀ w : W, w ≠ p_z1 → w ≠ p_z2 → B.degree w = 3 := by
      intro w hw1 hw2
      have h1 := hW_deg w
      have hinter : H.neighborFinset w.1 ∩ P₁₁ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
        rcases hcross_W_P w v hv.2 hv.1 with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact hw1 (Subtype.ext heq)
        · exact hw2 (Subtype.ext heq)
      rw [hinter, Finset.card_empty] at h1; omega
    have htwo := ctx.apply_TwoPort B hB_tf (ctx.k - 3) hm1 hcard_W p_z1 p_z2 hpz_ne hdeg_z1 hdeg_z2 hB_cub
    obtain ⟨S_B, hSB_card, hSB_iso⟩ := exists_k12IsolatingSet_card_eq B
    let S_H : Finset V := S_B.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ {md.x, md.y}
    have hSH_card : S_H.card ≤ ctx.k - 1 := by
      calc S_H.card ≤ (S_B.map ⟨Subtype.val, Subtype.val_injective⟩).card + ({md.x, md.y} : Finset V).card :=
            Finset.card_union_le _ _
        _ = S_B.card + 2 := by rw [Finset.card_map, Finset.card_pair hxy]
        _ ≤ ctx.k - 1 := by omega
    have hSH_iso : IsK12IsolatingSet H S_H := by
      intro u hu v w hv hw huv huw
      have hnotxy : ∀ z : V, (z ∉ S_H ∧ ∀ s ∈ S_H, ¬ H.Adj s z) →
          z ∉ ({md.x, md.y} : Finset V) ∧ ¬ H.Adj md.x z ∧ ¬ H.Adj md.y z := by
        intro z ⟨hz1, hz2⟩
        exact ⟨fun hmem => hz1 (Finset.mem_union_right _ hmem),
          hz2 md.x (Finset.mem_union_right _ (by simp)),
          hz2 md.y (Finset.mem_union_right _ (by simp))⟩
      by_cases huP : u ∈ P₁₁
      · exact hP₁₁_res_uniq u v w (hP₁₁_res u huP (hnotxy u hu)) (hnotxy v hv) (hnotxy w hw) huv huw
      · -- `u ∉ P₁₁`; show `v ∉ P₁₁` and `w ∉ P₁₁` as well
        have hnotP_of_adj : ∀ z : V, (z ∉ S_H ∧ ∀ s ∈ S_H, ¬ H.Adj s z) → H.Adj u z → z ∉ P₁₁ := by
          intro z hz huz hzP
          have hz4 := hP₁₁_res z hzP (hnotxy z hz)
          have hzu_ne_uf : z ≠ u_free := by
            rcases hz4 with rfl | rfl | rfl | rfl
            · rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf]
              · exact hUb
              · exact hUa
            · rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf]
              · exact htb
              · exact hta
            · rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf]
              · exact hh_ne_b
              · exact hh_ne_a
            · rcases huf_ab with ⟨_, huf, _⟩ | ⟨_, huf, _⟩ <;> rw [huf]
              · exact hs_ne_cub md.b md.hb_cub
              · exact hs_ne_cub md.a md.ha_cub
          have hzu_ne_d : z ≠ d := by
            rcases hz4 with rfl | rfl | rfl | rfl
            · exact hUd
            · exact ht_ne_cub d hd3
            · exact hhd
            · exact hs_ne_cub d hd3
          exact huP (hclosed_other z hzP hzu_ne_uf hzu_ne_d u huz.symm)
        have hvP := hnotP_of_adj v hv huv
        have hwP := hnotP_of_adj w hw huw
        have hresB : ∀ (z : V) (hzP : z ∉ P₁₁), (z ∉ S_H ∧ ∀ s ∈ S_H, ¬ H.Adj s z) →
            (⟨z, hzP⟩ : W) ∉ S_B ∧ ∀ s ∈ S_B, ¬ B.Adj s ⟨z, hzP⟩ := by
          intro z hzP ⟨hz1, hz2⟩
          refine ⟨fun hmem => hz1 (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨z, hzP⟩, hmem, rfl⟩)),
            fun s hs hadj => hz2 s.1 (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨s, hs, rfl⟩)) hadj⟩
        have heq := hSB_iso ⟨u, huP⟩ (hresB u huP hu) ⟨v, hvP⟩ ⟨w, hwP⟩
          (hresB v hvP hv) (hresB w hwP hw) huv huw
        exact congrArg Subtype.val heq
    exact ctx.hgt ((k12IsolationNumber_le hSH_iso).trans hSH_card)

/-- Step 3 combined: No singleton `(c, r)` can have a port tail `U - t - j` (`H.degree t = 2`). -/
private lemma port_tail_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} {r s t : V} (hsing : IsSingleton H c r) (md : MiddleData H c r)
    (hs2 : H.degree s = 2) (ht2 : H.degree t = 2)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hall_ports : ∀ p : V, H.degree p = 2 → p = r ∨ p = s ∨ p = t)
    {U j : V}
    (hUF : (crossingGraph H c).degree U = 3)
    (haU : (crossingGraph H c).Adj md.a U) (hbU : (crossingGraph H c).Adj md.b U)
    (hU_uniq : ∀ z : V, (crossingGraph H c).Adj md.a z → (crossingGraph H c).Adj md.b z → z = U)
    (hUt : (crossingGraph H c).Adj U t) (htj : (crossingGraph H c).Adj t j)
    (hUj : U ≠ j)
    (htF : (crossingGraph H c).degree t = 2) (hjF : (crossingGraph H c).degree j = 2)
    (ht_not5 : t ∉ ({md.x, r, md.y, md.a, md.b} : Finset V))
    (hj_not5 : j ∉ ({md.x, r, md.y, md.a, md.b} : Finset V)) :
    False := by
  by_cases h1 : j = md.mx
  · exact port_tail_mate_absurd ctx hsing md hs2 ht2 hrs hrt hst hall_ports
      hUF haU hbU hUt htj hUj htF hjF ht_not5 hj_not5 h1
  · by_cases h2 : j = md.my
    · have ht_not5' := ht_not5; have hj_not5' := hj_not5
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht_not5' hj_not5'
      exact port_tail_mate_absurd ctx hsing md.swap hs2 ht2 hrs hrt hst hall_ports
        hUF hbU haU hUt htj hUj htF hjF
        (by simp only [MiddleData.swap, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨ht_not5'.2.2.1, ht_not5'.2.1, ht_not5'.1, ht_not5'.2.2.2.2, ht_not5'.2.2.2.1⟩)
        (by simp only [MiddleData.swap, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hj_not5'.2.2.1, hj_not5'.2.1, hj_not5'.1, hj_not5'.2.2.2.2, hj_not5'.2.2.2.1⟩)
        h2
    · exact port_tail_nonmate_absurd ctx hsing md hUF haU hbU hU_uniq
        hUt htj hUj htF hjF ht_not5 hj_not5 ht2 h1 h2

/-! ## 5. Step 4: Exhausting Twin Connectors and Proof of `no_endport_mu1` -/

private def TwinConnector.swapLeft {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {r₁ x₁ y₁ r₂ x₂ y₂ : V}
    (tc : TwinConnector H r₁ x₁ y₁ r₂ x₂ y₂) : TwinConnector H r₁ y₁ x₁ r₂ x₂ y₂ :=
  { a := tc.b
    b := tc.a
    U := tc.U
    V' := tc.V'
    hab := tc.hab.symm
    hUV := tc.hUV
    haU := tc.hbU
    hbU := tc.haU
    haV := tc.hbV
    hbV := tc.haV
    hxa := tc.hyb
    hyb := tc.hxa
    hUh := tc.hUh
    hVl := tc.hVl
    hr₁x := tc.hr₁y
    hr₁y := tc.hr₁x
    hr₂x := tc.hr₂x
    hr₂y := tc.hr₂y
    ha3 := tc.hb3
    hb3 := tc.ha3
    hU3 := tc.hU3
    hV3 := tc.hV3
    hx₁3 := tc.hy₁3
    hy₁3 := tc.hx₁3
    hx₂3 := tc.hx₂3
    hy₂3 := tc.hy₂3
    hr₁2 := tc.hr₁2
    hr₂2 := tc.hr₂2
    hnb_a := tc.hnb_b
    hnb_b := tc.hnb_a
    hnb_U := by
      rw [tc.hnb_U]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl),
             fun h => by rcases h with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)⟩
    hnb_V := by
      rw [tc.hnb_V]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl),
             fun h => by rcases h with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr rfl)⟩ }

private def TwinConnector.qset {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {r₁ x₁ y₁ r₂ x₂ y₂ : V}
    (tc : TwinConnector H r₁ x₁ y₁ r₂ x₂ y₂) : Finset V :=
  {tc.a, tc.b, tc.U, tc.V'}

private lemma TwinConnector.card_qset {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {r₁ x₁ y₁ r₂ x₂ y₂ : V}
    (tc : TwinConnector H r₁ x₁ y₁ r₂ x₂ y₂) :
    tc.qset.card = 4 := by
  have haU : tc.a ≠ tc.U := H.ne_of_adj tc.haU
  have haV : tc.a ≠ tc.V' := H.ne_of_adj tc.haV
  have hbU : tc.b ≠ tc.U := H.ne_of_adj tc.hbU
  have hbV : tc.b ≠ tc.V' := H.ne_of_adj tc.hbV
  simp only [TwinConnector.qset]
  rw [Finset.card_insert_of_notMem (by simp [tc.hab, haU, haV]),
    Finset.card_insert_of_notMem (by simp [hbU, hbV]),
    Finset.card_insert_of_notMem (by simp [tc.hUV]),
    Finset.card_singleton]

private lemma TwinConnector.deg_three_of_mem_qset {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {r₁ x₁ y₁ r₂ x₂ y₂ : V}
    (tc : TwinConnector H r₁ x₁ y₁ r₂ x₂ y₂) {v : V} (hv : v ∈ tc.qset) :
    H.degree v = 3 := by
  simp only [TwinConnector.qset, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact tc.ha3
  · exact tc.hb3
  · exact tc.hU3
  · exact tc.hV3

private lemma TwinConnector.no_port_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {r₁ x₁ y₁ r₂ x₂ y₂ : V}
    (tc : TwinConnector H r₁ x₁ y₁ r₂ x₂ y₂) {v w : V} (hv : v ∈ tc.qset) (hvw : H.Adj v w) :
    H.degree w = 3 := by
  simp only [TwinConnector.qset, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · have hmem : w ∈ H.neighborFinset tc.a := (SimpleGraph.mem_neighborFinset H tc.a w).mpr hvw
    rw [tc.hnb_a] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl; exact tc.hx₁3; exact tc.hU3; exact tc.hV3
  · have hmem : w ∈ H.neighborFinset tc.b := (SimpleGraph.mem_neighborFinset H tc.b w).mpr hvw
    rw [tc.hnb_b] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl; exact tc.hy₁3; exact tc.hU3; exact tc.hV3
  · have hmem : w ∈ H.neighborFinset tc.U := (SimpleGraph.mem_neighborFinset H tc.U w).mpr hvw
    rw [tc.hnb_U] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl; exact tc.ha3; exact tc.hb3; exact tc.hx₂3
  · have hmem : w ∈ H.neighborFinset tc.V' := (SimpleGraph.mem_neighborFinset H tc.V' w).mpr hvw
    rw [tc.hnb_V] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl; exact tc.ha3; exact tc.hb3; exact tc.hy₂3

private lemma TwinConnector.qset_disjoint_armTriple {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {r₁ x₁ y₁ r₂ x₂ y₂ r x y : V}
    (tc : TwinConnector H r₁ x₁ y₁ r₂ x₂ y₂)
    (hr2 : H.degree r = 2) (hrx : H.Adj r x) (hry : H.Adj r y) :
    Disjoint tc.qset ({r, x, y} : Finset V) := by
  rw [Finset.disjoint_left]
  intro v hv hvT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
  rcases hvT with rfl | rfl | rfl
  · have := tc.deg_three_of_mem_qset hv; omega
  · have := tc.no_port_neighbor hv hrx.symm; omega
  · have := tc.no_port_neighbor hv hry.symm; omega

private def HasDist2Port {V : Type*} (H : SimpleGraph V) (v p : V) : Prop :=
  ∃ z : V, H.Adj v z ∧ H.Adj z p

private lemma TwinConnector.dist2_characterization {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {r₁ x₁ y₁ r₂ x₂ y₂ : V}
    (tc : TwinConnector H r₁ x₁ y₁ r₂ x₂ y₂)
    (hno_shared_arm : ∀ p q z : V, H.degree p = 2 → H.degree q = 2 → H.Adj p z → H.Adj q z → p = q)
    {v : V} (hv : v ∈ tc.qset) :
    let myP := if v = tc.a ∨ v = tc.b then r₁ else r₂
    let oppP := if v = tc.a ∨ v = tc.b then r₂ else r₁
    (H.degree myP = 2 ∧ H.degree oppP = 2) ∧
    (∀ p : V, H.degree p = 2 → (HasDist2Port H v p ↔ p = myP)) ∧
    (∃ w : V, H.Adj v w ∧ (∀ p : V, H.degree p = 2 → ¬ H.Adj w p) ∧
      HasDist2Port H w oppP) ∧
    (∀ w : V, H.Adj v w → (∀ p : V, H.degree p = 2 → ¬ H.Adj w p) →
      ∀ p : V, H.degree p = 2 → (HasDist2Port H w p ↔ p = oppP)) := by
  have ha_d2 : ∀ p : V, H.degree p = 2 → (HasDist2Port H tc.a p ↔ p = r₁) := by
    intro p hp2
    constructor
    · rintro ⟨z, haz, hzp⟩
      have hz : z ∈ H.neighborFinset tc.a := (SimpleGraph.mem_neighborFinset H tc.a z).mpr haz
      rw [tc.hnb_a] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz
      · rw [hz] at hzp; exact hno_shared_arm p r₁ x₁ hp2 tc.hr₁2 hzp.symm tc.hr₁x
      · rw [hz] at hzp; have := tc.no_port_neighbor (by simp [TwinConnector.qset]) hzp; omega
      · rw [hz] at hzp; have := tc.no_port_neighbor (by simp [TwinConnector.qset]) hzp; omega
    · rintro rfl; exact ⟨x₁, tc.hxa.symm, tc.hr₁x.symm⟩
  have hb_d2 : ∀ p : V, H.degree p = 2 → (HasDist2Port H tc.b p ↔ p = r₁) := by
    intro p hp2
    constructor
    · rintro ⟨z, hbz, hzp⟩
      have hz : z ∈ H.neighborFinset tc.b := (SimpleGraph.mem_neighborFinset H tc.b z).mpr hbz
      rw [tc.hnb_b] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz
      · rw [hz] at hzp; exact hno_shared_arm p r₁ y₁ hp2 tc.hr₁2 hzp.symm tc.hr₁y
      · rw [hz] at hzp; have := tc.no_port_neighbor (by simp [TwinConnector.qset]) hzp; omega
      · rw [hz] at hzp; have := tc.no_port_neighbor (by simp [TwinConnector.qset]) hzp; omega
    · rintro rfl; exact ⟨y₁, tc.hyb.symm, tc.hr₁y.symm⟩
  have hU_d2 : ∀ p : V, H.degree p = 2 → (HasDist2Port H tc.U p ↔ p = r₂) := by
    intro p hp2
    constructor
    · rintro ⟨z, hUz, hzp⟩
      have hz : z ∈ H.neighborFinset tc.U := (SimpleGraph.mem_neighborFinset H tc.U z).mpr hUz
      rw [tc.hnb_U] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz
      · rw [hz] at hzp; have := tc.no_port_neighbor (by simp [TwinConnector.qset]) hzp; omega
      · rw [hz] at hzp; have := tc.no_port_neighbor (by simp [TwinConnector.qset]) hzp; omega
      · rw [hz] at hzp; exact hno_shared_arm p r₂ x₂ hp2 tc.hr₂2 hzp.symm tc.hr₂x
    · rintro rfl; exact ⟨x₂, tc.hUh, tc.hr₂x.symm⟩
  have hV_d2 : ∀ p : V, H.degree p = 2 → (HasDist2Port H tc.V' p ↔ p = r₂) := by
    intro p hp2
    constructor
    · rintro ⟨z, hVz, hzp⟩
      have hz : z ∈ H.neighborFinset tc.V' := (SimpleGraph.mem_neighborFinset H tc.V' z).mpr hVz
      rw [tc.hnb_V] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz
      · rw [hz] at hzp; have := tc.no_port_neighbor (by simp [TwinConnector.qset]) hzp; omega
      · rw [hz] at hzp; have := tc.no_port_neighbor (by simp [TwinConnector.qset]) hzp; omega
      · rw [hz] at hzp; exact hno_shared_arm p r₂ y₂ hp2 tc.hr₂2 hzp.symm tc.hr₂y
    · rintro rfl; exact ⟨y₂, tc.hVl, tc.hr₂y.symm⟩
  have haU : tc.a ≠ tc.U := H.ne_of_adj tc.haU
  have haV : tc.a ≠ tc.V' := H.ne_of_adj tc.haV
  have hbU : tc.b ≠ tc.U := H.ne_of_adj tc.hbU
  have hbV : tc.b ≠ tc.V' := H.ne_of_adj tc.hbV
  dsimp only
  simp only [TwinConnector.qset, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · rw [if_pos (Or.inl rfl), if_pos (Or.inl rfl)]
    refine ⟨⟨tc.hr₁2, tc.hr₂2⟩, ha_d2,
      ⟨tc.U, tc.haU, fun p hp2 hUp => by have := tc.no_port_neighbor (by simp [TwinConnector.qset]) hUp; omega,
        (hU_d2 r₂ tc.hr₂2).mpr rfl⟩, ?_⟩
    intro w haw hw_nop p hp2
    have hw : w ∈ H.neighborFinset tc.a := (SimpleGraph.mem_neighborFinset H tc.a w).mpr haw
    rw [tc.hnb_a] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hw_nop r₁ tc.hr₁2 tc.hr₁x.symm).elim
    · exact hU_d2 p hp2
    · exact hV_d2 p hp2
  · rw [if_pos (Or.inr rfl), if_pos (Or.inr rfl)]
    refine ⟨⟨tc.hr₁2, tc.hr₂2⟩, hb_d2,
      ⟨tc.U, tc.hbU, fun p hp2 hUp => by have := tc.no_port_neighbor (by simp [TwinConnector.qset]) hUp; omega,
        (hU_d2 r₂ tc.hr₂2).mpr rfl⟩, ?_⟩
    intro w hbw hw_nop p hp2
    have hw : w ∈ H.neighborFinset tc.b := (SimpleGraph.mem_neighborFinset H tc.b w).mpr hbw
    rw [tc.hnb_b] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hw_nop r₁ tc.hr₁2 tc.hr₁y.symm).elim
    · exact hU_d2 p hp2
    · exact hV_d2 p hp2
  · have hUab : ¬ (tc.U = tc.a ∨ tc.U = tc.b) := by rintro (h | h); exact haU h.symm; exact hbU h.symm
    rw [if_neg hUab, if_neg hUab]
    refine ⟨⟨tc.hr₂2, tc.hr₁2⟩, hU_d2,
      ⟨tc.a, tc.haU.symm, fun p hp2 hap => by have := tc.no_port_neighbor (by simp [TwinConnector.qset]) hap; omega,
        (ha_d2 r₁ tc.hr₁2).mpr rfl⟩, ?_⟩
    intro w hUw hw_nop p hp2
    have hw : w ∈ H.neighborFinset tc.U := (SimpleGraph.mem_neighborFinset H tc.U w).mpr hUw
    rw [tc.hnb_U] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ha_d2 p hp2
    · exact hb_d2 p hp2
    · exact (hw_nop r₂ tc.hr₂2 tc.hr₂x.symm).elim
  · have hVab : ¬ (tc.V' = tc.a ∨ tc.V' = tc.b) := by rintro (h | h); exact haV h.symm; exact hbV h.symm
    rw [if_neg hVab, if_neg hVab]
    refine ⟨⟨tc.hr₂2, tc.hr₁2⟩, hV_d2,
      ⟨tc.a, tc.haV.symm, fun p hp2 hap => by have := tc.no_port_neighbor (by simp [TwinConnector.qset]) hap; omega,
        (ha_d2 r₁ tc.hr₁2).mpr rfl⟩, ?_⟩
    intro w hVw hw_nop p hp2
    have hw : w ∈ H.neighborFinset tc.V' := (SimpleGraph.mem_neighborFinset H tc.V' w).mpr hVw
    rw [tc.hnb_V] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ha_d2 p hp2
    · exact hb_d2 p hp2
    · exact (hw_nop r₂ tc.hr₂2 tc.hr₂y.symm).elim

private lemma twinConnector_qset_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {r₁ x₁ y₁ r₂ x₂ y₂ r₃ x₃ y₃ r₄ x₄ y₄ : V}
    (hne_pair : ({r₁, r₂} : Finset V) ≠ {r₃, r₄})
    (hno_shared_arm : ∀ p q z : V, H.degree p = 2 → H.degree q = 2 → H.Adj p z → H.Adj q z → p = q)
    (tc₁ : TwinConnector H r₁ x₁ y₁ r₂ x₂ y₂)
    (tc₂ : TwinConnector H r₃ x₃ y₃ r₄ x₄ y₄) :
    Disjoint tc₁.qset tc₂.qset := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨⟨hmy1_deg, hopp1_deg⟩, hmy1_iff, ⟨w, hvw, hw_nop, hw_d2⟩, _⟩ :=
    tc₁.dist2_characterization hno_shared_arm hv₁
  obtain ⟨_, hmy2_iff, _, hopp2_iff⟩ :=
    tc₂.dist2_characterization hno_shared_arm hv₂
  set my1 := if v = tc₁.a ∨ v = tc₁.b then r₁ else r₂
  set opp1 := if v = tc₁.a ∨ v = tc₁.b then r₂ else r₁
  set my2 := if v = tc₂.a ∨ v = tc₂.b then r₃ else r₄
  set opp2 := if v = tc₂.a ∨ v = tc₂.b then r₄ else r₃
  have hmy_eq : my1 = my2 := (hmy2_iff my1 hmy1_deg).mp ((hmy1_iff my1 hmy1_deg).mpr rfl)
  have hopp_eq : opp1 = opp2 := (hopp2_iff w hvw hw_nop opp1 hopp1_deg).mp hw_d2
  have hpair1 : ({my1, opp1} : Finset V) = {r₁, r₂} := by
    by_cases h : v = tc₁.a ∨ v = tc₁.b
    · simp [my1, opp1, h]
    · simp only [my1, opp1, if_neg h]; exact Finset.pair_comm r₂ r₁
  have hpair2 : ({my2, opp2} : Finset V) = {r₃, r₄} := by
    by_cases h : v = tc₂.a ∨ v = tc₂.b
    · simp [my2, opp2, h]
    · simp only [my2, opp2, if_neg h]; exact Finset.pair_comm r₄ r₃
  exact hne_pair (hpair1.symm.trans (by rw [hmy_eq, hopp_eq]; exact hpair2))

/-- Helper: in any singleton `(c, r)`, the two spare ports cannot both share the color of `r`. -/
private lemma singleton_both_spares_same_as_r_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} {r s t : V} (hsing : IsSingleton H c r)
    (hs2 : H.degree s = 2) (ht2 : H.degree t = 2)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hall_ports : ∀ p : V, H.degree p = 2 → p = r ∨ p = s ∨ p = t)
    (hcs : c s = c r) (hct : c t = c r) :
    False := by
  obtain ⟨md⟩ := exists_middleData_of_hasMiddleAt ctx hsing.1 hsing.2.2.1
  rcases singleton_ext_pair_structure ctx hsing md with
    ⟨U, V', hUV, hUF, hVF, haU, hbU, haV, hbV⟩ |
    ⟨U, w, j, hUF, haU, hbU, hU_uniq, hUw, hwj, hUj, hwF, hjF, hw_not5, hj_not5⟩
  · exact twin_same_spare_colors_absurd ctx hsing md hrs hrt hall_ports hcs hct
      hUV hUF hVF haU hbU haV hbV
  · rcases ctx.hdeg w with hw2 | hw3
    · rcases hall_ports w hw2 with hw | hw | hw
      · exact hw_not5 (by simp [hw])
      · rw [hw] at hUw hwj hwF hw_not5
        have hall_swap : ∀ p : V, H.degree p = 2 → p = r ∨ p = t ∨ p = s := by
          intro p hp; rcases hall_ports p hp with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
        exact port_tail_absurd ctx hsing md ht2 hs2 hrt hrs hst.symm hall_swap
          hUF haU hbU hU_uniq hUw hwj hUj hwF hjF hw_not5 hj_not5
      · rw [hw] at hUw hwj hwF hw_not5
        exact port_tail_absurd ctx hsing md hs2 ht2 hrs hrt hst hall_ports
          hUF haU hbU hU_uniq hUw hwj hUj hwF hjF hw_not5 hj_not5
    · exact ordinary_tail_absurd ctx hsing md hs2 ht2 hrs hrt hst hall_ports
        hUF haU hbU hUw hwj hUj hwF hjF hw_not5 hj_not5 hw3 (Or.inl (Or.inl hcs))

/-- Step 4A: In any singleton `(c, r)`, the two spare ports `s, t` have opposite colors. -/
private lemma singleton_spare_colors_ne {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} {r s t : V} (hsing : IsSingleton H c r)
    (hs2 : H.degree s = 2) (ht2 : H.degree t = 2)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hall_ports : ∀ p : V, H.degree p = 2 → p = r ∨ p = s ∨ p = t) :
    c s ≠ c t := by
  intro hst_col
  by_cases hcs : c s = c r
  · exact singleton_both_spares_same_as_r_absurd ctx hsing hs2 ht2 hrs hrt hst hall_ports
      hcs (hst_col.symm.trans hcs)
  · obtain ⟨md⟩ := exists_middleData_of_hasMiddleAt ctx hsing.1 hsing.2.2.1
    let W : Finset V := {md.x, r, md.y}
    let c' := switchCut c W
    have hsing' : IsSingleton H c' r := singleton_flip_is_singleton ctx hsing md
    have hs_notW : s ∉ W := by
      simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by rw [h] at hs2; have := md.hmid.2.2.1; omega,
        hrs.symm, fun h => by rw [h] at hs2; have := md.hmid.2.2.2.1; omega⟩
    have ht_notW : t ∉ W := by
      simp only [W, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by rw [h] at ht2; have := md.hmid.2.2.1; omega,
        hrt.symm, fun h => by rw [h] at ht2; have := md.hmid.2.2.2.1; omega⟩
    have hcr' : c' r = !c r := by simp [c', switchCut, W]
    have hcs' : c' s = c s := by simp [c', switchCut, hs_notW]
    have hct' : c' t = c t := by simp [c', switchCut, ht_notW]
    have hcs_eq : c' s = c' r := by
      rw [hcs', hcr']
      cases h1 : c s <;> cases h2 : c r <;> simp_all
    have hct_eq : c' t = c' r := by rw [hct', ← hst_col, ← hcs']; exact hcs_eq
    exact singleton_both_spares_same_as_r_absurd ctx hsing' hs2 ht2 hrs hrt hst hall_ports
      hcs_eq hct_eq

/-- Step 4B: Every oriented singleton `(c, r)` (`c s ≠ c r`, `c t = c r`) transfers via a twin
connector `TwinConnector H r md.x md.y s x₂ y₂` to an oriented singleton `(c', s)`. -/
private lemma singleton_oriented_twin_transfer {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    {c : V → Bool} {r s t : V} (hsing : IsSingleton H c r) (md : MiddleData H c r)
    (hs2 : H.degree s = 2) (ht2 : H.degree t = 2)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hall_ports : ∀ p : V, H.degree p = 2 → p = r ∨ p = s ∨ p = t)
    (hcs : c s ≠ c r) (hct : c t = c r) :
    ∃ (c' : V → Bool) (x₂ y₂ : V),
      IsSingleton H c' s ∧
      IsMiddle H c' x₂ s y₂ ∧
      c' s = c' r ∧ c' t ≠ c' s ∧
      Nonempty (TwinConnector H r md.x md.y s x₂ y₂) := by
  rcases singleton_ext_pair_structure ctx hsing md with
    ⟨U, V', hUV, hUF, hVF, haU, hbU, haV, hbV⟩ |
    ⟨U, w, j, hUF, haU, hbU, hU_uniq, hUw, hwj, hUj, hwF, hjF, hw_not5, hj_not5⟩
  · exact twin_transfer ctx hsing md hs2 ht2 hrs hrt hall_ports hcs hct
      hUV hUF hVF haU hbU haV hbV
  · exfalso
    rcases ctx.hdeg w with hw2 | hw3
    · rcases hall_ports w hw2 with hw | hw | hw
      · exact hw_not5 (by simp [hw])
      · rw [hw] at hUw hwj hwF hw_not5
        have hall_swap : ∀ p : V, H.degree p = 2 → p = r ∨ p = t ∨ p = s := by
          intro p hp; rcases hall_ports p hp with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
        exact port_tail_absurd ctx hsing md ht2 hs2 hrt hrs hst.symm hall_swap
          hUF haU hbU hU_uniq hUw hwj hUj hwF hjF hw_not5 hj_not5
      · rw [hw] at hUw hwj hwF hw_not5
        exact port_tail_absurd ctx hsing md hs2 ht2 hrs hrt hst hall_ports
          hUF haU hbU hU_uniq hUw hwj hUj hwF hjF hw_not5 hj_not5
    · exact ordinary_tail_absurd ctx hsing md hs2 ht2 hrs hrt hst hall_ports
        hUF haU hbU hUw hwj hUj hwF hjF hw_not5 hj_not5 hw3 (Or.inl (Or.inr hct))

/-- Step 4C: Exhausting twin connectors yields 21 pairwise disjoint saturated vertices,
forcing `|V(H)| = 21 ≢ 3 (mod 4)`. -/
private lemma no_endport_mu1_core {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ctx : Mu1Ctx H)
    (hhas : ∃ c : V → Bool, ∃ r : V, IsSingleton H c r) :
    False := by
  obtain ⟨c₀, r₁, hsing₀⟩ := hhas
  have hr₁2 : H.degree r₁ = 2 := hsing₀.2.2.1.1
  obtain ⟨r₂, r₃, hr₂2, hr₃2, h12, h13, h23, hall_ports⟩ := ctx.exists_other_ports hr₁2
  have hc₀_ne : c₀ r₂ ≠ c₀ r₃ :=
    singleton_spare_colors_ne ctx hsing₀ hr₂2 hr₃2 h12 h13 h23 hall_ports
  -- Orient a singleton `(c₁₂, r₁)` with `c₁₂ r₂ ≠ c₁₂ r₁` and `c₁₂ r₃ = c₁₂ r₁`
  have hex_c₁₂ : ∃ c₁₂ : V → Bool, IsSingleton H c₁₂ r₁ ∧ c₁₂ r₂ ≠ c₁₂ r₁ ∧ c₁₂ r₃ = c₁₂ r₁ := by
    by_cases h : c₀ r₂ ≠ c₀ r₁
    · exact ⟨c₀, hsing₀, h, bool_eq_of_ne_ne hc₀_ne.symm h⟩
    · push Not at h
      obtain ⟨md₀⟩ := exists_middleData_of_hasMiddleAt ctx hsing₀.1 hsing₀.2.2.1
      let W₀ : Finset V := {md₀.x, r₁, md₀.y}
      let c₁₂ := switchCut c₀ W₀
      have hsing₁₂ : IsSingleton H c₁₂ r₁ := singleton_flip_is_singleton ctx hsing₀ md₀
      have hr₂_notW : r₂ ∉ W₀ := by
        simp only [W₀, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun heq => by rw [heq] at hr₂2; have := md₀.hmid.2.2.1; omega,
          h12.symm, fun heq => by rw [heq] at hr₂2; have := md₀.hmid.2.2.2.1; omega⟩
      have hr₃_notW : r₃ ∉ W₀ := by
        simp only [W₀, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun heq => by rw [heq] at hr₃2; have := md₀.hmid.2.2.1; omega,
          h13.symm, fun heq => by rw [heq] at hr₃2; have := md₀.hmid.2.2.2.1; omega⟩
      have hcr₁ : c₁₂ r₁ = !c₀ r₁ := by simp [c₁₂, switchCut, W₀]
      have hcr₂ : c₁₂ r₂ = c₀ r₂ := by simp [c₁₂, switchCut, hr₂_notW]
      have hcr₃ : c₁₂ r₃ = c₀ r₃ := by simp [c₁₂, switchCut, hr₃_notW]
      refine ⟨c₁₂, hsing₁₂, ?_, ?_⟩
      · rw [hcr₂, hcr₁, h]; cases c₀ r₁ <;> decide
      · rw [hcr₃, hcr₁, ← h]; cases h1 : c₀ r₂ <;> cases h2 : c₀ r₃ <;> simp_all
  obtain ⟨c₁₂, hsing₁₂, hc₁₂_r₂, hc₁₂_r₃⟩ := hex_c₁₂
  obtain ⟨md₁₂⟩ := exists_middleData_of_hasMiddleAt ctx hsing₁₂.1 hsing₁₂.2.2.1
  let x₁ := md₁₂.x
  let y₁ := md₁₂.y
  have hx₁y₁ : x₁ ≠ y₁ := md₁₂.hmid.1
  have hx₁3 : H.degree x₁ = 3 := md₁₂.hmid.2.2.1
  have hy₁3 : H.degree y₁ = 3 := md₁₂.hmid.2.2.2.1
  have hnb_r₁ : H.neighborFinset r₁ = {x₁, y₁} := md₁₂.hnb_rH
  -- Transfer `r₁ → r₂` to get `Q₁₂` and oriented singleton `(c₂, r₂)`
  obtain ⟨c₂, x₂, y₂, hsing₂, hmid₂, hc₂_r₁, hc₂_r₃, ⟨Q₁₂⟩⟩ :=
    singleton_oriented_twin_transfer ctx hsing₁₂ md₁₂ hr₂2 hr₃2 h12 h13 h23 hall_ports
      hc₁₂_r₂ hc₁₂_r₃
  have hx₂y₂ : x₂ ≠ y₂ := hmid₂.1
  have hx₂3 : H.degree x₂ = 3 := hmid₂.2.2.1
  have hy₂3 : H.degree y₂ = 3 := hmid₂.2.2.2.1
  have hnb_r₂ : H.neighborFinset r₂ = {x₂, y₂} :=
    neighborFinset_eq_pair hr₂2 hx₂y₂ Q₁₂.hr₂x Q₁₂.hr₂y
  -- Flip `c₁₂` at `{x₁, r₁, y₁}` to get `(c₁₃, r₁)` and transfer `r₁ → r₃` to get `Q₁₃`
  let W₁ : Finset V := {x₁, r₁, y₁}
  let c₁₃ := switchCut c₁₂ W₁
  have hsing₁₃ : IsSingleton H c₁₃ r₁ := singleton_flip_is_singleton ctx hsing₁₂ md₁₂
  have hr₂_notW₁ : r₂ ∉ W₁ := by
    simp only [W₁, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun heq => by rw [heq] at hr₂2; omega, h12.symm, fun heq => by rw [heq] at hr₂2; omega⟩
  have hr₃_notW₁ : r₃ ∉ W₁ := by
    simp only [W₁, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun heq => by rw [heq] at hr₃2; omega, h13.symm, fun heq => by rw [heq] at hr₃2; omega⟩
  have hc₁₃_r₁ : c₁₃ r₁ = !c₁₂ r₁ := by simp [c₁₃, switchCut, W₁]
  have hc₁₃_r₂ : c₁₃ r₂ = c₁₃ r₁ := by
    have h1 : c₁₃ r₂ = c₁₂ r₂ := by simp [c₁₃, switchCut, hr₂_notW₁]
    rw [h1, hc₁₃_r₁]; cases h2 : c₁₂ r₂ <;> cases h3 : c₁₂ r₁ <;> simp_all
  have hc₁₃_r₃ : c₁₃ r₃ ≠ c₁₃ r₁ := by
    have h1 : c₁₃ r₃ = c₁₂ r₃ := by simp [c₁₃, switchCut, hr₃_notW₁]
    rw [h1, hc₁₃_r₁, hc₁₂_r₃]; cases c₁₂ r₁ <;> decide
  have hall_132 : ∀ p : V, H.degree p = 2 → p = r₁ ∨ p = r₃ ∨ p = r₂ := by
    intro p hp; rcases hall_ports p hp with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  obtain ⟨md₁₃⟩ := exists_middleData_of_hasMiddleAt ctx hsing₁₃.1 hsing₁₃.2.2.1
  obtain ⟨_, x₃, y₃, _, hmid₃, _, _, ⟨Q₁₃_raw⟩⟩ :=
    singleton_oriented_twin_transfer ctx hsing₁₃ md₁₃ hr₃2 hr₂2 h13 h12 h23.symm hall_132
      hc₁₃_r₃ hc₁₃_r₂
  have hx₃y₃ : x₃ ≠ y₃ := hmid₃.1
  have hx₃3 : H.degree x₃ = 3 := hmid₃.2.2.1
  have hy₃3 : H.degree y₃ = 3 := hmid₃.2.2.2.1
  have hnb_r₃ : H.neighborFinset r₃ = {x₃, y₃} :=
    neighborFinset_eq_pair hr₃2 hx₃y₃ Q₁₃_raw.hr₂x Q₁₃_raw.hr₂y
  -- Helper to align unordered arm pairs `{u, v} = {u', v'}`
  have pair_align : ∀ {u v u' v' : V}, u ≠ v → u' ≠ v' →
      ({u, v} : Finset V) = {u', v'} → (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
    intro u v u' v' huv hu'v' heq
    have hu : u ∈ ({u', v'} : Finset V) := heq ▸ (by simp)
    have hv : v ∈ ({u', v'} : Finset V) := heq ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (huv rfl).elim
  have hQ₁₃_ex : Nonempty (TwinConnector H r₁ x₁ y₁ r₃ x₃ y₃) := by
    rcases pair_align md₁₃.hmid.1 hx₁y₁ (md₁₃.hnb_rH.symm.trans hnb_r₁) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ h2 ▸ Q₁₃_raw⟩
    · exact ⟨h1 ▸ h2 ▸ Q₁₃_raw.swapLeft⟩
  obtain ⟨Q₁₃⟩ := hQ₁₃_ex
  -- Transfer `r₂ → r₃` from `(c₂, r₂)` to get `Q₂₃`
  have hall_231 : ∀ p : V, H.degree p = 2 → p = r₂ ∨ p = r₃ ∨ p = r₁ := by
    intro p hp; rcases hall_ports p hp with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  obtain ⟨md₂⟩ := exists_middleData_of_hasMiddleAt ctx hsing₂.1 hsing₂.2.2.1
  obtain ⟨_, x₃', y₃', _, hmid₃', _, _, ⟨Q₂₃_raw⟩⟩ :=
    singleton_oriented_twin_transfer ctx hsing₂ md₂ hr₃2 hr₁2 h23 h12.symm h13.symm hall_231
      hc₂_r₃ hc₂_r₁.symm
  have hnb_r₃' : H.neighborFinset r₃ = {x₃', y₃'} :=
    neighborFinset_eq_pair hr₃2 hmid₃'.1 Q₂₃_raw.hr₂x Q₂₃_raw.hr₂y
  have hQ₂₃_left : Nonempty (TwinConnector H r₂ x₂ y₂ r₃ x₃' y₃') := by
    rcases pair_align md₂.hmid.1 hx₂y₂ (md₂.hnb_rH.symm.trans hnb_r₂) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ h2 ▸ Q₂₃_raw⟩
    · exact ⟨h1 ▸ h2 ▸ Q₂₃_raw.swapLeft⟩
  obtain ⟨Q₂₃_mid⟩ := hQ₂₃_left
  have hQ₂₃_ex : Nonempty (TwinConnector H r₂ x₂ y₂ r₃ x₃ y₃) := by
    rcases pair_align hmid₃'.1 hx₃y₃ (hnb_r₃'.symm.trans hnb_r₃) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ h2 ▸ Q₂₃_mid⟩
    · exact ⟨h1 ▸ h2 ▸ Q₂₃_mid.swapRight⟩
  obtain ⟨Q₂₃⟩ := hQ₂₃_ex
  -- No two distinct ports share a neighbor in `H`
  have hno_shared_arm : ∀ p q z : V, H.degree p = 2 → H.degree q = 2 →
      H.Adj p z → H.Adj q z → p = q := by
    intro p q z hp2 hq2 hpz hqz
    by_contra hpq
    rcases hall_ports p hp2 with hp | hp | hp
    · rw [hp] at hpz hpq
      exact middle_port_no_shared_neighbor ctx hsing₁₂.1 hsing₁₂.2.2.1 hq2 (fun h => hpq h.symm) hpz hqz
    · rw [hp] at hpz hpq
      exact middle_port_no_shared_neighbor ctx hsing₂.1 hsing₂.2.2.1 hq2 (fun h => hpq h.symm) hpz hqz
    · rcases hall_ports q hq2 with hq | hq | hq
      · rw [hq] at hqz hpq
        exact middle_port_no_shared_neighbor ctx hsing₁₂.1 hsing₁₂.2.2.1 hp2 hpq hqz hpz
      · rw [hq] at hqz hpq
        exact middle_port_no_shared_neighbor ctx hsing₂.1 hsing₂.2.2.1 hp2 hpq hqz hpz
      · exact hpq (hp.trans hq.symm)
  -- Build the 6 pairwise disjoint sets: `T₁, T₂, T₃` (size 3 each) and `Q₁₂, Q₁₃, Q₂₃` (size 4 each)
  let T₁ : Finset V := {r₁, x₁, y₁}
  let T₂ : Finset V := {r₂, x₂, y₂}
  let T₃ : Finset V := {r₃, x₃, y₃}
  have card_armTriple : ∀ {r x y : V}, H.degree r = 2 → H.degree x = 3 → H.degree y = 3 →
      x ≠ y → ({r, x, y} : Finset V).card = 3 := by
    intro r x y hr hx hy hxy
    have hrx : r ≠ x := fun h => by rw [h] at hr; omega
    have hry : r ≠ y := fun h => by rw [h] at hr; omega
    rw [Finset.card_insert_of_notMem (by simp [hrx, hry]),
      Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
  have hT₁_card : T₁.card = 3 := card_armTriple hr₁2 hx₁3 hy₁3 hx₁y₁
  have hT₂_card : T₂.card = 3 := card_armTriple hr₂2 hx₂3 hy₂3 hx₂y₂
  have hT₃_card : T₃.card = 3 := card_armTriple hr₃2 hx₃3 hy₃3 hx₃y₃
  have armTriple_disj : ∀ {r x y r' x' y' : V}, r ≠ r' →
      H.degree r = 2 → H.degree r' = 2 →
      H.degree x = 3 → H.degree y = 3 → H.degree x' = 3 → H.degree y' = 3 →
      H.Adj r x → H.Adj r y → H.Adj r' x' → H.Adj r' y' →
      Disjoint ({r, x, y} : Finset V) ({r', x', y'} : Finset V) := by
    intro r x y r' x' y' hrr' hr hr' hx hy hx' hy' hrx hry hr'x' hr'y'
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h | h | h
    · exact hrr' h
    · rw [h] at hr; omega
    · rw [h] at hr; omega
    · rw [h] at hx; omega
    · exact hrr' (hno_shared_arm r r' v hr hr' hrx (h ▸ hr'x'))
    · exact hrr' (hno_shared_arm r r' v hr hr' hrx (h ▸ hr'y'))
    · rw [h] at hy; omega
    · exact hrr' (hno_shared_arm r r' v hr hr' hry (h ▸ hr'x'))
    · exact hrr' (hno_shared_arm r r' v hr hr' hry (h ▸ hr'y'))
  have hT12 : Disjoint T₁ T₂ :=
    armTriple_disj h12 hr₁2 hr₂2 hx₁3 hy₁3 hx₂3 hy₂3 Q₁₂.hr₁x Q₁₂.hr₁y Q₁₂.hr₂x Q₁₂.hr₂y
  have hT13 : Disjoint T₁ T₃ :=
    armTriple_disj h13 hr₁2 hr₃2 hx₁3 hy₁3 hx₃3 hy₃3 Q₁₃.hr₁x Q₁₃.hr₁y Q₁₃.hr₂x Q₁₃.hr₂y
  have hT23 : Disjoint T₂ T₃ :=
    armTriple_disj h23 hr₂2 hr₃2 hx₂3 hy₂3 hx₃3 hy₃3 Q₂₃.hr₁x Q₂₃.hr₁y Q₂₃.hr₂x Q₂₃.hr₂y
  have hQ12_T1 : Disjoint Q₁₂.qset T₁ := Q₁₂.qset_disjoint_armTriple hr₁2 Q₁₂.hr₁x Q₁₂.hr₁y
  have hQ12_T2 : Disjoint Q₁₂.qset T₂ := Q₁₂.qset_disjoint_armTriple hr₂2 Q₁₂.hr₂x Q₁₂.hr₂y
  have hQ12_T3 : Disjoint Q₁₂.qset T₃ := Q₁₂.qset_disjoint_armTriple hr₃2 Q₁₃.hr₂x Q₁₃.hr₂y
  have hQ13_T1 : Disjoint Q₁₃.qset T₁ := Q₁₃.qset_disjoint_armTriple hr₁2 Q₁₃.hr₁x Q₁₃.hr₁y
  have hQ13_T2 : Disjoint Q₁₃.qset T₂ := Q₁₃.qset_disjoint_armTriple hr₂2 Q₁₂.hr₂x Q₁₂.hr₂y
  have hQ13_T3 : Disjoint Q₁₃.qset T₃ := Q₁₃.qset_disjoint_armTriple hr₃2 Q₁₃.hr₂x Q₁₃.hr₂y
  have hQ23_T1 : Disjoint Q₂₃.qset T₁ := Q₂₃.qset_disjoint_armTriple hr₁2 Q₁₂.hr₁x Q₁₂.hr₁y
  have hQ23_T2 : Disjoint Q₂₃.qset T₂ := Q₂₃.qset_disjoint_armTriple hr₂2 Q₂₃.hr₁x Q₂₃.hr₁y
  have hQ23_T3 : Disjoint Q₂₃.qset T₃ := Q₂₃.qset_disjoint_armTriple hr₃2 Q₂₃.hr₂x Q₂₃.hr₂y
  have hpair_12_13 : ({r₁, r₂} : Finset V) ≠ {r₁, r₃} := by
    intro heq
    have hmem : r₂ ∈ ({r₁, r₃} : Finset V) := heq ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h; exact h12.symm h; exact h23 h
  have hpair_12_23 : ({r₁, r₂} : Finset V) ≠ {r₂, r₃} := by
    intro heq
    have hmem : r₁ ∈ ({r₂, r₃} : Finset V) := heq ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h; exact h12 h; exact h13 h
  have hpair_13_23 : ({r₁, r₃} : Finset V) ≠ {r₂, r₃} := by
    intro heq
    have hmem : r₁ ∈ ({r₂, r₃} : Finset V) := heq ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h; exact h12 h; exact h13 h
  have hQ12_Q13 : Disjoint Q₁₂.qset Q₁₃.qset :=
    twinConnector_qset_disjoint hpair_12_13 hno_shared_arm Q₁₂ Q₁₃
  have hQ12_Q23 : Disjoint Q₁₂.qset Q₂₃.qset :=
    twinConnector_qset_disjoint hpair_12_23 hno_shared_arm Q₁₂ Q₂₃
  have hQ13_Q23 : Disjoint Q₁₃.qset Q₂₃.qset :=
    twinConnector_qset_disjoint hpair_13_23 hno_shared_arm Q₁₃ Q₂₃
  -- Combine into `S₂₁` of cardinality 21
  let S₂₁ : Finset V := ((((T₁ ∪ T₂) ∪ T₃) ∪ Q₁₂.qset) ∪ Q₁₃.qset) ∪ Q₂₃.qset
  have hcard_S₂₁ : S₂₁.card = 21 := by
    have hd1 : Disjoint (T₁ ∪ T₂) T₃ := Finset.disjoint_union_left.mpr ⟨hT13, hT23⟩
    have hd2 : Disjoint ((T₁ ∪ T₂) ∪ T₃) Q₁₂.qset :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hQ12_T1.symm, hQ12_T2.symm⟩, hQ12_T3.symm⟩
    have hd3 : Disjoint (((T₁ ∪ T₂) ∪ T₃) ∪ Q₁₂.qset) Q₁₃.qset :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hQ13_T1.symm, hQ13_T2.symm⟩, hQ13_T3.symm⟩, hQ12_Q13⟩
    have hd4 : Disjoint ((((T₁ ∪ T₂) ∪ T₃) ∪ Q₁₂.qset) ∪ Q₁₃.qset) Q₂₃.qset :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr ⟨hQ23_T1.symm, hQ23_T2.symm⟩, hQ23_T3.symm⟩,
            hQ12_Q23⟩, hQ13_Q23⟩
    simp only [S₂₁]
    rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hT12,
      hT₁_card, hT₂_card, hT₃_card, Q₁₂.card_qset, Q₁₃.card_qset, Q₂₃.card_qset]
  -- Prove `S₂₁` is closed under `H.Adj`
  have mem_S₂₁_T1 : ∀ v ∈ T₁, v ∈ S₂₁ := fun v hv => by simp [S₂₁, hv]
  have mem_S₂₁_T2 : ∀ v ∈ T₂, v ∈ S₂₁ := fun v hv => by simp [S₂₁, hv]
  have mem_S₂₁_T3 : ∀ v ∈ T₃, v ∈ S₂₁ := fun v hv => by simp [S₂₁, hv]
  have mem_S₂₁_Q12 : ∀ v ∈ Q₁₂.qset, v ∈ S₂₁ := fun v hv => by simp [S₂₁, hv]
  have mem_S₂₁_Q13 : ∀ v ∈ Q₁₃.qset, v ∈ S₂₁ := fun v hv => by simp [S₂₁, hv]
  have mem_S₂₁_Q23 : ∀ v ∈ Q₂₃.qset, v ∈ S₂₁ := fun v hv => by simp [S₂₁, hv]
  have arm_closed : ∀ {u r w₁ w₂ : V},
      H.degree u = 3 → H.degree r = 2 → H.degree w₁ = 3 → H.degree w₂ = 3 →
      w₁ ≠ w₂ → H.Adj u r → H.Adj u w₁ → H.Adj u w₂ →
      r ∈ S₂₁ → w₁ ∈ S₂₁ → w₂ ∈ S₂₁ →
      ∀ v : V, H.Adj u v → v ∈ S₂₁ := by
    intro u r w₁ w₂ hu3 hr2 hw₁3 hw₂3 hw12 hur huw1 huw2 hrS hw1S hw2S v huv
    have hrw1 : r ≠ w₁ := fun h => by rw [h] at hr2; omega
    have hrw2 : r ≠ w₂ := fun h => by rw [h] at hr2; omega
    have hnb : H.neighborFinset u = {r, w₁, w₂} :=
      neighborFinset_eq_triple hu3 hrw1 hrw2 hw12 hur huw1 huw2
    have hv_in : v ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u v).mpr huv
    rw [hnb] at hv_in; simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
    rcases hv_in with rfl | rfl | rfl; exact hrS; exact hw1S; exact hw2S
  have qset_closed : ∀ {ra xa ya rb xb yb : V} (Q : TwinConnector H ra xa ya rb xb yb),
      xa ∈ S₂₁ → ya ∈ S₂₁ → xb ∈ S₂₁ → yb ∈ S₂₁ →
      (∀ z ∈ Q.qset, z ∈ S₂₁) →
      ∀ u ∈ Q.qset, ∀ v : V, H.Adj u v → v ∈ S₂₁ := by
    intro ra xa ya rb xb yb Q hxa hya hxb hyb hQS u hu v huv
    simp only [TwinConnector.qset, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · have hv : v ∈ H.neighborFinset Q.a := (SimpleGraph.mem_neighborFinset H Q.a v).mpr huv
      rw [Q.hnb_a] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hxa
      · exact hQS _ (by simp [TwinConnector.qset])
      · exact hQS _ (by simp [TwinConnector.qset])
    · have hv : v ∈ H.neighborFinset Q.b := (SimpleGraph.mem_neighborFinset H Q.b v).mpr huv
      rw [Q.hnb_b] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hya
      · exact hQS _ (by simp [TwinConnector.qset])
      · exact hQS _ (by simp [TwinConnector.qset])
    · have hv : v ∈ H.neighborFinset Q.U := (SimpleGraph.mem_neighborFinset H Q.U v).mpr huv
      rw [Q.hnb_U] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hQS _ (by simp [TwinConnector.qset])
      · exact hQS _ (by simp [TwinConnector.qset])
      · exact hxb
    · have hv : v ∈ H.neighborFinset Q.V' := (SimpleGraph.mem_neighborFinset H Q.V' v).mpr huv
      rw [Q.hnb_V] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hQS _ (by simp [TwinConnector.qset])
      · exact hQS _ (by simp [TwinConnector.qset])
      · exact hyb
  have hclosed : ∀ u ∈ S₂₁, ∀ v : V, H.Adj u v → v ∈ S₂₁ := by
    intro u hu v huv
    simp only [S₂₁, Finset.mem_union] at hu
    rcases hu with ((((hu | hu) | hu) | hu) | hu) | hu
    · simp only [T₁, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu
      · rw [hu] at huv
        have hv : v ∈ H.neighborFinset r₁ := (SimpleGraph.mem_neighborFinset H r₁ v).mpr huv
        rw [hnb_r₁] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact mem_S₂₁_T1 _ (by simp [T₁])
        · exact mem_S₂₁_T1 _ (by simp [T₁])
      · rw [hu] at huv
        exact arm_closed hx₁3 hr₁2 Q₁₂.ha3 Q₁₃.ha3
          (fun h => Finset.disjoint_left.mp hQ12_Q13 (show Q₁₂.a ∈ Q₁₂.qset by simp [TwinConnector.qset])
            (by rw [h]; simp [TwinConnector.qset]))
          Q₁₂.hr₁x.symm Q₁₂.hxa Q₁₃.hxa
          (mem_S₂₁_T1 _ (by simp [T₁])) (mem_S₂₁_Q12 _ (by simp [TwinConnector.qset]))
          (mem_S₂₁_Q13 _ (by simp [TwinConnector.qset])) v huv
      · rw [hu] at huv
        exact arm_closed hy₁3 hr₁2 Q₁₂.hb3 Q₁₃.hb3
          (fun h => Finset.disjoint_left.mp hQ12_Q13 (show Q₁₂.b ∈ Q₁₂.qset by simp [TwinConnector.qset])
            (by rw [h]; simp [TwinConnector.qset]))
          Q₁₂.hr₁y.symm Q₁₂.hyb Q₁₃.hyb
          (mem_S₂₁_T1 _ (by simp [T₁])) (mem_S₂₁_Q12 _ (by simp [TwinConnector.qset]))
          (mem_S₂₁_Q13 _ (by simp [TwinConnector.qset])) v huv
    · simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu
      · rw [hu] at huv
        have hv : v ∈ H.neighborFinset r₂ := (SimpleGraph.mem_neighborFinset H r₂ v).mpr huv
        rw [hnb_r₂] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact mem_S₂₁_T2 _ (by simp [T₂])
        · exact mem_S₂₁_T2 _ (by simp [T₂])
      · rw [hu] at huv
        exact arm_closed hx₂3 hr₂2 Q₁₂.hU3 Q₂₃.ha3
          (fun h => Finset.disjoint_left.mp hQ12_Q23 (show Q₁₂.U ∈ Q₁₂.qset by simp [TwinConnector.qset])
            (by rw [h]; simp [TwinConnector.qset]))
          Q₁₂.hr₂x.symm Q₁₂.hUh.symm Q₂₃.hxa
          (mem_S₂₁_T2 _ (by simp [T₂])) (mem_S₂₁_Q12 _ (by simp [TwinConnector.qset]))
          (mem_S₂₁_Q23 _ (by simp [TwinConnector.qset])) v huv
      · rw [hu] at huv
        exact arm_closed hy₂3 hr₂2 Q₁₂.hV3 Q₂₃.hb3
          (fun h => Finset.disjoint_left.mp hQ12_Q23 (show Q₁₂.V' ∈ Q₁₂.qset by simp [TwinConnector.qset])
            (by rw [h]; simp [TwinConnector.qset]))
          Q₁₂.hr₂y.symm Q₁₂.hVl.symm Q₂₃.hyb
          (mem_S₂₁_T2 _ (by simp [T₂])) (mem_S₂₁_Q12 _ (by simp [TwinConnector.qset]))
          (mem_S₂₁_Q23 _ (by simp [TwinConnector.qset])) v huv
    · simp only [T₃, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu
      · rw [hu] at huv
        have hv : v ∈ H.neighborFinset r₃ := (SimpleGraph.mem_neighborFinset H r₃ v).mpr huv
        rw [hnb_r₃] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact mem_S₂₁_T3 _ (by simp [T₃])
        · exact mem_S₂₁_T3 _ (by simp [T₃])
      · rw [hu] at huv
        exact arm_closed hx₃3 hr₃2 Q₁₃.hU3 Q₂₃.hU3
          (fun h => Finset.disjoint_left.mp hQ13_Q23 (show Q₁₃.U ∈ Q₁₃.qset by simp [TwinConnector.qset])
            (by rw [h]; simp [TwinConnector.qset]))
          Q₁₃.hr₂x.symm Q₁₃.hUh.symm Q₂₃.hUh.symm
          (mem_S₂₁_T3 _ (by simp [T₃])) (mem_S₂₁_Q13 _ (by simp [TwinConnector.qset]))
          (mem_S₂₁_Q23 _ (by simp [TwinConnector.qset])) v huv
      · rw [hu] at huv
        exact arm_closed hy₃3 hr₃2 Q₁₃.hV3 Q₂₃.hV3
          (fun h => Finset.disjoint_left.mp hQ13_Q23 (show Q₁₃.V' ∈ Q₁₃.qset by simp [TwinConnector.qset])
            (by rw [h]; simp [TwinConnector.qset]))
          Q₁₃.hr₂y.symm Q₁₃.hVl.symm Q₂₃.hVl.symm
          (mem_S₂₁_T3 _ (by simp [T₃])) (mem_S₂₁_Q13 _ (by simp [TwinConnector.qset]))
          (mem_S₂₁_Q23 _ (by simp [TwinConnector.qset])) v huv
    · exact qset_closed Q₁₂ (mem_S₂₁_T1 _ (by simp [T₁, x₁])) (mem_S₂₁_T1 _ (by simp [T₁, y₁]))
        (mem_S₂₁_T2 _ (by simp [T₂])) (mem_S₂₁_T2 _ (by simp [T₂])) mem_S₂₁_Q12 u hu v huv
    · exact qset_closed Q₁₃ (mem_S₂₁_T1 _ (by simp [T₁])) (mem_S₂₁_T1 _ (by simp [T₁]))
        (mem_S₂₁_T3 _ (by simp [T₃])) (mem_S₂₁_T3 _ (by simp [T₃])) mem_S₂₁_Q13 u hu v huv
    · exact qset_closed Q₂₃ (mem_S₂₁_T2 _ (by simp [T₂])) (mem_S₂₁_T2 _ (by simp [T₂]))
        (mem_S₂₁_T3 _ (by simp [T₃])) (mem_S₂₁_T3 _ (by simp [T₃])) mem_S₂₁_Q23 u hu v huv
  have hS₂₁_univ : S₂₁ = Finset.univ :=
    eq_univ_of_closed_connected ctx.hconn ⟨r₁, mem_S₂₁_T1 _ (by simp [T₁])⟩ hclosed
  have hcard21 : Fintype.card V = 21 := by
    rw [← Finset.card_univ, ← hS₂₁_univ, hcard_S₂₁]
  have hcard4k := ctx.hcard
  omega

end Mu1

/-- Proposition (`prop:mu1`, Singleton Minimum `μ = 1`): Under the standing hypotheses on `H`,
if every endport-free maximum cut contains a middle triple and some endport-free maximum cut has
a unique middle triple, then `k12IsolationNumber H ≤ k - 1`. -/
theorem no_endport_mu1
    (hHY : ∀ (n : ℕ) (X : SimpleGraph (Fin n)) [DecidableRel X.Adj],
      X.Connected → (∀ v : Fin n, 2 ≤ X.degree v) → (∃ v : Fin n, 3 ≤ X.degree v) →
      (∀ C₁ C₂ : (lowSubgraph X).ConnectedComponent,
        4 ≤ (lowCompVerts X C₁).card → 4 ≤ (lowCompVerts X C₂).card → C₁ = C₂) →
      2 * totalDominationNumber X ≤ n + hyChargedCount X)
    (hTwoPort : ∀ (n : ℕ) (B : SimpleGraph (Fin n)) [DecidableRel B.Adj],
      B.CliqueFree 3 → ∀ m : ℕ, 1 ≤ m → n = 4 * m →
      ∀ p q : Fin n, p ≠ q → B.degree p = 2 → B.degree q = 2 →
      (∀ x : Fin n, x ≠ p → x ≠ q → B.degree x = 3) → k12IsolationNumber B ≤ m)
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
    (hAntipodal : ∀ (c : V → Bool), IsMaxCut H c →
      ∀ (x r y a b w : V),
        x ≠ y → H.degree r = 2 → H.degree x = 3 → H.degree y = 3 →
        (crossingGraph H c).degree x = 2 → (crossingGraph H c).degree r = 2 →
        (crossingGraph H c).degree y = 2 →
        (crossingGraph H c).Adj x r → (crossingGraph H c).Adj r y →
        a ≠ r → b ≠ r → a ≠ b →
        (crossingGraph H c).Adj x a → (crossingGraph H c).Adj y b →
        w ≠ r → H.degree w = 2 →
        (crossingGraph H c).Adj a w → (crossingGraph H c).Adj b w →
        k12IsolationNumber H ≤ k - 1)
    (hMated : ∀ (c : V → Bool), IsMaxCut H c →
      ∀ (x r y X s Y : V),
        r ≠ s → x ≠ y → X ≠ Y →
        H.degree r = 2 → H.degree x = 3 → H.degree y = 3 →
        H.degree s = 2 → H.degree X = 3 → H.degree Y = 3 →
        (crossingGraph H c).degree x = 2 → (crossingGraph H c).degree r = 2 →
        (crossingGraph H c).degree y = 2 →
        (crossingGraph H c).degree X = 2 → (crossingGraph H c).degree s = 2 →
        (crossingGraph H c).degree Y = 2 →
        (crossingGraph H c).Adj x r → (crossingGraph H c).Adj r y →
        (crossingGraph H c).Adj X s → (crossingGraph H c).Adj s Y →
        (∀ t : V, H.degree t = 2 → t ≠ r → t ≠ s →
          ¬ ∃ u w : V, u ≠ w ∧ H.degree u = 3 ∧ H.degree w = 3 ∧
            (crossingGraph H c).degree u = 2 ∧ (crossingGraph H c).degree t = 2 ∧
            (crossingGraph H c).degree w = 2 ∧
            (crossingGraph H c).Adj u t ∧ (crossingGraph H c).Adj t w) →
        (noncrossingGraph H c).Adj x X →
        k12IsolationNumber H ≤ k - 1)
    (hmin_mu1 : ∀ c' : V → Bool, IsMaxCut H c' →
      (¬ ∃ p u q : V, p ≠ q ∧ H.degree p = 2 ∧ H.degree u = 3 ∧ H.degree q = 2 ∧
          (crossingGraph H c').degree p = 2 ∧ (crossingGraph H c').degree u = 2 ∧
          (crossingGraph H c').degree q = 2 ∧
          (crossingGraph H c').Adj p u ∧ (crossingGraph H c').Adj u q) →
      ∃ x r y : V, x ≠ y ∧ H.degree r = 2 ∧ H.degree x = 3 ∧ H.degree y = 3 ∧
        (crossingGraph H c').degree x = 2 ∧ (crossingGraph H c').degree r = 2 ∧
        (crossingGraph H c').degree y = 2 ∧
        (crossingGraph H c').Adj x r ∧ (crossingGraph H c').Adj r y)
    (hhas_singleton : ∃ c : V → Bool, IsMaxCut H c ∧
      (¬ ∃ p u q : V, p ≠ q ∧ H.degree p = 2 ∧ H.degree u = 3 ∧ H.degree q = 2 ∧
          (crossingGraph H c).degree p = 2 ∧ (crossingGraph H c).degree u = 2 ∧
          (crossingGraph H c).degree q = 2 ∧
          (crossingGraph H c).Adj p u ∧ (crossingGraph H c).Adj u q) ∧
      ∃ r : V, H.degree r = 2 ∧
        (∃ x y : V, x ≠ y ∧ H.degree x = 3 ∧ H.degree y = 3 ∧
          (crossingGraph H c).degree x = 2 ∧ (crossingGraph H c).degree r = 2 ∧
          (crossingGraph H c).degree y = 2 ∧
          (crossingGraph H c).Adj x r ∧ (crossingGraph H c).Adj r y) ∧
        (∀ r' : V, H.degree r' = 2 → r' ≠ r →
          ¬ ∃ x y : V, x ≠ y ∧ H.degree x = 3 ∧ H.degree y = 3 ∧
            (crossingGraph H c).degree x = 2 ∧ (crossingGraph H c).degree r' = 2 ∧
            (crossingGraph H c).degree y = 2 ∧
            (crossingGraph H c).Adj x r' ∧ (crossingGraph H c).Adj r' y)) :
    k12IsolationNumber H ≤ k - 1 := by
  by_contra hgt
  let ctx : Mu1Ctx H :=
    { hHY := hHY
      hTwoPort := hTwoPort
      hconn := hconn
      htf := htf
      k := k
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
      hnoleaf := hnoleaf
      hAntipodal := hAntipodal
      hMated := hMated
      hmin_mu1 := fun c' hmax hnoend => hmin_mu1 c' hmax hnoend
      hgt := hgt }
  obtain ⟨c, hmax, hnoend, r, hr2, ⟨x, y, hxy, hx3, hy3, hxF, hrF, hyF, hxr, hry⟩, huniq⟩ :=
    hhas_singleton
  refine no_endport_mu1_core ctx ⟨c, r, hmax, hnoend, ⟨hr2, x, y, hxy, hr2, hx3, hy3, hxF, hrF, hyF, hxr, hry⟩, ?_⟩
  intro r' hr'2 hne ⟨_, u, w, huw, _, hu3, hw3, huF, hr'F, hwF, hur', hr'w⟩
  exact huniq r' hr'2 hne ⟨u, w, huw, hu3, hw3, huF, hr'F, hwF, hur', hr'w⟩
