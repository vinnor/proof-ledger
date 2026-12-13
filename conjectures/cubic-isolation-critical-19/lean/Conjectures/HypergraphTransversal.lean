import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

/-!
# Thomassé–Yeo 3-Uniform Hypergraph Transversal Bound

This file proves Theorem 1 of Thomassé and Yeo ("Total domination of graphs and small
transversals of hypergraphs", *Combinatorica* 27 (2007), 229–241): every finite
hypergraph `(V, E)` whose edges all have cardinality at least 3 admits a transversal
`T ⊆ V` satisfying `4 * T.card ≤ V.card + E.length`.

As an immediate corollary (`exists_tds_card_le_half_of_minDegree_ge_three`), every finite
simple graph with minimum degree at least 3 admits a total dominating set of size at most
half the number of vertices.
-/

/-- `T` is a transversal of the hypergraph with edge list `E` if `T` intersects every edge. -/
def IsHypergraphTransversal {α : Type*} (E : List (Finset α)) (T : Finset α) : Prop :=
  ∀ e ∈ E, ∃ x ∈ T, x ∈ e

section Helpers

private def cycNext {k : ℕ} (hk : 3 ≤ k) (r : Fin k) : Fin k :=
  ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩

private def cycPrev {k : ℕ} (hk : 3 ≤ k) (r : Fin k) : Fin k :=
  ⟨(r.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩

private lemma cycNext_cycPrev {k : ℕ} (hk : 3 ≤ k) (r : Fin k) :
    cycNext hk (cycPrev hk r) = r := by
  apply Fin.ext
  dsimp [cycNext, cycPrev]
  have hr := r.isLt
  by_cases h0 : r.val = 0
  · rw [h0]
    have h0k : (0 + k - 1) % k = k - 1 := by
      have : 0 + k - 1 = k - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [h0k]
    have h2 : k - 1 + 1 = k := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (r.val + k - 1) % k = r.val - 1 := by
      have hsub : r.val + k - 1 = (r.val - 1) + k := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : r.val - 1 + 1 = r.val := by omega
    rw [h2, Nat.mod_eq_of_lt hr]

private lemma cycPrev_cycNext {k : ℕ} (hk : 3 ≤ k) (r : Fin k) :
    cycPrev hk (cycNext hk r) = r := by
  apply Fin.ext
  dsimp [cycNext, cycPrev]
  have hr := r.isLt
  by_cases hlast : r.val + 1 = k
  · rw [hlast, Nat.mod_self]
    have h0k : 0 + k - 1 = k - 1 := by omega
    rw [h0k, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have hsub : r.val + 1 + k - 1 = r.val + k := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

private lemma cycNext_ne_self {k : ℕ} (hk : 3 ≤ k) (r : Fin k) :
    cycNext hk r ≠ r := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [cycNext] at hval
  have hr := r.isLt
  by_cases hlast : r.val + 1 = k
  · rw [hlast, Nat.mod_self] at hval
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega

private lemma cycPrev_ne_self {k : ℕ} (hk : 3 ≤ k) (r : Fin k) :
    cycPrev hk r ≠ r := by
  intro h
  have h1 := congrArg (cycNext hk) h
  rw [cycNext_cycPrev] at h1
  exact cycNext_ne_self hk r h1.symm

private lemma cycNext_cycNext_ne_self {k : ℕ} (hk : 3 ≤ k) (r : Fin k) :
    cycNext hk (cycNext hk r) ≠ r := by
  intro h
  have hval := congrArg Fin.val h
  dsimp [cycNext] at hval
  have hr := r.isLt
  by_cases h1 : r.val + 1 = k
  · rw [h1, Nat.mod_self] at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · have hm1 : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm1] at hval
    by_cases h2 : r.val + 2 = k
    · have hm2 : r.val + 1 + 1 = k := by omega
      rw [hm2, Nat.mod_self] at hval
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hval
      omega

private lemma cycNext_val_of_lt {k : ℕ} (hk : 3 ≤ k) {r : Fin k} (hr : r.val + 1 < k) :
    (cycNext hk r).val = r.val + 1 := by
  dsimp [cycNext]
  exact Nat.mod_eq_of_lt hr

private def IsSimplePath {m : ℕ} (adj : Fin m → Fin m → Prop) (p : List (Fin m)) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ ∀ (a : ℕ) (ha : a + 1 < p.length), adj p[a] p[a + 1]

private lemma exists_cycle_of_minDegree_ge_two {m : ℕ} (hm : 0 < m)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (hirrefl : ∀ i, ¬ adj i i)
    (hdeg : ∀ i : Fin m, 2 ≤ (Finset.univ.filter (fun j => adj i j)).card) :
    ∃ (k : ℕ) (hk : 3 ≤ k) (c : Fin k → Fin m),
      Function.Injective c ∧ ∀ r : Fin k, adj (c r) (c (cycNext hk r)) := by
  classical
  let lengths : Finset ℕ :=
    (Finset.range (m + 1)).filter (fun L => ∃ p : List (Fin m), IsSimplePath adj p ∧ p.length = L)
  have h1_mem : 1 ∈ lengths := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ⟨[⟨0, hm⟩], ?_, rfl⟩⟩
    refine ⟨by simp, by simp, ?_⟩
    intro a ha
    simp at ha
  have hne : lengths.Nonempty := ⟨1, h1_mem⟩
  let Lmax := lengths.max' hne
  have hLmax_mem : Lmax ∈ lengths := Finset.max'_mem lengths hne
  rw [Finset.mem_filter, Finset.mem_range] at hLmax_mem
  obtain ⟨_, p, hp_path, hp_len⟩ := hLmax_mem
  obtain ⟨hp_ne, hp_nodup, hp_adj⟩ := hp_path
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp_ne
  let u : Fin m := p[p.length - 1]
  have hnbr_mem : ∀ w : Fin m, adj u w → w ∈ p := by
    intro w huw
    by_contra hw
    let p' := p ++ [w]
    have hp'_nodup : p'.Nodup := by
      rw [List.nodup_append]
      refine ⟨hp_nodup, List.nodup_singleton w, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton] at hy
      subst hy
      exact hw (hxy ▸ hx)
    have hp'_len : p'.length = p.length + 1 := by simp [p']
    have hp'_le_m : p'.length ≤ m := by
      have hcard : p'.toFinset.card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup hp'_nodup, Fintype.card_fin] at hcard
      exact hcard
    have hp'_path : IsSimplePath adj p' := by
      refine ⟨by simp [p'], hp'_nodup, ?_⟩
      intro a ha
      by_cases hlt : a + 1 < p.length
      · have h1 : p'[a] = p[a] := List.getElem_append_left (by omega)
        have h2 : p'[a + 1] = p[a + 1] := List.getElem_append_left hlt
        rw [h1, h2]
        exact hp_adj a hlt
      · have ha_eq : a = p.length - 1 := by omega
        have h1 : p'[a] = u := by
          have : p'[a] = p[a] := List.getElem_append_left (by omega)
          rw [this]
          simp [u, ha_eq]
        have h2 : p'[a + 1] = w := by
          have hge : p.length ≤ a + 1 := by omega
          rw [List.getElem_append_right hge]
          have hidx : a + 1 - p.length = 0 := by omega
          simp [hidx]
        rw [h1, h2]
        exact huw
    have hmem' : p'.length ∈ lengths := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, p', hp'_path, rfl⟩
    have hle : p'.length ≤ Lmax := Finset.le_max' lengths p'.length hmem'
    omega
  have hu_deg : 1 < (Finset.univ.filter (fun j => adj u j)).card := by
    have := hdeg u
    omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := Finset.one_lt_card.mp hu_deg
  rw [Finset.mem_filter] at hw₁ hw₂
  have hw₁_p : w₁ ∈ p := hnbr_mem w₁ hw₁.2
  have hw₂_p : w₂ ∈ p := hnbr_mem w₂ hw₂.2
  obtain ⟨a₁, ha₁, hw₁_eq⟩ := List.mem_iff_getElem.mp hw₁_p
  obtain ⟨a₂, ha₂, hw₂_eq⟩ := List.mem_iff_getElem.mp hw₂_p
  have ha₁_lt : a₁ < p.length - 1 := by
    by_contra hge
    have heq : a₁ = p.length - 1 := by omega
    have : w₁ = u := by simpa [u, heq] using hw₁_eq.symm
    exact hirrefl u (this ▸ hw₁.2)
  have ha₂_lt : a₂ < p.length - 1 := by
    by_contra hge
    have heq : a₂ = p.length - 1 := by omega
    have : w₂ = u := by simpa [u, heq] using hw₂_eq.symm
    exact hirrefl u (this ▸ hw₂.2)
  have ha_ne : a₁ ≠ a₂ := by
    intro h
    apply hwne
    rw [← hw₁_eq, ← hw₂_eq]
    simp [h]
  let a := min a₁ a₂
  have ha_le : a + 2 ≤ p.length - 1 := by omega
  have ha_adj : adj u (p[a]'(by omega)) := by
    by_cases hle : a₁ ≤ a₂
    · have : a = a₁ := Nat.min_eq_left hle
      simpa [this, hw₁_eq] using hw₁.2
    · have : a = a₂ := Nat.min_eq_right (by omega)
      simpa [this, hw₂_eq] using hw₂.2
  let k := p.length - a
  have hk : 3 ≤ k := by omega
  let c : Fin k → Fin m := fun r => p[a + r.val]'(by omega)
  refine ⟨k, hk, c, ?_, ?_⟩
  · intro r s hrs
    apply Fin.ext
    have hidx : a + r.val = a + s.val :=
      (List.Nodup.getElem_inj_iff hp_nodup).mp hrs
    omega
  · intro r
    by_cases hlt : r.val + 1 < k
    · have hnext : (cycNext hk r).val = r.val + 1 := cycNext_val_of_lt hk hlt
      dsimp [c]
      have hidx : a + (cycNext hk r).val = (a + r.val) + 1 := by omega
      have hget : p[a + (cycNext hk r).val]'(by omega) = p[(a + r.val) + 1]'(by omega) := by
        congr 1
      rw [hget]
      exact hp_adj (a + r.val) (by omega)
    · have hlast : r.val + 1 = k := by omega
      have hnext : (cycNext hk r).val = 0 := by
        dsimp [cycNext]
        rw [hlast, Nat.mod_self]
      dsimp [c]
      have h1 : p[a + r.val]'(by omega) = u := by
        dsimp [u]
        congr 1
        omega
      have h2 : p[a + (cycNext hk r).val]'(by omega) = p[a]'(by omega) := by
        congr 1
        omega
      rw [h1, h2]
      exact ha_adj

private lemma exists_chordless_cycle {m : ℕ} (hm : 0 < m)
    (adj : Fin m → Fin m → Prop) [DecidableRel adj]
    (hirrefl : ∀ i, ¬ adj i i) (hsymm : ∀ i j, adj i j → adj j i)
    (hdeg : ∀ i : Fin m, 2 ≤ (Finset.univ.filter (fun j => adj i j)).card) :
    ∃ (k : ℕ) (hk : 3 ≤ k) (c : Fin k → Fin m),
      Function.Injective c ∧
      (∀ r : Fin k, adj (c r) (c (cycNext hk r))) ∧
      (∀ r s : Fin k, adj (c r) (c s) → s = cycNext hk r ∨ r = cycNext hk s) := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ (hk : 3 ≤ k) (c : Fin k → Fin m),
      Function.Injective c ∧ ∀ r : Fin k, adj (c r) (c (cycNext hk r))
  have hex : ∃ k, P k := by
    obtain ⟨k, hk, c, hinj, hcyc⟩ := exists_cycle_of_minDegree_ge_two hm adj hirrefl hdeg
    exact ⟨k, hk, c, hinj, hcyc⟩
  let k := Nat.find hex
  obtain ⟨hk, c, hinj, hcyc⟩ := Nat.find_spec hex
  refine ⟨k, hk, c, hinj, hcyc, ?_⟩
  intro r s hrs
  by_contra hnot
  push Not at hnot
  obtain ⟨hs_ne, hr_ne⟩ := hnot
  have hrs_ne : r ≠ s := by
    intro h
    subst h
    exact hirrefl (c r) hrs
  let d := (s.val + k - r.val) % k
  have hd_lt : d < k := Nat.mod_lt _ (by omega)
  have hd_val : (r.val ≤ s.val → d = s.val - r.val) ∧ (s.val < r.val → d = s.val + k - r.val) := by
    have hr := r.isLt
    have hs := s.isLt
    constructor
    · intro hle
      dsimp only [d]
      have hsub : s.val + k - r.val = (s.val - r.val) + k := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · intro hlt
      dsimp only [d]
      exact Nat.mod_eq_of_lt (by omega)
  have hd_ne0 : d ≠ 0 := by
    intro h0
    apply hrs_ne
    apply Fin.ext
    have hr := r.isLt
    have hs := s.isLt
    by_cases hle : r.val ≤ s.val
    · have := hd_val.1 hle
      omega
    · have := hd_val.2 (by omega)
      omega
  have hd_ne1 : d ≠ 1 := by
    intro h1
    apply hs_ne
    apply Fin.ext
    dsimp [cycNext]
    have hr := r.isLt
    have hs := s.isLt
    by_cases hle : r.val ≤ s.val
    · have := hd_val.1 hle
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have := hd_val.2 (by omega)
      have hlast : r.val + 1 = k := by omega
      rw [hlast, Nat.mod_self]
      omega
  have hd_ne_last : d ≠ k - 1 := by
    intro hlast
    apply hr_ne
    apply Fin.ext
    dsimp [cycNext]
    have hr := r.isLt
    have hs := s.isLt
    by_cases hle : r.val ≤ s.val
    · have := hd_val.1 hle
      have hs1 : s.val + 1 = k := by omega
      rw [hs1, Nat.mod_self]
      omega
    · have := hd_val.2 (by omega)
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hd_ge2 : 2 ≤ d := by omega
  have hd_le : d + 2 ≤ k := by omega
  let k' := d + 1
  have hk' : 3 ≤ k' := by omega
  have hk'_lt : k' < k := by omega
  let c' : Fin k' → Fin m := fun t => c ⟨(r.val + t.val) % k, Nat.mod_lt _ (by omega)⟩
  have hmod_shift : ∀ (t : Fin k'), ¬ r.val + t.val < k → (r.val + t.val) % k = r.val + t.val - k := by
    intro t hge
    have ht := t.isLt
    have hr := r.isLt
    calc (r.val + t.val) % k
        = ((r.val + t.val - k) + k) % k := by congr 1; omega
      _ = (r.val + t.val - k) % k := Nat.add_mod_right _ _
      _ = r.val + t.val - k := Nat.mod_eq_of_lt (by omega)
  have hc'_P : P k' := by
    refine ⟨hk', c', ?_, ?_⟩
    · intro t₁ t₂ ht
      have hmod := congrArg Fin.val (hinj ht)
      dsimp at hmod
      apply Fin.ext
      have ht₁ := t₁.isLt
      have ht₂ := t₂.isLt
      have hr := r.isLt
      by_cases h1 : r.val + t₁.val < k <;> by_cases h2 : r.val + t₂.val < k
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
        omega
      · rw [Nat.mod_eq_of_lt h1, hmod_shift t₂ h2] at hmod
        omega
      · rw [hmod_shift t₁ h1, Nat.mod_eq_of_lt h2] at hmod
        omega
      · rw [hmod_shift t₁ h1, hmod_shift t₂ h2] at hmod
        omega
    · intro t
      by_cases hlt : t.val + 1 < k'
      · have hnext : (cycNext hk' t).val = t.val + 1 := cycNext_val_of_lt hk' hlt
        dsimp [c']
        have hstep :
            (⟨(r.val + (cycNext hk' t).val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              cycNext hk ⟨(r.val + t.val) % k, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext
          rw [hnext]
          dsimp only [cycNext]
          rw [← Nat.add_assoc, Nat.mod_add_mod]
        rw [hstep]
        exact hcyc ⟨(r.val + t.val) % k, Nat.mod_lt _ (by omega)⟩
      · have ht_eq : t.val = d := by omega
        have hnext : (cycNext hk' t).val = 0 := by
          dsimp [cycNext]
          have : t.val + 1 = k' := by omega
          rw [this, Nat.mod_self]
        dsimp [c']
        have h1 : (⟨(r.val + t.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = s := by
          apply Fin.ext
          dsimp
          rw [ht_eq]
          have hr := r.isLt
          have hs := s.isLt
          by_cases hle : r.val ≤ s.val
          · rw [hd_val.1 hle]
            have : r.val + (s.val - r.val) = s.val := by omega
            rw [this, Nat.mod_eq_of_lt hs]
          · rw [hd_val.2 (by omega)]
            have : r.val + (s.val + k - r.val) = s.val + k := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
        have h2 : (⟨(r.val + (cycNext hk' t).val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = r := by
          apply Fin.ext
          dsimp
          rw [hnext, Nat.add_zero, Nat.mod_eq_of_lt r.isLt]
        rw [h1, h2]
        exact hsymm _ _ hrs
  exact Nat.find_min hex hk'_lt hc'_P

/-- Core indexed version of Thomassé–Yeo Theorem 1 for exact 3-uniform hypergraphs. -/
private theorem thomasse_yeo_3uniform_exact {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (V : Finset α) (_hVn : V.card = n) (m : ℕ) (edge : Fin m → Finset α),
      (∀ i : Fin m, edge i ⊆ V) →
      (∀ i : Fin m, (edge i).card = 3) →
      ∃ T : Finset α, T ⊆ V ∧ (∀ i : Fin m, ∃ x ∈ T, x ∈ edge i) ∧ 4 * T.card ≤ V.card + m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V hVn m edge hsub hcard
    by_cases hm0 : m = 0
    · refine ⟨∅, Finset.empty_subset V, ?_, by simp⟩
      intro i
      exact (Nat.not_lt_zero i.val (hm0 ▸ i.isLt)).elim
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    -- Reusable reduction step: delete `X ⊆ V` (`X.Nonempty`) and put `T₀ ⊆ X` into `T`.
    have reduce_step :
        ∀ (X T₀ : Finset α),
          X ⊆ V →
          X.Nonempty →
          T₀ ⊆ X →
          (∀ i : Fin m, ¬ Disjoint (edge i) X → ∃ x ∈ T₀, x ∈ edge i) →
          4 * T₀.card ≤ X.card + (Finset.univ.filter (fun i : Fin m => ¬ Disjoint (edge i) X)).card →
          ∃ T : Finset α, T ⊆ V ∧ (∀ i : Fin m, ∃ x ∈ T, x ∈ edge i) ∧
            4 * T.card ≤ V.card + m := by
      intro X T₀ hXV hXne hT₀X hcov hbal
      let V' := V \ X
      have hXpos : 0 < X.card := Finset.card_pos.mpr hXne
      have hV'card : V'.card + X.card = V.card := Finset.card_sdiff_add_card_eq_card hXV
      have hV'lt : V'.card < n := by omega
      let I' := Finset.univ.filter (fun i : Fin m => Disjoint (edge i) X)
      let D := Finset.univ.filter (fun i : Fin m => ¬ Disjoint (edge i) X)
      have hI'D : I'.card + D.card = m := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun i : Fin m => Disjoint (edge i) X)
        simpa [I', D] using this
      let eI := Fintype.equivFin ↥I'
      have hcardI' : Fintype.card ↥I' = I'.card := Fintype.card_coe I'
      let edge' : Fin I'.card → Finset α :=
        fun j => edge (eI.symm (Fin.cast hcardI'.symm j)).1
      have hsub' : ∀ j : Fin I'.card, edge' j ⊆ V' := by
        intro j
        have hjmem := (eI.symm (Fin.cast hcardI'.symm j)).2
        rw [Finset.mem_filter] at hjmem
        exact Finset.subset_sdiff.mpr ⟨hsub _, hjmem.2⟩
      have hcard' : ∀ j : Fin I'.card, (edge' j).card = 3 := fun j => hcard _
      obtain ⟨T', hT'V', hT'cov, hT'card⟩ := ih V'.card hV'lt V' rfl I'.card edge' hsub' hcard'
      refine ⟨T' ∪ T₀, ?_, ?_, ?_⟩
      · exact Finset.union_subset (hT'V'.trans Finset.sdiff_subset) (hT₀X.trans hXV)
      · intro i
        by_cases hdisj : Disjoint (edge i) X
        · have hiI' : i ∈ I' := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdisj⟩
          let j : Fin I'.card := Fin.cast hcardI' (eI ⟨i, hiI'⟩)
          obtain ⟨x, hxT', hxe⟩ := hT'cov j
          have hedge_eq : edge' j = edge i := by
            dsimp [edge', j]
            simp
          exact ⟨x, Finset.mem_union_left T₀ hxT', hedge_eq ▸ hxe⟩
        · obtain ⟨x, hxT₀, hxe⟩ := hcov i hdisj
          exact ⟨x, Finset.mem_union_right T' hxT₀, hxe⟩
      · have hcup : (T' ∪ T₀).card ≤ T'.card + T₀.card := Finset.card_union_le T' T₀
        have hbal' : 4 * T₀.card ≤ X.card + D.card := hbal
        omega
    -- Degree of a vertex in the hypergraph
    let deg : α → ℕ := fun v => (Finset.univ.filter (fun i : Fin m => v ∈ edge i)).card
    -- Case 1: Some vertex `v ∈ V` has degree 0.
    by_cases hdeg0 : ∃ v ∈ V, deg v = 0
    · obtain ⟨v, hvV, hdv0⟩ := hdeg0
      apply reduce_step {v} ∅ (Finset.singleton_subset_iff.mpr hvV) (Finset.singleton_nonempty v)
        (Finset.empty_subset _)
      · intro i hnd
        rw [Finset.disjoint_singleton_right, not_not] at hnd
        have hpos : 0 < deg v :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩⟩
        omega
      · simp
    push Not at hdeg0
    -- Case 2: Some vertex `v ∈ V` has degree ≥ 3.
    by_cases hdeg3 : ∃ v ∈ V, 3 ≤ deg v
    · obtain ⟨v, hvV, hdv3⟩ := hdeg3
      apply reduce_step {v} {v} (Finset.singleton_subset_iff.mpr hvV) (Finset.singleton_nonempty v)
        (Finset.Subset.refl _)
      · intro i hnd
        rw [Finset.disjoint_singleton_right, not_not] at hnd
        exact ⟨v, Finset.mem_singleton_self v, hnd⟩
      · have hDeq :
            Finset.univ.filter (fun i : Fin m => ¬ Disjoint (edge i) {v}) =
              Finset.univ.filter (fun i : Fin m => v ∈ edge i) := by
          ext i
          simp [Finset.disjoint_singleton_right]
        rw [hDeq]
        simp only [Finset.card_singleton]
        change 4 * 1 ≤ 1 + deg v
        omega
    push Not at hdeg3
    -- Now every `v ∈ V` has `deg v = 1 ∨ deg v = 2`.
    -- Case 3: Some edge has a vertex `a` of degree 2 and a vertex `b` of degree 1.
    by_cases hmixed : ∃ (i₀ : Fin m), ∃ a ∈ edge i₀, ∃ b ∈ edge i₀, deg a = 2 ∧ deg b = 1
    · obtain ⟨i₀, a, ha, b, hb, hda, hdb⟩ := hmixed
      have hab : a ≠ b := by
        intro h
        subst h
        omega
      apply reduce_step {a, b} {a}
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hsub i₀ ha
        · rw [Finset.mem_singleton] at hx
          exact hsub i₀ (hx ▸ hb)
      · exact ⟨a, Finset.mem_insert_self a {b}⟩
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a {b})
      · intro i hnd
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨x, hxi, hxab⟩ := hnd
        rcases Finset.mem_insert.mp hxab with rfl | hxb
        · exact ⟨x, Finset.mem_singleton_self x, hxi⟩
        · have hxb' : x = b := Finset.mem_singleton.mp hxb
          rw [hxb'] at hxi
          have hset : Finset.univ.filter (fun j : Fin m => b ∈ edge j) = {i₀} := by
            apply (Finset.eq_of_subset_of_card_le
              (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hb⟩))
              (by simpa [deg] using le_of_eq hdb)).symm
          have hi_mem : i ∈ ({i₀} : Finset (Fin m)) := by
            rw [← hset]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
          rw [Finset.mem_singleton] at hi_mem
          subst hi_mem
          exact ⟨a, Finset.mem_singleton_self a, ha⟩
      · have hXcard : ({a, b} : Finset α).card = 2 := Finset.card_pair hab
        have hDsub :
            Finset.univ.filter (fun i : Fin m => a ∈ edge i) ⊆
              Finset.univ.filter (fun i : Fin m => ¬ Disjoint (edge i) {a, b}) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ i, ?_⟩
          rw [Finset.not_disjoint_iff]
          exact ⟨a, hi.2, Finset.mem_insert_self a {b}⟩
        have hDle := Finset.card_le_card hDsub
        rw [hXcard, Finset.card_singleton]
        change 4 * 1 ≤ 2 + _
        change deg a ≤ _ at hDle
        omega
    push Not at hmixed
    -- Case 4: Some edge has all vertices of degree 1 (no vertex of degree 2).
    by_cases hall1 : ∃ i₀ : Fin m, ∀ x ∈ edge i₀, deg x = 1
    · obtain ⟨i₀, hi₀⟩ := hall1
      have hne_i₀ : (edge i₀).Nonempty := Finset.card_pos.mp (by rw [hcard i₀]; omega)
      obtain ⟨a, ha⟩ := hne_i₀
      apply reduce_step (edge i₀) {a} (hsub i₀) ⟨a, ha⟩ (Finset.singleton_subset_iff.mpr ha)
      · intro i hnd
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨x, hxi, hxi₀⟩ := hnd
        have hdx : deg x = 1 := hi₀ x hxi₀
        have hset : Finset.univ.filter (fun j : Fin m => x ∈ edge j) = {i₀} := by
          apply (Finset.eq_of_subset_of_card_le
            (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hxi₀⟩))
            (by simpa [deg] using le_of_eq hdx)).symm
        have hi_mem : i ∈ ({i₀} : Finset (Fin m)) := by
          rw [← hset]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
        rw [Finset.mem_singleton] at hi_mem
        subst hi_mem
        exact ⟨a, Finset.mem_singleton_self a, ha⟩
      · have hi₀_mem :
            i₀ ∈ Finset.univ.filter (fun i : Fin m => ¬ Disjoint (edge i) (edge i₀)) := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ i₀, ?_⟩
          rw [Finset.not_disjoint_iff]
          exact ⟨a, ha, ha⟩
        have hDpos :
            1 ≤ (Finset.univ.filter (fun i : Fin m => ¬ Disjoint (edge i) (edge i₀))).card :=
          Finset.card_pos.mpr ⟨i₀, hi₀_mem⟩
        rw [hcard i₀, Finset.card_singleton]
        omega
    push Not at hall1
    -- Hence every vertex in `V` has degree exactly 2!
    have hreg : ∀ v ∈ V, deg v = 2 := by
      intro v hvV
      have hv_ne0 : deg v ≠ 0 := hdeg0 v hvV
      have hv_lt3 : deg v < 3 := hdeg3 v hvV
      by_contra hv_ne2
      have hdv1 : deg v = 1 := by omega
      have hpos : 0 < deg v := by omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at hi₀
      obtain ⟨a, ha, hda_ne1⟩ := hall1 i₀
      have haV : a ∈ V := hsub i₀ ha
      have hda_ne0 : deg a ≠ 0 := hdeg0 a haV
      have hda_lt3 : deg a < 3 := hdeg3 a haV
      have hda2 : deg a = 2 := by omega
      exact hmixed i₀ a ha v hi₀.2 hda2 hdv1
    -- Helper: if `x ∈ edge i₁` and `x ∈ edge i₂` with `i₁ ≠ i₂`, those are the only edges containing `x`.
    have hdeg2_mem :
        ∀ {x : α} {i₁ i₂ i : Fin m},
          i₁ ≠ i₂ → x ∈ edge i₁ → x ∈ edge i₂ → x ∈ edge i → i = i₁ ∨ i = i₂ := by
      intro x i₁ i₂ i hne hx₁ hx₂ hxi
      have hxV : x ∈ V := hsub i₁ hx₁
      have hdx : deg x = 2 := hreg x hxV
      have hsub_pair :
          ({i₁, i₂} : Finset (Fin m)) ⊆ Finset.univ.filter (fun j : Fin m => x ∈ edge j) := by
        intro j hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ j, ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hx₁
        · rw [Finset.mem_singleton] at hj
          exact hj ▸ hx₂
      have hcard_eq :
          (Finset.univ.filter (fun j : Fin m => x ∈ edge j)).card ≤ ({i₁, i₂} : Finset (Fin m)).card := by
        rw [Finset.card_pair hne]
        exact le_of_eq hdx
      have heq := Finset.eq_of_subset_of_card_le hsub_pair hcard_eq
      have hi_mem : i ∈ ({i₁, i₂} : Finset (Fin m)) := by
        rw [heq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
      rcases Finset.mem_insert.mp hi_mem with rfl | hi_mem
      · exact Or.inl rfl
      · rw [Finset.mem_singleton] at hi_mem
        exact Or.inr hi_mem
    -- Case 5: Two distinct edges share at least 2 vertices.
    by_cases hoverlap : ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧ 2 ≤ (edge i₁ ∩ edge i₂).card
    · obtain ⟨i₁, i₂, hne, hcap⟩ := hoverlap
      obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := Finset.one_lt_card.mp (by omega : 1 < (edge i₁ ∩ edge i₂).card)
      rw [Finset.mem_inter] at hx₁ hx₂
      apply reduce_step {x₁, x₂} {x₁}
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hsub i₁ hx₁.1
        · rw [Finset.mem_singleton] at hx
          exact hsub i₁ (hx ▸ hx₂.1)
      · exact ⟨x₁, Finset.mem_insert_self x₁ {x₂}⟩
      · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x₁ {x₂})
      · intro i hnd
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨x, hxi, hxx⟩ := hnd
        rcases Finset.mem_insert.mp hxx with rfl | hx2eq
        · exact ⟨x, Finset.mem_singleton_self x, hxi⟩
        · have hx2' : x = x₂ := Finset.mem_singleton.mp hx2eq
          rw [hx2'] at hxi
          rcases hdeg2_mem hne hx₂.1 hx₂.2 hxi with rfl | rfl
          · exact ⟨x₁, Finset.mem_singleton_self x₁, hx₁.1⟩
          · exact ⟨x₁, Finset.mem_singleton_self x₁, hx₁.2⟩
      · have hXcard : ({x₁, x₂} : Finset α).card = 2 := Finset.card_pair hxne
        have hDsub :
            ({i₁, i₂} : Finset (Fin m)) ⊆
              Finset.univ.filter (fun i : Fin m => ¬ Disjoint (edge i) {x₁, x₂}) := by
          intro i hi
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ i, ?_⟩
          rw [Finset.not_disjoint_iff]
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact ⟨x₁, hx₁.1, Finset.mem_insert_self x₁ {x₂}⟩
          · rw [Finset.mem_singleton] at hi
            subst hi
            exact ⟨x₁, hx₁.2, Finset.mem_insert_self x₁ {x₂}⟩
        have hDge : 2 ≤ (Finset.univ.filter (fun i : Fin m => ¬ Disjoint (edge i) {x₁, x₂})).card := by
          calc 2 = ({i₁, i₂} : Finset (Fin m)).card := (Finset.card_pair hne).symm
            _ ≤ _ := Finset.card_le_card hDsub
        rw [hXcard, Finset.card_singleton]
        omega
    push Not at hoverlap
    -- Case 6: Linear 2-regular 3-uniform hypergraph!
    have hlinear : ∀ {i₁ i₂ : Fin m}, i₁ ≠ i₂ → (edge i₁ ∩ edge i₂).card ≤ 1 := by
      intro i₁ i₂ hne
      have := hoverlap i₁ i₂ hne
      omega
    -- Define the edge-intersection adjacency relation on `Fin m`.
    let adj : Fin m → Fin m → Prop := fun i j => i ≠ j ∧ ¬ Disjoint (edge i) (edge j)
    have hirrefl : ∀ i : Fin m, ¬ adj i i := fun i h => h.1 rfl
    have hsymm : ∀ i j : Fin m, adj i j → adj j i :=
      fun _ _ ⟨hne, hnd⟩ => ⟨hne.symm, fun h => hnd h.symm⟩
    -- Every edge index has 3 distinct neighbors in `adj` (one per vertex of `edge i`).
    have hdeg_adj : ∀ i : Fin m, 2 ≤ (Finset.univ.filter (fun j : Fin m => adj i j)).card := by
      intro i
      -- For each `v ∈ edge i`, since `deg v = 2`, there is another edge `other v ≠ i` containing `v`.
      have hother : ∀ v ∈ edge i, ∃ j : Fin m, j ≠ i ∧ v ∈ edge j := by
        intro v hv
        have hdv : deg v = 2 := hreg v (hsub i hv)
        have hgt : 1 < (Finset.univ.filter (fun j : Fin m => v ∈ edge j)).card := by
          dsimp only [deg] at hdv
          omega
        obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp hgt
        rw [Finset.mem_filter] at hj₁ hj₂
        by_cases h1 : j₁ = i
        · exact ⟨j₂, fun h2 => hjne (h1.trans h2.symm), hj₂.2⟩
        · exact ⟨j₁, h1, hj₁.2⟩
      let f : α → Fin m := fun v =>
        if hv : v ∈ edge i then Classical.choose (hother v hv) else i
      have hf_spec : ∀ v (hv : v ∈ edge i), f v ≠ i ∧ v ∈ edge (f v) := by
        intro v hv
        simp only [f, dif_pos hv]
        exact Classical.choose_spec (hother v hv)
      have hf_inj : Set.InjOn f (edge i) := by
        intro v₁ hv₁ v₂ hv₂ hfeq
        by_contra hvne
        have h1 := hf_spec v₁ hv₁
        have h2 := hf_spec v₂ hv₂
        rw [← hfeq] at h2
        have hsub_cap : ({v₁, v₂} : Finset α) ⊆ edge i ∩ edge (f v₁) := by
          intro x hx
          rw [Finset.mem_inter]
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ⟨hv₁, h1.2⟩
          · rw [Finset.mem_singleton] at hx
            subst hx
            exact ⟨hv₂, h2.2⟩
        have hle1 := hlinear h1.1.symm
        have hge2 : 2 ≤ (edge i ∩ edge (f v₁)).card := by
          calc 2 = ({v₁, v₂} : Finset α).card := (Finset.card_pair hvne).symm
            _ ≤ (edge i ∩ edge (f v₁)).card := Finset.card_le_card hsub_cap
        omega
      have hf_sub : (edge i).image f ⊆ Finset.univ.filter (fun j : Fin m => adj i j) := by
        intro j hj
        rw [Finset.mem_image] at hj
        obtain ⟨v, hv, rfl⟩ := hj
        have hspec := hf_spec v hv
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hspec.1.symm, ?_⟩
        rw [Finset.not_disjoint_iff]
        exact ⟨v, hv, hspec.2⟩
      have hcard_ge : 3 ≤ (Finset.univ.filter (fun j : Fin m => adj i j)).card := by
        calc 3 = (edge i).card := (hcard i).symm
          _ = ((edge i).image f).card := (Finset.card_image_of_injOn hf_inj).symm
          _ ≤ (Finset.univ.filter (fun j : Fin m => adj i j)).card := Finset.card_le_card hf_sub
      omega
    -- Obtain a chordless cycle `c : Fin k → Fin m` of length `k ≥ 3`.
    obtain ⟨k, hk, c, hc_inj, hc_adj, hc_chordless⟩ :=
      exists_chordless_cycle hm_pos adj hirrefl hsymm hdeg_adj
    -- Pick the unique intersection vertex `x r ∈ edge (c r) ∩ edge (c (cycNext hk r))`.
    have hx_ex : ∀ r : Fin k, ∃ v : α, v ∈ edge (c r) ∧ v ∈ edge (c (cycNext hk r)) := by
      intro r
      exact Finset.not_disjoint_iff.mp (hc_adj r).2
    let x : Fin k → α := fun r => Classical.choose (hx_ex r)
    have hx_mem_l : ∀ r : Fin k, x r ∈ edge (c r) :=
      fun r => (Classical.choose_spec (hx_ex r)).1
    have hx_mem_r : ∀ r : Fin k, x r ∈ edge (c (cycNext hk r)) :=
      fun r => (Classical.choose_spec (hx_ex r)).2
    have hx_mem_edges : ∀ (r : Fin k) (i : Fin m), x r ∈ edge i → i = c r ∨ i = c (cycNext hk r) := by
      intro r i hxi
      have hne : c r ≠ c (cycNext hk r) := fun h => cycNext_ne_self hk r (hc_inj h).symm
      exact hdeg2_mem hne (hx_mem_l r) (hx_mem_r r) hxi
    have hx_inj : Function.Injective x := by
      intro r s hrs
      by_contra hne
      have h1 : c s = c r ∨ c s = c (cycNext hk r) :=
        hx_mem_edges r (c s) (hrs ▸ hx_mem_l s)
      have h2 : c (cycNext hk s) = c r ∨ c (cycNext hk s) = c (cycNext hk r) :=
        hx_mem_edges r (c (cycNext hk s)) (hrs ▸ hx_mem_r s)
      rcases h1 with h1 | h1
      · exact hne (hc_inj h1).symm
      · have hs : s = cycNext hk r := hc_inj h1
        rcases h2 with h2 | h2
        · have hr : cycNext hk s = r := hc_inj h2
          rw [hs] at hr
          exact cycNext_cycNext_ne_self hk r hr
        · have hss : cycNext hk s = cycNext hk r := hc_inj h2
          rw [← hs] at hss
          exact cycNext_ne_self hk s hss
    -- Split by parity of `k`.
    by_cases heven : k % 2 = 0
    · -- Even cycle `k = 2 * ℓ`.
      let ℓ := k / 2
      have hk_eq : k = 2 * ℓ := by omega
      let X : Finset α := Finset.univ.image x
      let T₀ : Finset α := Finset.univ.image (fun j : Fin ℓ => x ⟨2 * j.val, by omega⟩)
      apply reduce_step X T₀
      · intro v hv
        rw [Finset.mem_image] at hv
        obtain ⟨r, _, rfl⟩ := hv
        exact hsub (c r) (hx_mem_l r)
      · exact ⟨x ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
      · intro v hv
        rw [Finset.mem_image] at hv
        obtain ⟨j, _, rfl⟩ := hv
        exact Finset.mem_image.mpr ⟨⟨2 * j.val, by omega⟩, Finset.mem_univ _, rfl⟩
      · intro i hnd
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨v, hvi, hvX⟩ := hnd
        rw [Finset.mem_image] at hvX
        obtain ⟨r, _, rfl⟩ := hvX
        have hi_cyc : ∃ s : Fin k, i = c s := by
          rcases hx_mem_edges r i hvi with rfl | rfl
          · exact ⟨r, rfl⟩
          · exact ⟨cycNext hk r, rfl⟩
        obtain ⟨s, rfl⟩ := hi_cyc
        by_cases hs_even : s.val % 2 = 0
        · let j : Fin ℓ := ⟨s.val / 2, by omega⟩
          have hj_eq : (⟨2 * j.val, by omega⟩ : Fin k) = s := by
            apply Fin.ext
            dsimp [j]
            omega
          refine ⟨x ⟨2 * j.val, by omega⟩,
            Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, ?_⟩
          simpa [hj_eq] using hx_mem_l ⟨2 * j.val, by omega⟩
        · let j : Fin ℓ := ⟨s.val / 2, by omega⟩
          have hj_next : cycNext hk ⟨2 * j.val, by omega⟩ = s := by
            apply Fin.ext
            have hlt : 2 * j.val + 1 < k := by dsimp [j]; omega
            rw [cycNext_val_of_lt hk hlt]
            dsimp [j]
            omega
          refine ⟨x ⟨2 * j.val, by omega⟩,
            Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, ?_⟩
          simpa [hj_next] using hx_mem_r ⟨2 * j.val, by omega⟩
      · have hXcard : X.card = k := by
          dsimp [X]
          rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]
        have hT₀card : T₀.card ≤ ℓ := by
          dsimp [T₀]
          calc (Finset.univ.image (fun j : Fin ℓ => x ⟨2 * j.val, by omega⟩)).card
              ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_image_le
            _ = ℓ := Finset.card_fin ℓ
        have hDsub :
            Finset.univ.image c ⊆ Finset.univ.filter (fun i : Fin m => ¬ Disjoint (edge i) X) := by
          intro i hi
          rw [Finset.mem_image] at hi
          obtain ⟨r, _, rfl⟩ := hi
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Finset.not_disjoint_iff]
          exact ⟨x r, hx_mem_l r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩⟩
        have hDge : k ≤ (Finset.univ.filter (fun i : Fin m => ¬ Disjoint (edge i) X)).card := by
          calc k = (Finset.univ.image c).card := by
                rw [Finset.card_image_of_injective _ hc_inj, Finset.card_fin]
            _ ≤ _ := Finset.card_le_card hDsub
        omega
    · -- Odd cycle `k = 2 * ℓ + 1`.
      let ℓ := k / 2
      have hk_eq : k = 2 * ℓ + 1 := by omega
      let r₀ : Fin k := ⟨2 * ℓ, by omega⟩
      -- Pick the third vertex `y` of `edge (c r₀)`, distinct from `x (cycPrev hk r₀)` and `x r₀`.
      have hy_ex : ∃ y ∈ edge (c r₀), y ≠ x (cycPrev hk r₀) ∧ y ≠ x r₀ := by
        have hcard_diff : 0 < (edge (c r₀) \ {x (cycPrev hk r₀), x r₀}).card := by
          have hle : ({x (cycPrev hk r₀), x r₀} : Finset α).card ≤ 2 := Finset.card_le_two
          have hsdiff := Finset.card_sdiff_add_card_inter (edge (c r₀)) {x (cycPrev hk r₀), x r₀}
          have hinter : (edge (c r₀) ∩ {x (cycPrev hk r₀), x r₀}).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_right).trans hle
          have h3 := hcard (c r₀)
          omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_diff
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy
        push Not at hy
        exact ⟨y, hy.1, hy.2.1, hy.2.2⟩
      obtain ⟨y, hy_mem, hy_ne_prev, hy_ne_r₀⟩ := hy_ex
      -- `y` is not equal to any `x r`.
      have hy_not_x : ∀ r : Fin k, y ≠ x r := by
        intro r hyr
        rcases hx_mem_edges r (c r₀) (hyr ▸ hy_mem) with heq | heq
        · have hr : r₀ = r := hc_inj heq
          exact hy_ne_r₀ (hr ▸ hyr)
        · have hr : r₀ = cycNext hk r := hc_inj heq
          have hprev : cycPrev hk r₀ = r := by
            rw [hr, cycPrev_cycNext]
          exact hy_ne_prev (hprev ▸ hyr)
      -- Since `deg y = 2`, there is a second edge `i' ≠ c r₀` containing `y`.
      have hi'_ex : ∃ i' : Fin m, i' ≠ c r₀ ∧ y ∈ edge i' := by
        have hdy : deg y = 2 := hreg y (hsub (c r₀) hy_mem)
        have hgt : 1 < (Finset.univ.filter (fun j : Fin m => y ∈ edge j)).card := by
          dsimp only [deg] at hdy
          omega
        obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp hgt
        rw [Finset.mem_filter] at hj₁ hj₂
        by_cases h1 : j₁ = c r₀
        · exact ⟨j₂, fun h2 => hjne (h1.trans h2.symm), hj₂.2⟩
        · exact ⟨j₁, h1, hj₁.2⟩
      obtain ⟨i', hi'_ne, hy_mem'⟩ := hi'_ex
      -- Crucially, `i'` does not lie on the chordless cycle `c`!
      have hi'_not_cyc : ∀ r : Fin k, i' ≠ c r := by
        intro r hir
        have hr_ne : r ≠ r₀ := fun h => hi'_ne (hir.trans (congrArg c h))
        have hadj_r₀_r : adj (c r₀) (c r) := by
          refine ⟨fun h => hr_ne (hc_inj h).symm, ?_⟩
          rw [Finset.not_disjoint_iff]
          exact ⟨y, hy_mem, hir ▸ hy_mem'⟩
        rcases hc_chordless r₀ r hadj_r₀_r with hr_next | hr₀_next
        · -- `r = cycNext hk r₀`: then `y` and `x r₀` both lie in `edge (c r₀) ∩ edge (c r)`.
          have hsub_cap : ({y, x r₀} : Finset α) ⊆ edge (c r₀) ∩ edge (c r) := by
            intro z hz
            rw [Finset.mem_inter]
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact ⟨hy_mem, hir ▸ hy_mem'⟩
            · rw [Finset.mem_singleton] at hz
              subst hz
              exact ⟨hx_mem_l r₀, hr_next ▸ hx_mem_r r₀⟩
          have hle1 := hlinear hadj_r₀_r.1
          have hge2 : 2 ≤ (edge (c r₀) ∩ edge (c r)).card := by
            calc 2 = ({y, x r₀} : Finset α).card := (Finset.card_pair hy_ne_r₀).symm
              _ ≤ (edge (c r₀) ∩ edge (c r)).card := Finset.card_le_card hsub_cap
          omega
        · -- `r₀ = cycNext hk r`, so `r = cycPrev hk r₀`.
          have hr_prev : r = cycPrev hk r₀ := by
            rw [hr₀_next, cycPrev_cycNext]
          have hsub_cap : ({y, x (cycPrev hk r₀)} : Finset α) ⊆ edge (c r₀) ∩ edge (c r) := by
            intro z hz
            rw [Finset.mem_inter]
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact ⟨hy_mem, hir ▸ hy_mem'⟩
            · rw [Finset.mem_singleton] at hz
              subst hz
              have hx_r₀ : x (cycPrev hk r₀) ∈ edge (c r₀) := by
                simpa [cycNext_cycPrev] using hx_mem_r (cycPrev hk r₀)
              exact ⟨hx_r₀, hr_prev ▸ hx_mem_l (cycPrev hk r₀)⟩
          have hle1 := hlinear hadj_r₀_r.1
          have hge2 : 2 ≤ (edge (c r₀) ∩ edge (c r)).card := by
            calc 2 = ({y, x (cycPrev hk r₀)} : Finset α).card := (Finset.card_pair hy_ne_prev).symm
              _ ≤ (edge (c r₀) ∩ edge (c r)).card := Finset.card_le_card hsub_cap
          omega
      -- Now delete `X = {y} ∪ {x r}` and pick `T₀ = {y} ∪ {x (2j) | j < ℓ}`.
      let X : Finset α := insert y (Finset.univ.image x)
      let T₀ : Finset α := insert y (Finset.univ.image (fun j : Fin ℓ => x ⟨2 * j.val, by omega⟩))
      apply reduce_step X T₀
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hsub (c r₀) hy_mem
        · rw [Finset.mem_image] at hv
          obtain ⟨r, _, rfl⟩ := hv
          exact hsub (c r) (hx_mem_l r)
      · exact ⟨y, Finset.mem_insert_self y _⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Finset.mem_insert_self v _
        · rw [Finset.mem_image] at hv
          obtain ⟨j, _, rfl⟩ := hv
          exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨⟨2 * j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
      · intro i hnd
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨v, hvi, hvX⟩ := hnd
        rcases Finset.mem_insert.mp hvX with rfl | hvX
        · exact ⟨v, Finset.mem_insert_self v _, hvi⟩
        · rw [Finset.mem_image] at hvX
          obtain ⟨r, _, rfl⟩ := hvX
          have hi_cyc : ∃ s : Fin k, i = c s := by
            rcases hx_mem_edges r i hvi with rfl | rfl
            · exact ⟨r, rfl⟩
            · exact ⟨cycNext hk r, rfl⟩
          obtain ⟨s, rfl⟩ := hi_cyc
          by_cases hs_last : s.val = 2 * ℓ
          · have hs_eq : s = r₀ := Fin.ext hs_last
            rw [hs_eq]
            exact ⟨y, Finset.mem_insert_self y _, hy_mem⟩
          · by_cases hs_even : s.val % 2 = 0
            · let j : Fin ℓ := ⟨s.val / 2, by omega⟩
              have hj_eq : (⟨2 * j.val, by omega⟩ : Fin k) = s := by
                apply Fin.ext
                dsimp [j]
                omega
              refine ⟨x ⟨2 * j.val, by omega⟩,
                Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩), ?_⟩
              simpa [hj_eq] using hx_mem_l ⟨2 * j.val, by omega⟩
            · let j : Fin ℓ := ⟨s.val / 2, by omega⟩
              have hj_next : cycNext hk ⟨2 * j.val, by omega⟩ = s := by
                apply Fin.ext
                have hlt : 2 * j.val + 1 < k := by dsimp [j]; omega
                rw [cycNext_val_of_lt hk hlt]
                dsimp [j]
                omega
              refine ⟨x ⟨2 * j.val, by omega⟩,
                Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩), ?_⟩
              simpa [hj_next] using hx_mem_r ⟨2 * j.val, by omega⟩
      · have hy_not_img : y ∉ Finset.univ.image x := by
          intro h
          rw [Finset.mem_image] at h
          obtain ⟨r, _, hr⟩ := h
          exact hy_not_x r hr.symm
        have hXcard : X.card = k + 1 := by
          dsimp [X]
          rw [Finset.card_insert_of_notMem hy_not_img,
            Finset.card_image_of_injective _ hx_inj, Finset.card_fin]
        have hT₀card : T₀.card ≤ ℓ + 1 := by
          dsimp [T₀]
          calc (insert y (Finset.univ.image (fun j : Fin ℓ => x ⟨2 * j.val, by omega⟩))).card
              ≤ (Finset.univ.image (fun j : Fin ℓ => x ⟨2 * j.val, by omega⟩)).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ (Finset.univ : Finset (Fin ℓ)).card + 1 :=
                Nat.add_le_add_right Finset.card_image_le 1
            _ = ℓ + 1 := by rw [Finset.card_fin]
        have hi'_not_img : i' ∉ Finset.univ.image c := by
          intro h
          rw [Finset.mem_image] at h
          obtain ⟨r, _, hr⟩ := h
          exact hi'_not_cyc r hr.symm
        have hDsub :
            insert i' (Finset.univ.image c) ⊆
              Finset.univ.filter (fun i : Fin m => ¬ Disjoint (edge i) X) := by
          intro i hi
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ i, ?_⟩
          rw [Finset.not_disjoint_iff]
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact ⟨y, hy_mem', Finset.mem_insert_self y _⟩
          · rw [Finset.mem_image] at hi
            obtain ⟨r, _, rfl⟩ := hi
            exact ⟨x r, hx_mem_l r,
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)⟩
        have hDge : k + 1 ≤ (Finset.univ.filter (fun i : Fin m => ¬ Disjoint (edge i) X)).card := by
          calc k + 1 = (insert i' (Finset.univ.image c)).card := by
                rw [Finset.card_insert_of_notMem hi'_not_img,
                  Finset.card_image_of_injective _ hc_inj, Finset.card_fin]
            _ ≤ _ := Finset.card_le_card hDsub
        omega

end Helpers

/-- **Thomassé–Yeo Theorem 1**: Every finite hypergraph `(V, E)` in which every edge has
cardinality at least 3 admits a transversal `T ⊆ V` satisfying `4 * T.card ≤ V.card + E.length`. -/
theorem thomasse_yeo_3uniform {α : Type*} [DecidableEq α]
    (V : Finset α) (E : List (Finset α))
    (hsub : ∀ e ∈ E, e ⊆ V) (hcard : ∀ e ∈ E, 3 ≤ e.card) :
    ∃ T : Finset α, T ⊆ V ∧ IsHypergraphTransversal E T ∧ 4 * T.card ≤ V.card + E.length := by
  have hsub3 : ∀ i : Fin E.length, ∃ e' : Finset α, e' ⊆ E[i] ∧ e'.card = 3 :=
    fun i => Finset.exists_subset_card_eq (hcard E[i] (List.getElem_mem i.isLt))
  let edge : Fin E.length → Finset α := fun i => Classical.choose (hsub3 i)
  have hedge_sub : ∀ i : Fin E.length, edge i ⊆ E[i] :=
    fun i => (Classical.choose_spec (hsub3 i)).1
  have hedge_card : ∀ i : Fin E.length, (edge i).card = 3 :=
    fun i => (Classical.choose_spec (hsub3 i)).2
  obtain ⟨T, hTV, hTcov, hTcard⟩ :=
    thomasse_yeo_3uniform_exact V.card V rfl E.length edge
      (fun i => (hedge_sub i).trans (hsub E[i] (List.getElem_mem i.isLt))) hedge_card
  refine ⟨T, hTV, ?_, hTcard⟩
  intro e he
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨x, hxT, hxe⟩ := hTcov ⟨idx, hidx⟩
  exact ⟨x, hxT, hedge_sub ⟨idx, hidx⟩ hxe⟩

/-- **Graph Corollary (Thomassé–Yeo / Chvátal–McDiarmid)**: Every finite simple graph with
minimum degree at least 3 admits a total dominating set of size at most `|V| / 2`. -/
theorem exists_tds_card_le_half_of_minDegree_ge_three {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v : V, 3 ≤ G.degree v) :
    ∃ T : Finset V, (∀ v : V, ∃ t ∈ T, G.Adj t v) ∧ 2 * T.card ≤ Fintype.card V := by
  let E : List (Finset V) := (Finset.univ : Finset V).toList.map (fun v => G.neighborFinset v)
  have hElen : E.length = Fintype.card V := by
    simp [E]
  have hsub : ∀ e ∈ E, e ⊆ Finset.univ := fun _ _ => Finset.subset_univ _
  have hcard : ∀ e ∈ E, 3 ≤ e.card := by
    intro e he
    rw [List.mem_map] at he
    obtain ⟨v, _, rfl⟩ := he
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hmin v
  obtain ⟨T, _, hTcov, hTcard⟩ := thomasse_yeo_3uniform Finset.univ E hsub hcard
  refine ⟨T, ?_, ?_⟩
  · intro v
    have hvE : G.neighborFinset v ∈ E :=
      List.mem_map.mpr ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩
    obtain ⟨t, htT, htv⟩ := hTcov (G.neighborFinset v) hvE
    rw [SimpleGraph.mem_neighborFinset] at htv
    exact ⟨t, htT, (G.adj_comm v t).mp htv⟩
  · rw [Finset.card_univ, hElen] at hTcard
    omega
