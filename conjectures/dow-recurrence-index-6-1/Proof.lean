import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Rat.Init
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Pi
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

/-- A double occurrence word (DOW) over `Σ = ℤ⁺` (represented by positive natural numbers):
every symbol occurring in `w` is positive and occurs exactly twice in `w`. -/
def IsDOW (w : List ℕ) : Prop :=
  (∀ s ∈ w, 0 < s) ∧ (∀ s ∈ w, w.count s = 2)

/-- A leximin DOW of size `n` over `{1, ..., n}`:
`w` is a DOW whose distinct symbols are exactly `{1, ..., n}` and whose first occurrences
of `1, 2, ..., n` appear in strictly increasing order from left to right. -/
def IsLeximinDOW (n : ℕ) (w : List ℕ) : Prop :=
  IsDOW w ∧
  (∀ s, s ∈ w ↔ 1 ≤ s ∧ s ≤ n) ∧
  (∀ a b, 1 ≤ a → a < b → b ≤ n → w.idxOf a < w.idxOf b)

/-- A single pattern reduction deletes two disjoint contiguous copies of a nonempty word `α`,
with the second copy equal either to `α` (repeat pattern) or to `α.reverse` (return pattern). -/
def Reduces (w w' : List ℕ) : Prop :=
  ∃ u α v z : List ℕ, α ≠ [] ∧
    (w = u ++ α ++ v ++ α ++ z ∨ w = u ++ α ++ v ++ α.reverse ++ z) ∧
    w' = u ++ v ++ z

/-- `ReducesIn t w w'` holds when `w` reduces to `w'` in `t` reduction steps. -/
inductive ReducesIn : ℕ → List ℕ → List ℕ → Prop
  | zero (w : List ℕ) : ReducesIn 0 w w
  | succ {t : ℕ} {w w₁ w₂ : List ℕ} :
      Reduces w w₁ → ReducesIn t w₁ w₂ → ReducesIn (t + 1) w w₂

/-- The pattern recurrence index `PI(w)`: the minimum length `t ≥ 0` of a reduction sequence
from `w` to the empty word `[]`. -/
noncomputable def PI (w : List ℕ) : ℕ :=
  sInf {t : ℕ | ReducesIn t w []}

private lemma pi_eq_of_reducesIn {w : List ℕ} {t : ℕ}
    (ht : ReducesIn t w []) (hmin : ∀ k < t, ¬ ReducesIn k w []) : PI w = t := by
  unfold PI
  apply le_antisymm
  · exact Nat.sInf_le ht
  · exact le_csInf ⟨t, ht⟩ (fun k hk => by
      by_contra hlt
      exact hmin k (Nat.lt_of_not_ge hlt) hk)

private lemma not_reducesIn_zero_of_ne_nil {w : List ℕ} (hw : w ≠ []) : ¬ ReducesIn 0 w [] := by
  intro h
  cases h
  exact hw rfl

private lemma reducesIn_one_iff {w : List ℕ} : ReducesIn 1 w [] ↔ Reduces w [] := by
  constructor
  · intro h
    cases h with
    | succ h1 h2 =>
      cases h2
      exact h1
  · intro h
    exact ReducesIn.succ h (ReducesIn.zero [])

private lemma not_reduces_nil_of_ne {w : List ℕ}
    (h : ∀ α : List ℕ, α ≠ [] → w ≠ α ++ α ∧ w ≠ α ++ α.reverse) : ¬ Reduces w [] := by
  rintro ⟨u, α, v, z, hα, hw, hnil⟩
  have hlen : 0 = u.length + (v.length + z.length) := by
    simpa [List.length_append, Nat.add_assoc] using congrArg List.length hnil
  have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hz : z = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hu; subst hv; subst hz
  simp only [List.nil_append, List.append_nil] at hw
  rcases hw with rfl | rfl
  · exact (h α hα).1 rfl
  · exact (h α hα).2 rfl

/-- Concrete check from `source.json`:
`w = 12234341` reduces by repeat pattern `34` to `1221`, then by return pattern `12` to `[]`,
so `PI(12234341) = 2`. -/
theorem check_reduction_example :
    IsLeximinDOW 4 [1, 2, 2, 3, 4, 3, 4, 1] ∧ PI [1, 2, 2, 3, 4, 3, 4, 1] = 2 := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
    · intro s
      constructor
      · intro hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        omega
      · rintro ⟨h1, h2⟩
        interval_cases s <;> decide
    · intro a b ha hab hb
      have ha' : a ≤ 4 := by omega
      interval_cases a <;> interval_cases b <;> decide
  · apply pi_eq_of_reducesIn
    · refine ReducesIn.succ (w₁ := [1, 2, 2, 1]) ?_ (ReducesIn.succ (w₁ := []) ?_ (ReducesIn.zero []))
      · exact ⟨[1, 2, 2], [3, 4], [], [1], by decide, Or.inl rfl, rfl⟩
      · exact ⟨[], [1, 2], [], [], by decide, Or.inr rfl, rfl⟩
    · intro k hk
      interval_cases k
      · exact not_reducesIn_zero_of_ne_nil (by decide)
      · rw [reducesIn_one_iff]
        apply not_reduces_nil_of_ne
        intro α hα
        constructor <;> intro heq
        · have hlen : α.length = 4 := by
            have := congrArg List.length heq
            simp at this
            omega
          have htake : α = [1, 2, 2, 3] := by
            have := congrArg (List.take 4) heq
            simp [hlen] at this
            exact this.symm
          subst htake
          simp at heq
        · have hlen : α.length = 4 := by
            have := congrArg List.length heq
            simp at this
            omega
          have htake : α = [1, 2, 2, 3] := by
            have := congrArg (List.take 4) heq
            simp [hlen] at this
            exact this.symm
          subst htake
          simp at heq

/-- Concrete check from `source.json`: `123123` is a leximin DOW of size 3 with `PI = 1`. -/
theorem check_n3_pi1_repeat :
    IsLeximinDOW 3 [1, 2, 3, 1, 2, 3] ∧ PI [1, 2, 3, 1, 2, 3] = 1 := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
    · intro s
      constructor
      · intro hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        omega
      · rintro ⟨h1, h2⟩
        interval_cases s <;> decide
    · intro a b ha hab hb
      have ha' : a ≤ 3 := by omega
      interval_cases a <;> interval_cases b <;> decide
  · apply pi_eq_of_reducesIn
    · exact ReducesIn.succ ⟨[], [1, 2, 3], [], [], by decide, Or.inl rfl, rfl⟩ (ReducesIn.zero [])
    · intro k hk
      interval_cases k
      exact not_reducesIn_zero_of_ne_nil (by decide)

/-- Concrete check from `source.json`: `123321` is a leximin DOW of size 3 with `PI = 1`. -/
theorem check_n3_pi1_return :
    IsLeximinDOW 3 [1, 2, 3, 3, 2, 1] ∧ PI [1, 2, 3, 3, 2, 1] = 1 := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
    · intro s
      constructor
      · intro hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        omega
      · rintro ⟨h1, h2⟩
        interval_cases s <;> decide
    · intro a b ha hab hb
      have ha' : a ≤ 3 := by omega
      interval_cases a <;> interval_cases b <;> decide
  · apply pi_eq_of_reducesIn
    · exact ReducesIn.succ ⟨[], [1, 2, 3], [], [], by decide, Or.inr rfl, rfl⟩ (ReducesIn.zero [])
    · intro k hk
      interval_cases k
      exact not_reducesIn_zero_of_ne_nil (by decide)

#check (show Prop from
  ∀ n : ℕ, 3 ≤ n →
    (({w : List ℕ | IsLeximinDOW n w ∧ PI w = 2}.ncard : ℚ) =
      (7 : ℚ) / 3 * (n : ℚ) ^ 3 - 6 * (n : ℚ) ^ 2 - (7 : ℚ) / 3 * (n : ℚ) + 10))

/-! === Begin Part1_Basic.lean === -/


namespace DOWProof

/-! ### Part 1: Basic properties of DOWs, mates, reductions, and finite enumeration -/

lemma isDOW_count_eq_two {w : List ℕ} (h : IsDOW w) {s : ℕ} (hs : s ∈ w) :
    w.count s = 2 := h.2 s hs

lemma isDOW_pos_of_mem {w : List ℕ} (h : IsDOW w) {s : ℕ} (hs : s ∈ w) :
    0 < s := h.1 s hs

lemma list_length_eq_sum_count {w : List ℕ} :
    w.length = ∑ s ∈ w.toFinset, w.count s := by
  induction w with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a ∈ t
    · have hfs : (a :: t).toFinset = t.toFinset := by
        ext x; simp [ha]
      rw [hfs, List.length_cons, ih]
      have hmem : a ∈ t.toFinset := List.mem_toFinset.mpr ha
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun s => (a :: t).count s) hmem]
      have hrest : ∑ x ∈ t.toFinset.erase a, (a :: t).count x = ∑ x ∈ t.toFinset.erase a, t.count x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hne : x ≠ a := (Finset.mem_erase.mp hx).1
        simp [List.count_cons, beq_eq_false_iff_ne.mpr hne.symm]
      rw [hrest, List.count_cons_self]
      omega
    · have hfs : (a :: t).toFinset = insert a t.toFinset := by
        ext x; simp
      have hnot : a ∉ t.toFinset := by simpa using ha
      rw [hfs, Finset.sum_insert hnot, List.length_cons, ih]
      have hrest : ∑ x ∈ t.toFinset, (a :: t).count x = ∑ x ∈ t.toFinset, t.count x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hne : x ≠ a := fun h => hnot (h ▸ hx)
        simp [List.count_cons, beq_eq_false_iff_ne.mpr hne.symm]
      rw [hrest, List.count_cons_self, List.count_eq_zero.mpr ha]
      omega

lemma isDOW_length_eq_two_mul {w : List ℕ} (h : IsDOW w) :
    w.length = 2 * w.toFinset.card := by
  rw [list_length_eq_sum_count]
  have : ∑ s ∈ w.toFinset, w.count s = ∑ _s ∈ w.toFinset, 2 := by
    apply Finset.sum_congr rfl
    intro s hs
    exact h.2 s (List.mem_toFinset.mp hs)
  rw [this, Finset.sum_const, smul_eq_mul, mul_comm]

lemma isLeximinDOW_toFinset_eq {n : ℕ} {w : List ℕ} (h : IsLeximinDOW n w) :
    w.toFinset = Finset.Icc 1 n := by
  ext s
  simp [h.2.1]

lemma isLeximinDOW_length_eq {n : ℕ} {w : List ℕ} (h : IsLeximinDOW n w) :
    w.length = 2 * n := by
  rw [isDOW_length_eq_two_mul h.1, isLeximinDOW_toFinset_eq h, Nat.card_Icc]
  omega

/-- Number of indices `i : Fin w.length` with `w[i] = s` equals `w.count s`. -/
lemma card_filter_getElem_eq_count (w : List ℕ) (s : ℕ) :
    (Finset.univ.filter (fun i : Fin w.length => w[i.val] = s)).card = w.count s := by
  induction w with
  | nil => simp
  | cons a t ih =>
    rw [List.count_cons]
    have hbij : (Finset.univ.filter (fun i : Fin (a :: t).length => (a :: t)[i.val] = s)).card =
        (if a = s then 1 else 0) +
        (Finset.univ.filter (fun i : Fin t.length => t[i.val] = s)).card := by
      have hunion :
          Finset.univ.filter (fun i : Fin (a :: t).length => (a :: t)[i.val] = s) =
          (if a = s then {(0 : Fin (a :: t).length)} else ∅) ∪
          (Finset.univ.filter (fun i : Fin t.length => t[i.val] = s)).map
            ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext i
        cases i using Fin.cases with
        | zero =>
          by_cases h : a = s <;> simp [h]
        | succ j =>
          by_cases h : a = s <;> simp [h, Fin.succ_ne_zero]
      rw [hunion, Finset.card_union_of_disjoint]
      · simp [Finset.card_map]
        split_ifs <;> simp
      · rw [Finset.disjoint_left]
        intro i hi1 hi2
        split_ifs at hi1 with h
        · simp at hi1 hi2
          rcases hi2 with ⟨j, _, hj⟩
          exact Fin.succ_ne_zero j (hj.trans hi1)
        · simp at hi1
    rw [hbij, ih]
    by_cases h : a = s
    · subst h; simp [Nat.add_comm]
    · simp [h, beq_eq_false_iff_ne.mpr h]

/-- In a DOW, every position `i` has a unique mate `j ≠ i` with `w[j] = w[i]`. -/
lemma isDOW_exists_unique_mate {w : List ℕ} (h : IsDOW w) (i : Fin w.length) :
    ∃! j : Fin w.length, j ≠ i ∧ w[j.val] = w[i.val] := by
  let S := Finset.univ.filter (fun j : Fin w.length => w[j.val] = w[i.val])
  have hcard : S.card = 2 := by
    rw [card_filter_getElem_eq_count]
    exact h.2 w[i.val] (List.getElem_mem i.isLt)
  have hi : i ∈ S := by simp [S]
  have hcard' : (S.erase i).card = 1 := by
    rw [Finset.card_erase_of_mem hi, hcard]
  rcases Finset.card_eq_one.mp hcard' with ⟨j, hj⟩
  refine ⟨j, ?_, ?_⟩
  · have hmem : j ∈ S.erase i := by rw [hj]; exact Finset.mem_singleton_self j
    rcases Finset.mem_erase.mp hmem with ⟨hne, hS⟩
    exact ⟨hne, (Finset.mem_filter.mp hS).2⟩
  · intro k ⟨hkne, hkeq⟩
    have hmem : k ∈ S.erase i := Finset.mem_erase.mpr ⟨hkne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkeq⟩⟩
    rw [hj] at hmem
    exact Finset.mem_singleton.mp hmem

/-- The mate of position `i` in a DOW `w`. -/
noncomputable def mate {w : List ℕ} (h : IsDOW w) (i : Fin w.length) : Fin w.length :=
  (isDOW_exists_unique_mate h i).choose

lemma mate_ne {w : List ℕ} (h : IsDOW w) (i : Fin w.length) : mate h i ≠ i :=
  (isDOW_exists_unique_mate h i).choose_spec.1.1

lemma mate_get {w : List ℕ} (h : IsDOW w) (i : Fin w.length) : w[(mate h i).val] = w[i.val] :=
  (isDOW_exists_unique_mate h i).choose_spec.1.2

lemma eq_mate_of_ne_of_get_eq {w : List ℕ} (h : IsDOW w) {i j : Fin w.length}
    (hne : j ≠ i) (heq : w[j.val] = w[i.val]) : j = mate h i :=
  (isDOW_exists_unique_mate h i).choose_spec.2 j ⟨hne, heq⟩

lemma get_eq_iff_eq_or_eq_mate {w : List ℕ} (h : IsDOW w) (i j : Fin w.length) :
    w[j.val] = w[i.val] ↔ j = i ∨ j = mate h i := by
  constructor
  · intro heq
    by_cases hji : j = i
    · exact Or.inl hji
    · exact Or.inr (eq_mate_of_ne_of_get_eq h hji heq)
  · rintro (rfl | rfl)
    · rfl
    · exact mate_get h i

lemma mate_involutive {w : List ℕ} (h : IsDOW w) (i : Fin w.length) :
    mate h (mate h i) = i :=
  (eq_mate_of_ne_of_get_eq h (mate_ne h i).symm (mate_get h i).symm).symm

lemma mate_injective {w : List ℕ} (h : IsDOW w) : Function.Injective (mate h) :=
  Function.Involutive.injective (mate_involutive h)

/-- Characterization of `Reduces w []` (one-step words). -/
lemma reduces_nil_iff {w : List ℕ} :
    Reduces w [] ↔ ∃ α : List ℕ, α ≠ [] ∧ (w = α ++ α ∨ w = α ++ α.reverse) := by
  constructor
  · rintro ⟨u, α, v, z, hα, hw, hnil⟩
    have hlen : 0 = u.length + (v.length + z.length) := by
      simpa [List.length_append, Nat.add_assoc] using congrArg List.length hnil
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hz : z = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu; subst hv; subst hz
    simp only [List.nil_append, List.append_nil] at hw
    exact ⟨α, hα, hw⟩
  · rintro ⟨α, hα, hw⟩
    exact ⟨[], α, [], [], hα, by simpa using hw, rfl⟩

lemma reducesIn_two_iff {w : List ℕ} :
    ReducesIn 2 w [] ↔ ∃ w', Reduces w w' ∧ Reduces w' [] := by
  constructor
  · intro h
    cases h with
    | succ h1 h2 =>
      cases h2 with
      | succ h3 h4 =>
        cases h4
        exact ⟨_, h1, h3⟩
  · rintro ⟨w', h1, h2⟩
    exact ReducesIn.succ h1 (ReducesIn.succ h2 (ReducesIn.zero []))

lemma pi_eq_two_iff {w : List ℕ} :
    PI w = 2 ↔ w ≠ [] ∧ ¬ Reduces w [] ∧ ∃ w', Reduces w w' ∧ Reduces w' [] := by
  constructor
  · intro h
    have hne : {t : ℕ | ReducesIn t w []}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      unfold PI at h
      rw [hempty, Nat.sInf_empty] at h
      omega
    have h2 : ReducesIn 2 w [] := h ▸ Nat.sInf_mem hne
    have hnot0 : ¬ ReducesIn 0 w [] := by
      intro h0
      have hle : PI w ≤ 0 := Nat.sInf_le h0
      omega
    have hnot1 : ¬ ReducesIn 1 w [] := by
      intro h1
      have hle : PI w ≤ 1 := Nat.sInf_le h1
      omega
    refine ⟨?_, ?_, reducesIn_two_iff.mp h2⟩
    · intro hnil
      exact hnot0 (hnil ▸ ReducesIn.zero [])
    · intro hr
      exact hnot1 (ReducesIn.succ hr (ReducesIn.zero []))
  · rintro ⟨hw, hnot1, h2⟩
    unfold PI
    apply le_antisymm
    · exact Nat.sInf_le (reducesIn_two_iff.mpr h2)
    · apply le_csInf ⟨2, reducesIn_two_iff.mpr h2⟩
      intro k hk
      by_contra hlt
      have hklt : k < 2 := Nat.lt_of_not_ge hlt
      interval_cases k
      · cases hk; exact hw rfl
      · cases hk with
        | succ h1 h2' =>
          cases h2'
          exact hnot1 h1

/-- Reduction on a DOW deletes a `Nodup` pattern disjoint from the remaining pieces,
equals filtering out the pattern's symbols, and preserves `IsDOW`. -/
lemma isDOW_reduces_decomp {w u α v β z : List ℕ} (hw : IsDOW w)
    (hβ : β = α ∨ β = α.reverse) (heq : w = u ++ α ++ v ++ β ++ z) :
    α.Nodup ∧
    (∀ x ∈ α, x ∉ u ∧ x ∉ v ∧ x ∉ z) ∧
    u ++ v ++ z = w.filter (fun x => !α.contains x) ∧
    IsDOW (u ++ v ++ z) := by
  have hcount_β : ∀ x, β.count x = α.count x := by
    intro x
    rcases hβ with rfl | rfl
    · rfl
    · exact List.count_reverse
  have hcount_w : ∀ x, w.count x = u.count x + α.count x + v.count x + α.count x + z.count x := by
    intro x
    rw [heq]
    simp only [List.count_append, hcount_β]
  have hmem_α : ∀ x ∈ α, x ∈ w := by
    intro x hx
    rw [heq]
    simp [hx]
  have hcount_α : ∀ x ∈ α, α.count x = 1 ∧ u.count x = 0 ∧ v.count x = 0 ∧ z.count x = 0 := by
    intro x hx
    have h2 : w.count x = 2 := hw.2 x (hmem_α x hx)
    have hpos : 1 ≤ α.count x := List.count_pos_iff.mpr hx
    have hsum := hcount_w x
    omega
  have hnodup : α.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro x
    by_cases hx : x ∈ α
    · exact le_of_eq (hcount_α x hx).1
    · rw [List.count_eq_zero.mpr hx]; omega
  have hdisj : ∀ x ∈ α, x ∉ u ∧ x ∉ v ∧ x ∉ z := by
    intro x hx
    have hc := hcount_α x hx
    exact ⟨List.count_eq_zero.mp hc.2.1, List.count_eq_zero.mp hc.2.2.1, List.count_eq_zero.mp hc.2.2.2⟩
  have hfilt : u ++ v ++ z = w.filter (fun x => !α.contains x) := by
    rw [heq]
    simp only [List.filter_append]
    have hfu : u.filter (fun x => !α.contains x) = u := by
      rw [List.filter_eq_self]
      intro x hx
      have hnot : x ∉ α := fun hxα => (hdisj x hxα).1 hx
      simpa using hnot
    have hfv : v.filter (fun x => !α.contains x) = v := by
      rw [List.filter_eq_self]
      intro x hx
      have hnot : x ∉ α := fun hxα => (hdisj x hxα).2.1 hx
      simpa using hnot
    have hfz : z.filter (fun x => !α.contains x) = z := by
      rw [List.filter_eq_self]
      intro x hx
      have hnot : x ∉ α := fun hxα => (hdisj x hxα).2.2 hx
      simpa using hnot
    have hfα : α.filter (fun x => !α.contains x) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simp [hx]
    have hfβ : β.filter (fun x => !α.contains x) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      have hxα : x ∈ α := by
        rcases hβ with rfl | rfl
        · exact hx
        · exact List.mem_reverse.mp hx
      simp [hxα]
    rw [hfu, hfv, hfz, hfα, hfβ]
    simp
  have hdow' : IsDOW (u ++ v ++ z) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      apply hw.1 x
      rw [hfilt] at hx
      exact (List.mem_filter.mp hx).1
    · intro x hx
      have hxw : x ∈ w := by
        rw [hfilt] at hx
        exact (List.mem_filter.mp hx).1
      have hxnotα : x ∉ α := by
        rw [hfilt] at hx
        have := (List.mem_filter.mp hx).2
        simpa using this
      have hc0 : α.count x = 0 := List.count_eq_zero.mpr hxnotα
      have h2 := hw.2 x hxw
      have hsum := hcount_w x
      simp only [List.count_append]
      omega
  exact ⟨hnodup, hdisj, hfilt, hdow'⟩

/-- Any nonempty filtered subword of a one-step word is one-step. -/
lemma reduces_nil_filter {w : List ℕ} (h : Reduces w []) (p : ℕ → Bool)
    (hne : w.filter p ≠ []) : Reduces (w.filter p) [] := by
  rcases reduces_nil_iff.mp h with ⟨α, _, hw⟩
  rw [reduces_nil_iff]
  refine ⟨α.filter p, ?_, ?_⟩
  · intro hnil
    rcases hw with rfl | rfl
    · apply hne
      simp [List.filter_append, hnil]
    · apply hne
      simp [List.filter_append, List.filter_reverse, hnil]
  · rcases hw with rfl | rfl
    · left; simp [List.filter_append]
    · right; simp [List.filter_append, List.filter_reverse]

/-! ### Recursive generation of leximin DOWs and type vectors -/

def genSuffix (m : ℕ) : ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, nxt, opened =>
      if nxt = m + 1 ∧ opened = [] then [[]] else []
  | fuel + 1, nxt, opened =>
      (if nxt ≤ m then
        (genSuffix m fuel (nxt + 1) (opened ++ [nxt])).map (nxt :: ·)
      else []) ++
      opened.flatMap (fun x =>
        (genSuffix m fuel nxt (opened.erase x)).map (x :: ·))

def genLeximinDOWs (m : ℕ) : List (List ℕ) :=
  genSuffix m (2 * m) 1 []

def genTypes : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 =>
      (genTypes m).map (0 :: ·) ++
      (genTypes m).map (1 :: ·) ++
      (genTypes m).map (2 :: ·)

lemma mem_genTypes_iff {m : ℕ} {t : List ℕ} :
    t ∈ genTypes m ↔ t.length = m ∧ ∀ x ∈ t, x < 3 := by
  induction m generalizing t with
  | zero =>
    constructor
    · intro ht
      simp [genTypes] at ht
      subst ht
      simp
    · rintro ⟨hl, _⟩
      have : t = [] := List.eq_nil_of_length_eq_zero hl
      subst this
      simp [genTypes]
  | succ m ih =>
    simp only [genTypes, List.mem_append, List.mem_map]
    constructor
    · rintro ((⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩) | ⟨t', ht', rfl⟩)
      · rcases ih.mp ht' with ⟨hl, hb⟩
        exact ⟨by simp [hl], fun x hx => by simp at hx; rcases hx with rfl | hx; omega; exact hb x hx⟩
      · rcases ih.mp ht' with ⟨hl, hb⟩
        exact ⟨by simp [hl], fun x hx => by simp at hx; rcases hx with rfl | hx; omega; exact hb x hx⟩
      · rcases ih.mp ht' with ⟨hl, hb⟩
        exact ⟨by simp [hl], fun x hx => by simp at hx; rcases hx with rfl | hx; omega; exact hb x hx⟩
    · rintro ⟨hl, hb⟩
      cases t with
      | nil => simp at hl
      | cons a t' =>
        have ha : a < 3 := hb a (by simp)
        have ht' : t' ∈ genTypes m := ih.mpr ⟨by simp at hl; omega, fun x hx => hb x (by simp [hx])⟩
        interval_cases a
        · exact Or.inl (Or.inl ⟨t', ht', rfl⟩)
        · exact Or.inl (Or.inr ⟨t', ht', rfl⟩)
        · exact Or.inr ⟨t', ht', rfl⟩

lemma nodup_genTypes (m : ℕ) : (genTypes m).Nodup := by
  induction m with
  | zero => simp [genTypes]
  | succ m ih =>
    simp only [genTypes]
    have h0 : ((genTypes m).map (0 :: ·)).Nodup := ih.map (fun _ _ h => (List.cons.inj h).2)
    have h1 : ((genTypes m).map (1 :: ·)).Nodup := ih.map (fun _ _ h => (List.cons.inj h).2)
    have h2 : ((genTypes m).map (2 :: ·)).Nodup := ih.map (fun _ _ h => (List.cons.inj h).2)
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨h0, h1, ?_⟩, h2, ?_⟩
    · intro a ha b hb hab
      simp only [List.mem_map] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, rfl⟩
      simp at hab
    · intro a ha b hb hab
      simp only [List.mem_append, List.mem_map] at ha hb
      rcases hb with ⟨_, _, rfl⟩
      rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at hab

/-- Suffix invariant matching `genSuffix`. -/
def ValidSuffix (m fuel nxt : ℕ) (opened suf : List ℕ) : Prop :=
  suf.length = fuel ∧
  (∀ x ∈ opened, suf.count x = 1) ∧
  (∀ x, nxt ≤ x → x ≤ m → suf.count x = 2) ∧
  (∀ x ∈ suf, x ∈ opened ∨ (nxt ≤ x ∧ x ≤ m)) ∧
  (∀ a b, nxt ≤ a → a < b → b ≤ m → suf.idxOf a < suf.idxOf b)

lemma mem_genSuffix_of_valid {m fuel nxt : ℕ} {opened suf : List ℕ}
    (hnod : opened.Nodup) (hlt : ∀ x ∈ opened, x < nxt) (hnxt : nxt ≤ m + 1)
    (hv : ValidSuffix m fuel nxt opened suf) :
    suf ∈ genSuffix m fuel nxt opened := by
  induction fuel generalizing nxt opened suf with
  | zero =>
    rcases hv with ⟨hlen, hopen, hrem, _, _⟩
    have hnil : suf = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    have hop_nil : opened = [] := by
      cases opened with
      | nil => rfl
      | cons a as =>
        have := hopen a (by simp)
        simp at this
    have hnxt_eq : nxt = m + 1 := by
      by_contra hne
      have hle : nxt ≤ m := by omega
      have := hrem nxt (le_refl _) hle
      simp at this
    simp [genSuffix, hop_nil, hnxt_eq]
  | succ fuel ih =>
    rcases hv with ⟨hlen, hopen, hrem, hmem, hord⟩
    cases suf with
    | nil => simp at hlen
    | cons h t =>
      simp only [genSuffix, List.mem_append]
      rcases hmem h (by simp) with h_in_open | ⟨h_ge, h_le⟩
      · right
        rw [List.mem_flatMap]
        refine ⟨h, h_in_open, List.mem_map.mpr ⟨t, ?_, rfl⟩⟩
        apply ih (hnod.erase h) (fun x hx => hlt x (List.mem_of_mem_erase hx)) hnxt
        have hlt_h : h < nxt := hlt h h_in_open
        refine ⟨by simp at hlen; omega, ?_, ?_, ?_, ?_⟩
        · intro x hx
          have hne : x ≠ h := fun heq => by
            subst heq
            exact (List.nodup_iff_count_le_one.mp hnod x |> fun hc => by
              have h1 : opened.count x = 1 := le_antisymm hc (List.count_pos_iff.mpr h_in_open)
              have := List.count_erase_self (a := x) (l := opened)
              have hpos : 0 < (opened.erase x).count x := List.count_pos_iff.mpr hx
              omega)
          have := hopen x (List.mem_of_mem_erase hx)
          simp [List.count_cons, beq_eq_false_iff_ne.mpr hne.symm] at this
          exact this
        · intro x hx1 hx2
          have hne : h ≠ x := by omega
          have := hrem x hx1 hx2
          simp [List.count_cons, beq_eq_false_iff_ne.mpr hne] at this
          exact this
        · intro x hx
          rcases hmem x (by simp [hx]) with hxop | hxge
          · by_cases hxh : x = h
            · subst hxh
              have hc := hopen x h_in_open
              have htpos : 0 < t.count x := List.count_pos_iff.mpr hx
              simp [List.count_cons_self] at hc
              omega
            · left
              exact (List.mem_erase_of_ne hxh).mpr hxop
          · exact Or.inr hxge
        · intro a b ha hab hb
          have hha : h ≠ a := by omega
          have hhb : h ≠ b := by omega
          have hlt' := hord a b ha hab hb
          simp only [List.idxOf_cons_ne _ hha, List.idxOf_cons_ne _ hhb] at hlt'
          omega
      · have h_eq_nxt : h = nxt := by
          by_contra hne
          have hlt' : nxt < h := by omega
          have := hord nxt h (le_refl _) hlt' h_le
          simp [List.idxOf_cons_self] at this
        subst h_eq_nxt
        left
        have hle_m : h ≤ m := h_le
        simp only [hle_m, ↓reduceIte, List.mem_map]
        refine ⟨t, ?_, rfl⟩
        have hnot_open : h ∉ opened := fun hm => by have := hlt h hm; omega
        have hnod' : (opened ++ [h]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnod, List.nodup_singleton h, fun x hx y hy hxy => by
            simp at hy; subst hy; subst hxy; exact hnot_open hx⟩
        apply ih hnod'
        · intro x hx
          simp at hx
          rcases hx with hx | rfl
          · have := hlt x hx; omega
          · omega
        · omega
        refine ⟨by simp at hlen; omega, ?_, ?_, ?_, ?_⟩
        · intro x hx
          simp at hx
          rcases hx with hx | rfl
          · have hne : h ≠ x := by have := hlt x hx; omega
            have hc := hopen x hx
            simp [List.count_cons, beq_eq_false_iff_ne.mpr hne] at hc
            exact hc
          · have hc := hrem x (le_refl _) hle_m
            simp [List.count_cons_self] at hc
            omega
        · intro x hx1 hx2
          have hne : h ≠ x := by omega
          have hc := hrem x (by omega) hx2
          simp [List.count_cons, beq_eq_false_iff_ne.mpr hne] at hc
          exact hc
        · intro x hx
          rcases hmem x (by simp [hx]) with hxop | ⟨hx1, hx2⟩
          · exact Or.inl (by simp [hxop])
          · by_cases hxh : x = h
            · exact Or.inl (by simp [hxh])
            · exact Or.inr ⟨by omega, hx2⟩
        · intro a b ha hab hb
          have hha : h ≠ a := by omega
          have hhb : h ≠ b := by omega
          have hlt' := hord a b (by omega) hab hb
          simp only [List.idxOf_cons_ne _ hha, List.idxOf_cons_ne _ hhb] at hlt'
          omega

lemma valid_of_mem_genSuffix {m fuel nxt : ℕ} {opened suf : List ℕ}
    (hnod : opened.Nodup) (hlt : ∀ x ∈ opened, x < nxt) (hnxt : nxt ≤ m + 1)
    (hsuf : suf ∈ genSuffix m fuel nxt opened) :
    ValidSuffix m fuel nxt opened suf := by
  induction fuel generalizing nxt opened suf with
  | zero =>
    simp only [genSuffix] at hsuf
    split_ifs at hsuf with hcond
    · rcases hcond with ⟨rfl, rfl⟩
      simp at hsuf
      subst hsuf
      refine ⟨rfl, by simp, fun x hx1 hx2 => by omega, by simp, fun a b ha hab hb => by omega⟩
    · simp at hsuf
  | succ fuel ih =>
    simp only [genSuffix, List.mem_append] at hsuf
    rcases hsuf with hleft | hright
    · split_ifs at hleft with hle
      · rw [List.mem_map] at hleft
        rcases hleft with ⟨t, ht, rfl⟩
        have hnot_open : nxt ∉ opened := fun hm => by have := hlt nxt hm; omega
        have hnod' : (opened ++ [nxt]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnod, List.nodup_singleton nxt, fun x hx y hy hxy => by
            simp at hy; subst hy; subst hxy; exact hnot_open hx⟩
        have hvt := ih hnod' (fun x hx => by
          simp at hx; rcases hx with hx | rfl
          · have := hlt x hx; omega
          · omega) (by omega) ht
        rcases hvt with ⟨hlen, hopen, hrem, hmem, hord⟩
        refine ⟨by simp [hlen], ?_, ?_, ?_, ?_⟩
        · intro x hx
          have hne : nxt ≠ x := by have := hlt x hx; omega
          simp [List.count_cons, beq_eq_false_iff_ne.mpr hne]
          exact hopen x (by simp [hx])
        · intro x hx1 hx2
          by_cases hxn : x = nxt
          · subst hxn
            simp [List.count_cons_self, hopen x (by simp)]
          · have hne : nxt ≠ x := fun h => hxn h.symm
            simp [List.count_cons, beq_eq_false_iff_ne.mpr hne]
            exact hrem x (by omega) hx2
        · intro x hx
          simp at hx
          rcases hx with rfl | hx
          · exact Or.inr ⟨le_refl _, hle⟩
          · rcases hmem x hx with hxop | ⟨hx1, hx2⟩
            · simp at hxop
              rcases hxop with hxop | rfl
              · exact Or.inl hxop
              · exact Or.inr ⟨le_refl _, hle⟩
            · exact Or.inr ⟨by omega, hx2⟩
        · intro a b ha hab hb
          by_cases han : a = nxt
          · subst han
            have hnb : a ≠ b := by omega
            simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hnb]
          · have hna : nxt ≠ a := fun h => han h.symm
            have hnb : nxt ≠ b := by omega
            simp only [List.idxOf_cons_ne _ hna, List.idxOf_cons_ne _ hnb]
            have := hord a b (by omega) hab hb
            omega
      · simp at hleft
    · rw [List.mem_flatMap] at hright
      rcases hright with ⟨x, hxop, hmem_map⟩
      rw [List.mem_map] at hmem_map
      rcases hmem_map with ⟨t, ht, rfl⟩
      have hvt := ih (hnod.erase x) (fun y hy => hlt y (List.mem_of_mem_erase hy)) hnxt ht
      rcases hvt with ⟨hlen, hopen, hrem, hmem, hord⟩
      have hltx : x < nxt := hlt x hxop
      refine ⟨by simp [hlen], ?_, ?_, ?_, ?_⟩
      · intro y hy
        by_cases hyx : y = x
        · subst hyx
          have hnot : y ∉ opened.erase y := by
            intro hm
            have h1 : opened.count y ≤ 1 := List.nodup_iff_count_le_one.mp hnod y
            have hpos : 0 < (opened.erase y).count y := List.count_pos_iff.mpr hm
            have := List.count_erase_self (a := y) (l := opened)
            omega
          have hny : y ∉ t := by
            intro hyt
            rcases hmem y hyt with h1 | h2
            · exact hnot h1
            · omega
          simp [List.count_cons_self, List.count_eq_zero.mpr hny]
        · have hne : x ≠ y := fun h => hyx h.symm
          simp [List.count_cons, beq_eq_false_iff_ne.mpr hne]
          exact hopen y ((List.mem_erase_of_ne hyx).mpr hy)
      · intro y hy1 hy2
        have hne : x ≠ y := by omega
        simp [List.count_cons, beq_eq_false_iff_ne.mpr hne]
        exact hrem y hy1 hy2
      · intro y hy
        simp at hy
        rcases hy with rfl | hy
        · exact Or.inl hxop
        · rcases hmem y hy with h1 | h2
          · exact Or.inl (List.mem_of_mem_erase h1)
          · exact Or.inr h2
      · intro a b ha hab hb
        have hxa : x ≠ a := by omega
        have hxb : x ≠ b := by omega
        simp only [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb]
        have := hord a b ha hab hb
        omega

lemma nodup_genSuffix {m fuel nxt : ℕ} {opened : List ℕ}
    (hnod : opened.Nodup) (hlt : ∀ x ∈ opened, x < nxt) :
    (genSuffix m fuel nxt opened).Nodup := by
  induction fuel generalizing nxt opened with
  | zero =>
    simp only [genSuffix]
    split_ifs <;> simp
  | succ fuel ih =>
    simp only [genSuffix]
    rw [List.nodup_append]
    have hleft : (if nxt ≤ m then (genSuffix m fuel (nxt + 1) (opened ++ [nxt])).map (nxt :: ·) else []).Nodup := by
      split_ifs with hle
      · have hnot : nxt ∉ opened := fun hm => by have := hlt nxt hm; omega
        have hnod' : (opened ++ [nxt]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnod, List.nodup_singleton nxt, fun x hx y hy hxy => by
            simp at hy; subst hy; subst hxy; exact hnot hx⟩
        exact (ih hnod' (fun x hx => by
          simp at hx; rcases hx with hx | rfl
          · have := hlt x hx; omega
          · omega)).map (fun _ _ h => (List.cons.inj h).2)
      · simp
    have hright : (opened.flatMap (fun x => (genSuffix m fuel nxt (opened.erase x)).map (x :: ·))).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro x _
        exact (ih (hnod.erase x) (fun y hy => hlt y (List.mem_of_mem_erase hy))).map
          (fun _ _ h => (List.cons.inj h).2)
      · exact hnod.imp (fun {x y} hxy => by
          intro l hlx hly
          rw [List.mem_map] at hlx hly
          rcases hlx with ⟨_, _, rfl⟩
          rcases hly with ⟨_, _, heq⟩
          exact hxy (List.cons.inj heq).1.symm)
    refine ⟨hleft, hright, ?_⟩
    intro a ha b hb hab
    subst hab
    split_ifs at ha with hle
    · rw [List.mem_map] at ha
      rw [List.mem_flatMap] at hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨x, hxop, hmx⟩
      rw [List.mem_map] at hmx
      rcases hmx with ⟨_, _, heq⟩
      have : x = nxt := (List.cons.inj heq).1
      subst this
      have := hlt x hxop
      omega
    · simp at ha

lemma mem_genLeximinDOWs_iff {m : ℕ} {s : List ℕ} :
    s ∈ genLeximinDOWs m ↔ IsLeximinDOW m s := by
  unfold genLeximinDOWs
  constructor
  · intro hs
    have hv := valid_of_mem_genSuffix List.nodup_nil (by simp) (by omega) hs
    rcases hv with ⟨_, _, hrem, hmem, hord⟩
    have hmem_iff : ∀ x, x ∈ s ↔ 1 ≤ x ∧ x ≤ m := by
      intro x
      constructor
      · intro hx
        rcases hmem x hx with h | h
        · simp at h
        · exact h
      · rintro ⟨h1, h2⟩
        exact List.count_pos_iff.mp (by rw [hrem x h1 h2]; omega)
    refine ⟨⟨?_, ?_⟩, hmem_iff, hord⟩
    · intro x hx
      have := (hmem_iff x).mp hx
      omega
    · intro x hx
      have := (hmem_iff x).mp hx
      exact hrem x this.1 this.2
  · intro h
    apply mem_genSuffix_of_valid List.nodup_nil (by simp) (by omega)
    refine ⟨isLeximinDOW_length_eq h, by simp, ?_, ?_, h.2.2⟩
    · intro x hx1 hx2
      exact h.1.2 x ((h.2.1 x).mpr ⟨hx1, hx2⟩)
    · intro x hx
      exact Or.inr ((h.2.1 x).mp hx)

lemma nodup_genLeximinDOWs (m : ℕ) : (genLeximinDOWs m).Nodup :=
  nodup_genSuffix List.nodup_nil (by simp)

/-! ### Finite skeleton predicate and table verification -/

def tagOccsAux (seen : List ℕ) : List ℕ → List (ℕ × Bool)
  | [] => []
  | x :: xs => (x, seen.contains x) :: tagOccsAux (x :: seen) xs

def tagOccs (s : List ℕ) : List (ℕ × Bool) :=
  tagOccsAux [] s

def leftEnd (x : ℕ) (isSec : Bool) (tx : ℕ) : ℕ × Bool :=
  (x, tx == 2 && isSec)

def rightEnd (x : ℕ) (isSec : Bool) (tx : ℕ) : ℕ × Bool :=
  (x, if tx == 0 then false else if tx == 1 then true else !isSec)

def typeAt (t : List ℕ) (x : ℕ) : ℕ :=
  t.getD (x - 1) 0

def bndList (t : List ℕ) : List (ℕ × Bool) → ℕ → List (ℕ × (ℕ × Bool) × (ℕ × Bool))
  | (x, sx) :: (y, sy) :: rest, i =>
      let tail := bndList t ((y, sy) :: rest) (i + 1)
      if x != y then
        (i, rightEnd x sx (typeAt t x), leftEnd y sy (typeAt t y)) :: tail
      else tail
  | _, _ => []

def sameUnordPair (a b c d : ℕ × Bool) : Bool :=
  (a == c && b == d) || (a == d && b == c)

def hasMatchingLater (i : ℕ) (a b : ℕ × Bool) : List (ℕ × (ℕ × Bool) × (ℕ × Bool)) → Bool
  | [] => false
  | (j, c, d) :: rest =>
      (j ≥ i + 2 && sameUnordPair a b c d) || hasMatchingLater i a b rest

def anyExtBondAux : List (ℕ × (ℕ × Bool) × (ℕ × Bool)) → Bool
  | [] => false
  | (i, a, b) :: rest => hasMatchingLater i a b rest || anyExtBondAux rest

def hasExtBondB (s t : List ℕ) : Bool :=
  anyExtBondAux (bndList t (tagOccs s) 0)

def skelDelRep (m : ℕ) (s : List ℕ) (x : ℕ) : Bool :=
  let rem := s.filter (· != x)
  let a := rem.take (m - 1)
  let b := rem.drop (m - 1)
  a == b

def skelDelRet (m : ℕ) (s : List ℕ) (x : ℕ) : Bool :=
  let rem := s.filter (· != x)
  let a := rem.take (m - 1)
  let b := rem.drop (m - 1)
  a == b.reverse

def allOtherNe (t : List ℕ) (x forbidden : ℕ) : Bool :=
  (List.range t.length).all (fun idx => idx + 1 == x || t.getD idx 0 != forbidden)

def canDelOneStepB (m : ℕ) (s t : List ℕ) : Bool :=
  (List.range' 1 m).any (fun x =>
    (skelDelRep m s x && allOtherNe t x 2) ||
    (skelDelRet m s x && allOtherNe t x 1))

def isValidPairB (m : ℕ) (s t : List ℕ) : Bool :=
  canDelOneStepB m s t && !hasExtBondB s t

def canDelOneStepFast (repXs retXs : List ℕ) (t : List ℕ) : Bool :=
  repXs.any (fun x => allOtherNe t x 2) || retXs.any (fun x => allOtherNe t x 1)

lemma canDelOneStepFast_eq (m : ℕ) (s t : List ℕ) :
    canDelOneStepFast ((List.range' 1 m).filter (skelDelRep m s))
      ((List.range' 1 m).filter (skelDelRet m s)) t =
    canDelOneStepB m s t := by
  unfold canDelOneStepFast canDelOneStepB
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro (⟨x, ⟨hx, hrep⟩, hall⟩ | ⟨x, ⟨hx, hret⟩, hall⟩)
    · exact ⟨x, hx, Or.inl ⟨hrep, hall⟩⟩
    · exact ⟨x, hx, Or.inr ⟨hret, hall⟩⟩
  · rintro ⟨x, hx, ⟨hrep, hall⟩ | ⟨hret, hall⟩⟩
    · exact Or.inl ⟨x, ⟨hx, hrep⟩, hall⟩
    · exact Or.inr ⟨x, ⟨hx, hret⟩, hall⟩

def addVec : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x + y) :: addVec xs ys
  | [], ys => ys
  | xs, [] => xs

def unitVec (len idx : ℕ) : List ℕ :=
  (List.range len).map (fun j => if j == idx then 1 else 0)

def countTypesAux (m : ℕ) (repXs retXs : List ℕ) (tagged : List (ℕ × Bool)) :
    ℕ → List ℕ → List ℕ
  | 0, t =>
      if canDelOneStepFast repXs retXs t && !anyExtBondAux (bndList t tagged 0) then
        unitVec (m + 1) (m - t.count 0)
      else List.replicate (m + 1) 0
  | r + 1, t =>
      addVec (countTypesAux m repXs retXs tagged r (t ++ [0]))
        (addVec (countTypesAux m repXs retXs tagged r (t ++ [1]))
          (countTypesAux m repXs retXs tagged r (t ++ [2])))

def countRowForSkel (m : ℕ) (s : List ℕ) : List ℕ :=
  let repXs := (List.range' 1 m).filter (fun x => skelDelRep m s x)
  let retXs := (List.range' 1 m).filter (fun x => skelDelRet m s x)
  if repXs.isEmpty && retXs.isEmpty then
    List.replicate (m + 1) 0
  else
    countTypesAux m repXs retXs (tagOccs s) m []

def sumVecs (m : ℕ) : List (List ℕ) → List ℕ
  | [] => List.replicate (m + 1) 0
  | v :: vs => addVec v (sumVecs m vs)

def countRowList (m : ℕ) (skels : List (List ℕ)) : List ℕ :=
  sumVecs m (skels.map (countRowForSkel m))

lemma addVec_getD (u v : List ℕ) (k : ℕ) :
    (addVec u v).getD k 0 = u.getD k 0 + v.getD k 0 := by
  induction u generalizing v k with
  | nil => cases v <;> simp [addVec]
  | cons a us ih =>
    cases v with
    | nil => simp [addVec]
    | cons b vs =>
      cases k with
      | zero => simp [addVec]
      | succ k' => simpa [addVec] using ih vs k'

lemma unitVec_getD (len idx k : ℕ) (hk : k < len) :
    (unitVec len idx).getD k 0 = if idx = k then 1 else 0 := by
  unfold unitVec
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  by_cases h : idx = k
  · subst h; simp
  · simp [h, Ne.symm h]

lemma replicate_zero_getD (len k : ℕ) :
    (List.replicate len 0).getD k 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hk : k < len
  · simp [hk]
  · simp [hk]

lemma countTypesAux_getD (m : ℕ) (repXs retXs : List ℕ) (tagged : List (ℕ × Bool))
    (r : ℕ) (pref : List ℕ) (k : ℕ) (hk : k ≤ m) :
    (countTypesAux m repXs retXs tagged r pref).getD k 0 =
    ∑ suf ∈ (genTypes r).toFinset,
      if canDelOneStepFast repXs retXs (pref ++ suf) &&
         !anyExtBondAux (bndList (pref ++ suf) tagged 0) &&
         (m - (pref ++ suf).count 0 == k) then 1 else 0 := by
  induction r generalizing pref with
  | zero =>
    have hgen0 : (genTypes 0).toFinset = {[]} := by simp [genTypes]
    rw [hgen0, Finset.sum_singleton, List.append_nil]
    simp only [countTypesAux]
    by_cases h1 : (canDelOneStepFast repXs retXs pref && !anyExtBondAux (bndList pref tagged 0)) = true
    · simp only [h1, ↓reduceIte, Bool.true_and, beq_iff_eq]
      rw [unitVec_getD (m + 1) (m - pref.count 0) k (by omega)]
    · have h1f : (canDelOneStepFast repXs retXs pref && !anyExtBondAux (bndList pref tagged 0)) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [replicate_zero_getD]
  | succ r ih =>
    simp only [countTypesAux, addVec_getD]
    rw [ih (pref ++ [0]), ih (pref ++ [1]), ih (pref ++ [2])]
    have hgen : (genTypes (r + 1)).toFinset =
        ((genTypes r).map (0 :: ·)).toFinset ∪
        ((genTypes r).map (1 :: ·)).toFinset ∪
        ((genTypes r).map (2 :: ·)).toFinset := by
      simp [genTypes, List.toFinset_append]
    rw [hgen]
    have hd01 : Disjoint ((genTypes r).map (0 :: ·)).toFinset ((genTypes r).map (1 :: ·)).toFinset := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp at hx1 hx2; rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩; simp at h
    have hd012 : Disjoint (((genTypes r).map (0 :: ·)).toFinset ∪ ((genTypes r).map (1 :: ·)).toFinset)
        ((genTypes r).map (2 :: ·)).toFinset := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp at hx1 hx2; rcases hx2 with ⟨_, _, rfl⟩
      rcases hx1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp at h
    rw [Finset.sum_union hd012, Finset.sum_union hd01]
    have hmap : ∀ c : ℕ,
        ∑ suf ∈ ((genTypes r).map (c :: ·)).toFinset,
          (if canDelOneStepFast repXs retXs (pref ++ suf) &&
              !anyExtBondAux (bndList (pref ++ suf) tagged 0) &&
              (m - (pref ++ suf).count 0 == k) then (1 : ℕ) else 0) =
        ∑ suf ∈ (genTypes r).toFinset,
          (if canDelOneStepFast repXs retXs ((pref ++ [c]) ++ suf) &&
              !anyExtBondAux (bndList ((pref ++ [c]) ++ suf) tagged 0) &&
              (m - ((pref ++ [c]) ++ suf).count 0 == k) then (1 : ℕ) else 0) := by
      intro c
      have hto : ((genTypes r).map (c :: ·)).toFinset = (genTypes r).toFinset.image (c :: ·) := by
        ext x; simp
      rw [hto, Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
      apply Finset.sum_congr rfl
      intro suf _
      simp [List.append_assoc]
    rw [hmap 0, hmap 1, hmap 2]
    omega

lemma countRowForSkel_getD (m : ℕ) (s : List ℕ) (k : ℕ) (hk : k ≤ m) :
    (countRowForSkel m s).getD k 0 =
    ∑ t ∈ (genTypes m).toFinset,
      if isValidPairB m s t && (m - t.count 0 == k) then 1 else 0 := by
  unfold countRowForSkel
  dsimp only
  split_ifs with hemp
  · rw [replicate_zero_getD]
    symm
    apply Finset.sum_eq_zero
    intro t _
    have hfalse : isValidPairB m s t = false := by
      unfold isValidPairB
      rw [← canDelOneStepFast_eq]
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
      simp [canDelOneStepFast, hemp.1, hemp.2]
    simp [hfalse]
  · rw [countTypesAux_getD m _ _ _ m [] k hk]
    apply Finset.sum_congr rfl
    intro t _
    rw [List.nil_append, canDelOneStepFast_eq]
    rfl

lemma sumVecs_getD (m : ℕ) (vs : List (List ℕ)) (k : ℕ) :
    (sumVecs m vs).getD k 0 = (vs.map (fun v => v.getD k 0)).sum := by
  induction vs with
  | nil =>
    change (List.replicate (m + 1) 0).getD k 0 = 0
    exact replicate_zero_getD (m + 1) k
  | cons v vs ih =>
    change (addVec v (sumVecs m vs)).getD k 0 = v.getD k 0 + (vs.map (fun v => v.getD k 0)).sum
    rw [addVec_getD, ih]

lemma countRowList_getD (m : ℕ) (k : ℕ) (hk : k ≤ m) :
    (countRowList m (genLeximinDOWs m)).getD k 0 =
    ∑ s ∈ (genLeximinDOWs m).toFinset, ∑ t ∈ (genTypes m).toFinset,
      if isValidPairB m s t && (m - t.count 0 == k) then 1 else 0 := by
  unfold countRowList
  rw [sumVecs_getD, List.map_map]
  have hcomp : ((fun v : List ℕ => v.getD k 0) ∘ countRowForSkel m) =
      (fun s => (countRowForSkel m s).getD k 0) := rfl
  rw [hcomp]
  have hsum : ∀ (l : List (List ℕ)), l.Nodup →
      (l.map (fun s => (countRowForSkel m s).getD k 0)).sum =
      ∑ s ∈ l.toFinset, (countRowForSkel m s).getD k 0 := by
    intro l hnod
    induction l with
    | nil => simp
    | cons a t ih =>
      rcases List.nodup_cons.mp hnod with ⟨ha, ht⟩
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using ha), ih ht]
  rw [hsum _ (nodup_genLeximinDOWs m)]
  apply Finset.sum_congr rfl
  intro s _
  exact countRowForSkel_getD m s k hk

theorem table_m2 : countRowList 2 (genLeximinDOWs 2) = [1, 8, 10] := by decide
theorem table_m3 : countRowList 3 (genLeximinDOWs 3) = [4, 32, 56, 28] := by decide
theorem table_m4 : countRowList 4 (genLeximinDOWs 4) = [4, 24, 50, 44, 14] := by decide

end DOWProof


/-! === Begin Part2_Blocks.lean === -/


namespace DOWProof

/-! ### Part 2: `PosBonded`, Maximal Paired Blocks (Lemma 1), Whole-Component Deletion (Lemma 2),
and Four-Component Bound (Lemma 3) -/

def IsAdj (a b : ℕ) : Prop :=
  a + 1 = b ∨ b + 1 = a

lemma isAdj_symm {a b : ℕ} (h : IsAdj a b) : IsAdj b a :=
  h.symm

lemma isAdj_min_max {a b : ℕ} (h : IsAdj a b) : min a b + 1 = max a b := by
  rcases h with h | h <;> omega

lemma getElem_ne_of_nodup {l : List ℕ} (h : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) : l[i]'hi ≠ l[j]'hj := by
  intro heq
  have hfin : (⟨i, hi⟩ : Fin l.length) = ⟨j, hj⟩ :=
    List.nodup_iff_injective_getElem.mp h heq
  exact hne (congrArg Fin.val hfin)

/-- Indexing helpers for 5-part decomposition `w = u ++ α ++ v ++ β ++ z`. -/
lemma getElem_five_u {u α v β z : List ℕ} {i : ℕ} (hi : i < u.length)
    (ht : i < (u ++ α ++ v ++ β ++ z).length) :
    (u ++ α ++ v ++ β ++ z)[i]'ht = u[i]'hi := by
  rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_left hi]

lemma getElem_five_α {u α v β z : List ℕ} {k : ℕ} (hk : k < α.length)
    (ht : u.length + k < (u ++ α ++ v ++ β ++ z).length) :
    (u ++ α ++ v ++ β ++ z)[u.length + k]'ht = α[k]'hk := by
  rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by omega)]
  simp

lemma getElem_five_v {u α v β z : List ℕ} {k : ℕ} (hk : k < v.length)
    (ht : u.length + α.length + k < (u ++ α ++ v ++ β ++ z).length) :
    (u ++ α ++ v ++ β ++ z)[u.length + α.length + k]'ht = v[k]'hk := by
  rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp)]
  congr 1; simp

lemma getElem_five_β {u α v β z : List ℕ} {k : ℕ} (hk : k < β.length)
    (ht : u.length + α.length + v.length + k < (u ++ α ++ v ++ β ++ z).length) :
    (u ++ α ++ v ++ β ++ z)[u.length + α.length + v.length + k]'ht = β[k]'hk := by
  rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

lemma getElem_five_z {u α v β z : List ℕ} {k : ℕ} (hk : k < z.length)
    (ht : u.length + α.length + v.length + β.length + k < (u ++ α ++ v ++ β ++ z).length) :
    (u ++ α ++ v ++ β ++ z)[u.length + α.length + v.length + β.length + k]'ht = z[k]'hk := by
  rw [List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

/-- Two consecutive positions `i, i + 1` in a DOW `w` are bonded if they hold distinct symbols
whose mates are adjacent in `w`. -/
def PosBonded {w : List ℕ} (h : IsDOW w) (i : ℕ) : Prop :=
  ∃ hi : i + 1 < w.length,
    w[i]'(by omega) ≠ w[i + 1]'hi ∧
    IsAdj (mate h ⟨i, by omega⟩).val (mate h ⟨i + 1, hi⟩).val

lemma posBonded_lt {w : List ℕ} {h : IsDOW w} {i : ℕ} (hb : PosBonded h i) :
    i + 1 < w.length := hb.1

/-- Symmetry of `PosBonded` under `mate`. -/
lemma posBonded_mate {w : List ℕ} (h : IsDOW w) {i : ℕ} (hb : PosBonded h i) :
    PosBonded h (min (mate h ⟨i, by have := hb.1; omega⟩).val (mate h ⟨i + 1, hb.1⟩).val) := by
  rcases hb with ⟨hi, hne, hadj⟩
  set p := mate h ⟨i, by omega⟩
  set q := mate h ⟨i + 1, hi⟩
  have hminmax : min p.val q.val + 1 = max p.val q.val := isAdj_min_max hadj
  have hlt : min p.val q.val + 1 < w.length := by
    rw [hminmax]
    exact max_lt p.isLt q.isLt
  refine ⟨hlt, ?_, ?_⟩
  · rcases hadj with h1 | h1
    · have hm : min p.val q.val = p.val := by omega
      have hM : min p.val q.val + 1 = q.val := by omega
      have hwp : w[min p.val q.val]'(by omega) = w[i]'(by omega) := by
        simpa [hm, p] using mate_get h ⟨i, by omega⟩
      have hwq : w[min p.val q.val + 1]'hlt = w[i + 1]'hi := by
        simpa [hM, q] using mate_get h ⟨i + 1, hi⟩
      rw [hwp, hwq]
      exact hne
    · have hm : min p.val q.val = q.val := by omega
      have hM : min p.val q.val + 1 = p.val := by omega
      have hwp : w[min p.val q.val]'(by omega) = w[i + 1]'hi := by
        simpa [hm, q] using mate_get h ⟨i + 1, hi⟩
      have hwq : w[min p.val q.val + 1]'hlt = w[i]'(by omega) := by
        simpa [hM, p] using mate_get h ⟨i, by omega⟩
      rw [hwp, hwq]
      exact hne.symm
  · rcases hadj with h1 | h1
    · have hfin1 : (⟨min p.val q.val, by omega⟩ : Fin w.length) = p := Fin.ext (by dsimp; omega)
      have hfin2 : (⟨min p.val q.val + 1, hlt⟩ : Fin w.length) = q := Fin.ext (by dsimp; omega)
      rw [hfin1, hfin2, mate_involutive, mate_involutive]
      exact Or.inl rfl
    · have hfin1 : (⟨min p.val q.val, by omega⟩ : Fin w.length) = q := Fin.ext (by dsimp; omega)
      have hfin2 : (⟨min p.val q.val + 1, hlt⟩ : Fin w.length) = p := Fin.ext (by dsimp; omega)
      rw [hfin1, hfin2, mate_involutive, mate_involutive]
      exact Or.inr rfl

/-- `[a, b]` (inclusive) is a maximal `PosBonded` block in `w`. -/
def IsBlock {w : List ℕ} (h : IsDOW w) (a b : ℕ) : Prop :=
  a ≤ b ∧ b < w.length ∧
  (a = 0 ∨ ¬ PosBonded h (a - 1)) ∧
  (b + 1 = w.length ∨ ¬ PosBonded h b) ∧
  (∀ k, a ≤ k → k < b → PosBonded h k)

lemma isBlock_unique_of_mem {w : List ℕ} {h : IsDOW w} {a₁ b₁ a₂ b₂ p : ℕ}
    (h1 : IsBlock h a₁ b₁) (h2 : IsBlock h a₂ b₂)
    (hp1 : a₁ ≤ p ∧ p ≤ b₁) (hp2 : a₂ ≤ p ∧ p ≤ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases h2.2.2.1 with ha2 | hnb
      · omega
      · exact hnb (h1.2.2.2.2 (a₂ - 1) (by omega) (by omega))
    · rcases h1.2.2.1 with ha1 | hnb
      · omega
      · exact hnb (h2.2.2.2.2 (a₁ - 1) (by omega) (by omega))
  have hb : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases h1.2.2.2.1 with hb1 | hnb
      · have := h2.2.1; omega
      · exact hnb (h2.2.2.2.2 b₁ (by omega) (by omega))
    · rcases h2.2.2.2.1 with hb2 | hnb
      · have := h1.2.1; omega
      · exact hnb (h1.2.2.2.2 b₂ (by omega) (by omega))
  exact ⟨ha, hb⟩

lemma isBlock_eq_or_disjoint {w : List ℕ} {h : IsDOW w} {a₁ b₁ a₂ b₂ : ℕ}
    (h1 : IsBlock h a₁ b₁) (h2 : IsBlock h a₂ b₂) :
    (a₁ = a₂ ∧ b₁ = b₂) ∨ b₁ < a₂ ∨ b₂ < a₁ := by
  by_cases hdisj : b₁ < a₂ ∨ b₂ < a₁
  · exact Or.inr hdisj
  · left
    push Not at hdisj
    have hp : max a₁ a₂ ≤ min b₁ b₂ := by
      have := h1.1; have := h2.1; omega
    exact isBlock_unique_of_mem h1 h2
      ⟨le_max_left _ _, le_trans hp (min_le_left _ _)⟩
      ⟨le_max_right _ _, le_trans hp (min_le_right _ _)⟩

lemma exists_isBlock_containing {w : List ℕ} (h : IsDOW w) {p : ℕ} (hp : p < w.length) :
    ∃ a b, IsBlock h a b ∧ a ≤ p ∧ p ≤ b := by
  have hex_left : ∃ a ≤ p, (a = 0 ∨ ¬ PosBonded h (a - 1)) ∧ ∀ k, a ≤ k → k < p → PosBonded h k := by
    induction p with
    | zero => exact ⟨0, le_refl _, Or.inl rfl, fun k hk1 hk2 => by omega⟩
    | succ p' ih =>
      by_cases hb : PosBonded h p'
      · rcases ih (by omega) with ⟨a, hap, hstart, hall⟩
        refine ⟨a, by omega, hstart, fun k hk1 hk2 => ?_⟩
        by_cases hkp : k = p'
        · subst hkp; exact hb
        · exact hall k hk1 (by omega)
      · exact ⟨p' + 1, le_refl _, Or.inr (by simpa using hb), fun k hk1 hk2 => by omega⟩
  have hex_right : ∀ q < w.length, ∃ b, q ≤ b ∧ b < w.length ∧
      (b + 1 = w.length ∨ ¬ PosBonded h b) ∧ ∀ k, q ≤ k → k < b → PosBonded h k := by
    intro q hq
    generalize hrem : w.length - 1 - q = rem
    induction rem generalizing q with
    | zero =>
      exact ⟨q, le_refl _, hq, Or.inl (by omega), fun k hk1 hk2 => by omega⟩
    | succ rem ih =>
      by_cases hb : PosBonded h q
      · rcases ih (q + 1) (by omega) (by omega) with ⟨b, hqb, hblt, hend, hall⟩
        refine ⟨b, by omega, hblt, hend, fun k hk1 hk2 => ?_⟩
        by_cases hkq : k = q
        · subst hkq; exact hb
        · exact hall k (by omega) hk2
      · exact ⟨q, le_refl _, hq, Or.inr hb, fun k hk1 hk2 => by omega⟩
  rcases hex_left with ⟨a, hap, hstart, hall_l⟩
  rcases hex_right p hp with ⟨b, hpb, hblt, hend, hall_r⟩
  refine ⟨a, b, ⟨by omega, hblt, hstart, hend, ?_⟩, hap, hpb⟩
  intro k hk1 hk2
  by_cases hkp : k < p
  · exact hall_l k hk1 hkp
  · exact hall_r k (by omega) hk2

/-- Lemma 1 (Core): Every maximal `PosBonded` block `[a, b]` maps under `mate` either strictly
increasingly (repeat) or strictly decreasingly (return) onto a disjoint maximal `PosBonded` block
`[c, d]` of the exact same length. -/
lemma isBlock_mate_dichotomy {w : List ℕ} (h : IsDOW w) {a b : ℕ} (hb : IsBlock h a b) :
    ∃ c d : ℕ, IsBlock h c d ∧ d - c = b - a ∧ (b < c ∨ d < a) ∧
      ((∀ k (hk : k ≤ b - a), (mate h ⟨a + k, by have := hb.1; have := hb.2.1; omega⟩).val = c + k) ∨
       (∀ k (hk : k ≤ b - a), (mate h ⟨a + k, by have := hb.1; have := hb.2.1; omega⟩).val = d - k)) := by
  have ha_le_b : a ≤ b := hb.1
  have hb_lt : b < w.length := hb.2.1
  have ha_lt : a < w.length := by omega
  set p₀ := (mate h ⟨a, ha_lt⟩).val
  have hp₀_lt : p₀ < w.length := (mate h ⟨a, ha_lt⟩).isLt
  by_cases hlen : a = b
  · subst hlen
    have hblk : IsBlock h p₀ p₀ := by
      refine ⟨le_refl _, hp₀_lt, ?_, ?_, fun k hk1 hk2 => by omega⟩
      · by_cases hp0 : p₀ = 0
        · exact Or.inl hp0
        · right
          intro hpb
          have hpm := posBonded_mate h hpb
          have hmf : (⟨p₀ - 1 + 1, by omega⟩ : Fin w.length) = mate h ⟨a, ha_lt⟩ :=
            Fin.ext (by dsimp [p₀]; omega)
          have hq := hpb.2.2
          rw [hmf, mate_involutive] at hq
          set r := (mate h ⟨p₀ - 1, by omega⟩).val
          have hr_adj : IsAdj r a := by simpa [r] using hq
          have hpm' : PosBonded h (min r a) := by
            convert hpm using 1
            simp [r, hmf, mate_involutive]
          rcases hr_adj with h1 | h1
          · rcases hb.2.2.1 with ha0 | hna
            · omega
            · have : min r a = a - 1 := by omega
              rw [this] at hpm'
              exact hna hpm'
          · rcases hb.2.2.2.1 with hba | hnb
            · have := hpm'.1; omega
            · have : min r a = a := by omega
              rw [this] at hpm'
              exact hnb hpm'
      · by_cases hp_end : p₀ + 1 = w.length
        · exact Or.inl hp_end
        · right
          intro hpb
          have hpm := posBonded_mate h hpb
          have hmf : (⟨p₀, by omega⟩ : Fin w.length) = mate h ⟨a, ha_lt⟩ := Fin.ext rfl
          have hq := hpb.2.2
          rw [hmf, mate_involutive] at hq
          set r := (mate h ⟨p₀ + 1, by omega⟩).val
          have hr_adj : IsAdj a r := by simpa [r] using hq
          have hpm' : PosBonded h (min a r) := by
            convert hpm using 1
            simp [r, hmf, mate_involutive]
          rcases hr_adj with h1 | h1
          · rcases hb.2.2.2.1 with hba | hnb
            · have := hpm'.1; omega
            · have : min a r = a := by omega
              rw [this] at hpm'
              exact hnb hpm'
          · rcases hb.2.2.1 with ha0 | hna
            · omega
            · have : min a r = a - 1 := by omega
              rw [this] at hpm'
              exact hna hpm'
    have hne : p₀ ≠ a := fun heq => mate_ne h ⟨a, ha_lt⟩ (Fin.ext heq)
    refine ⟨p₀, p₀, hblk, by omega, by omega, Or.inl ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [p₀]
  · have ha_lt_b : a < b := lt_of_le_of_ne ha_le_b hlen
    have hpb0 : PosBonded h a := hb.2.2.2.2 a (le_refl _) ha_lt_b
    have hadj0 : IsAdj p₀ (mate h ⟨a + 1, by omega⟩).val := hpb0.2.2
    rcases hadj0 with hinc | hdec
    · -- Case 1: Repeat orientation (`mate (a + k) = p₀ + k`)
      have hwalk : ∀ k (hk : k ≤ b - a),
          (mate h ⟨a + k, by omega⟩).val = p₀ + k := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk
          match k with
          | 0 => simp [p₀]
          | 1 => simpa using hinc.symm
          | k' + 2 =>
            have h1 := ih (k' + 1) (by omega) (by omega)
            have h0 := ih k' (by omega) (by omega)
            have hpb := hb.2.2.2.2 (a + k' + 1) (by omega) (by omega)
            have hadj := hpb.2.2
            have hf1 : (⟨a + k' + 1, by omega⟩ : Fin w.length) =
                ⟨a + (k' + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            have hf2 : (⟨a + k' + 1 + 1, by omega⟩ : Fin w.length) =
                ⟨a + (k' + 2), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hf1, hf2, h1] at hadj
            rcases hadj with hup | hdn
            · omega
            · exfalso
              have hmeq : mate h ⟨a + (k' + 2), by omega⟩ =
                  mate h ⟨a + k', by omega⟩ := Fin.ext (by omega)
              have := congrArg Fin.val (mate_injective h hmeq)
              simp at this
      set c := p₀
      set d := p₀ + (b - a)
      have hd_lt : d < w.length := by
        have := (mate h ⟨a + (b - a), by omega⟩).isLt
        rw [hwalk (b - a) (le_refl _)] at this
        exact this
      have hblk : IsBlock h c d := by
        refine ⟨by omega, hd_lt, ?_, ?_, ?_⟩
        · by_cases hc0 : c = 0
          · exact Or.inl hc0
          · right
            intro hpb
            have hpm := posBonded_mate h hpb
            have hmf : (⟨c - 1 + 1, by omega⟩ : Fin w.length) = mate h ⟨a, ha_lt⟩ :=
              Fin.ext (by dsimp [c, p₀]; omega)
            have hq := hpb.2.2
            rw [hmf, mate_involutive] at hq
            set r := (mate h ⟨c - 1, by omega⟩).val
            have hr_adj : IsAdj r a := by simpa [r] using hq
            rcases hr_adj with h1 | h1
            · have hpm' : PosBonded h (a - 1) := by
                convert hpm using 1
                have : min r a = a - 1 := by omega
                simpa [r, hmf, mate_involutive] using this.symm
              rcases hb.2.2.1 with ha0 | hna
              · omega
              · exact hna hpm'
            · have hr_eq : r = a + 1 := by omega
              have hfin : (⟨c - 1, by omega⟩ : Fin w.length) =
                  mate h ⟨a + 1, by omega⟩ := by
                have h1' : mate h ⟨c - 1, by omega⟩ = ⟨a + 1, by omega⟩ := Fin.ext hr_eq
                simpa [mate_involutive] using congrArg (mate h) h1'
              have hv := congrArg Fin.val hfin
              dsimp only at hv
              rw [hwalk 1 (by omega)] at hv
              omega
        · by_cases hd_end : d + 1 = w.length
          · exact Or.inl hd_end
          · right
            intro hpb
            have hpm := posBonded_mate h hpb
            have hmf : (⟨d, by omega⟩ : Fin w.length) = mate h ⟨a + (b - a), by omega⟩ := by
              apply Fin.ext
              dsimp only
              rw [hwalk (b - a) (le_refl _)]
            have hq := hpb.2.2
            rw [hmf, mate_involutive] at hq
            set r := (mate h ⟨d + 1, by omega⟩).val
            have hr_adj : IsAdj b r := by
              have hba : a + (b - a) = b := by omega
              simpa [r, hba] using hq
            rcases hr_adj with h1 | h1
            · have hpm' : PosBonded h b := by
                convert hpm using 1
                have hba : a + (b - a) = b := by omega
                have : min (a + (b - a)) r = b := by omega
                simpa [r, hmf, mate_involutive] using this.symm
              rcases hb.2.2.2.1 with hbend | hnb
              · have := hpm'.1; omega
              · exact hnb hpm'
            · have hr_eq : r = a + (b - a - 1) := by omega
              have hfin : (⟨d + 1, by omega⟩ : Fin w.length) =
                  mate h ⟨a + (b - a - 1), by omega⟩ := by
                have h1' : mate h ⟨d + 1, by omega⟩ = ⟨a + (b - a - 1), by omega⟩ := Fin.ext hr_eq
                simpa [mate_involutive] using congrArg (mate h) h1'
              have hv := congrArg Fin.val hfin
              dsimp only at hv
              rw [hwalk (b - a - 1) (by omega)] at hv
              omega
        · intro k hk1 hk2
          have hpb := hb.2.2.2.2 (a + (k - c)) (by omega) (by omega)
          have hpm := posBonded_mate h hpb
          convert hpm using 1
          have h1 := hwalk (k - c) (by omega)
          have h2 := hwalk (k - c + 1) (by omega)
          have hf2 : (⟨a + (k - c) + 1, by omega⟩ : Fin w.length) =
              ⟨a + (k - c + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hf2, h1, h2]
          omega
      have hdisj : b < c ∨ d < a := by
        rcases isBlock_eq_or_disjoint hb hblk with ⟨hac, _⟩ | hdisj
        · exfalso
          exact mate_ne h ⟨a, ha_lt⟩ (Fin.ext hac.symm)
        · exact hdisj
      exact ⟨c, d, hblk, by omega, hdisj, Or.inl hwalk⟩
    · -- Case 2: Return orientation (`mate (a + k) = p₀ - k`)
      have hwalk : ∀ k (hk : k ≤ b - a),
          k ≤ p₀ ∧ (mate h ⟨a + k, by omega⟩).val = p₀ - k := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk
          match k with
          | 0 => exact ⟨Nat.zero_le _, by simp [p₀]⟩
          | 1 => exact ⟨by omega, by omega⟩
          | k' + 2 =>
            have h1 := ih (k' + 1) (by omega) (by omega)
            have h0 := ih k' (by omega) (by omega)
            have hpb := hb.2.2.2.2 (a + k' + 1) (by omega) (by omega)
            have hadj := hpb.2.2
            have hf1 : (⟨a + k' + 1, by omega⟩ : Fin w.length) =
                ⟨a + (k' + 1), by omega⟩ := Fin.ext (by dsimp; omega)
            have hf2 : (⟨a + k' + 1 + 1, by omega⟩ : Fin w.length) =
                ⟨a + (k' + 2), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hf1, hf2, h1.2] at hadj
            rcases hadj with hup | hdn
            · exfalso
              have hmeq : mate h ⟨a + (k' + 2), by omega⟩ =
                  mate h ⟨a + k', by omega⟩ := Fin.ext (by omega)
              have := congrArg Fin.val (mate_injective h hmeq)
              simp at this
            · exact ⟨by omega, by omega⟩
      have hle_p₀ : b - a ≤ p₀ := (hwalk (b - a) (le_refl _)).1
      set c := p₀ - (b - a)
      set d := p₀
      have hblk : IsBlock h c d := by
        refine ⟨by omega, hp₀_lt, ?_, ?_, ?_⟩
        · by_cases hc0 : c = 0
          · exact Or.inl hc0
          · right
            intro hpb
            have hpm := posBonded_mate h hpb
            have hmf : (⟨c - 1 + 1, by omega⟩ : Fin w.length) = mate h ⟨a + (b - a), by omega⟩ := by
              apply Fin.ext
              dsimp only
              rw [(hwalk (b - a) (le_refl _)).2]
              omega
            have hq := hpb.2.2
            rw [hmf, mate_involutive] at hq
            set r := (mate h ⟨c - 1, by omega⟩).val
            have hr_adj : IsAdj r b := by
              have hba : a + (b - a) = b := by omega
              simpa [r, hba] using hq
            rcases hr_adj with h1 | h1
            · have hr_eq : r = a + (b - a - 1) := by omega
              have hfin : (⟨c - 1, by omega⟩ : Fin w.length) =
                  mate h ⟨a + (b - a - 1), by omega⟩ := by
                have h1' : mate h ⟨c - 1, by omega⟩ = ⟨a + (b - a - 1), by omega⟩ := Fin.ext hr_eq
                simpa [mate_involutive] using congrArg (mate h) h1'
              have hv := congrArg Fin.val hfin
              dsimp only at hv
              rw [(hwalk (b - a - 1) (by omega)).2] at hv
              omega
            · have hpm' : PosBonded h b := by
                convert hpm using 1
                have hba : a + (b - a) = b := by omega
                have : min r (a + (b - a)) = b := by omega
                simpa [r, hmf, mate_involutive] using this.symm
              rcases hb.2.2.2.1 with hbend | hnb
              · have := hpm'.1; omega
              · exact hnb hpm'
        · by_cases hd_end : d + 1 = w.length
          · exact Or.inl hd_end
          · right
            intro hpb
            have hpm := posBonded_mate h hpb
            have hmf : (⟨d, by omega⟩ : Fin w.length) = mate h ⟨a, ha_lt⟩ := Fin.ext rfl
            have hq := hpb.2.2
            rw [hmf, mate_involutive] at hq
            set r := (mate h ⟨d + 1, by omega⟩).val
            have hr_adj : IsAdj a r := by simpa [r] using hq
            rcases hr_adj with h1 | h1
            · have hr_eq : r = a + 1 := by omega
              have hfin : (⟨d + 1, by omega⟩ : Fin w.length) =
                  mate h ⟨a + 1, by omega⟩ := by
                have h1' : mate h ⟨d + 1, by omega⟩ = ⟨a + 1, by omega⟩ := Fin.ext hr_eq
                simpa [mate_involutive] using congrArg (mate h) h1'
              have hv := congrArg Fin.val hfin
              dsimp only at hv
              rw [(hwalk 1 (by omega)).2] at hv
              omega
            · have hpm' : PosBonded h (a - 1) := by
                convert hpm using 1
                have : min a r = a - 1 := by omega
                simpa [r, hmf, mate_involutive] using this.symm
              rcases hb.2.2.1 with ha0 | hna
              · omega
              · exact hna hpm'
        · intro k hk1 hk2
          have hpb := hb.2.2.2.2 (a + (d - 1 - k)) (by omega) (by omega)
          have hpm := posBonded_mate h hpb
          convert hpm using 1
          have h1 := (hwalk (d - 1 - k) (by omega)).2
          have h2 := (hwalk (d - k) (by omega)).2
          have hf2 : (⟨a + (d - 1 - k) + 1, by omega⟩ : Fin w.length) =
              ⟨a + (d - k), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hf2, h1, h2]
          omega
      have hdisj : b < c ∨ d < a := by
        rcases isBlock_eq_or_disjoint hb hblk with ⟨hac, hbd⟩ | hdisj
        · exfalso
          set mid := (b - a) / 2
          by_cases heven : (b - a) % 2 = 0
          · have hmeq := (hwalk mid (by omega)).2
            have hself : mate h ⟨a + mid, by omega⟩ =
                ⟨a + mid, by omega⟩ := Fin.ext (by dsimp; omega)
            exact mate_ne h _ hself
          · have hpb := hb.2.2.2.2 (a + mid) (by omega) (by omega)
            have hmeq := (hwalk mid (by omega)).2
            have hfin : mate h ⟨a + mid, by omega⟩ =
                ⟨a + mid + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hw_eq : w[a + mid + 1]'(by omega) = w[a + mid]'(by omega) := by
              simpa [hfin] using mate_get h ⟨a + mid, by omega⟩
            exact hpb.2.1 hw_eq.symm
        · exact hdisj
      exact ⟨c, d, hblk, by omega, hdisj, Or.inr (fun k hk => (hwalk k hk).2)⟩

/-! ### Block set, cuts, and pairing -/

noncomputable def blockSet {w : List ℕ} (h : IsDOW w) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range w.length) ×ˢ (Finset.range w.length)).filter (fun p => IsBlock h p.1 p.2)

lemma mem_blockSet_iff {w : List ℕ} (h : IsDOW w) {p : ℕ × ℕ} :
    p ∈ blockSet h ↔ IsBlock h p.1 p.2 := by
  classical
  simp only [blockSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
  intro hb
  exact ⟨by have := hb.1; have := hb.2.1; omega, hb.2.1⟩

noncomputable def cutSet {w : List ℕ} (h : IsDOW w) : Finset ℕ := by
  classical
  exact (Finset.range (w.length - 1)).filter (fun i => ¬ PosBonded h i)

lemma mem_cutSet_iff {w : List ℕ} (h : IsDOW w) {i : ℕ} :
    i ∈ cutSet h ↔ i + 1 < w.length ∧ ¬ PosBonded h i := by
  classical
  simp only [cutSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

lemma card_blockSet_eq_succ_card_cutSet {w : List ℕ} (h : IsDOW w) (hne : w ≠ []) :
    (blockSet h).card = (cutSet h).card + 1 := by
  have hlen_pos : 0 < w.length := List.length_pos_iff.mpr hne
  let starts : Finset ℕ := insert 0 ((cutSet h).image (· + 1))
  have h0_not : 0 ∉ (cutSet h).image (· + 1) := by simp
  have hcard_starts : starts.card = (cutSet h).card + 1 := by
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  rw [← hcard_starts]
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    rw [mem_blockSet_iff] at hp
    by_cases h0 : p.1 = 0
    · simp [starts, h0]
    · have hnb : ¬ PosBonded h (p.1 - 1) := hp.2.2.1.resolve_left h0
      simp only [starts, Finset.mem_insert, Finset.mem_image, mem_cutSet_iff]
      right
      have hp1 : p.1 ≤ p.2 := hp.1
      have hp2 : p.2 < w.length := hp.2.1
      refine ⟨p.1 - 1, ⟨by omega, hnb⟩, by omega⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_blockSet_iff] at hp₁ hp₂
    have hp1le := hp₁.1
    have hp2le := hp₂.1
    have huniq := isBlock_unique_of_mem hp₁ hp₂ ⟨le_refl _, hp1le⟩ ⟨by omega, by omega⟩
    exact Prod.ext huniq.1 huniq.2
  · intro a ha
    have ha_lt : a < w.length := by
      simp only [starts, Finset.mem_insert, Finset.mem_image, mem_cutSet_iff] at ha
      rcases ha with rfl | ⟨i, ⟨hi, _⟩, rfl⟩
      · exact hlen_pos
      · exact hi
    rcases exists_isBlock_containing h ha_lt with ⟨a', b', hb', ha1, ha2⟩
    have ha_eq : a' = a := by
      by_contra hne'
      have hlt : a' < a := lt_of_le_of_ne ha1 hne'
      have hpb : PosBonded h (a - 1) := hb'.2.2.2.2 (a - 1) (by omega) (by omega)
      simp only [starts, Finset.mem_insert, Finset.mem_image, mem_cutSet_iff] at ha
      rcases ha with rfl | ⟨i, ⟨_, hnb⟩, heq⟩
      · omega
      · have : a - 1 = i := by omega
        rw [this] at hpb
        exact hnb hpb
    subst ha_eq
    exact ⟨(a', b'), (mem_blockSet_iff h).mpr hb', rfl⟩

noncomputable def mateBlock {w : List ℕ} (h : IsDOW w) (p : ℕ × ℕ) : ℕ × ℕ := by
  classical
  exact if hp : IsBlock h p.1 p.2 then
    let hspec := isBlock_mate_dichotomy h hp
    (hspec.choose, hspec.choose_spec.choose)
  else p

lemma mateBlock_spec {w : List ℕ} (h : IsDOW w) {p : ℕ × ℕ} (hb : IsBlock h p.1 p.2) :
    let q := mateBlock h p
    IsBlock h q.1 q.2 ∧ q.2 - q.1 = p.2 - p.1 ∧ (p.2 < q.1 ∨ q.2 < p.1) ∧
    ((∀ k (hk : k ≤ p.2 - p.1), (mate h ⟨p.1 + k, by have := hb.1; have := hb.2.1; omega⟩).val = q.1 + k) ∨
     (∀ k (hk : k ≤ p.2 - p.1), (mate h ⟨p.1 + k, by have := hb.1; have := hb.2.1; omega⟩).val = q.2 - k)) := by
  classical
  have hdef : mateBlock h p =
      ((isBlock_mate_dichotomy h hb).choose, (isBlock_mate_dichotomy h hb).choose_spec.choose) := by
    simp [mateBlock, hb]
  rw [hdef]
  exact (isBlock_mate_dichotomy h hb).choose_spec.choose_spec

lemma mateBlock_mem {w : List ℕ} (h : IsDOW w) {p : ℕ × ℕ} (hp : p ∈ blockSet h) :
    mateBlock h p ∈ blockSet h := by
  rw [mem_blockSet_iff] at hp ⊢
  exact (mateBlock_spec h hp).1

lemma mateBlock_ne {w : List ℕ} (h : IsDOW w) {p : ℕ × ℕ} (hp : p ∈ blockSet h) :
    mateBlock h p ≠ p := by
  rw [mem_blockSet_iff] at hp
  have hspec := mateBlock_spec h hp
  intro heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  have hdisj := hspec.2.2.1
  have := hp.1
  omega

lemma mateBlock_involutive {w : List ℕ} (h : IsDOW w) {p : ℕ × ℕ} (hp : p ∈ blockSet h) :
    mateBlock h (mateBlock h p) = p := by
  rw [mem_blockSet_iff] at hp
  have h1 := mateBlock_spec h hp
  set q := mateBlock h p
  have h2 := mateBlock_spec h h1.1
  set r := mateBlock h q
  have hq_in_p : ∃ (k : ℕ) (hk : k ≤ p.2 - p.1), (mate h ⟨p.1 + k, by have := hp.1; have := hp.2.1; omega⟩).val = q.1 := by
    rcases h1.2.2.2 with hrep | hret
    · exact ⟨0, Nat.zero_le _, by simpa using hrep 0 (Nat.zero_le _)⟩
    · exact ⟨p.2 - p.1, le_refl _, by rw [hret (p.2 - p.1) (le_refl _)]; have := h1.1.1; omega⟩
  rcases hq_in_p with ⟨k, hk, hmk⟩
  have hp1_le : p.1 ≤ p.2 := hp.1
  have hp2_lt : p.2 < w.length := hp.2.1
  have hmate_q1 : (mate h ⟨q.1, by have := h1.1.1; have := h1.1.2.1; omega⟩).val = p.1 + k := by
    have hfin : (⟨q.1, by have := h1.1.1; have := h1.1.2.1; omega⟩ : Fin w.length) =
        mate h ⟨p.1 + k, by omega⟩ := Fin.ext hmk.symm
    rw [hfin, mate_involutive]
  have hmate_q1_in_r : r.1 ≤ p.1 + k ∧ p.1 + k ≤ r.2 := by
    rcases h2.2.2.2 with hrep | hret
    · have h0 := hrep 0 (Nat.zero_le _)
      simp only [Nat.add_zero] at h0
      rw [hmate_q1] at h0
      exact ⟨by omega, by have := h2.1.1; omega⟩
    · have h0 := hret 0 (Nat.zero_le _)
      simp only [Nat.add_zero, Nat.sub_zero] at h0
      rw [hmate_q1] at h0
      exact ⟨by have := h2.1.1; omega, by omega⟩
  have huniq := isBlock_unique_of_mem h2.1 hp hmate_q1_in_r ⟨by omega, by omega⟩
  exact Prod.ext huniq.1 huniq.2

noncomputable def firstBlocks {w : List ℕ} (h : IsDOW w) : Finset (ℕ × ℕ) := by
  classical
  exact (blockSet h).filter (fun p => p.1 < (mateBlock h p).1)

lemma card_blockSet_eq_two_mul_firstBlocks {w : List ℕ} (h : IsDOW w) :
    (blockSet h).card = 2 * (firstBlocks h).card := by
  classical
  let secondBlocks := (blockSet h).filter (fun p => (mateBlock h p).1 < p.1)
  have hunion : blockSet h = firstBlocks h ∪ secondBlocks := by
    ext p
    simp only [firstBlocks, secondBlocks, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have hspec := mateBlock_spec h ((mem_blockSet_iff h).mp hp)
      have hp1 := ((mem_blockSet_iff h).mp hp).1
      have hq1 := hspec.1.1
      rcases hspec.2.2.1 with hlt | hgt
      · left; exact ⟨hp, by omega⟩
      · right; exact ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint (firstBlocks h) secondBlocks := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [firstBlocks, secondBlocks, Finset.mem_filter] at h1 h2
    omega
  have hcard_eq : (firstBlocks h).card = secondBlocks.card := by
    apply Finset.card_bij (fun p _ => mateBlock h p)
    · intro p hp
      simp only [firstBlocks, Finset.mem_filter] at hp
      simp only [secondBlocks, Finset.mem_filter]
      exact ⟨mateBlock_mem h hp.1, by rw [mateBlock_involutive h hp.1]; exact hp.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [firstBlocks, Finset.mem_filter] at hp₁ hp₂
      have := congrArg (mateBlock h) heq
      rwa [mateBlock_involutive h hp₁.1, mateBlock_involutive h hp₂.1] at this
    · intro q hq
      simp only [secondBlocks, Finset.mem_filter] at hq
      refine ⟨mateBlock h q, ?_, mateBlock_involutive h hq.1⟩
      simp only [firstBlocks, Finset.mem_filter]
      exact ⟨mateBlock_mem h hq.1, by rw [mateBlock_involutive h hq.1]; exact hq.2⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq, two_mul]

lemma mem_extract_iff_exists_pos {w : List ℕ} {a b x : ℕ} (hb : b < w.length) :
    x ∈ w.extract a (b + 1) ↔ ∃ i, a ≤ i ∧ i ≤ b ∧ ∃ hi : i < w.length, w[i]'hi = x := by
  rw [List.extract_eq_take_drop, List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, hget⟩
    simp only [List.length_take, List.length_drop] at hk
    have hlt : a + k < w.length := by omega
    refine ⟨a + k, by omega, by omega, hlt, ?_⟩
    simpa [List.getElem_take, List.getElem_drop] using hget
  · rintro ⟨i, hi1, hi2, hlt, heq⟩
    refine ⟨i - a, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · simp only [List.getElem_take, List.getElem_drop]
      have : a + (i - a) = i := by omega
      simpa [this] using heq

lemma block_extract_mate_eq {w : List ℕ} (h : IsDOW w) {p : ℕ × ℕ} (hb : IsBlock h p.1 p.2) :
    let q := mateBlock h p
    w.extract q.1 (q.2 + 1) = w.extract p.1 (p.2 + 1) ∨
    w.extract q.1 (q.2 + 1) = (w.extract p.1 (p.2 + 1)).reverse := by
  have hspec := mateBlock_spec h hb
  set q := mateBlock h p
  have hp1 := hb.1; have hp2 := hb.2.1
  have hq1 := hspec.1.1; have hq2 := hspec.1.2.1; have hlen_eq := hspec.2.1
  have hlen1 : (w.extract p.1 (p.2 + 1)).length = p.2 - p.1 + 1 := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have hlen2 : (w.extract q.1 (q.2 + 1)).length = p.2 - p.1 + 1 := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  rcases hspec.2.2.2 with hrep | hret
  · left
    apply List.ext_getElem (by rw [hlen1, hlen2])
    intro k hk1 hk2
    have hk : k ≤ p.2 - p.1 := by omega
    simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]
    have hm := hrep k hk
    have hget := mate_get h ⟨p.1 + k, by omega⟩
    simpa [hm] using hget
  · right
    apply List.ext_getElem (by simp [hlen1, hlen2])
    intro k hk1 hk2
    have hk : k ≤ p.2 - p.1 := by omega
    simp only [List.extract_eq_take_drop, List.getElem_reverse, List.getElem_take, List.getElem_drop]
    have hm := hret (p.2 - p.1 - k) (by omega)
    have hget := mate_get h ⟨p.1 + (p.2 - p.1 - k), by omega⟩
    have hidx : (mate h ⟨p.1 + (p.2 - p.1 - k), by omega⟩).val = q.1 + k := by omega
    have hget' : w[q.1 + k]'(by omega) = w[p.1 + (p.2 - p.1 - k)]'(by omega) := by
      simpa [hidx] using hget
    rw [hget']
    congr 1
    simp only [List.length_take, List.length_drop]
    omega

lemma list_split_two_blocks {w : List ℕ} {a₁ b₁ a₂ b₂ : ℕ}
    (h1 : a₁ ≤ b₁) (h12 : b₁ < a₂) (h2 : a₂ ≤ b₂) (hb2 : b₂ < w.length) :
    w = w.extract 0 a₁ ++ w.extract a₁ (b₁ + 1) ++ w.extract (b₁ + 1) a₂ ++
        w.extract a₂ (b₂ + 1) ++ w.extract (b₂ + 1) w.length := by
  apply List.ext_getElem
  · simp only [List.length_append, List.extract_eq_take_drop, List.length_take, List.length_drop]
    omega
  · intro i hi1 hi2
    simp only [List.extract_eq_take_drop, List.length_append, List.length_take, List.length_drop] at hi2 ⊢
    by_cases h_a1 : i < a₁
    · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega)]
      simp
    · by_cases h_b1 : i < b₁ + 1
      · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
        simp only [List.getElem_take, List.getElem_drop, List.length_take, List.length_drop]
        congr 1; omega
      · by_cases h_a2 : i < a₂
        · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
          simp only [List.getElem_take, List.getElem_drop, List.length_append, List.length_take, List.length_drop]
          congr 1; omega
        · by_cases h_b2 : i < b₂ + 1
          · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_take, List.getElem_drop, List.length_append, List.length_take, List.length_drop]
            congr 1; omega
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_take, List.getElem_drop, List.length_append, List.length_take, List.length_drop]
            congr 1; omega

lemma reduces_delete_block {w : List ℕ} (h : IsDOW w) {p : ℕ × ℕ} (hp : p ∈ firstBlocks h) :
    Reduces w (w.filter (fun x => !(w.extract p.1 (p.2 + 1)).contains x)) := by
  classical
  simp only [firstBlocks, Finset.mem_filter, mem_blockSet_iff] at hp
  rcases hp with ⟨hb, hlt⟩
  have hspec := mateBlock_spec h hb
  set q := mateBlock h p
  have hpq : p.2 < q.1 := by
    rcases hspec.2.2.1 with h1 | h2
    · exact h1
    · have := hb.1; have := hspec.1.1; omega
  have hsplit := list_split_two_blocks hb.1 hpq hspec.1.1 hspec.1.2.1
  have hbm := block_extract_mate_eq h hb
  have hα_ne : w.extract p.1 (p.2 + 1) ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, List.length_nil] at this
    have := hb.1; have := hb.2.1; omega
  have hdecomp := isDOW_reduces_decomp h hbm hsplit
  refine ⟨w.extract 0 p.1, w.extract p.1 (p.2 + 1), w.extract (p.2 + 1) q.1,
      w.extract (q.2 + 1) w.length, hα_ne, ?_, hdecomp.2.2.1.symm⟩
  rcases hbm with hrep | hret
  · left; rw [hrep] at hsplit; exact hsplit
  · right; rw [hret] at hsplit; exact hsplit

/-! ### Helper: `PosBonded` inside a one-step word `w = α ++ α` or `w = α ++ α.reverse` -/

lemma cutSet_of_oneStep {w α : List ℕ} (h : IsDOW w) (hαne : α ≠ [])
    (hw : w = α ++ α ∨ w = α ++ α.reverse) :
    cutSet h = {α.length - 1} := by
  have hαpos : 0 < α.length := List.length_pos_iff.mpr hαne
  have hsplit : w = [] ++ α ++ [] ++ (if w = α ++ α then α else α.reverse) ++ [] := by
    rcases hw with rfl | rfl
    · simp
    · by_cases hEq : α ++ α.reverse = α ++ α <;> simp [hEq]
  have hβ : (if w = α ++ α then α else α.reverse) = α ∨
      (if w = α ++ α then α else α.reverse) = α.reverse := by
    split_ifs <;> simp
  have hnodup : α.Nodup := (isDOW_reduces_decomp h hβ hsplit).1
  have hwlen : w.length = 2 * α.length := by
    rcases hw with rfl | rfl <;> simp [two_mul]
  ext i
  rw [mem_cutSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hi, hnb⟩
    by_contra hne_mid
    apply hnb
    refine ⟨hi, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne_mid with hleft | hright
      · rcases hw with rfl | rfl
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact getElem_ne_of_nodup hnodup (by omega) (by omega) (by omega)
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact getElem_ne_of_nodup hnodup (by omega) (by omega) (by omega)
      · rcases hw with rfl | rfl
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          exact getElem_ne_of_nodup hnodup (by omega) (by omega) (by omega)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp only [List.getElem_reverse]
          exact getElem_ne_of_nodup hnodup (by omega) (by omega) (by omega)
    · rcases hw with rfl | rfl
      · have hmate_rep : ∀ p : Fin (α ++ α).length,
            (mate h p).val = if p.val < α.length then p.val + α.length else p.val - α.length := by
          intro p
          have hplt : p.val < 2 * α.length := by have := p.isLt; simp at this; omega
          have hlt' : (if p.val < α.length then p.val + α.length else p.val - α.length) < (α ++ α).length := by
            simp only [List.length_append]; split_ifs <;> omega
          have hval : (⟨if p.val < α.length then p.val + α.length else p.val - α.length, hlt'⟩ :
              Fin (α ++ α).length) = mate h p := by
            apply eq_mate_of_ne_of_get_eq h
            · intro heq
              have hv := congrArg Fin.val heq
              dsimp only at hv
              split_ifs at hv <;> omega
            · dsimp only
              split_ifs with hp
              · rw [List.getElem_append_right (by omega), List.getElem_append_left hp]
                congr 1; omega
              · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          exact (congrArg Fin.val hval).symm
        rw [hmate_rep ⟨i, by omega⟩, hmate_rep ⟨i + 1, hi⟩]
        dsimp only
        split_ifs <;> [exact Or.inl (by omega); omega; omega; exact Or.inl (by omega)]
      · have hmate_ret : ∀ p : Fin (α ++ α.reverse).length,
            (mate h p).val = 2 * α.length - 1 - p.val := by
          intro p
          have hplt : p.val < 2 * α.length := by have := p.isLt; simp at this; omega
          have hlt' : 2 * α.length - 1 - p.val < (α ++ α.reverse).length := by
            simp only [List.length_append, List.length_reverse]; omega
          have hval : (⟨2 * α.length - 1 - p.val, hlt'⟩ : Fin (α ++ α.reverse).length) = mate h p := by
            apply eq_mate_of_ne_of_get_eq h
            · intro heq
              have hv := congrArg Fin.val heq
              dsimp only at hv; omega
            · dsimp only
              by_cases hp : p.val < α.length
              · rw [List.getElem_append_right (by omega), List.getElem_append_left hp,
                    List.getElem_reverse]
                congr 1; omega
              · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                    List.getElem_reverse]
                congr 1; omega
          exact (congrArg Fin.val hval).symm
        rw [hmate_ret ⟨i, by omega⟩, hmate_ret ⟨i + 1, hi⟩]
        dsimp only
        exact Or.inr (by omega)
  · rintro rfl
    refine ⟨by omega, ?_⟩
    rintro ⟨hi, hne_adj, hadj⟩
    rcases hw with rfl | rfl
    · have hm1 : (mate h ⟨α.length - 1, by omega⟩).val = 2 * α.length - 1 := by
        have hlt1 : 2 * α.length - 1 < (α ++ α).length := by simp; omega
        have hval : (⟨2 * α.length - 1, hlt1⟩ : Fin (α ++ α).length) =
            mate h ⟨α.length - 1, by omega⟩ := by
          apply eq_mate_of_ne_of_get_eq h
          · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
          · dsimp only
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
            congr 1; omega
        exact (congrArg Fin.val hval).symm
      have hm2 : (mate h ⟨α.length - 1 + 1, hi⟩).val = 0 := by
        have hlt2 : 0 < (α ++ α).length := by simp; omega
        have hval : (⟨0, hlt2⟩ : Fin (α ++ α).length) =
            mate h ⟨α.length - 1 + 1, hi⟩ := by
          apply eq_mate_of_ne_of_get_eq h
          · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
          · dsimp only
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            congr 1; omega
        exact (congrArg Fin.val hval).symm
      rw [hm1, hm2] at hadj
      by_cases hlen1 : α.length = 1
      · apply hne_adj
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        congr 1; omega
      · rcases hadj with h1 | h1 <;> omega
    · apply hne_adj
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
          List.getElem_reverse]
      congr 1; omega

lemma reduces_nil_iff_card_firstBlocks_eq_one {w : List ℕ} (h : IsDOW w) (hne : w ≠ []) :
    Reduces w [] ↔ (firstBlocks h).card = 1 := by
  constructor
  · intro hr
    rcases reduces_nil_iff.mp hr with ⟨α, hαne, hw⟩
    have hcut_eq := cutSet_of_oneStep h hαne hw
    have hcard := card_blockSet_eq_succ_card_cutSet h hne
    rw [card_blockSet_eq_two_mul_firstBlocks, hcut_eq, Finset.card_singleton] at hcard
    omega
  · intro hcard1
    rcases Finset.card_eq_one.mp hcard1 with ⟨p, hp_eq⟩
    have hp_mem : p ∈ firstBlocks h := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hred := reduces_delete_block h hp_mem
    have hfilt_nil : w.filter (fun x => !(w.extract p.1 (p.2 + 1)).contains x) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      suffices hx_in : x ∈ w.extract p.1 (p.2 + 1) by simp [hx_in]
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      rcases exists_isBlock_containing h hi with ⟨a, b, hab, ha1, ha2⟩
      have hab_mem : (a, b) ∈ blockSet h := (mem_blockSet_iff h).mpr hab
      have hp_blk : IsBlock h p.1 p.2 := by
        simp only [firstBlocks, Finset.mem_filter, mem_blockSet_iff] at hp_mem
        exact hp_mem.1
      have hspec := mateBlock_spec h hp_blk
      have h_or : (a, b) = p ∨ (a, b) = mateBlock h p := by
        by_cases hlt : a < (mateBlock h (a, b)).1
        · left
          have hmem : (a, b) ∈ firstBlocks h := by
            simp only [firstBlocks, Finset.mem_filter]; exact ⟨hab_mem, hlt⟩
          rw [hp_eq] at hmem
          exact Finset.mem_singleton.mp hmem
        · right
          have hlt' : (mateBlock h (a, b)).1 < a := by
            have hs := mateBlock_spec h (p := (a, b)) hab
            rcases hs.2.2.1 with h1 | h2
            · have := hab.1; omega
            · have := hs.1.1; omega
          have hmem : mateBlock h (a, b) ∈ firstBlocks h := by
            simp only [firstBlocks, Finset.mem_filter]
            exact ⟨mateBlock_mem h hab_mem, by rw [mateBlock_involutive h hab_mem]; exact hlt'⟩
          rw [hp_eq] at hmem
          have heq := Finset.mem_singleton.mp hmem
          have := congrArg (mateBlock h) heq
          rwa [mateBlock_involutive h hab_mem] at this
      rcases h_or with heq | heq
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        rw [mem_extract_iff_exists_pos hp_blk.2.1]
        exact ⟨i, by omega, by omega, hi, rfl⟩
      · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        have hx_in_q : w[i]'hi ∈ w.extract (mateBlock h p).1 ((mateBlock h p).2 + 1) := by
          rw [mem_extract_iff_exists_pos hspec.1.2.1]
          exact ⟨i, by omega, by omega, hi, rfl⟩
        rcases block_extract_mate_eq h hp_blk with hrep | hret
        · rwa [hrep] at hx_in_q
        · rwa [hret, List.mem_reverse] at hx_in_q
    rwa [hfilt_nil] at hred

/-! ### Helper: internal `PosBonded` inside `α` and `β` of a reduction -/

lemma mate_of_α_in_five {w u α v β z : List ℕ} (h : IsDOW w)
    (hβ : β = α ∨ β = α.reverse) (hw_split : w = u ++ α ++ v ++ β ++ z) :
    ∀ j (hj : j < α.length),
      (mate h ⟨u.length + j, by rw [hw_split]; simp; omega⟩).val =
        if β = α then u.length + α.length + v.length + j
        else u.length + α.length + v.length + (α.length - 1 - j) := by
  have hβlen : β.length = α.length := by rcases hβ with rfl | rfl <;> simp
  intro j hj
  have h1 : w[u.length + j]'(by rw [hw_split]; simp; omega) = α[j]'hj := by
    simpa [hw_split] using getElem_five_α (u := u) (α := α) (v := v) (β := β) (z := z) hj
      (by simp; omega)
  by_cases hrep : β = α
  · simp only [hrep, ↓reduceIte]
    have hlt2 : u.length + α.length + v.length + j < w.length := by
      rw [hw_split, hrep]; simp; omega
    have hfin : (⟨u.length + α.length + v.length + j, hlt2⟩ : Fin w.length) =
        mate h ⟨u.length + j, by rw [hw_split]; simp; omega⟩ := by
      apply eq_mate_of_ne_of_get_eq h
      · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
      · have h2 : w[u.length + α.length + v.length + j]'hlt2 = α[j]'hj := by
          simpa [hw_split, hrep] using getElem_five_β (u := u) (α := α) (v := v) (β := α) (z := z)
            hj (by simp; omega)
        rw [h1, h2]
    exact (congrArg Fin.val hfin).symm
  · have hret : β = α.reverse := hβ.resolve_left hrep
    simp only [hrep, ↓reduceIte]
    have hlt2 : u.length + α.length + v.length + (α.length - 1 - j) < w.length := by
      rw [hw_split, hret]; simp; omega
    have hfin : (⟨u.length + α.length + v.length + (α.length - 1 - j), hlt2⟩ : Fin w.length) =
        mate h ⟨u.length + j, by rw [hw_split]; simp; omega⟩ := by
      apply eq_mate_of_ne_of_get_eq h
      · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
      · have h2 : w[u.length + α.length + v.length + (α.length - 1 - j)]'hlt2 = α[j]'hj := by
          have hb := getElem_five_β (u := u) (α := α) (v := v) (β := α.reverse) (z := z)
            (k := α.length - 1 - j) (by simp; omega) (by simp; omega)
          have hb' : w[u.length + α.length + v.length + (α.length - 1 - j)]'hlt2 =
              α.reverse[α.length - 1 - j]'(by simp; omega) := by
            simpa [hw_split, hret] using hb
          rw [hb', List.getElem_reverse]
          congr 1; omega
        rw [h1, h2]
    exact (congrArg Fin.val hfin).symm

lemma posBonded_α_of_five {w u α v β z : List ℕ} (h : IsDOW w)
    (hβ : β = α ∨ β = α.reverse) (hw_split : w = u ++ α ++ v ++ β ++ z) :
    ∀ k, k + 1 < α.length → PosBonded h (u.length + k) := by
  have hnodup := (isDOW_reduces_decomp h hβ hw_split).1
  have hmate := mate_of_α_in_five h hβ hw_split
  have hβlen : β.length = α.length := by rcases hβ with rfl | rfl <;> simp
  intro k hk
  have hi1 : u.length + k + 1 < w.length := by rw [hw_split]; simp [hβlen]; omega
  refine ⟨hi1, ?_, ?_⟩
  · have hg1 : w[u.length + k]'(by omega) = α[k]'(by omega) := by
      simpa [hw_split] using getElem_five_α (u := u) (α := α) (v := v) (β := β) (z := z)
        (k := k) (by omega) (by simp; omega)
    have hg2 : w[u.length + k + 1]'hi1 = α[k + 1]'hk := by
      have := getElem_five_α (u := u) (α := α) (v := v) (β := β) (z := z)
        (k := k + 1) hk (by simp; omega)
      simpa [hw_split, Nat.add_assoc] using this
    rw [hg1, hg2]
    exact getElem_ne_of_nodup hnodup (by omega) hk (by omega)
  · have hf2 : (⟨u.length + k + 1, hi1⟩ : Fin w.length) =
        ⟨u.length + (k + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hf2, hmate k (by omega), hmate (k + 1) hk]
    split_ifs
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

lemma posBonded_β_of_five {w u α v β z : List ℕ} (h : IsDOW w)
    (hβ : β = α ∨ β = α.reverse) (hw_split : w = u ++ α ++ v ++ β ++ z) :
    ∀ k, k + 1 < α.length → PosBonded h (u.length + α.length + v.length + k) := by
  have hαb := posBonded_α_of_five h hβ hw_split
  have hmate := mate_of_α_in_five h hβ hw_split
  intro k hk
  by_cases hrep : β = α
  · have hpm := posBonded_mate h (hαb k hk)
    convert hpm using 1
    have hf2 : (⟨u.length + k + 1, by have := (hαb k hk).1; omega⟩ : Fin w.length) =
        ⟨u.length + (k + 1), by have := (hαb k hk).1; omega⟩ := Fin.ext (by dsimp; omega)
    rw [hf2, hmate k (by omega), hmate (k + 1) hk]
    simp only [hrep, ↓reduceIte]
    omega
  · have hpm := posBonded_mate h (hαb (α.length - 2 - k) (by omega))
    convert hpm using 1
    have hf2 : (⟨u.length + (α.length - 2 - k) + 1, by have := (hαb (α.length - 2 - k) (by omega)).1; omega⟩ : Fin w.length) =
        ⟨u.length + (α.length - 1 - k), by have := (hαb (α.length - 2 - k) (by omega)).1; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hf2, hmate (α.length - 2 - k) (by omega), hmate (α.length - 1 - k) (by omega)]
    simp only [hrep, ↓reduceIte]
    omega

/-! ### Lemma 2: Whole-component deletion -/

lemma pi_eq_two_iff_exists_block_deletion {w : List ℕ} (h : IsDOW w) (hm : 2 ≤ (firstBlocks h).card) :
    PI w = 2 ↔
    ∃ p ∈ firstBlocks h,
      Reduces (w.filter (fun x => !(w.extract p.1 (p.2 + 1)).contains x)) [] := by
  have hne : w ≠ [] := by
    intro hnil
    subst hnil
    have hemp : firstBlocks h = ∅ := by
      ext p
      simp [firstBlocks, mem_blockSet_iff, IsBlock]
    rw [hemp] at hm
    simp at hm
  rw [pi_eq_two_iff]
  constructor
  · rintro ⟨_, _, w', hred1, hred2⟩
    rcases hred1 with ⟨u, α, v, z, hαne, hw_eq, rfl⟩
    have hex_β : ∃ β, (β = α ∨ β = α.reverse) ∧ w = u ++ α ++ v ++ β ++ z := by
      rcases hw_eq with h1 | h1
      · exact ⟨α, Or.inl rfl, h1⟩
      · exact ⟨α.reverse, Or.inr rfl, h1⟩
    rcases hex_β with ⟨β, hβ, hw_split⟩
    have hdecomp := isDOW_reduces_decomp h hβ hw_split
    have hαpos : 0 < α.length := List.length_pos_iff.mpr hαne
    have hu_lt : u.length < w.length := by rw [hw_split]; simp; omega
    have hα_bonded := posBonded_α_of_five h hβ hw_split
    rcases exists_isBlock_containing h hu_lt with ⟨a, b, hab, ha_le, hb_ge⟩
    have hα_in_ab : u.length + α.length - 1 ≤ b := by
      by_contra hlt
      have hb_lt : b < u.length + α.length - 1 := by omega
      have hpb : PosBonded h b := by
        have := hα_bonded (b - u.length) (by omega)
        have hidx : u.length + (b - u.length) = b := by omega
        rwa [hidx] at this
      rcases hab.2.2.2.1 with hbend | hnb
      · have := hpb.1; omega
      · exact hnb hpb
    have hab_mem : (a, b) ∈ blockSet h := (mem_blockSet_iff h).mpr hab
    have hex_p : ∃ p ∈ firstBlocks h, ∀ x ∈ α, x ∈ w.extract p.1 (p.2 + 1) := by
      have hsub_ab : ∀ x ∈ α, x ∈ w.extract a (b + 1) := by
        intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
        rw [mem_extract_iff_exists_pos hab.2.1]
        refine ⟨u.length + j, by omega, by omega, by rw [hw_split]; simp; omega, ?_⟩
        simpa [hw_split] using getElem_five_α (u := u) (α := α) (v := v) (β := β) (z := z)
          hj (by simp; omega)
      by_cases hlt : a < (mateBlock h (a, b)).1
      · exact ⟨(a, b), by simp only [firstBlocks, Finset.mem_filter]; exact ⟨hab_mem, hlt⟩, hsub_ab⟩
      · refine ⟨mateBlock h (a, b), ?_, ?_⟩
        · simp only [firstBlocks, Finset.mem_filter]
          refine ⟨mateBlock_mem h hab_mem, ?_⟩
          rw [mateBlock_involutive h hab_mem]
          have hs := mateBlock_spec h (p := (a, b)) hab
          rcases hs.2.2.1 with h1 | h2
          · have := hab.1; omega
          · have := hs.1.1; omega
        · intro x hx
          have hxab := hsub_ab x hx
          rcases block_extract_mate_eq h (p := (a, b)) hab with hrep | hret
          · rwa [hrep]
          · rwa [hret, List.mem_reverse]
    rcases hex_p with ⟨p, hp_mem, hα_sub⟩
    refine ⟨p, hp_mem, ?_⟩
    have hfilt_eq : w.filter (fun x => !(w.extract p.1 (p.2 + 1)).contains x) =
        (u ++ v ++ z).filter (fun x => !(w.extract p.1 (p.2 + 1)).contains x) := by
      rw [hdecomp.2.2.1, List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hx : x ∈ w.extract p.1 (p.2 + 1)
      · simp [hx]
      · have hxnotα : x ∉ α := fun hxa => hx (hα_sub x hxa)
        simp [hx, hxnotα]
    rw [hfilt_eq]
    apply reduces_nil_filter hred2
    rw [← hfilt_eq]
    have hother : ∃ p' ∈ firstBlocks h, p' ≠ p := by
      by_contra hno
      push Not at hno
      have hsub : firstBlocks h ⊆ {p} := fun q hq => Finset.mem_singleton.mpr (hno q hq)
      have hle := Finset.card_le_card hsub
      simp at hle
      omega
    rcases hother with ⟨p', hp'_mem, hp'_ne⟩
    intro hnil
    have hp'_blk : IsBlock h p'.1 p'.2 := by
      simp only [firstBlocks, Finset.mem_filter, mem_blockSet_iff] at hp'_mem; exact hp'_mem.1
    have hp_blk : IsBlock h p.1 p.2 := by
      simp only [firstBlocks, Finset.mem_filter, mem_blockSet_iff] at hp_mem; exact hp_mem.1
    have hp'_lt : p'.1 < w.length := by have := hp'_blk.1; have := hp'_blk.2.1; omega
    have hsym_mem : w[p'.1]'hp'_lt ∈ w := List.getElem_mem hp'_lt
    have hsym_in_p : w[p'.1]'hp'_lt ∈ w.extract p.1 (p.2 + 1) := by
      have := (List.filter_eq_nil_iff.mp hnil) (w[p'.1]'hp'_lt) hsym_mem
      simpa using this
    rcases (mem_extract_iff_exists_pos hp_blk.2.1).mp hsym_in_p with ⟨i, hi1, hi2, hilt, heq⟩
    have hget_or := (get_eq_iff_eq_or_eq_mate h ⟨p'.1, hp'_lt⟩ ⟨i, hilt⟩).mp heq
    rcases hget_or with hfi | hfm
    · have hi_eq : i = p'.1 := congrArg Fin.val hfi
      have huniq := isBlock_unique_of_mem hp_blk hp'_blk ⟨by omega, by omega⟩ ⟨le_refl _, hp'_blk.1⟩
      exact hp'_ne (Prod.ext huniq.1 huniq.2).symm
    · have hs' := mateBlock_spec h hp'_blk
      have hi_eq : i = (mate h ⟨p'.1, hp'_lt⟩).val := congrArg Fin.val hfm
      have hi_in_mq : (mateBlock h p').1 ≤ i ∧ i ≤ (mateBlock h p').2 := by
        rcases hs'.2.2.2 with hrep | hret
        · have h0 := hrep 0 (Nat.zero_le _)
          simp only [Nat.add_zero] at h0
          have hq1 := hs'.1.1
          exact ⟨by omega, by omega⟩
        · have h0 := hret 0 (Nat.zero_le _)
          simp only [Nat.add_zero, Nat.sub_zero] at h0
          have hq1 := hs'.1.1
          exact ⟨by omega, by omega⟩
      have huniq := isBlock_unique_of_mem hp_blk hs'.1 ⟨hi1, hi2⟩ hi_in_mq
      have hp_eq_mq : p = mateBlock h p' := Prod.ext huniq.1 huniq.2
      simp only [firstBlocks, Finset.mem_filter] at hp_mem hp'_mem
      rw [hp_eq_mq, mateBlock_involutive h hp'_mem.1] at hp_mem
      omega
  · rintro ⟨p, hp_mem, hred2⟩
    refine ⟨hne, ?_, _, reduces_delete_block h hp_mem, hred2⟩
    rw [reduces_nil_iff_card_firstBlocks_eq_one h hne]
    omega

/-! ### Lemma 3: Four-component bound (`(firstBlocks h).card ≤ 4` whenever `PI w = 2`) -/

lemma card_firstBlocks_le_four_of_pi_two {w : List ℕ} (h : IsDOW w) (hpi : PI w = 2) :
    (firstBlocks h).card ≤ 4 := by
  rcases pi_eq_two_iff.mp hpi with ⟨hne, _, w', hred1, hred2⟩
  rcases hred1 with ⟨u, α, v, z, hαne, hw_eq, rfl⟩
  have hex_β : ∃ β, (β = α ∨ β = α.reverse) ∧ w = u ++ α ++ v ++ β ++ z := by
    rcases hw_eq with h1 | h1
    · exact ⟨α, Or.inl rfl, h1⟩
    · exact ⟨α.reverse, Or.inr rfl, h1⟩
  rcases hex_β with ⟨β, hβ, hw_split⟩
  have hdecomp := isDOW_reduces_decomp h hβ hw_split
  have hw'_dow : IsDOW (u ++ v ++ z) := hdecomp.2.2.2
  rcases reduces_nil_iff.mp hred2 with ⟨γ, hγne, hw'_eq⟩
  have hγpos : 0 < γ.length := List.length_pos_iff.mpr hγne
  have hw'_len : (u ++ v ++ z).length = 2 * γ.length := by
    rcases hw'_eq with h1 | h1 <;> rw [h1] <;> simp [two_mul]
  have hβlen : β.length = α.length := by rcases hβ with rfl | rfl <;> simp
  have hαpos : 0 < α.length := List.length_pos_iff.mpr hαne
  have hw_len : w.length = u.length + α.length + v.length + α.length + z.length := by
    rw [hw_split]; simp [hβlen]; omega
  let g : ℕ → ℕ := fun q =>
    if q < u.length then q
    else if q < u.length + v.length then q + α.length
    else q + 2 * α.length
  have hg_lt : ∀ q < (u ++ v ++ z).length, g q < w.length := by
    intro q hq
    simp only [List.length_append] at hq
    dsimp only [g]
    split_ifs <;> omega
  have hg_get : ∀ q (hq : q < (u ++ v ++ z).length),
      w[g q]'(hg_lt q hq) = (u ++ v ++ z)[q]'hq := by
    intro q hq
    simp only [List.length_append] at hq
    dsimp only [g]
    split_ifs with h1 h2
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
      simpa [hw_split] using getElem_five_u (u := u) (α := α) (v := v) (β := β) (z := z) h1
        (by simp; omega)
    · have hq1 : u.length ≤ q := by omega
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right hq1]
      have hv := getElem_five_v (u := u) (α := α) (v := v) (β := β) (z := z)
        (k := q - u.length) (by omega) (by simp; omega)
      have hidx : u.length + α.length + (q - u.length) = q + α.length := by omega
      simpa [hw_split, hidx] using hv
    · have hq2 : u.length + v.length ≤ q := by omega
      rw [List.getElem_append_right (by simp; omega)]
      have hz := getElem_five_z (u := u) (α := α) (v := v) (β := β) (z := z)
        (k := q - (u.length + v.length)) (by omega) (by simp [hβlen]; omega)
      have hidx : u.length + α.length + v.length + β.length + (q - (u.length + v.length)) =
          q + 2 * α.length := by omega
      have hidx' : q - (u ++ v).length = q - (u.length + v.length) := by simp
      simpa [hw_split, hidx, hidx'] using hz
  have hg_inj : ∀ q₁ q₂, g q₁ = g q₂ → q₁ = q₂ := by
    intro q₁ q₂ heq
    dsimp only [g] at heq
    split_ifs at heq <;> omega
  have hg_mate : ∀ q (hq : q < (u ++ v ++ z).length),
      (mate h ⟨g q, hg_lt q hq⟩).val = g (mate hw'_dow ⟨q, hq⟩).val := by
    intro q hq
    set q' := mate hw'_dow ⟨q, hq⟩
    have hfin : (⟨g q'.val, hg_lt q'.val q'.isLt⟩ : Fin w.length) =
        mate h ⟨g q, hg_lt q hq⟩ := by
      apply eq_mate_of_ne_of_get_eq h
      · intro heq
        have hqeq := hg_inj q'.val q (congrArg Fin.val heq)
        exact mate_ne hw'_dow ⟨q, hq⟩ (Fin.ext hqeq)
      · rw [hg_get q'.val q'.isLt, hg_get q hq]
        exact mate_get hw'_dow ⟨q, hq⟩
    exact (congrArg Fin.val hfin).symm
  have hα_bonded := posBonded_α_of_five h hβ hw_split
  have hβ_bonded := posBonded_β_of_five h hβ hw_split
  have hw'_cut := cutSet_of_oneStep hw'_dow hγne hw'_eq
  have hw'_bonded : ∀ q, q + 1 < (u ++ v ++ z).length → q ≠ γ.length - 1 → PosBonded hw'_dow q := by
    intro q hq hne_mid
    by_contra hnb
    have hq_in : q ∈ cutSet hw'_dow := (mem_cutSet_iff hw'_dow).mpr ⟨hq, hnb⟩
    rw [hw'_cut, Finset.mem_singleton] at hq_in
    exact hne_mid hq_in
  let sepMap : ℕ → ℕ := fun j' =>
    if hj' : j' + 1 < (u ++ v ++ z).length then
      g (min (mate hw'_dow ⟨j', by omega⟩).val (mate hw'_dow ⟨j' + 1, hj'⟩).val)
    else 0
  let cover : Finset ℕ :=
    { u.length - 1,
      u.length + α.length - 1,
      u.length + α.length + v.length - 1,
      u.length + α.length + v.length + α.length - 1,
      g (γ.length - 1),
      sepMap (u.length - 1),
      sepMap (u.length + v.length - 1) }
  have hsub : cutSet h ⊆ cover := by
    intro i hi
    rw [mem_cutSet_iff] at hi
    rcases hi with ⟨hi_lt, hnb⟩
    by_cases hb1 : i = u.length - 1 ∨ i = u.length + α.length - 1 ∨
        i = u.length + α.length + v.length - 1 ∨ i = u.length + α.length + v.length + α.length - 1
    · simp only [cover, Finset.mem_insert, Finset.mem_singleton]
      rcases hb1 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    push Not at hb1
    rcases hb1 with ⟨hb1, hb2, hb3, hb4⟩
    have hnot_α : ¬ (u.length ≤ i ∧ i + 1 < u.length + α.length) := by
      rintro ⟨h1, h2⟩
      apply hnb
      have := hα_bonded (i - u.length) (by omega)
      have hidx : u.length + (i - u.length) = i := by omega
      rwa [hidx] at this
    have hnot_β : ¬ (u.length + α.length + v.length ≤ i ∧
        i + 1 < u.length + α.length + v.length + α.length) := by
      rintro ⟨h1, h2⟩
      apply hnb
      have := hβ_bonded (i - (u.length + α.length + v.length)) (by omega)
      have hidx : u.length + α.length + v.length + (i - (u.length + α.length + v.length)) = i := by omega
      rwa [hidx] at this
    have hex_q : ∃ q, q + 1 < (u ++ v ++ z).length ∧ g q = i ∧ g (q + 1) = i + 1 := by
      by_cases hu : i + 1 < u.length
      · refine ⟨i, by simp; omega, ?_, ?_⟩ <;> (dsimp only [g]; split_ifs <;> omega)
      · by_cases hv : u.length + α.length ≤ i ∧ i + 1 < u.length + α.length + v.length
        · refine ⟨i - α.length, by simp; omega, ?_, ?_⟩ <;> (dsimp only [g]; split_ifs <;> omega)
        · have hz : u.length + α.length + v.length + α.length ≤ i := by omega
          refine ⟨i - 2 * α.length, by simp; omega, ?_, ?_⟩ <;> (dsimp only [g]; split_ifs <;> omega)
    rcases hex_q with ⟨q, hq_lt, hgq, hgq1⟩
    by_cases hmid : q = γ.length - 1
    · subst hmid
      simp only [cover, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hgq.symm))))
    · have hpb' := hw'_bonded q hq_lt hmid
      set m1 := (mate hw'_dow ⟨q, by omega⟩).val
      set m2 := (mate hw'_dow ⟨q + 1, hq_lt⟩).val
      have hadj' : IsAdj m1 m2 := hpb'.2.2
      set j' := min m1 m2
      have hj'_max : j' + 1 = max m1 m2 := isAdj_min_max hadj'
      have hj'_lt : j' + 1 < (u ++ v ++ z).length := by
        rw [hj'_max]
        exact max_lt (mate hw'_dow ⟨q, by omega⟩).isLt (mate hw'_dow ⟨q + 1, hq_lt⟩).isLt
      have hg_not_adj : g (j' + 1) ≠ g j' + 1 := by
        intro hgad
        apply hnb
        refine ⟨hi_lt, ?_, ?_⟩
        · have h1 : w[i]'(by omega) = (u ++ v ++ z)[q]'(by omega) := by
            have := hg_get q (by omega); simpa [hgq] using this
          have h2 : w[i + 1]'hi_lt = (u ++ v ++ z)[q + 1]'hq_lt := by
            have := hg_get (q + 1) hq_lt; simpa [hgq1] using this
          rw [h1, h2]
          exact hpb'.2.1
        · have hmi : (mate h ⟨i, by omega⟩).val = g m1 := by
            have := hg_mate q (by omega); simpa [hgq, m1] using this
          have hmi1 : (mate h ⟨i + 1, hi_lt⟩).val = g m2 := by
            have := hg_mate (q + 1) hq_lt; simpa [hgq1, m2] using this
          rw [hmi, hmi1]
          rcases hadj' with h1 | h1
          · have hm1 : m1 = j' := by omega
            have hm2 : m2 = j' + 1 := by omega
            rw [hm1, hm2]
            exact Or.inl hgad.symm
          · have hm2 : m2 = j' := by omega
            have hm1 : m1 = j' + 1 := by omega
            rw [hm1, hm2]
            exact Or.inr hgad.symm
      have hj'_cases : j' = u.length - 1 ∨ j' = u.length + v.length - 1 := by
        dsimp only [g] at hg_not_adj
        split_ifs at hg_not_adj <;> omega
      have hsep_eq : sepMap j' = i := by
        dsimp only [sepMap]
        rw [dif_pos hj'_lt]
        have hmin_eq : min (mate hw'_dow ⟨j', by omega⟩).val (mate hw'_dow ⟨j' + 1, hj'_lt⟩).val = q := by
          rcases hadj' with h1 | h1
          · have hf1 : (⟨j', by omega⟩ : Fin (u ++ v ++ z).length) = mate hw'_dow ⟨q, by omega⟩ :=
              Fin.ext (by dsimp [j', m1, m2]; omega)
            have hf2 : (⟨j' + 1, hj'_lt⟩ : Fin (u ++ v ++ z).length) = mate hw'_dow ⟨q + 1, hq_lt⟩ :=
              Fin.ext (by dsimp [j', m1, m2]; omega)
            rw [hf1, hf2, mate_involutive, mate_involutive]
            simp
          · have hf1 : (⟨j', by omega⟩ : Fin (u ++ v ++ z).length) = mate hw'_dow ⟨q + 1, hq_lt⟩ :=
              Fin.ext (by dsimp [j', m1, m2]; omega)
            have hf2 : (⟨j' + 1, hj'_lt⟩ : Fin (u ++ v ++ z).length) = mate hw'_dow ⟨q, by omega⟩ :=
              Fin.ext (by dsimp [j', m1, m2]; omega)
            rw [hf1, hf2, mate_involutive, mate_involutive]
            simp
        rw [hmin_eq, hgq]
      simp only [cover, Finset.mem_insert, Finset.mem_singleton]
      rcases hj'_cases with h1 | h2
      · rw [h1] at hsep_eq
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsep_eq.symm)))))
      · rw [h2] at hsep_eq
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hsep_eq.symm)))))
  have hcover_card : cover.card ≤ 7 := by
    dsimp only [cover]
    calc _ ≤ _ + 1 := Finset.card_insert_le _ _
      _ ≤ _ + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ ≤ _ + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _
      _ ≤ _ + 1 + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ _ + 1 + 1 + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ ≤ _ + 1 + 1 + 1 + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
      _ = 7 := by simp
  have hcut_le : (cutSet h).card ≤ 7 := le_trans (Finset.card_le_card hsub) hcover_card
  have hblk_card := card_blockSet_eq_succ_card_cutSet h hne
  rw [card_blockSet_eq_two_mul_firstBlocks] at hblk_card
  omega

end DOWProof


/-! === Begin Part3a_Expand.lean === -/


namespace DOWProof

/-! ### Part 3a: Length vectors, `expandLex`, Lemma 4 (no external bonds), and Lemma 5 (one-step deletion) -/

lemma list_idxOf_le_of_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.idxOf (l[i]'hi) ≤ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.getElem_cons_succ]
      by_cases h : a = t[i']'(by simpa using hi)
      · rw [h, List.idxOf_cons_self]; exact Nat.zero_le _
      · rw [List.idxOf_cons_ne _ h]
        exact Nat.succ_le_succ (ih (by simpa using hi))

lemma list_getD_eq_getElem {l : List ℕ} {i d : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

lemma typeAt_lt_three {m : ℕ} {t : List ℕ} (ht : t ∈ genTypes m) {x : ℕ}
    (hx1 : 1 ≤ x) (hx2 : x ≤ m) : typeAt t x < 3 := by
  have ht_spec := mem_genTypes_iff.mp ht
  unfold typeAt
  have hlt : x - 1 < t.length := by omega
  rw [list_getD_eq_getElem hlt]
  exact ht_spec.2 _ (List.getElem_mem hlt)

/-- Valid length assignments `l : Fin m → ℕ` for type vector `t` and total size `n`. -/
def ValidLengths (m : ℕ) (t : List ℕ) (n : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset (fun _ : Fin m => Finset.range (n + 1))).filter (fun l =>
    (∀ c : Fin m, (t.getD c.val 0 = 0 → l c = 1) ∧ (t.getD c.val 0 ≠ 0 → 2 ≤ l c)) ∧
    (∑ c : Fin m, l c) = n)

lemma mem_validLengths_iff {m : ℕ} {t : List ℕ} {n : ℕ} {l : Fin m → ℕ} :
    l ∈ ValidLengths m t n ↔
    (∀ c : Fin m, (t.getD c.val 0 = 0 → l c = 1) ∧ (t.getD c.val 0 ≠ 0 → 2 ≤ l c)) ∧
    (∑ c : Fin m, l c) = n := by
  simp only [ValidLengths, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  rintro ⟨_, hsum⟩ c
  have hle : l c ≤ ∑ c' : Fin m, l c' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  omega

lemma validLengths_pos {m : ℕ} {t : List ℕ} {n : ℕ} {l : Fin m → ℕ}
    (hl : l ∈ ValidLengths m t n) (c : Fin m) : 1 ≤ l c := by
  have hc := (mem_validLengths_iff.mp hl).1 c
  by_cases h0 : t.getD c.val 0 = 0
  · rw [hc.1 h0]
  · have := hc.2 h0; omega

lemma validLengths_sum {m : ℕ} {t : List ℕ} {n : ℕ} {l : Fin m → ℕ}
    (hl : l ∈ ValidLengths m t n) : (∑ c : Fin m, l c) = n :=
  (mem_validLengths_iff.mp hl).2

/-- Starting symbol value (1-based) of component `k` under length vector `l`. -/
def compOffsetNat (m : ℕ) (l : Fin m → ℕ) (k : ℕ) : ℕ :=
  1 + ∑ c : Fin m with c.val < k, l c

lemma compOffsetNat_zero (m : ℕ) (l : Fin m → ℕ) : compOffsetNat m l 0 = 1 := by
  simp [compOffsetNat]

lemma compOffsetNat_succ (m : ℕ) (l : Fin m → ℕ) (c : Fin m) :
    compOffsetNat m l (c.val + 1) = compOffsetNat m l c.val + l c := by
  unfold compOffsetNat
  have hset : (Finset.univ.filter (fun c' : Fin m => c'.val < c.val + 1)) =
      insert c (Finset.univ.filter (fun c' : Fin m => c'.val < c.val)) := by
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases heq : c'.val = c.val
      · left; exact Fin.ext heq
      · right; omega
    · rintro (rfl | h) <;> omega
  have hnot : c ∉ Finset.univ.filter (fun c' : Fin m => c'.val < c.val) := by simp
  rw [hset, Finset.sum_insert hnot]
  omega

lemma compOffsetNat_m (m : ℕ) (l : Fin m → ℕ) :
    compOffsetNat m l m = 1 + ∑ c : Fin m, l c := by
  unfold compOffsetNat
  congr 1
  apply Finset.sum_congr
  · ext c; simp
  · intro _ _; rfl

lemma compOffsetNat_mono (m : ℕ) (l : Fin m → ℕ) {a b : ℕ} (hab : a ≤ b) :
    compOffsetNat m l a ≤ compOffsetNat m l b := by
  unfold compOffsetNat
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum_of_subset
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  omega

lemma compOffsetNat_add_le {m : ℕ} {l : Fin m → ℕ} {c₁ c₂ : Fin m} (h : c₁.val < c₂.val) :
    compOffsetNat m l c₁.val + l c₁ ≤ compOffsetNat m l c₂.val := by
  rw [← compOffsetNat_succ]
  exact compOffsetNat_mono m l (by omega)

lemma exists_unique_comp_of_symbol {m n : ℕ} {l : Fin m → ℕ}
    (hsum : (∑ c : Fin m, l c) = n) {v : ℕ} (hv1 : 1 ≤ v) (hv2 : v ≤ n) :
    ∃ c : Fin m, compOffsetNat m l c.val ≤ v ∧ v < compOffsetNat m l c.val + l c := by
  have hlt : v < compOffsetNat m l m := by rw [compOffsetNat_m, hsum]; omega
  have hex : ∀ k ≤ m, v < compOffsetNat m l k →
      ∃ c : Fin m, c.val < k ∧ compOffsetNat m l c.val ≤ v ∧ v < compOffsetNat m l c.val + l c := by
    intro k
    induction k with
    | zero =>
      intro _ hlt0
      rw [compOffsetNat_zero] at hlt0
      omega
    | succ k ih =>
      intro hkm hlt'
      by_cases hlt_prev : v < compOffsetNat m l k
      · rcases ih (by omega) hlt_prev with ⟨c, hck, h1, h2⟩
        exact ⟨c, by omega, h1, h2⟩
      · refine ⟨⟨k, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
        dsimp only
        rw [← compOffsetNat_succ m l ⟨k, by omega⟩]
        exact hlt'
  rcases hex m (le_refl _) hlt with ⟨c, _, h1, h2⟩
  exact ⟨c, h1, h2⟩

lemma comp_eq_of_mem_range {m : ℕ} {l : Fin m → ℕ} {c₁ c₂ : Fin m} {v : ℕ}
    (h1 : compOffsetNat m l c₁.val ≤ v ∧ v < compOffsetNat m l c₁.val + l c₁)
    (h2 : compOffsetNat m l c₂.val ≤ v ∧ v < compOffsetNat m l c₂.val + l c₂) :
    c₁ = c₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (fun heq => hne (Fin.ext heq)) with hlt | hgt
  · have := compOffsetNat_add_le (l := l) hlt; omega
  · have := compOffsetNat_add_le (l := l) hgt; omega

/-! ### Properties of `tagOccs` -/

lemma tagOccsAux_length (seen xs : List ℕ) : (tagOccsAux seen xs).length = xs.length := by
  induction xs generalizing seen with
  | nil => simp [tagOccsAux]
  | cons x xs ih => simp [tagOccsAux, ih]

lemma tagOccs_length (s : List ℕ) : (tagOccs s).length = s.length :=
  tagOccsAux_length [] s

lemma tagOccsAux_getElem (seen xs : List ℕ) (j : ℕ) (hj : j < xs.length) :
    (tagOccsAux seen xs)[j]'(by rw [tagOccsAux_length]; exact hj) =
    (xs[j]'hj, (seen.contains (xs[j]'hj)) || ((xs.take j).contains (xs[j]'hj))) := by
  induction xs generalizing seen j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      simp [tagOccsAux]
    | succ j' =>
      simp only [tagOccsAux, List.getElem_cons_succ]
      rw [ih (x :: seen) j' (by simpa using hj)]
      congr 1
      simp only [List.take_succ_cons, List.contains_cons, Bool.or_assoc]
      cases seen.contains (xs[j']'(by simpa using hj)) <;>
        cases (xs[j']'(by simpa using hj) == x) <;>
        cases (xs.take j').contains (xs[j']'(by simpa using hj)) <;> rfl

lemma tagOccs_getElem (s : List ℕ) (j : ℕ) (hj : j < s.length) :
    (tagOccs s)[j]'(by rw [tagOccs_length]; exact hj) =
    (s[j]'hj, (s.take j).contains (s[j]'hj)) := by
  simpa [tagOccs] using tagOccsAux_getElem [] s j hj

lemma tagOccs_getElem_snd_of_isDOW {s : List ℕ} (hs : IsDOW s) (j : ℕ) (hj : j < s.length) :
    ((tagOccs s)[j]'(by rw [tagOccs_length]; exact hj)).2 =
    decide ((mate hs ⟨j, hj⟩).val < j) := by
  rw [tagOccs_getElem]
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, decide_eq_true_eq]
  constructor
  · intro hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, heq⟩
    simp only [List.length_take] at hi
    have hilt : i < s.length := by omega
    rw [List.getElem_take] at heq
    have hne : (⟨i, hilt⟩ : Fin s.length) ≠ ⟨j, hj⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hm := eq_mate_of_ne_of_get_eq hs hne heq
    have hval := congrArg Fin.val hm
    dsimp at hval
    omega
  · intro hlt
    rw [List.mem_iff_getElem]
    refine ⟨(mate hs ⟨j, hj⟩).val, by simp; omega, ?_⟩
    rw [List.getElem_take]
    exact mate_get hs ⟨j, hj⟩

/-! ### Generic `flatMap` indexing helpers -/

def pieceLen {α β : Type*} (xs : List α) (f : α → List β) (j : ℕ) : ℕ :=
  if hj : j < xs.length then (f (xs[j]'hj)).length else 0

lemma flatMap_length_eq_sum_pieceLen {α β : Type*} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = ∑ j ∈ Finset.range xs.length, pieceLen xs f j := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    rw [Finset.sum_range_succ']
    have h0 : pieceLen (a :: t) f 0 = (f a).length := by simp [pieceLen]
    have hshift : ∑ k ∈ Finset.range t.length, pieceLen (a :: t) f (k + 1) =
        ∑ k ∈ Finset.range t.length, pieceLen t f k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkt : k < t.length := Finset.mem_range.mp hk
      simp [pieceLen, hkt]
    rw [h0, hshift, Nat.add_comm]

lemma flatMap_getElem_at {α β : Type*} (xs : List α) (f : α → List β)
    (j : ℕ) (hj : j < xs.length) (k : ℕ) (hk : k < (f (xs[j]'hj)).length)
    (hlt : (∑ i ∈ Finset.range j, pieceLen xs f i) + k < (xs.flatMap f).length) :
    (xs.flatMap f)[(∑ i ∈ Finset.range j, pieceLen xs f i) + k]'hlt = (f (xs[j]'hj))[k]'hk := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    cases j with
    | zero =>
      simp only [List.flatMap_cons, List.getElem_cons_zero] at hk hlt ⊢
      have hidx : (∑ i ∈ Finset.range 0, pieceLen (a :: t) f i) + k = k := by simp
      have heq : (f a ++ t.flatMap f)[(∑ i ∈ Finset.range 0, pieceLen (a :: t) f i) + k]'hlt =
          (f a ++ t.flatMap f)[k]'(hidx ▸ hlt) := by congr 1
      rw [heq, List.getElem_append_left hk]
    | succ j' =>
      simp only [List.flatMap_cons]
      have hsum : ∑ i ∈ Finset.range (j' + 1), pieceLen (a :: t) f i =
          (f a).length + ∑ i ∈ Finset.range j', pieceLen t f i := by
        rw [Finset.sum_range_succ', Nat.add_comm]
        have h0 : pieceLen (a :: t) f 0 = (f a).length := by simp [pieceLen]
        rw [h0]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hit : i < t.length := by
          have := Finset.mem_range.mp hi
          simp only [List.length_cons] at hj
          omega
        simp [pieceLen, hit]
      rw [List.getElem_append_right (by rw [hsum]; omega)]
      have hj' : j' < t.length := by simpa using hj
      have hk' : k < (f (t[j']'hj')).length := hk
      have hlt' : (∑ i ∈ Finset.range j', pieceLen t f i) + k < (t.flatMap f).length := by
        rw [flatMap_length_eq_sum_pieceLen]
        have hsub : ∑ i ∈ Finset.range j', pieceLen t f i + pieceLen t f j' ≤
            ∑ i ∈ Finset.range t.length, pieceLen t f i := by
          rw [← Finset.sum_range_succ]
          exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        have hpj : pieceLen t f j' = (f (t[j']'hj')).length := by simp [pieceLen, hj']
        omega
      have hidx : (∑ i ∈ Finset.range (j' + 1), pieceLen (a :: t) f i) + k - (f a).length =
          (∑ i ∈ Finset.range j', pieceLen t f i) + k := by omega
      simpa [hidx] using ih j' hj' hk' hlt'

/-! ### `blockWord`, `expandLex`, `occLen`, and `blkStart` -/

def blockWord (m : ℕ) (t : List ℕ) (l : Fin m → ℕ) (x : ℕ) (isSec : Bool) : List ℕ :=
  if hx : 1 ≤ x ∧ x ≤ m then
    let c : Fin m := ⟨x - 1, by omega⟩
    let base := List.range' (compOffsetNat m l c.val) (l c)
    if isSec && typeAt t x == 2 then base.reverse else base
  else []

def expandLex (m : ℕ) (s t : List ℕ) (l : Fin m → ℕ) : List ℕ :=
  (tagOccs s).flatMap (fun p => blockWord m t l p.1 p.2)

def occLen (m : ℕ) (s : List ℕ) (l : Fin m → ℕ) (j : ℕ) : ℕ :=
  if hj : j < s.length then
    if hx : 1 ≤ s[j]'hj ∧ s[j]'hj ≤ m then l ⟨s[j]'hj - 1, by omega⟩ else 0
  else 0

def blkStart (m : ℕ) (s : List ℕ) (l : Fin m → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, occLen m s l i

lemma blockWord_length (m : ℕ) (t : List ℕ) (l : Fin m → ℕ) (x : ℕ) (isSec : Bool)
    (hx : 1 ≤ x ∧ x ≤ m) :
    (blockWord m t l x isSec).length = l ⟨x - 1, by omega⟩ := by
  unfold blockWord
  rw [dif_pos hx]
  split_ifs <;> simp

lemma pieceLen_expandLex_eq_occLen (m : ℕ) (s t : List ℕ) (l : Fin m → ℕ) (j : ℕ) :
    pieceLen (tagOccs s) (fun p => blockWord m t l p.1 p.2) j = occLen m s l j := by
  unfold pieceLen occLen
  by_cases hj : j < s.length
  · have hj' : j < (tagOccs s).length := by rw [tagOccs_length]; exact hj
    rw [dif_pos hj', dif_pos hj, tagOccs_getElem s j hj]
    dsimp only
    unfold blockWord
    by_cases hx : 1 ≤ s[j]'hj ∧ s[j]'hj ≤ m
    · rw [dif_pos hx, dif_pos hx]
      split_ifs <;> simp
    · rw [dif_neg hx, dif_neg hx]
      simp
  · have hj' : ¬ j < (tagOccs s).length := by rw [tagOccs_length]; exact hj
    rw [dif_neg hj', dif_neg hj]

lemma blkStart_zero (m : ℕ) (s : List ℕ) (l : Fin m → ℕ) : blkStart m s l 0 = 0 := by
  simp [blkStart]

lemma blkStart_succ (m : ℕ) (s : List ℕ) (l : Fin m → ℕ) (j : ℕ) :
    blkStart m s l (j + 1) = blkStart m s l j + occLen m s l j := by
  simp [blkStart, Finset.sum_range_succ]

lemma blkStart_mono (m : ℕ) (s : List ℕ) (l : Fin m → ℕ) {a b : ℕ} (hab : a ≤ b) :
    blkStart m s l a ≤ blkStart m s l b := by
  unfold blkStart
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

lemma occLen_eq_of_isLeximinDOW {m : ℕ} {s : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s) {j : ℕ} (hj : j < s.length) :
    occLen m s l j = l ⟨s[j]'hj - 1, by have := (hs.2.1 _).mp (List.getElem_mem hj); omega⟩ := by
  have hx : 1 ≤ s[j]'hj ∧ s[j]'hj ≤ m := (hs.2.1 _).mp (List.getElem_mem hj)
  unfold occLen
  rw [dif_pos hj, dif_pos hx]

lemma occLen_pos {m n : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s) (hl : l ∈ ValidLengths m t n) {j : ℕ} (hj : j < s.length) :
    1 ≤ occLen m s l j := by
  rw [occLen_eq_of_isLeximinDOW hs hj]
  exact validLengths_pos hl _

lemma blkStart_strictMono {m n : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s) (hl : l ∈ ValidLengths m t n)
    {a b : ℕ} (hab : a < b) (hb : b ≤ s.length) :
    blkStart m s l a < blkStart m s l b := by
  have h1 : blkStart m s l a < blkStart m s l (a + 1) := by
    rw [blkStart_succ]
    have := occLen_pos hs hl (j := a) (by omega)
    omega
  exact lt_of_lt_of_le h1 (blkStart_mono m s l (by omega))

lemma expandLex_length_eq_blkStart (m : ℕ) (s t : List ℕ) (l : Fin m → ℕ) :
    (expandLex m s t l).length = blkStart m s l s.length := by
  unfold expandLex blkStart
  rw [flatMap_length_eq_sum_pieceLen, tagOccs_length]
  apply Finset.sum_congr rfl
  intro j _
  exact pieceLen_expandLex_eq_occLen m s t l j

lemma expandLex_length {m n : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s) (hl : l ∈ ValidLengths m t n) :
    (expandLex m s t l).length = 2 * n := by
  rw [expandLex_length_eq_blkStart]
  unfold blkStart
  have hsum1 : ∑ i ∈ Finset.range s.length, occLen m s l i =
      ∑ i : Fin s.length, occLen m s l i.val := by
    rw [Fin.sum_univ_eq_sum_range]
  rw [hsum1]
  have hpart : ∑ i : Fin s.length, occLen m s l i.val =
      ∑ c : Fin m, ∑ i ∈ Finset.univ.filter (fun i : Fin s.length => s[i.val] = c.val + 1),
        occLen m s l i.val := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun i : Fin s.length =>
        (⟨s[i.val] - 1, by have := (hs.2.1 _).mp (List.getElem_mem i.isLt); omega⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    have hx := (hs.2.1 _).mp (List.getElem_mem i.isLt)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  rw [hpart]
  have hterm : ∀ c : Fin m,
      ∑ i ∈ Finset.univ.filter (fun i : Fin s.length => s[i.val] = c.val + 1),
        occLen m s l i.val = 2 * l c := by
    intro c
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin s.length => s[i.val] = c.val + 1),
        occLen m s l i.val = l c := by
      intro i hi
      have heq : s[i.val] = c.val + 1 := (Finset.mem_filter.mp hi).2
      rw [occLen_eq_of_isLeximinDOW hs i.isLt]
      congr 1; apply Fin.ext; dsimp; omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_filter_getElem_eq_count]
    have hmem : c.val + 1 ∈ s := (hs.2.1 _).mpr ⟨by omega, by omega⟩
    rw [hs.1.2 _ hmem]
  simp_rw [hterm]
  rw [← Finset.mul_sum, validLengths_sum hl]

lemma expandLex_getElem_at {m : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s)
    (j : ℕ) (hj : j < s.length) (k : ℕ) (hk : k < occLen m s l j)
    (hlt : blkStart m s l j + k < (expandLex m s t l).length) :
    (expandLex m s t l)[blkStart m s l j + k]'hlt =
      let x := s[j]'hj
      let isSec := decide ((mate hs.1 ⟨j, hj⟩).val < j)
      let off := compOffsetNat m l (x - 1)
      if isSec && typeAt t x == 2 then off + (occLen m s l j - 1 - k) else off + k := by
  have hsum_eq : blkStart m s l j =
      ∑ i ∈ Finset.range j, pieceLen (tagOccs s) (fun p => blockWord m t l p.1 p.2) i := by
    unfold blkStart
    apply Finset.sum_congr rfl
    intro i _
    exact (pieceLen_expandLex_eq_occLen m s t l i).symm
  have hj' : j < (tagOccs s).length := by rw [tagOccs_length]; exact hj
  have hx : 1 ≤ s[j]'hj ∧ s[j]'hj ≤ m := (hs.2.1 _).mp (List.getElem_mem hj)
  have htag := tagOccs_getElem s j hj
  have hsnd := tagOccs_getElem_snd_of_isDOW hs.1 j hj
  have hblen : (blockWord m t l ((tagOccs s)[j]'hj').1 ((tagOccs s)[j]'hj').2).length = occLen m s l j := by
    have := pieceLen_expandLex_eq_occLen m s t l j
    unfold pieceLen at this
    rw [dif_pos hj'] at this
    exact this
  have hget := flatMap_getElem_at (tagOccs s) (fun p => blockWord m t l p.1 p.2) j hj' k
    (by rw [hblen]; exact hk) (by rw [← hsum_eq]; exact hlt)
  have hget' : (expandLex m s t l)[blkStart m s l j + k]'hlt =
      (blockWord m t l ((tagOccs s)[j]'hj').1 ((tagOccs s)[j]'hj').2)[k]'(by rw [hblen]; exact hk) := by
    simpa [expandLex, hsum_eq] using hget
  rw [hget']
  have hfst : ((tagOccs s)[j]'hj').1 = s[j]'hj := congrArg Prod.fst htag
  have hocclen : occLen m s l j = l ⟨s[j]'hj - 1, by omega⟩ := occLen_eq_of_isLeximinDOW hs hj
  simp only [hfst, hsnd, blockWord, dif_pos hx]
  split_ifs with hrev
  · simp only [List.getElem_reverse, List.length_range', List.getElem_range']
    omega
  · simp only [List.getElem_range', Nat.one_mul]

lemma exists_unique_blk_of_lt {m : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    {p : ℕ} (hp : p < (expandLex m s t l).length) :
    ∃ j < s.length, ∃ k < occLen m s l j, p = blkStart m s l j + k := by
  rw [expandLex_length_eq_blkStart] at hp
  have hex : ∀ r ≤ s.length, p < blkStart m s l r →
      ∃ j < r, ∃ k < occLen m s l j, p = blkStart m s l j + k := by
    intro r
    induction r with
    | zero =>
      intro _ h0
      rw [blkStart_zero] at h0
      omega
    | succ r ih =>
      intro hrm hlt
      by_cases hlt_prev : p < blkStart m s l r
      · rcases ih (by omega) hlt_prev with ⟨j, hj, k, hk, heq⟩
        exact ⟨j, by omega, k, hk, heq⟩
      · rw [blkStart_succ] at hlt
        exact ⟨r, by omega, p - blkStart m s l r, by omega, by omega⟩
  exact hex s.length (le_refl _) hp

lemma blk_eq_of_pos_eq {m : ℕ} {s : List ℕ} {l : Fin m → ℕ}
    {j₁ j₂ k₁ k₂ : ℕ}
    (hk₁ : k₁ < occLen m s l j₁) (hk₂ : k₂ < occLen m s l j₂)
    (heq : blkStart m s l j₁ + k₁ = blkStart m s l j₂ + k₂) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : blkStart m s l (j₁ + 1) ≤ blkStart m s l j₂ := blkStart_mono m s l (by omega)
      rw [blkStart_succ] at h1; omega
    · have h1 : blkStart m s l (j₂ + 1) ≤ blkStart m s l j₁ := blkStart_mono m s l (by omega)
      rw [blkStart_succ] at h1; omega
  subst hj
  exact ⟨rfl, by omega⟩

/-! ### `expandLex` produces a leximin DOW and has an explicit `mate` formula -/

lemma expandLex_isLeximinDOW {m n : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s) (hl : l ∈ ValidLengths m t n) :
    IsLeximinDOW n (expandLex m s t l) := by
  set w := expandLex m s t l
  have hmem_range : ∀ j (hj : j < s.length) k (hk : k < occLen m s l j),
      let c : Fin m := ⟨s[j]'hj - 1, by have := (hs.2.1 _).mp (List.getElem_mem hj); omega⟩
      compOffsetNat m l c.val ≤ w[blkStart m s l j + k]'(by
        rw [expandLex_length_eq_blkStart]
        have := blkStart_mono m s l (a := j + 1) (b := s.length) (by omega)
        rw [blkStart_succ] at this; omega) ∧
      w[blkStart m s l j + k]'(by
        rw [expandLex_length_eq_blkStart]
        have := blkStart_mono m s l (a := j + 1) (b := s.length) (by omega)
        rw [blkStart_succ] at this; omega) < compOffsetNat m l c.val + l c := by
    intro j hj k hk
    have hocclen := occLen_eq_of_isLeximinDOW (l := l) hs hj
    rw [expandLex_getElem_at hs j hj k hk]
    dsimp only
    split_ifs <;> omega
  have htwo_pos : ∀ v, 1 ≤ v → v ≤ n →
      ∃ p₁ p₂ : Fin w.length, p₁.val < p₂.val ∧
        (∀ p : Fin w.length, w[p.val] = v ↔ p = p₁ ∨ p = p₂) ∧
        (∃ c : Fin m, compOffsetNat m l c.val ≤ v ∧ v < compOffsetNat m l c.val + l c ∧
          p₁.val = blkStart m s l (s.idxOf (c.val + 1)) + (v - compOffsetNat m l c.val)) := by
    intro v hv1 hv2
    rcases exists_unique_comp_of_symbol (validLengths_sum hl) hv1 hv2 with ⟨c, hc1, hc2⟩
    have hcmem : c.val + 1 ∈ s := (hs.2.1 _).mpr ⟨by omega, by omega⟩
    let j₁ := s.idxOf (c.val + 1)
    have hj₁_lt : j₁ < s.length := List.idxOf_lt_length_iff.mpr hcmem
    have hsj₁ : s[j₁]'hj₁_lt = c.val + 1 := List.getElem_idxOf hj₁_lt
    let j₂ := (mate hs.1 ⟨j₁, hj₁_lt⟩).val
    have hj₂_lt : j₂ < s.length := (mate hs.1 ⟨j₁, hj₁_lt⟩).isLt
    have hsj₂ : s[j₂]'hj₂_lt = c.val + 1 := by
      have := mate_get hs.1 ⟨j₁, hj₁_lt⟩
      simpa [j₂, hsj₁] using this
    have hj₁_lt_j₂ : j₁ < j₂ := by
      have hne : j₂ ≠ j₁ := fun h => mate_ne hs.1 ⟨j₁, hj₁_lt⟩ (Fin.ext h)
      have hle : j₁ ≤ j₂ := by
        have := list_idxOf_le_of_getElem (l := s) (i := j₂) hj₂_lt
        simpa [j₁, hsj₂] using this
      omega
    have hocc1 : occLen m s l j₁ = l c := by
      rw [occLen_eq_of_isLeximinDOW hs hj₁_lt]; congr 1; apply Fin.ext; dsimp; omega
    have hocc2 : occLen m s l j₂ = l c := by
      rw [occLen_eq_of_isLeximinDOW hs hj₂_lt]; congr 1; apply Fin.ext; dsimp; omega
    let k₁ := v - compOffsetNat m l c.val
    let k₂ := if typeAt t (c.val + 1) == 2 then l c - 1 - k₁ else k₁
    have hk₁ : k₁ < occLen m s l j₁ := by omega
    have hk₂ : k₂ < occLen m s l j₂ := by dsimp [k₂]; split_ifs <;> omega
    have hp₁_lt : blkStart m s l j₁ + k₁ < w.length := by
      rw [expandLex_length_eq_blkStart]
      have := blkStart_mono m s l (a := j₁ + 1) (b := s.length) (by omega)
      rw [blkStart_succ] at this; omega
    have hp₂_lt : blkStart m s l j₂ + k₂ < w.length := by
      rw [expandLex_length_eq_blkStart]
      have := blkStart_mono m s l (a := j₂ + 1) (b := s.length) (by omega)
      rw [blkStart_succ] at this; omega
    let p₁ : Fin w.length := ⟨blkStart m s l j₁ + k₁, hp₁_lt⟩
    let p₂ : Fin w.length := ⟨blkStart m s l j₂ + k₂, hp₂_lt⟩
    have hp1_lt_p2 : p₁.val < p₂.val := by
      have := blkStart_mono m s l (a := j₁ + 1) (b := j₂) (by omega)
      rw [blkStart_succ] at this
      dsimp [p₁, p₂]; omega
    have hnotsec1 : decide ((mate hs.1 ⟨j₁, hj₁_lt⟩).val < j₁) = false := by
      simp only [decide_eq_false_iff_not, not_lt]
      exact le_of_lt hj₁_lt_j₂
    have hsec2 : decide ((mate hs.1 ⟨j₂, hj₂_lt⟩).val < j₂) = true := by
      have hm2 : mate hs.1 ⟨j₂, hj₂_lt⟩ = ⟨j₁, hj₁_lt⟩ := by
        simpa [j₂] using mate_involutive hs.1 ⟨j₁, hj₁_lt⟩
      simp [hm2, hj₁_lt_j₂]
    have hwp1 : w[p₁.val] = v := by
      change (expandLex m s t l)[blkStart m s l j₁ + k₁]'hp₁_lt = v
      rw [expandLex_getElem_at hs j₁ hj₁_lt k₁ hk₁]
      dsimp only
      rw [hnotsec1]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsj₁, Nat.add_sub_cancel]
      omega
    have hwp2 : w[p₂.val] = v := by
      change (expandLex m s t l)[blkStart m s l j₂ + k₂]'hp₂_lt = v
      rw [expandLex_getElem_at hs j₂ hj₂_lt k₂ hk₂]
      dsimp only
      rw [hsec2]
      simp only [Bool.true_and, hsj₂, Nat.add_sub_cancel, hocc2]
      dsimp only [k₂]
      split_ifs <;> omega
    refine ⟨p₁, p₂, hp1_lt_p2, ?_, ⟨c, hc1, hc2, rfl⟩⟩
    intro p
    constructor
    · intro hwp
      rcases exists_unique_blk_of_lt p.isLt with ⟨j, hj, k, hk, hp_eq⟩
      have hmr := hmem_range j hj k hk
      have hw_eq : w[blkStart m s l j + k]'(hp_eq ▸ p.isLt) = v := by simpa [hp_eq] using hwp
      have hc_eq : (⟨s[j]'hj - 1, by have := (hs.2.1 _).mp (List.getElem_mem hj); omega⟩ : Fin m) = c :=
        comp_eq_of_mem_range (by simpa [hw_eq] using hmr) ⟨hc1, hc2⟩
      have hsj : s[j]'hj = c.val + 1 := by
        have := congrArg Fin.val hc_eq
        have hx := (hs.2.1 _).mp (List.getElem_mem hj)
        dsimp at this; omega
      have hj_or : (⟨j, hj⟩ : Fin s.length) = ⟨j₁, hj₁_lt⟩ ∨
          (⟨j, hj⟩ : Fin s.length) = mate hs.1 ⟨j₁, hj₁_lt⟩ :=
        (get_eq_iff_eq_or_eq_mate hs.1 ⟨j₁, hj₁_lt⟩ ⟨j, hj⟩).mp (by rw [hsj, hsj₁])
      rcases hj_or with hfj | hfj
      · have hj_eq : j = j₁ := congrArg Fin.val hfj
        subst hj_eq
        have hget := expandLex_getElem_at (t := t) (l := l) hs j₁ hj₁_lt k hk (hp_eq ▸ p.isLt)
        rw [hw_eq, hnotsec1] at hget
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsj₁, Nat.add_sub_cancel] at hget
        left; apply Fin.ext; dsimp [p₁]; omega
      · have hj_eq : j = j₂ := congrArg Fin.val hfj
        subst hj_eq
        have hget := expandLex_getElem_at (t := t) (l := l) hs j₂ hj₂_lt k hk (hp_eq ▸ p.isLt)
        rw [hw_eq, hsec2] at hget
        simp only [Bool.true_and, hsj₂, Nat.add_sub_cancel, hocc2] at hget
        right; apply Fin.ext; dsimp [p₂, k₂]
        split_ifs at hget ⊢ <;> omega
    · rintro (rfl | rfl)
      · exact hwp1
      · exact hwp2
  have hmem_iff : ∀ v, v ∈ w ↔ 1 ≤ v ∧ v ≤ n := by
    intro v
    constructor
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨p, hp, rfl⟩
      rcases exists_unique_blk_of_lt hp with ⟨j, hj, k, hk, hp_eq⟩
      have hmr := hmem_range j hj k hk
      set c : Fin m := ⟨s[j]'hj - 1, by have := (hs.2.1 _).mp (List.getElem_mem hj); omega⟩
      have h1 : 1 ≤ compOffsetNat m l c.val := by unfold compOffsetNat; omega
      have h2 : compOffsetNat m l c.val + l c ≤ 1 + n := by
        rw [← compOffsetNat_succ, ← validLengths_sum hl, ← compOffsetNat_m]
        exact compOffsetNat_mono m l (by omega)
      have hget_eq : w[p]'hp = w[blkStart m s l j + k]'(hp_eq ▸ hp) := by congr 1
      rw [hget_eq]
      omega
    · rintro ⟨hv1, hv2⟩
      rcases htwo_pos v hv1 hv2 with ⟨p₁, _, _, hiff, _⟩
      have hv_eq : w[p₁.val] = v := (hiff p₁).mpr (Or.inl rfl)
      rw [← hv_eq]
      exact List.getElem_mem p₁.isLt
  have hidxOf : ∀ v, 1 ≤ v → v ≤ n →
      ∃ c : Fin m, compOffsetNat m l c.val ≤ v ∧ v < compOffsetNat m l c.val + l c ∧
        w.idxOf v = blkStart m s l (s.idxOf (c.val + 1)) + (v - compOffsetNat m l c.val) := by
    intro v hv1 hv2
    rcases htwo_pos v hv1 hv2 with ⟨p₁, p₂, hp12, hiff, c, hc1, hc2, hp1_eq⟩
    refine ⟨c, hc1, hc2, ?_⟩
    have hmemv : v ∈ w := (hmem_iff v).mpr ⟨hv1, hv2⟩
    have hidx_lt : w.idxOf v < w.length := List.idxOf_lt_length_iff.mpr hmemv
    have hidx_get : w[w.idxOf v]'hidx_lt = v := List.getElem_idxOf hidx_lt
    have hidx_le : w.idxOf v ≤ p₁.val := by
      have := list_idxOf_le_of_getElem (l := w) (i := p₁.val) p₁.isLt
      rwa [(hiff p₁).mpr (Or.inl rfl)] at this
    rcases (hiff ⟨w.idxOf v, hidx_lt⟩).mp hidx_get with heq | heq
    · have := congrArg Fin.val heq; dsimp at this; omega
    · have := congrArg Fin.val heq; dsimp at this; omega
  refine ⟨⟨?_, ?_⟩, hmem_iff, ?_⟩
  · intro v hv
    have := (hmem_iff v).mp hv; omega
  · intro v hv
    rcases (hmem_iff v).mp hv with ⟨hv1, hv2⟩
    rcases htwo_pos v hv1 hv2 with ⟨p₁, p₂, hp12, hiff, _⟩
    rw [← card_filter_getElem_eq_count]
    have hset : Finset.univ.filter (fun p : Fin w.length => w[p.val] = v) = {p₁, p₂} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact hiff p
    rw [hset, Finset.card_pair (fun h => by have := congrArg Fin.val h; omega)]
  · intro a b ha hab hb
    rcases hidxOf a ha (by omega) with ⟨c₁, hc1a, hc1b, hia⟩
    rcases hidxOf b (by omega) hb with ⟨c₂, hc2a, hc2b, hib⟩
    rw [hia, hib]
    by_cases hceq : c₁ = c₂
    · subst hceq; omega
    · have hclt : c₁.val < c₂.val := by
        by_contra hge
        have hgt : c₂.val < c₁.val := by
          have : c₁.val ≠ c₂.val := fun h => hceq (Fin.ext h)
          omega
        have := compOffsetNat_add_le (l := l) hgt
        omega
      have hs_lt : s.idxOf (c₁.val + 1) < s.idxOf (c₂.val + 1) :=
        hs.2.2 (c₁.val + 1) (c₂.val + 1) (by omega) (by omega) (by omega)
      have hj1_lt : s.idxOf (c₁.val + 1) < s.length :=
        List.idxOf_lt_length_iff.mpr ((hs.2.1 _).mpr ⟨by omega, by omega⟩)
      have hocc1 : occLen m s l (s.idxOf (c₁.val + 1)) = l c₁ := by
        rw [occLen_eq_of_isLeximinDOW hs hj1_lt]
        have hsj1 : s[s.idxOf (c₁.val + 1)]'hj1_lt = c₁.val + 1 := List.getElem_idxOf hj1_lt
        congr 1; apply Fin.ext; dsimp; omega
      have hmono := blkStart_mono m s l (a := s.idxOf (c₁.val + 1) + 1)
        (b := s.idxOf (c₂.val + 1)) (by omega)
      rw [blkStart_succ, hocc1] at hmono
      omega

lemma expandLex_mate_val {m : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s) (hw : IsDOW (expandLex m s t l))
    (j : ℕ) (hj : j < s.length) (k : ℕ) (hk : k < occLen m s l j)
    (hp : blkStart m s l j + k < (expandLex m s t l).length) :
    let j' := (mate hs.1 ⟨j, hj⟩).val
    (mate hw ⟨blkStart m s l j + k, hp⟩).val =
      blkStart m s l j' +
        (if typeAt t (s[j]'hj) == 2 then occLen m s l j - 1 - k else k) := by
  set j' := (mate hs.1 ⟨j, hj⟩).val
  have hj' : j' < s.length := (mate hs.1 ⟨j, hj⟩).isLt
  have hsj' : s[j']'hj' = s[j]'hj := mate_get hs.1 ⟨j, hj⟩
  have hne_j : j' ≠ j := fun h => mate_ne hs.1 ⟨j, hj⟩ (Fin.ext h)
  have hocc_eq : occLen m s l j' = occLen m s l j := by
    rw [occLen_eq_of_isLeximinDOW hs hj', occLen_eq_of_isLeximinDOW hs hj]
    congr 1; apply Fin.ext; dsimp; omega
  let k' := if typeAt t (s[j]'hj) == 2 then occLen m s l j - 1 - k else k
  have hk' : k' < occLen m s l j' := by
    rw [hocc_eq]; dsimp [k']; split_ifs <;> omega
  have hp' : blkStart m s l j' + k' < (expandLex m s t l).length := by
    rw [expandLex_length_eq_blkStart]
    have := blkStart_mono m s l (a := j' + 1) (b := s.length) (by omega)
    rw [blkStart_succ] at this; omega
  have hfin : (⟨blkStart m s l j' + k', hp'⟩ : Fin (expandLex m s t l).length) =
      mate hw ⟨blkStart m s l j + k, hp⟩ := by
    apply eq_mate_of_ne_of_get_eq hw
    · intro heq
      have hpos := congrArg Fin.val heq
      dsimp at hpos
      exact hne_j (blk_eq_of_pos_eq hk' hk hpos).1
    · dsimp only
      rw [expandLex_getElem_at hs j' hj' k' hk' hp', expandLex_getElem_at hs j hj k hk hp]
      dsimp only
      have hm_inv : (mate hs.1 ⟨j', hj'⟩).val = j := by
        have := mate_involutive hs.1 ⟨j, hj⟩
        exact congrArg Fin.val this
      rw [hsj', hocc_eq, hm_inv]
      by_cases hlt_j : j' < j
      · have h1 : decide (j < j') = false := by simp; omega
        have h2 : decide (j' < j) = true := by simp [hlt_j]
        rw [h1, h2]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        dsimp [k']; split_ifs <;> omega
      · have h1 : decide (j < j') = true := by simp; omega
        have h2 : decide (j' < j) = false := by simp; omega
        rw [h1, h2]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        dsimp [k']; split_ifs <;> omega
  exact (congrArg Fin.val hfin).symm

/-! ### Lemma 4: Internal bonds, same-component cuts, and `hasExtBondB` equivalence -/

lemma expandLex_posBonded_internal {m : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s) (hw : IsDOW (expandLex m s t l))
    {j k : ℕ} (hj : j < s.length) (hk : k + 1 < occLen m s l j) :
    PosBonded hw (blkStart m s l j + k) := by
  have hp1 : blkStart m s l j + k + 1 < (expandLex m s t l).length := by
    rw [expandLex_length_eq_blkStart]
    have := blkStart_mono m s l (a := j + 1) (b := s.length) (by omega)
    rw [blkStart_succ] at this; omega
  refine ⟨hp1, ?_, ?_⟩
  · have hg1 := expandLex_getElem_at (t := t) (l := l) hs j hj k (by omega) (by omega)
    have hg2 := expandLex_getElem_at (t := t) (l := l) hs j hj (k + 1) hk (by simpa [Nat.add_assoc] using hp1)
    rw [hg1]
    have hg2' : (expandLex m s t l)[blkStart m s l j + k + 1]'hp1 =
        (expandLex m s t l)[blkStart m s l j + (k + 1)]'(by simpa [Nat.add_assoc] using hp1) := by
      congr 1
    rw [hg2', hg2]
    dsimp only
    split_ifs <;> omega
  · have hm1 := expandLex_mate_val (t := t) (l := l) hs hw j hj k (by omega) (by omega)
    have hm2 := expandLex_mate_val (t := t) (l := l) hs hw j hj (k + 1) hk (by simpa [Nat.add_assoc] using hp1)
    have hf2 : (⟨blkStart m s l j + k + 1, hp1⟩ : Fin (expandLex m s t l).length) =
        ⟨blkStart m s l j + (k + 1), by simpa [Nat.add_assoc] using hp1⟩ := Fin.ext (by dsimp; omega)
    rw [hf2, hm1, hm2]
    split_ifs
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

lemma expandLex_not_posBonded_same_comp {m n : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s) (ht : t ∈ genTypes m) (hl : l ∈ ValidLengths m t n)
    (hw : IsDOW (expandLex m s t l))
    {j : ℕ} (hj : j + 1 < s.length) (hsame : s[j]'(by omega) = s[j + 1]'hj) :
    ¬ PosBonded hw (blkStart m s l (j + 1) - 1) := by
  have hocc_pos := occLen_pos hs hl (j := j) (by omega)
  have hocc1_pos := occLen_pos hs hl (j := j + 1) hj
  have hpos_bs : 1 ≤ blkStart m s l (j + 1) := by rw [blkStart_succ]; omega
  have hbm1 : blkStart m s l (j + 1) - 1 = blkStart m s l j + (occLen m s l j - 1) := by
    rw [blkStart_succ]; omega
  have hbp1 : blkStart m s l (j + 1) - 1 + 1 = blkStart m s l (j + 1) + 0 := by omega
  have hm_j : (mate hs.1 ⟨j, by omega⟩).val = j + 1 := by
    have hfin : (⟨j + 1, hj⟩ : Fin s.length) = mate hs.1 ⟨j, by omega⟩ :=
      eq_mate_of_ne_of_get_eq hs.1 (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        hsame.symm
    exact (congrArg Fin.val hfin).symm
  have hm_j1 : (mate hs.1 ⟨j + 1, hj⟩).val = j := by
    have hfin : (⟨j, by omega⟩ : Fin s.length) = mate hs.1 ⟨j + 1, hj⟩ :=
      eq_mate_of_ne_of_get_eq hs.1 (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        hsame
    exact (congrArg Fin.val hfin).symm
  have hocc_eq : occLen m s l (j + 1) = occLen m s l j := by
    rw [occLen_eq_of_isLeximinDOW hs hj, occLen_eq_of_isLeximinDOW hs (by omega)]
    congr 1; apply Fin.ext; dsimp; omega
  rintro ⟨hp1, hne, hadj⟩
  have hx : 1 ≤ s[j]'(by omega) ∧ s[j]'(by omega) ≤ m :=
    (hs.2.1 _).mp (List.getElem_mem (by omega))
  have htx_lt : typeAt t (s[j]'(by omega)) < 3 := typeAt_lt_three ht hx.1 hx.2
  have hvl := (mem_validLengths_iff.mp hl).1 ⟨s[j]'(by omega) - 1, by omega⟩
  have hocclen : occLen m s l j = l ⟨s[j]'(by omega) - 1, by omega⟩ :=
    occLen_eq_of_isLeximinDOW hs (by omega)
  have htype_eq : typeAt t (s[j]'(by omega)) = t.getD (s[j]'(by omega) - 1) 0 := rfl
  interval_cases htv : typeAt t (s[j]'(by omega))
  · have hl1 : occLen m s l j = 1 := by rw [hocclen]; exact hvl.1 htv
    apply hne
    have hg1 := expandLex_getElem_at (t := t) (l := l) hs j (by omega) (occLen m s l j - 1) (by omega) (by omega)
    have hg2 := expandLex_getElem_at (t := t) (l := l) hs (j + 1) hj 0 (by omega) (by omega)
    have he1 : (expandLex m s t l)[blkStart m s l (j + 1) - 1]'(by omega) =
        (expandLex m s t l)[blkStart m s l j + (occLen m s l j - 1)]'(by omega) := by
      congr 1
    have he2 : (expandLex m s t l)[blkStart m s l (j + 1) - 1 + 1]'hp1 =
        (expandLex m s t l)[blkStart m s l (j + 1) + 0]'(by omega) := by
      congr 1
    rw [he1, he2, hg1, hg2]
    dsimp only
    rw [← hsame, htv]
    simp [hl1]
  · have hl2 : 2 ≤ occLen m s l j := by rw [hocclen]; exact hvl.2 (by rw [← htype_eq]; omega)
    have hm1 := expandLex_mate_val (t := t) (l := l) hs hw j (by omega) (occLen m s l j - 1) (by omega) (by omega)
    have hm2 := expandLex_mate_val (t := t) (l := l) hs hw (j + 1) hj 0 (by omega) (by omega)
    have hf1 : (⟨blkStart m s l (j + 1) - 1, by omega⟩ : Fin (expandLex m s t l).length) =
        ⟨blkStart m s l j + (occLen m s l j - 1), by omega⟩ := Fin.ext hbm1
    have hf2 : (⟨blkStart m s l (j + 1) - 1 + 1, hp1⟩ : Fin (expandLex m s t l).length) =
        ⟨blkStart m s l (j + 1) + 0, by omega⟩ := Fin.ext hbp1
    rw [hf1, hf2, hm1, hm2] at hadj
    rw [hm_j, hm_j1, ← hsame, htv] at hadj
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, blkStart_succ] at hadj
    rcases hadj with h1 | h1 <;> omega
  · apply hne
    have hg1 := expandLex_getElem_at (t := t) (l := l) hs j (by omega) (occLen m s l j - 1) (by omega) (by omega)
    have hg2 := expandLex_getElem_at (t := t) (l := l) hs (j + 1) hj 0 (by omega) (by omega)
    have he1 : (expandLex m s t l)[blkStart m s l (j + 1) - 1]'(by omega) =
        (expandLex m s t l)[blkStart m s l j + (occLen m s l j - 1)]'(by omega) := by
      congr 1
    have he2 : (expandLex m s t l)[blkStart m s l (j + 1) - 1 + 1]'hp1 =
        (expandLex m s t l)[blkStart m s l (j + 1) + 0]'(by omega) := by
      congr 1
    rw [he1, he2, hg1, hg2]
    dsimp only
    rw [hm_j, hm_j1, ← hsame, htv, hocc_eq]
    have hd1 : decide (j + 1 < j) = false := by simp
    have hd2 : decide (j < j + 1) = true := by simp
    rw [hd1, hd2]
    simp

/-- Maps an endpoint tag `(x, isRight)` to the actual symbol in `expandLex`. -/
def endSym (m : ℕ) (l : Fin m → ℕ) (e : ℕ × Bool) : ℕ :=
  if hx : 1 ≤ e.1 ∧ e.1 ≤ m then
    let c : Fin m := ⟨e.1 - 1, by omega⟩
    if e.2 then compOffsetNat m l c.val + (l c - 1) else compOffsetNat m l c.val
  else 0

lemma endSym_rightEnd {m n : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s) (ht : t ∈ genTypes m) (hl : l ∈ ValidLengths m t n)
    (j : ℕ) (hj : j < s.length)
    (hlt : blkStart m s l (j + 1) - 1 < (expandLex m s t l).length) :
    (expandLex m s t l)[blkStart m s l (j + 1) - 1]'hlt =
      endSym m l (rightEnd (s[j]'hj) (decide ((mate hs.1 ⟨j, hj⟩).val < j))
        (typeAt t (s[j]'hj))) := by
  have hocc_pos := occLen_pos hs hl hj
  have hbm1 : blkStart m s l (j + 1) - 1 = blkStart m s l j + (occLen m s l j - 1) := by
    rw [blkStart_succ]; omega
  have he1 : (expandLex m s t l)[blkStart m s l (j + 1) - 1]'hlt =
      (expandLex m s t l)[blkStart m s l j + (occLen m s l j - 1)]'(hbm1 ▸ hlt) := by
    congr 1
  rw [he1, expandLex_getElem_at hs j hj (occLen m s l j - 1) (by omega) (hbm1 ▸ hlt)]
  dsimp only
  have hx : 1 ≤ s[j]'hj ∧ s[j]'hj ≤ m := (hs.2.1 _).mp (List.getElem_mem hj)
  have hocclen : occLen m s l j = l ⟨s[j]'hj - 1, by omega⟩ := occLen_eq_of_isLeximinDOW hs hj
  have htx_lt : typeAt t (s[j]'hj) < 3 := typeAt_lt_three ht hx.1 hx.2
  have hvl := (mem_validLengths_iff.mp hl).1 ⟨s[j]'hj - 1, by omega⟩
  have htype_eq : typeAt t (s[j]'hj) = t.getD (s[j]'hj - 1) 0 := rfl
  unfold rightEnd endSym
  dsimp only
  rw [dif_pos hx]
  interval_cases htv : typeAt t (s[j]'hj)
  · have hl1 : l ⟨s[j]'hj - 1, by omega⟩ = 1 := hvl.1 htv
    simp [hocclen, hl1]
  · simp [hocclen]
  · cases decide ((mate hs.1 ⟨j, hj⟩).val < j) <;> simp [hocclen]

lemma endSym_leftEnd {m n : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s) (ht : t ∈ genTypes m) (hl : l ∈ ValidLengths m t n)
    (j : ℕ) (hj : j < s.length)
    (hlt : blkStart m s l j < (expandLex m s t l).length) :
    (expandLex m s t l)[blkStart m s l j]'hlt =
      endSym m l (leftEnd (s[j]'hj) (decide ((mate hs.1 ⟨j, hj⟩).val < j))
        (typeAt t (s[j]'hj))) := by
  have hocc_pos := occLen_pos hs hl hj
  have he1 : (expandLex m s t l)[blkStart m s l j]'hlt =
      (expandLex m s t l)[blkStart m s l j + 0]'(by simpa using hlt) := by
    congr 1
  rw [he1, expandLex_getElem_at hs j hj 0 (by omega) (by simpa using hlt)]
  dsimp only
  have hx : 1 ≤ s[j]'hj ∧ s[j]'hj ≤ m := (hs.2.1 _).mp (List.getElem_mem hj)
  have hocclen : occLen m s l j = l ⟨s[j]'hj - 1, by omega⟩ := occLen_eq_of_isLeximinDOW hs hj
  have htx_lt : typeAt t (s[j]'hj) < 3 := typeAt_lt_three ht hx.1 hx.2
  unfold leftEnd endSym
  dsimp only
  rw [dif_pos hx]
  interval_cases htv : typeAt t (s[j]'hj)
  · simp
  · simp
  · cases decide ((mate hs.1 ⟨j, hj⟩).val < j) <;> simp [hocclen]

lemma endSym_inj {m n : ℕ} {t : List ℕ} {l : Fin m → ℕ} (hl : l ∈ ValidLengths m t n)
    {e₁ e₂ : ℕ × Bool}
    (he1 : 1 ≤ e₁.1 ∧ e₁.1 ≤ m ∧ (typeAt t e₁.1 = 0 → e₁.2 = false))
    (he2 : 1 ≤ e₂.1 ∧ e₂.1 ≤ m ∧ (typeAt t e₂.1 = 0 → e₂.2 = false))
    (heq : endSym m l e₁ = endSym m l e₂) :
    e₁ = e₂ := by
  rcases e₁ with ⟨x₁, b₁⟩
  rcases e₂ with ⟨x₂, b₂⟩
  dsimp only at he1 he2
  set c₁ : Fin m := ⟨x₁ - 1, by omega⟩
  set c₂ : Fin m := ⟨x₂ - 1, by omega⟩
  have hpos1 := validLengths_pos hl c₁
  have hpos2 := validLengths_pos hl c₂
  have hval1 : endSym m l (x₁, b₁) = if b₁ then compOffsetNat m l c₁.val + (l c₁ - 1) else compOffsetNat m l c₁.val := by
    unfold endSym; rw [dif_pos ⟨he1.1, he1.2.1⟩]
  have hval2 : endSym m l (x₂, b₂) = if b₂ then compOffsetNat m l c₂.val + (l c₂ - 1) else compOffsetNat m l c₂.val := by
    unfold endSym; rw [dif_pos ⟨he2.1, he2.2.1⟩]
  have hr1 : compOffsetNat m l c₁.val ≤ endSym m l (x₁, b₁) ∧
      endSym m l (x₁, b₁) < compOffsetNat m l c₁.val + l c₁ := by
    rw [hval1]; split_ifs <;> omega
  have hr2 : compOffsetNat m l c₂.val ≤ endSym m l (x₁, b₁) ∧
      endSym m l (x₁, b₁) < compOffsetNat m l c₂.val + l c₂ := by
    rw [heq, hval2]; split_ifs <;> omega
  have hc_eq : c₁ = c₂ := comp_eq_of_mem_range hr1 hr2
  have hx_eq : x₁ = x₂ := by
    have := congrArg Fin.val hc_eq; dsimp [c₁, c₂] at this; omega
  subst hx_eq
  have hcc : c₁ = c₂ := rfl
  rw [hval1, hval2, ← hcc] at heq
  by_cases hb : b₁ = b₂
  · subst hb; rfl
  · exfalso
    have hne0 : typeAt t x₁ ≠ 0 := by
      intro h0
      exact hb ((he1.2.2 h0).trans (he2.2.2 h0).symm)
    have hl2 : 2 ≤ l c₁ := ((mem_validLengths_iff.mp hl).1 c₁).2 hne0
    cases b₁ <;> cases b₂ <;> simp at hb heq <;> omega

lemma sameUnordPair_of_endSym_eq {m n : ℕ} {t : List ℕ} {l : Fin m → ℕ} (hl : l ∈ ValidLengths m t n)
    {a b c d : ℕ × Bool}
    (va : 1 ≤ a.1 ∧ a.1 ≤ m ∧ (typeAt t a.1 = 0 → a.2 = false))
    (vb : 1 ≤ b.1 ∧ b.1 ≤ m ∧ (typeAt t b.1 = 0 → b.2 = false))
    (vc : 1 ≤ c.1 ∧ c.1 ≤ m ∧ (typeAt t c.1 = 0 → c.2 = false))
    (vd : 1 ≤ d.1 ∧ d.1 ≤ m ∧ (typeAt t d.1 = 0 → d.2 = false))
    (h : (endSym m l a = endSym m l c ∧ endSym m l b = endSym m l d) ∨
         (endSym m l a = endSym m l d ∧ endSym m l b = endSym m l c)) :
    sameUnordPair a b c d = true := by
  unfold sameUnordPair
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [endSym_inj hl va vc h1, endSym_inj hl vb vd h2]; simp
  · rw [endSym_inj hl va vd h1, endSym_inj hl vb vc h2]; simp

lemma rightEnd_valid {m : ℕ} {t : List ℕ} {x : ℕ} {isSec : Bool} (hx : 1 ≤ x ∧ x ≤ m) :
    let e := rightEnd x isSec (typeAt t x)
    1 ≤ e.1 ∧ e.1 ≤ m ∧ (typeAt t e.1 = 0 → e.2 = false) := by
  unfold rightEnd
  refine ⟨hx.1, hx.2, ?_⟩
  intro h0
  simp [h0]

lemma leftEnd_valid {m : ℕ} {t : List ℕ} {x : ℕ} {isSec : Bool} (hx : 1 ≤ x ∧ x ≤ m) :
    let e := leftEnd x isSec (typeAt t x)
    1 ≤ e.1 ∧ e.1 ≤ m ∧ (typeAt t e.1 = 0 → e.2 = false) := by
  unfold leftEnd
  refine ⟨hx.1, hx.2, ?_⟩
  intro h0
  simp [h0]

/-! ### Specification of `bndList` and `anyExtBondAux` -/

lemma bndList_spec (t : List ℕ) (xs : List (ℕ × Bool)) (base : ℕ) :
    ∀ entry, entry ∈ bndList t xs base ↔
      ∃ (k : ℕ) (hk : k + 1 < xs.length),
        (xs[k]'(by omega)).1 ≠ (xs[k + 1]'hk).1 ∧
        entry = (base + k,
          rightEnd (xs[k]'(by omega)).1 (xs[k]'(by omega)).2 (typeAt t (xs[k]'(by omega)).1),
          leftEnd (xs[k + 1]'hk).1 (xs[k + 1]'hk).2 (typeAt t (xs[k + 1]'hk).1)) := by
  induction xs generalizing base with
  | nil =>
    intro entry
    simp [bndList]
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro entry
      simp [bndList]
    | cons b tail =>
      intro entry
      unfold bndList
      dsimp only
      by_cases hne : a.1 ≠ b.1
      · have hneB : (a.1 != b.1) = true := bne_iff_ne.mpr hne
        simp only [hneB, ↓reduceIte, List.mem_cons]
        rw [ih (base + 1)]
        constructor
        · rintro (rfl | ⟨k, hk, hk_ne, rfl⟩)
          · exact ⟨0, by simp, hne, by simp⟩
          · refine ⟨k + 1, by simpa using hk, hk_ne, ?_⟩
            have hadd : base + 1 + k = base + (k + 1) := by omega
            simp only [hadd, List.getElem_cons_succ]
        · rintro ⟨k, hk, hk_ne, rfl⟩
          cases k with
          | zero => left; simp
          | succ k' =>
            right
            refine ⟨k', by simpa using hk, hk_ne, ?_⟩
            have hadd : base + (k' + 1) = base + 1 + k' := by omega
            simp only [hadd, List.getElem_cons_succ]
      · have hneB : (a.1 != b.1) = false := by
          have heq : a.1 = b.1 := not_not.mp hne
          simp [heq]
        simp only [hneB, Bool.false_eq_true, ↓reduceIte]
        rw [ih (base + 1)]
        constructor
        · rintro ⟨k, hk, hk_ne, rfl⟩
          refine ⟨k + 1, by simpa using hk, hk_ne, ?_⟩
          have hadd : base + 1 + k = base + (k + 1) := by omega
          simp only [hadd, List.getElem_cons_succ]
        · rintro ⟨k, hk, hk_ne, rfl⟩
          cases k with
          | zero => exfalso; exact hne hk_ne
          | succ k' =>
            refine ⟨k', by simpa using hk, hk_ne, ?_⟩
            have hadd : base + (k' + 1) = base + 1 + k' := by omega
            simp only [hadd, List.getElem_cons_succ]

lemma bndList_pairwise_lt (t : List ℕ) (xs : List (ℕ × Bool)) (base : ℕ) :
    (bndList t xs base).Pairwise (fun u v => u.1 < v.1) := by
  induction xs generalizing base with
  | nil => simp [bndList]
  | cons a rest ih =>
    cases rest with
    | nil => simp [bndList]
    | cons b tail =>
      unfold bndList
      dsimp only
      split_ifs
      · rw [List.pairwise_cons]
        refine ⟨?_, ih (base + 1)⟩
        intro entry hentry
        rcases (bndList_spec t (b :: tail) (base + 1) entry).mp hentry with ⟨k, _, _, rfl⟩
        dsimp only; omega
      · exact ih (base + 1)

lemma hasMatchingLater_iff (i : ℕ) (a b : ℕ × Bool) (L : List (ℕ × (ℕ × Bool) × (ℕ × Bool))) :
    hasMatchingLater i a b L = true ↔
      ∃ j c d, (j, c, d) ∈ L ∧ j ≥ i + 2 ∧ sameUnordPair a b c d = true := by
  induction L with
  | nil => simp [hasMatchingLater]
  | cons h rest ih =>
    rcases h with ⟨j, c, d⟩
    simp only [hasMatchingLater, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih,
      List.mem_cons]
    constructor
    · rintro (⟨hge, hsame⟩ | ⟨j', c', d', hm, hge, hsame⟩)
      · exact ⟨j, c, d, Or.inl rfl, hge, hsame⟩
      · exact ⟨j', c', d', Or.inr hm, hge, hsame⟩
    · rintro ⟨j', c', d', hmem, hge, hsame⟩
      rcases hmem with heq | hmem
      · rcases Prod.mk.inj heq with ⟨rfl, hcd⟩
        rcases Prod.mk.inj hcd with ⟨rfl, rfl⟩
        exact Or.inl ⟨hge, hsame⟩
      · exact Or.inr ⟨j', c', d', hmem, hge, hsame⟩

lemma anyExtBondAux_iff (L : List (ℕ × (ℕ × Bool) × (ℕ × Bool)))
    (hpw : L.Pairwise (fun u v => u.1 < v.1)) :
    anyExtBondAux L = true ↔
      ∃ i a b j c d, (i, a, b) ∈ L ∧ (j, c, d) ∈ L ∧ j ≥ i + 2 ∧ sameUnordPair a b c d = true := by
  induction L with
  | nil => simp [anyExtBondAux]
  | cons h rest ih =>
    rcases h with ⟨i, a, b⟩
    rcases List.pairwise_cons.mp hpw with ⟨hhead, htail⟩
    simp only [anyExtBondAux, Bool.or_eq_true, hasMatchingLater_iff, ih htail, List.mem_cons]
    constructor
    · rintro (⟨j, c, d, hm, hge, hsame⟩ | ⟨i', a', b', j, c, d, hm1, hm2, hge, hsame⟩)
      · exact ⟨i, a, b, j, c, d, Or.inl rfl, Or.inr hm, hge, hsame⟩
      · exact ⟨i', a', b', j, c, d, Or.inr hm1, Or.inr hm2, hge, hsame⟩
    · rintro ⟨i', a', b', j, c, d, hm1, hm2, hge, hsame⟩
      rcases hm1 with heq1 | hm1
      · rcases Prod.mk.inj heq1 with ⟨rfl, hab⟩
        rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
        rcases hm2 with heq2 | hm2
        · rcases Prod.mk.inj heq2 with ⟨hji, _⟩; omega
        · exact Or.inl ⟨j, c, d, hm2, hge, hsame⟩
      · rcases hm2 with heq2 | hm2
        · rcases Prod.mk.inj heq2 with ⟨rfl, _⟩
          have hlt := hhead (i', a', b') hm1
          dsimp at hlt; omega
        · exact Or.inr ⟨i', a', b', j, c, d, hm1, hm2, hge, hsame⟩

lemma expandLex_hasExtBond_iff {m n : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s) (ht : t ∈ genTypes m) (hl : l ∈ ValidLengths m t n)
    (hw : IsDOW (expandLex m s t l)) :
    (∃ i, i + 1 < s.length ∧ PosBonded hw (blkStart m s l (i + 1) - 1)) ↔
      hasExtBondB s t = true := by
  unfold hasExtBondB
  rw [anyExtBondAux_iff _ (bndList_pairwise_lt t (tagOccs s) 0)]
  set w := expandLex m s t l
  have hmem_bnd : ∀ i a b, (i, a, b) ∈ bndList t (tagOccs s) 0 ↔
      ∃ hi : i + 1 < s.length,
        s[i]'(by omega) ≠ s[i + 1]'hi ∧
        a = rightEnd (s[i]'(by omega)) (decide ((mate hs.1 ⟨i, by omega⟩).val < i))
              (typeAt t (s[i]'(by omega))) ∧
        b = leftEnd (s[i + 1]'hi) (decide ((mate hs.1 ⟨i + 1, hi⟩).val < i + 1))
              (typeAt t (s[i + 1]'hi)) := by
    intro i a b
    rw [bndList_spec]
    constructor
    · rintro ⟨k, hk, hne, heq⟩
      rw [tagOccs_length] at hk
      rcases Prod.mk.inj heq with ⟨hik, hab⟩
      have hi_eq : i = k := by omega
      subst hi_eq
      rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
      have h1 := tagOccs_getElem s i (by omega)
      have h2 := tagOccs_getElem s (i + 1) hk
      have hs1 := tagOccs_getElem_snd_of_isDOW hs.1 i (by omega)
      have hs2 := tagOccs_getElem_snd_of_isDOW hs.1 (i + 1) hk
      refine ⟨hk, ?_, ?_, ?_⟩
      · simpa [congrArg Prod.fst h1, congrArg Prod.fst h2] using hne
      · simp [congrArg Prod.fst h1, hs1]
      · simp [congrArg Prod.fst h2, hs2]
    · rintro ⟨hi, hne, rfl, rfl⟩
      refine ⟨i, by rw [tagOccs_length]; exact hi, ?_, ?_⟩
      · have h1 := tagOccs_getElem s i (by omega)
        have h2 := tagOccs_getElem s (i + 1) hi
        simpa [congrArg Prod.fst h1, congrArg Prod.fst h2] using hne
      · have h1 := tagOccs_getElem s i (by omega)
        have h2 := tagOccs_getElem s (i + 1) hi
        have hs1 := tagOccs_getElem_snd_of_isDOW hs.1 i (by omega)
        have hs2 := tagOccs_getElem_snd_of_isDOW hs.1 (i + 1) hi
        simp [congrArg Prod.fst h1, congrArg Prod.fst h2, hs1, hs2]
  constructor
  · rintro ⟨i, hi, hpb⟩
    have hne_comp : s[i]'(by omega) ≠ s[i + 1]'hi := by
      intro hsame
      exact expandLex_not_posBonded_same_comp hs ht hl hw hi hsame hpb
    have hocc_i := occLen_pos hs hl (j := i) (by omega)
    have hocc_i1 := occLen_pos hs hl (j := i + 1) hi
    have hpos_bs_i : 1 ≤ blkStart m s l (i + 1) := by rw [blkStart_succ]; omega
    have hp1 : blkStart m s l (i + 1) - 1 + 1 < w.length := hpb.1
    have hbm1 : blkStart m s l (i + 1) - 1 = blkStart m s l i + (occLen m s l i - 1) := by
      rw [blkStart_succ]; omega
    have hbp1 : blkStart m s l (i + 1) - 1 + 1 = blkStart m s l (i + 1) + 0 := by omega
    set p1 := (mate hw ⟨blkStart m s l (i + 1) - 1, by omega⟩).val
    set p2 := (mate hw ⟨blkStart m s l (i + 1) - 1 + 1, hp1⟩).val
    have hadj : IsAdj p1 p2 := hpb.2.2
    have hwl : (expandLex m s t l).length = w.length := rfl
    have hmp1 := expandLex_mate_val (t := t) (l := l) hs hw i (by omega) (occLen m s l i - 1) (by omega) (by omega)
    have hmp2 := expandLex_mate_val (t := t) (l := l) hs hw (i + 1) hi 0 (by omega) (by omega)
    have hp1_eq : p1 = blkStart m s l (mate hs.1 ⟨i, by omega⟩).val +
        (if typeAt t (s[i]'(by omega)) == 2 then 0 else occLen m s l i - 1) := by
      have hf1 : (⟨blkStart m s l (i + 1) - 1, by omega⟩ : Fin w.length) =
          ⟨blkStart m s l i + (occLen m s l i - 1), by omega⟩ := Fin.ext hbm1
      have hsub : occLen m s l i - 1 - (occLen m s l i - 1) = 0 := by omega
      simpa [p1, hf1, hsub] using hmp1
    have hp2_eq : p2 = blkStart m s l (mate hs.1 ⟨i + 1, hi⟩).val +
        (if typeAt t (s[i + 1]'hi) == 2 then occLen m s l (i + 1) - 1 else 0) := by
      have hf2 : (⟨blkStart m s l (i + 1) - 1 + 1, hp1⟩ : Fin w.length) =
          ⟨blkStart m s l (i + 1) + 0, by omega⟩ := Fin.ext hbp1
      simpa [p2, hf2] using hmp2
    set ji := (mate hs.1 ⟨i, by omega⟩).val
    set ji1 := (mate hs.1 ⟨i + 1, hi⟩).val
    have hji_lt : ji < s.length := (mate hs.1 ⟨i, by omega⟩).isLt
    have hji1_lt : ji1 < s.length := (mate hs.1 ⟨i + 1, hi⟩).isLt
    have hji_ne : ji ≠ ji1 := by
      intro heq
      have hfin : mate hs.1 ⟨i, by omega⟩ = mate hs.1 ⟨i + 1, hi⟩ := Fin.ext heq
      have := congrArg Fin.val (mate_injective hs.1 hfin)
      dsimp at this; omega
    have hocc_ji : occLen m s l ji = occLen m s l i := by
      rw [occLen_eq_of_isLeximinDOW hs hji_lt, occLen_eq_of_isLeximinDOW hs (by omega)]
      have hg : s[ji]'hji_lt = s[i]'(by omega) := mate_get hs.1 ⟨i, by omega⟩
      congr 1; apply Fin.ext; dsimp; omega
    have hocc_ji1 : occLen m s l ji1 = occLen m s l (i + 1) := by
      rw [occLen_eq_of_isLeximinDOW hs hji1_lt, occLen_eq_of_isLeximinDOW hs hi]
      have hg : s[ji1]'hji1_lt = s[i + 1]'hi := mate_get hs.1 ⟨i + 1, hi⟩
      congr 1; apply Fin.ext; dsimp; omega
    set j := min ji ji1
    have hj_adj : IsAdj ji ji1 := by
      have hp1_lo : blkStart m s l ji ≤ p1 := by rw [hp1_eq]; omega
      have hp1_hi : p1 < blkStart m s l (ji + 1) := by
        rw [hp1_eq, blkStart_succ, hocc_ji]; split_ifs <;> omega
      have hp2_lo : blkStart m s l ji1 ≤ p2 := by rw [hp2_eq]; omega
      have hp2_hi : p2 < blkStart m s l (ji1 + 1) := by
        rw [hp2_eq, blkStart_succ, hocc_ji1]; split_ifs <;> omega
      rcases lt_or_gt_of_ne hji_ne with hlt | hgt
      · left
        by_contra hne_s
        have hstep := blkStart_strictMono hs hl (a := ji + 1) (b := ji1) (by omega) (by omega)
        rcases hadj with h1 | h1 <;> omega
      · right
        by_contra hne_s
        have hstep := blkStart_strictMono hs hl (a := ji1 + 1) (b := ji) (by omega) (by omega)
        rcases hadj with h1 | h1 <;> omega
    have hj1_lt : j + 1 < s.length := by
      have hmax : j + 1 = max ji ji1 := isAdj_min_max hj_adj
      rw [hmax]; exact max_lt hji_lt hji1_lt
    have hmin_p : min p1 p2 = blkStart m s l (j + 1) - 1 := by
      have hp1_lo : blkStart m s l ji ≤ p1 := by rw [hp1_eq]; omega
      have hp1_hi : p1 < blkStart m s l (ji + 1) := by
        rw [hp1_eq, blkStart_succ, hocc_ji]; split_ifs <;> omega
      have hp2_lo : blkStart m s l ji1 ≤ p2 := by rw [hp2_eq]; omega
      have hp2_hi : p2 < blkStart m s l (ji1 + 1) := by
        rw [hp2_eq, blkStart_succ, hocc_ji1]; split_ifs <;> omega
      rcases hj_adj with h1 | h1
      · have hj1_eq : j + 1 = ji1 := by omega
        rw [h1] at hp1_hi
        rw [hj1_eq]
        rcases hadj with h2 | h2 <;> omega
      · have hj1_eq : j + 1 = ji := by omega
        rw [h1] at hp2_hi
        rw [hj1_eq]
        rcases hadj with h2 | h2 <;> omega
    have hmax_p : max p1 p2 = blkStart m s l (j + 1) := by
      have h1 := isAdj_min_max hadj
      have hocc_j := occLen_pos hs hl (j := j) (by omega)
      have hpos_bs : 1 ≤ blkStart m s l (j + 1) := by rw [blkStart_succ]; omega
      omega
    have hne_comp_j : s[j]'(by omega) ≠ s[j + 1]'hj1_lt := by
      have hm1_get := mate_get hs.1 ⟨i, by omega⟩
      have hm2_get := mate_get hs.1 ⟨i + 1, hi⟩
      rcases hj_adj with h1 | h1
      · have hj_eq : j = ji := by omega
        have hj1_eq : j + 1 = ji1 := by omega
        intro hsame
        apply hne_comp
        have e1 : s[j]'(by omega) = s[i]'(by omega) := by simpa [hj_eq, ji] using hm1_get
        have e2 : s[j + 1]'hj1_lt = s[i + 1]'hi := by simpa [hj1_eq, ji1] using hm2_get
        rw [← e1, ← e2, hsame]
      · have hj_eq : j = ji1 := by omega
        have hj1_eq : j + 1 = ji := by omega
        intro hsame
        apply hne_comp
        have e1 : s[j]'(by omega) = s[i + 1]'hi := by simpa [hj_eq, ji1] using hm2_get
        have e2 : s[j + 1]'hj1_lt = s[i]'(by omega) := by simpa [hj1_eq, ji] using hm1_get
        rw [← e2, ← e1, hsame]
    have hji_sep : j ≥ i + 2 ∨ i ≥ j + 2 := by
      have hne_ji : ji ≠ i := fun h => mate_ne hs.1 ⟨i, by omega⟩ (Fin.ext h)
      have hne_ji1 : ji1 ≠ i + 1 := fun h => mate_ne hs.1 ⟨i + 1, hi⟩ (Fin.ext h)
      have hne_ji_i1 : ji ≠ i + 1 := by
        intro h
        apply hne_comp
        have := mate_get hs.1 ⟨i, by omega⟩
        simpa [ji, h] using this.symm
      have hne_ji1_i : ji1 ≠ i := by
        intro h
        apply hne_comp
        have := mate_get hs.1 ⟨i + 1, hi⟩
        simpa [ji1, h] using this
      rcases hj_adj with h1 | h1 <;> omega
    let ai := rightEnd (s[i]'(by omega)) (decide ((mate hs.1 ⟨i, by omega⟩).val < i))
                (typeAt t (s[i]'(by omega)))
    let bi := leftEnd (s[i + 1]'hi) (decide ((mate hs.1 ⟨i + 1, hi⟩).val < i + 1))
                (typeAt t (s[i + 1]'hi))
    let aj := rightEnd (s[j]'(by omega)) (decide ((mate hs.1 ⟨j, by omega⟩).val < j))
                (typeAt t (s[j]'(by omega)))
    let bj := leftEnd (s[j + 1]'hj1_lt) (decide ((mate hs.1 ⟨j + 1, hj1_lt⟩).val < j + 1))
                (typeAt t (s[j + 1]'hj1_lt))
    have hai_lt : blkStart m s l (i + 1) - 1 < w.length := by omega
    have hbi_lt : blkStart m s l (i + 1) < w.length := by omega
    have haj_lt : blkStart m s l (j + 1) - 1 < w.length := by
      rw [← hmin_p]; exact min_lt_iff.mpr (Or.inl (mate hw _).isLt)
    have hbj_lt : blkStart m s l (j + 1) < w.length := by
      rw [← hmax_p]; exact max_lt (mate hw _).isLt (mate hw _).isLt
    have hwi1 : w[blkStart m s l (i + 1) - 1]'hai_lt = endSym m l ai :=
      endSym_rightEnd hs ht hl i (by omega) hai_lt
    have hwi2 : w[blkStart m s l (i + 1)]'hbi_lt = endSym m l bi :=
      endSym_leftEnd hs ht hl (i + 1) hi hbi_lt
    have hwj1 : w[blkStart m s l (j + 1) - 1]'haj_lt = endSym m l aj :=
      endSym_rightEnd hs ht hl j (by omega) haj_lt
    have hwj2 : w[blkStart m s l (j + 1)]'hbj_lt = endSym m l bj :=
      endSym_leftEnd hs ht hl (j + 1) hj1_lt hbj_lt
    have hwp1_eq : w[p1]'(mate hw _).isLt = endSym m l ai := by
      rw [← hwi1]; exact mate_get hw ⟨blkStart m s l (i + 1) - 1, hai_lt⟩
    have hwp2_eq : w[p2]'(mate hw _).isLt = endSym m l bi := by
      rw [← hwi2]
      have h1 := mate_get hw ⟨blkStart m s l (i + 1) - 1 + 1, hp1⟩
      have hidx : blkStart m s l (i + 1) - 1 + 1 = blkStart m s l (i + 1) := by omega
      have h2 : w[blkStart m s l (i + 1) - 1 + 1]'hp1 = w[blkStart m s l (i + 1)]'hbi_lt := by
        congr 1
      exact h1.trans h2
    have hsame_ab : sameUnordPair ai bi aj bj = true := by
      apply sameUnordPair_of_endSym_eq hl
        (rightEnd_valid ((hs.2.1 _).mp (List.getElem_mem (by omega))))
        (leftEnd_valid ((hs.2.1 _).mp (List.getElem_mem hi)))
        (rightEnd_valid ((hs.2.1 _).mp (List.getElem_mem (by omega))))
        (leftEnd_valid ((hs.2.1 _).mp (List.getElem_mem hj1_lt)))
      rcases hadj with h1 | h1
      · left
        have hp1m : p1 = blkStart m s l (j + 1) - 1 := by omega
        have hp2m : p2 = blkStart m s l (j + 1) := by omega
        exact ⟨by rw [← hwp1_eq, ← hwj1]; congr 1, by rw [← hwp2_eq, ← hwj2]; congr 1⟩
      · right
        have hp2m : p2 = blkStart m s l (j + 1) - 1 := by omega
        have hp1m : p1 = blkStart m s l (j + 1) := by omega
        exact ⟨by rw [← hwp1_eq, ← hwj2]; congr 1, by rw [← hwp2_eq, ← hwj1]; congr 1⟩
    have hmem_i : (i, ai, bi) ∈ bndList t (tagOccs s) 0 :=
      (hmem_bnd i ai bi).mpr ⟨hi, hne_comp, rfl, rfl⟩
    have hmem_j : (j, aj, bj) ∈ bndList t (tagOccs s) 0 :=
      (hmem_bnd j aj bj).mpr ⟨hj1_lt, hne_comp_j, rfl, rfl⟩
    rcases hji_sep with hge | hge
    · exact ⟨i, ai, bi, j, aj, bj, hmem_i, hmem_j, hge, hsame_ab⟩
    · refine ⟨j, aj, bj, i, ai, bi, hmem_j, hmem_i, hge, ?_⟩
      unfold sameUnordPair at hsame_ab ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsame_ab ⊢
      rcases hsame_ab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
  · rintro ⟨i, ai, bi, j, aj, bj, hmi, hmj, hge, hsame⟩
    rcases (hmem_bnd i ai bi).mp hmi with ⟨hi, hne_i, rfl, rfl⟩
    rcases (hmem_bnd j aj bj).mp hmj with ⟨hj, hne_j, rfl, rfl⟩
    refine ⟨i, hi, ?_⟩
    have hocc_i := occLen_pos hs hl (j := i) (by omega)
    have hocc_i1 := occLen_pos hs hl (j := i + 1) hi
    have hocc_j := occLen_pos hs hl (j := j) (by omega)
    have hocc_j1 := occLen_pos hs hl (j := j + 1) hj
    have hpos_i : 1 ≤ blkStart m s l (i + 1) := by rw [blkStart_succ]; omega
    have hpos_j : 1 ≤ blkStart m s l (j + 1) := by rw [blkStart_succ]; omega
    have hi1_lt : blkStart m s l (i + 1) - 1 + 1 < w.length := by
      rw [expandLex_length_eq_blkStart]
      have h1 := blkStart_strictMono hs hl (a := i + 1) (b := s.length) (by omega) (le_refl _)
      omega
    have hj1_lt : blkStart m s l (j + 1) < w.length := by
      rw [expandLex_length_eq_blkStart]
      exact blkStart_strictMono hs hl (a := j + 1) (b := s.length) (by omega) (le_refl _)
    have hwl : (expandLex m s t l).length = w.length := rfl
    have hsep_pos : blkStart m s l (i + 1) < blkStart m s l (j + 1) - 1 := by
      have hmono := blkStart_mono m s l (a := i + 2) (b := j) (by omega)
      have hstep1 : blkStart m s l (i + 1) + 1 ≤ blkStart m s l (i + 2) := by
        have hsu : blkStart m s l (i + 2) = blkStart m s l (i + 1) + occLen m s l (i + 1) :=
          blkStart_succ m s l (i + 1)
        omega
      have hstep2 : blkStart m s l j + 1 ≤ blkStart m s l (j + 1) := by
        rw [blkStart_succ]; omega
      omega
    have hwi1 : w[blkStart m s l (i + 1) - 1]'(by omega) =
        endSym m l (rightEnd (s[i]'(by omega)) (decide ((mate hs.1 ⟨i, by omega⟩).val < i))
          (typeAt t (s[i]'(by omega)))) :=
      endSym_rightEnd hs ht hl i (by omega) (by omega)
    have hwi2 : w[blkStart m s l (i + 1) - 1 + 1]'hi1_lt =
        endSym m l (leftEnd (s[i + 1]'hi) (decide ((mate hs.1 ⟨i + 1, hi⟩).val < i + 1))
          (typeAt t (s[i + 1]'hi))) := by
      have h := endSym_leftEnd hs ht hl (i + 1) hi (by omega)
      have heq : blkStart m s l (i + 1) - 1 + 1 = blkStart m s l (i + 1) := by omega
      simpa [heq] using h
    have hwj1 : w[blkStart m s l (j + 1) - 1]'(by omega) =
        endSym m l (rightEnd (s[j]'(by omega)) (decide ((mate hs.1 ⟨j, by omega⟩).val < j))
          (typeAt t (s[j]'(by omega)))) :=
      endSym_rightEnd hs ht hl j (by omega) (by omega)
    have hwj2 : w[blkStart m s l (j + 1)]'hj1_lt =
        endSym m l (leftEnd (s[j + 1]'hj) (decide ((mate hs.1 ⟨j + 1, hj⟩).val < j + 1))
          (typeAt t (s[j + 1]'hj))) :=
      endSym_leftEnd hs ht hl (j + 1) hj hj1_lt
    refine ⟨hi1_lt, ?_, ?_⟩
    · intro heq
      rw [hwi1, hwi2] at heq
      have hpair := endSym_inj hl
        (rightEnd_valid ((hs.2.1 _).mp (List.getElem_mem (by omega))))
        (leftEnd_valid ((hs.2.1 _).mp (List.getElem_mem hi))) heq
      have hf := congrArg Prod.fst hpair
      simp [rightEnd, leftEnd] at hf
      exact hne_i hf
    · unfold sameUnordPair at hsame
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hsame
      rcases hsame with ⟨he1, he2⟩ | ⟨he1, he2⟩
      · have hm1 : (mate hw ⟨blkStart m s l (i + 1) - 1, by omega⟩).val =
            blkStart m s l (j + 1) - 1 := by
          have hfin : (⟨blkStart m s l (j + 1) - 1, by omega⟩ : Fin w.length) =
              mate hw ⟨blkStart m s l (i + 1) - 1, by omega⟩ :=
            eq_mate_of_ne_of_get_eq hw
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              (by rw [hwj1, hwi1, he1])
          exact (congrArg Fin.val hfin).symm
        have hm2 : (mate hw ⟨blkStart m s l (i + 1) - 1 + 1, hi1_lt⟩).val =
            blkStart m s l (j + 1) := by
          have hfin : (⟨blkStart m s l (j + 1), hj1_lt⟩ : Fin w.length) =
              mate hw ⟨blkStart m s l (i + 1) - 1 + 1, hi1_lt⟩ :=
            eq_mate_of_ne_of_get_eq hw
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              (by rw [hwj2, hwi2, he2])
          exact (congrArg Fin.val hfin).symm
        rw [hm1, hm2]
        exact Or.inl (by omega)
      · have hm1 : (mate hw ⟨blkStart m s l (i + 1) - 1, by omega⟩).val =
            blkStart m s l (j + 1) := by
          have hfin : (⟨blkStart m s l (j + 1), hj1_lt⟩ : Fin w.length) =
              mate hw ⟨blkStart m s l (i + 1) - 1, by omega⟩ :=
            eq_mate_of_ne_of_get_eq hw
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              (by rw [hwj2, hwi1, he1])
          exact (congrArg Fin.val hfin).symm
        have hm2 : (mate hw ⟨blkStart m s l (i + 1) - 1 + 1, hi1_lt⟩).val =
            blkStart m s l (j + 1) - 1 := by
          have hfin : (⟨blkStart m s l (j + 1) - 1, by omega⟩ : Fin w.length) =
              mate hw ⟨blkStart m s l (i + 1) - 1 + 1, hi1_lt⟩ :=
            eq_mate_of_ne_of_get_eq hw
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              (by rw [hwj1, hwi2, he2])
          exact (congrArg Fin.val hfin).symm
        rw [hm1, hm2]
        exact Or.inr (by omega)

/-! ### Exact `blockSet` and `firstBlocks` when `hasExtBondB s t = false` -/

lemma expandLex_isBlock_iff_of_no_extBond {m n : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s) (ht : t ∈ genTypes m) (hl : l ∈ ValidLengths m t n)
    (hno : hasExtBondB s t = false) (hw : IsDOW (expandLex m s t l))
    (a b : ℕ) :
    IsBlock hw a b ↔ ∃ j < s.length, a = blkStart m s l j ∧ b = blkStart m s l (j + 1) - 1 := by
  have hno_bnd : ∀ i, i + 1 < s.length → ¬ PosBonded hw (blkStart m s l (i + 1) - 1) := by
    intro i hi hpb
    have := (expandLex_hasExtBond_iff hs ht hl hw).mp ⟨i, hi, hpb⟩
    rw [hno] at this; simp at this
  have hblk_j : ∀ j < s.length, IsBlock hw (blkStart m s l j) (blkStart m s l (j + 1) - 1) := by
    intro j hj
    have hocc_pos := occLen_pos hs hl hj
    have hlt : blkStart m s l (j + 1) - 1 < (expandLex m s t l).length := by
      rw [expandLex_length_eq_blkStart]
      have hmono := blkStart_mono m s l (a := j + 1) (b := s.length) (by omega)
      rw [blkStart_succ] at hmono ⊢; omega
    refine ⟨by rw [blkStart_succ]; omega, hlt, ?_, ?_, ?_⟩
    · cases j with
      | zero => left; exact blkStart_zero m s l
      | succ j' => right; exact hno_bnd j' hj
    · by_cases hlast : j + 1 = s.length
      · left
        rw [expandLex_length_eq_blkStart, ← hlast]
        rw [blkStart_succ]; omega
      · right; exact hno_bnd j (by omega)
    · intro k hk1 hk2
      have hsub : k = blkStart m s l j + (k - blkStart m s l j) := by omega
      rw [hsub]
      apply expandLex_posBonded_internal hs hw hj
      rw [blkStart_succ] at hk2; omega
  constructor
  · intro hab
    have halt : a < (expandLex m s t l).length := by have := hab.1; have := hab.2.1; omega
    rcases exists_unique_blk_of_lt halt with ⟨j, hj, k, hk, ha_eq⟩
    have hj_blk := hblk_j j hj
    have huniq := isBlock_unique_of_mem hab hj_blk ⟨le_refl _, hab.1⟩
      ⟨by omega, by rw [blkStart_succ]; omega⟩
    exact ⟨j, hj, huniq.1, huniq.2⟩
  · rintro ⟨j, hj, rfl, rfl⟩
    exact hblk_j j hj

lemma expandLex_card_firstBlocks_of_no_extBond {m n : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s) (ht : t ∈ genTypes m) (hl : l ∈ ValidLengths m t n)
    (hno : hasExtBondB s t = false) (hw : IsDOW (expandLex m s t l)) :
    (firstBlocks hw).card = m := by
  have hblk_card : (blockSet hw).card = s.length := by
    have hset : blockSet hw =
        (Finset.range s.length).image (fun j => (blkStart m s l j, blkStart m s l (j + 1) - 1)) := by
      ext p
      rw [mem_blockSet_iff, expandLex_isBlock_iff_of_no_extBond hs ht hl hno hw, Finset.mem_image]
      simp only [Finset.mem_range]
      constructor
      · rintro ⟨j, hj, hp1, hp2⟩; exact ⟨j, hj, Prod.ext hp1.symm hp2.symm⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl, rfl⟩
    rw [hset, Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hf := congrArg Prod.fst heq
    dsimp at hf
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := blkStart_strictMono hs hl hlt (by omega); omega
    · have := blkStart_strictMono hs hl hgt (by omega); omega
  have h2m : s.length = 2 * m := isLeximinDOW_length_eq hs
  have h2f := card_blockSet_eq_two_mul_firstBlocks hw
  omega

lemma expandLex_firstBlocks_iff_idxOf {m n : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s) (ht : t ∈ genTypes m) (hl : l ∈ ValidLengths m t n)
    (hno : hasExtBondB s t = false) (hw : IsDOW (expandLex m s t l))
    (p : ℕ × ℕ) :
    p ∈ firstBlocks hw ↔
      ∃ x, 1 ≤ x ∧ x ≤ m ∧
        p = (blkStart m s l (s.idxOf x), blkStart m s l (s.idxOf x + 1) - 1) := by
  classical
  have hmb_j : ∀ j (hj : j < s.length),
      mateBlock hw (blkStart m s l j, blkStart m s l (j + 1) - 1) =
      (blkStart m s l (mate hs.1 ⟨j, hj⟩).val, blkStart m s l ((mate hs.1 ⟨j, hj⟩).val + 1) - 1) := by
    intro j hj
    have hblk := (expandLex_isBlock_iff_of_no_extBond hs ht hl hno hw _ _).mpr ⟨j, hj, rfl, rfl⟩
    have hmb := mateBlock_spec hw (p := (blkStart m s l j, blkStart m s l (j + 1) - 1)) hblk
    rcases (expandLex_isBlock_iff_of_no_extBond hs ht hl hno hw _ _).mp hmb.1 with ⟨j', hj', hq1, hq2⟩
    have hocc_pos := occLen_pos hs hl hj
    have h0_lt : blkStart m s l j + 0 < (expandLex m s t l).length := by
      rw [expandLex_length_eq_blkStart]
      have := blkStart_mono m s l (a := j + 1) (b := s.length) (by omega)
      rw [blkStart_succ] at this; omega
    have hm0 := expandLex_mate_val (t := t) (l := l) hs hw j hj 0 (by omega) h0_lt
    have hm0_in_q : (mateBlock hw (blkStart m s l j, blkStart m s l (j + 1) - 1)).1 ≤
          (mate hw ⟨blkStart m s l j + 0, h0_lt⟩).val ∧
        (mate hw ⟨blkStart m s l j + 0, h0_lt⟩).val ≤
          (mateBlock hw (blkStart m s l j, blkStart m s l (j + 1) - 1)).2 := by
      rcases hmb.2.2.2 with hrep | hret
      · have h0 := hrep 0 (Nat.zero_le _)
        have hfeq : (⟨blkStart m s l j + 0, h0_lt⟩ : Fin (expandLex m s t l).length) =
            ⟨blkStart m s l j + 0, by omega⟩ := rfl
        rw [hfeq, h0]; have := hmb.1.1; omega
      · have h0 := hret 0 (Nat.zero_le _)
        have hfeq : (⟨blkStart m s l j + 0, h0_lt⟩ : Fin (expandLex m s t l).length) =
            ⟨blkStart m s l j + 0, by omega⟩ := rfl
        rw [hfeq, h0]; have := hmb.1.1; omega
    rw [hm0, hq1, hq2] at hm0_in_q
    set jm := (mate hs.1 ⟨j, hj⟩).val
    have hjm_lt : jm < s.length := (mate hs.1 ⟨j, hj⟩).isLt
    have hocc_jm : occLen m s l jm = occLen m s l j := by
      rw [occLen_eq_of_isLeximinDOW hs hjm_lt, occLen_eq_of_isLeximinDOW hs hj]
      have hget : s[jm]'hjm_lt = s[j]'hj := mate_get hs.1 ⟨j, hj⟩
      congr 1; apply Fin.ext; dsimp; omega
    have hpos_j' : 1 ≤ blkStart m s l (j' + 1) := by
      rw [blkStart_succ]; have := occLen_pos hs hl hj'; omega
    have hj'_eq : j' = jm := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · have hmono := blkStart_mono m s l (a := j' + 1) (b := jm) (by omega)
        split_ifs at hm0_in_q <;> omega
      · have hmono := blkStart_mono m s l (a := jm + 1) (b := j') (by omega)
        rw [blkStart_succ, hocc_jm] at hmono
        split_ifs at hm0_in_q <;> omega
    exact Prod.ext (by rw [hq1, hj'_eq]) (by rw [hq2, hj'_eq])
  simp only [firstBlocks, Finset.mem_filter, mem_blockSet_iff,
    expandLex_isBlock_iff_of_no_extBond hs ht hl hno hw]
  constructor
  · rintro ⟨⟨j, hj, hp1, hp2⟩, hlt_mate⟩
    have hp_eq : p = (blkStart m s l j, blkStart m s l (j + 1) - 1) := Prod.ext hp1 hp2
    rw [hp_eq, hmb_j j hj] at hlt_mate
    dsimp only at hlt_mate
    have hj_lt_m : j < (mate hs.1 ⟨j, hj⟩).val := by
      by_contra hge
      have hmono := blkStart_mono m s l (a := (mate hs.1 ⟨j, hj⟩).val) (b := j) (by omega)
      omega
    have hx : 1 ≤ s[j]'hj ∧ s[j]'hj ≤ m := (hs.2.1 _).mp (List.getElem_mem hj)
    have hj_eq_idx : j = s.idxOf (s[j]'hj) := by
      have hidx_lt : s.idxOf (s[j]'hj) < s.length :=
        List.idxOf_lt_length_iff.mpr (List.getElem_mem hj)
      have hidx_le : s.idxOf (s[j]'hj) ≤ j := list_idxOf_le_of_getElem hj
      have hidx_get : s[s.idxOf (s[j]'hj)]'hidx_lt = s[j]'hj := List.getElem_idxOf hidx_lt
      rcases (get_eq_iff_eq_or_eq_mate hs.1 ⟨j, hj⟩ ⟨s.idxOf (s[j]'hj), hidx_lt⟩).mp hidx_get with heq | heq
      · exact (congrArg Fin.val heq).symm
      · have := congrArg Fin.val heq; dsimp at this; omega
    exact ⟨s[j]'hj, hx.1, hx.2, by rw [← hj_eq_idx]; exact hp_eq⟩
  · rintro ⟨x, hx1, hx2, rfl⟩
    have hxmem : x ∈ s := (hs.2.1 x).mpr ⟨hx1, hx2⟩
    have hj_lt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hxmem
    refine ⟨⟨s.idxOf x, hj_lt, rfl, rfl⟩, ?_⟩
    rw [hmb_j (s.idxOf x) hj_lt]
    dsimp only
    have hlt_m : s.idxOf x < (mate hs.1 ⟨s.idxOf x, hj_lt⟩).val := by
      have hm_lt := (mate hs.1 ⟨s.idxOf x, hj_lt⟩).isLt
      have hne : (mate hs.1 ⟨s.idxOf x, hj_lt⟩).val ≠ s.idxOf x :=
        fun h => mate_ne hs.1 ⟨s.idxOf x, hj_lt⟩ (Fin.ext h)
      have hle : s.idxOf x ≤ (mate hs.1 ⟨s.idxOf x, hj_lt⟩).val := by
        have hget : s[(mate hs.1 ⟨s.idxOf x, hj_lt⟩).val]'hm_lt = x := by
          rw [mate_get hs.1 ⟨s.idxOf x, hj_lt⟩, List.getElem_idxOf hj_lt]
        have := list_idxOf_le_of_getElem hm_lt
        rwa [hget] at this
      omega
    exact blkStart_strictMono hs hl hlt_m (by omega)

lemma expandLex_extract_firstBlock {m n : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s) (hl : l ∈ ValidLengths m t n)
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ m) :
    (expandLex m s t l).extract (blkStart m s l (s.idxOf x))
      (blkStart m s l (s.idxOf x + 1) - 1 + 1) =
    List.range' (compOffsetNat m l (x - 1)) (l ⟨x - 1, by omega⟩) := by
  have hxmem : x ∈ s := (hs.2.1 x).mpr ⟨hx1, hx2⟩
  have hj_lt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hxmem
  have hsj : s[s.idxOf x]'hj_lt = x := List.getElem_idxOf hj_lt
  have hocc : occLen m s l (s.idxOf x) = l ⟨x - 1, by omega⟩ := by
    rw [occLen_eq_of_isLeximinDOW hs hj_lt]; congr 1; apply Fin.ext; dsimp; omega
  have hpos := occLen_pos hs hl hj_lt
  have hend_le : blkStart m s l (s.idxOf x + 1) ≤ (expandLex m s t l).length := by
    rw [expandLex_length_eq_blkStart]
    exact blkStart_mono m s l (by omega)
  have hnotsec : decide ((mate hs.1 ⟨s.idxOf x, hj_lt⟩).val < s.idxOf x) = false := by
    have hm_lt := (mate hs.1 ⟨s.idxOf x, hj_lt⟩).isLt
    have hle : s.idxOf x ≤ (mate hs.1 ⟨s.idxOf x, hj_lt⟩).val := by
      have hget : s[(mate hs.1 ⟨s.idxOf x, hj_lt⟩).val]'hm_lt = x := by
        rw [mate_get hs.1 ⟨s.idxOf x, hj_lt⟩, hsj]
      have := list_idxOf_le_of_getElem hm_lt
      rwa [hget] at this
    simp; omega
  apply List.ext_getElem
  · simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, List.length_range']
    rw [blkStart_succ] at hend_le ⊢
    omega
  · intro k hk1 hk2
    simp only [List.length_range'] at hk2
    simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop, List.getElem_range']
    have hlt : blkStart m s l (s.idxOf x) + k < (expandLex m s t l).length := by
      rw [blkStart_succ] at hend_le; omega
    rw [expandLex_getElem_at hs (s.idxOf x) hj_lt k (by omega) hlt]
    dsimp only
    rw [hnotsec, hsj]
    simp

/-! ### Lemma 5: One-step deletion criterion -/

lemma flatMap_eq_of_compOf {α β : Type*} (comp : β → α)
    (f g : α → List β)
    (hf_ne : ∀ x, f x ≠ []) (hg_len : ∀ x, (f x).length = (g x).length)
    (hf_comp : ∀ x b, b ∈ f x → comp b = x)
    (hg_comp : ∀ x b, b ∈ g x → comp b = x) :
    ∀ a b : List α, a.flatMap f = b.flatMap g → a = b ∧ ∀ x ∈ a, f x = g x := by
  intro a
  induction a with
  | nil =>
    intro b heq
    cases b with
    | nil => exact ⟨rfl, by simp⟩
    | cons y bs =>
      exfalso
      simp only [List.flatMap_nil, List.flatMap_cons] at heq
      have hlen := congrArg List.length heq
      simp only [List.length_nil, List.length_append] at hlen
      have hgy : 0 < (g y).length := by
        rw [← hg_len y]; exact List.length_pos_iff.mpr (hf_ne y)
      omega
  | cons x as ih =>
    intro b heq
    cases b with
    | nil =>
      exfalso
      simp only [List.flatMap_cons, List.flatMap_nil] at heq
      have hlen := congrArg List.length heq
      simp only [List.length_nil, List.length_append] at hlen
      have hfx : 0 < (f x).length := List.length_pos_iff.mpr (hf_ne x)
      omega
    | cons y bs =>
      simp only [List.flatMap_cons] at heq
      have hfx_pos : 0 < (f x).length := List.length_pos_iff.mpr (hf_ne x)
      have hgy_pos : 0 < (g y).length := by
        rw [← hg_len y]; exact List.length_pos_iff.mpr (hf_ne y)
      have h0 : (f x)[0]'hfx_pos = (g y)[0]'hgy_pos := by
        have := congrArg (fun l => l[0]?) heq
        simp only [List.getElem?_append_left hfx_pos, List.getElem?_append_left hgy_pos,
          List.getElem?_eq_getElem hfx_pos, List.getElem?_eq_getElem hgy_pos, Option.some.injEq] at this
        exact this
      have hxy : x = y := by
        have h1 := hf_comp x _ (List.getElem_mem hfx_pos)
        have h2 := hg_comp y _ (List.getElem_mem hgy_pos)
        rw [← h1, h0, h2]
      subst hxy
      rcases List.append_inj heq (hg_len x) with ⟨hfg, htail⟩
      rcases ih bs htail with ⟨habs, hall⟩
      refine ⟨by rw [habs], ?_⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hfg
      · exact hall z hz

lemma tagOccsAux_filter_ne (seen xs : List ℕ) (x : ℕ) :
    (tagOccsAux seen xs).filter (fun p => p.1 != x) =
    tagOccsAux (seen.filter (· != x)) (xs.filter (· != x)) := by
  induction xs generalizing seen with
  | nil => simp [tagOccsAux]
  | cons a rest ih =>
    simp only [tagOccsAux, List.filter_cons]
    by_cases hax : a = x
    · subst hax
      simp only [bne_self_eq_false]
      rw [ih (a :: seen)]
      simp
    · have hne : (a != x) = true := bne_iff_ne.mpr hax
      simp only [hne, ↓reduceIte, tagOccsAux]
      congr 1
      · congr 1
        apply Bool.eq_iff_iff.mpr
        simp [List.mem_filter, hne]
      · rw [ih (a :: seen)]
        simp [hne]

lemma tagOccs_filter_ne (s : List ℕ) (x : ℕ) :
    (tagOccs s).filter (fun p => p.1 != x) = tagOccs (s.filter (· != x)) := by
  simpa [tagOccs] using tagOccsAux_filter_ne [] s x

lemma tagOccs_append_nodup (a b : List ℕ) (hnd : a.Nodup) (hb : ∀ y ∈ b, y ∈ a) :
    tagOccs (a ++ b) = a.map (·, false) ++ b.map (·, true) := by
  have haux : ∀ seen xs : List ℕ,
      (∀ y ∈ xs, y ∉ seen) → xs.Nodup →
      tagOccsAux seen xs = xs.map (·, false) := by
    intro seen xs
    induction xs generalizing seen with
    | nil => intro _ _; simp [tagOccsAux]
    | cons z zs ih =>
      intro hdisj hndz
      rcases List.nodup_cons.mp hndz with ⟨hz_not, hnd_zs⟩
      have hz_seen : seen.contains z = false := by
        simp [hdisj z (by simp)]
      simp only [tagOccsAux, hz_seen, List.map_cons]
      congr 1
      apply ih (z :: seen)
      · intro y hy
        simp only [List.mem_cons, not_or]
        exact ⟨fun heq => hz_not (heq ▸ hy), hdisj y (by simp [hy])⟩
      · exact hnd_zs
  have haux_all : ∀ seen xs : List ℕ,
      (∀ y ∈ xs, y ∈ seen) →
      tagOccsAux seen xs = xs.map (·, true) := by
    intro seen xs
    induction xs generalizing seen with
    | nil => intro _; simp [tagOccsAux]
    | cons z zs ih =>
      intro hmem
      have hz_seen : seen.contains z = true := by
        simp [hmem z (by simp)]
      simp only [tagOccsAux, hz_seen, List.map_cons]
      congr 1
      exact ih (z :: seen) (fun y hy => by simp [hmem y (by simp [hy])])
  have hsplit : ∀ seen u v : List ℕ,
      tagOccsAux seen (u ++ v) = tagOccsAux seen u ++ tagOccsAux (u.reverse ++ seen) v := by
    intro seen u v
    induction u generalizing seen with
    | nil => simp [tagOccsAux]
    | cons z zs ih =>
      simp only [List.cons_append, tagOccsAux, List.reverse_cons, List.append_assoc,
        List.nil_append]
      rw [ih (z :: seen)]
  unfold tagOccs
  rw [hsplit [] a b, haux [] a (by simp) hnd, haux_all (a.reverse ++ []) b]
  intro y hy
  simp [hb y hy]

lemma allOtherNe_iff {m : ℕ} {t : List ℕ} (ht : t ∈ genTypes m) (x forbidden : ℕ) :
    allOtherNe t x forbidden = true ↔
      ∀ y, 1 ≤ y → y ≤ m → y ≠ x → typeAt t y ≠ forbidden := by
  have htlen : t.length = m := (mem_genTypes_iff.mp ht).1
  unfold allOtherNe
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, htlen]
  constructor
  · intro hall y hy1 hy2 hyx
    have h := hall (y - 1) (by omega)
    have hne : ¬ (y - 1 + 1 = x) := by omega
    exact h.resolve_left hne
  · intro hall idx hidx
    by_cases heq : idx + 1 = x
    · exact Or.inl heq
    · right
      have h := hall (idx + 1) (by omega) (by omega) heq
      simpa [typeAt] using h

lemma expandLex_filter_del_comp {m : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hs : IsLeximinDOW m s)
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ m) :
    (expandLex m s t l).filter
      (fun v => !(List.range' (compOffsetNat m l (x - 1)) (l ⟨x - 1, by omega⟩)).contains v) =
    (tagOccs (s.filter (· != x))).flatMap (fun p => blockWord m t l p.1 p.2) := by
  unfold expandLex
  rw [List.filter_flatMap, ← tagOccs_filter_ne s x]
  set rng := List.range' (compOffsetNat m l (x - 1)) (l ⟨x - 1, by omega⟩)
  have hpiece : ∀ p ∈ tagOccs s,
      (blockWord m t l p.1 p.2).filter (fun v => !rng.contains v) =
      if p.1 != x then blockWord m t l p.1 p.2 else [] := by
    intro p hp
    have hp1_mem : p.1 ∈ s := by
      rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
      rw [tagOccs_length] at hj
      rw [tagOccs_getElem s j hj]
      exact List.getElem_mem hj
    have hpy : 1 ≤ p.1 ∧ p.1 ≤ m := (hs.2.1 p.1).mp hp1_mem
    by_cases hpx : p.1 = x
    · subst hpx
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_eq_nil_iff]
      intro v hv
      unfold blockWord at hv
      rw [dif_pos hpy] at hv
      have hvr : v ∈ rng := by
        split_ifs at hv
        · exact List.mem_reverse.mp hv
        · exact hv
      simp [hvr]
    · have hneB : (p.1 != x) = true := bne_iff_ne.mpr hpx
      simp only [hneB, ↓reduceIte]
      rw [List.filter_eq_self]
      intro v hv
      have hv_not : v ∉ rng := by
        intro hvr
        unfold blockWord at hv
        rw [dif_pos hpy] at hv
        have hv1 : v ∈ List.range' (compOffsetNat m l (p.1 - 1)) (l ⟨p.1 - 1, by omega⟩) := by
          split_ifs at hv
          · exact List.mem_reverse.mp hv
          · exact hv
        rw [List.mem_range'] at hv1 hvr
        rcases hv1 with ⟨k1, hk1, hv1_eq⟩
        rcases hvr with ⟨k2, hk2, hv2_eq⟩
        have hc := comp_eq_of_mem_range (l := l)
          (c₁ := ⟨p.1 - 1, by omega⟩) (c₂ := ⟨x - 1, by omega⟩) (v := v)
          ⟨by dsimp; omega, by dsimp; omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
        have := congrArg Fin.val hc; dsimp at this; omega
      simp [hv_not]
  have hgen : ∀ L : List (ℕ × Bool),
      (∀ p ∈ L, (blockWord m t l p.1 p.2).filter (fun v => !rng.contains v) =
        if p.1 != x then blockWord m t l p.1 p.2 else []) →
      L.flatMap (fun p => (blockWord m t l p.1 p.2).filter (fun v => !rng.contains v)) =
      (L.filter (fun p => p.1 != x)).flatMap (fun p => blockWord m t l p.1 p.2) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a rest ih =>
      intro h
      simp only [List.flatMap_cons, List.filter_cons]
      rw [h a (by simp), ih (fun p hp => h p (by simp [hp]))]
      split_ifs <;> simp
  exact hgen (tagOccs s) hpiece

lemma range'_ne_reverse {start len : ℕ} (hlen : 2 ≤ len) :
    List.range' start len ≠ (List.range' start len).reverse := by
  intro heq
  have h0 := congrArg (fun l => l[0]?) heq
  have hpos : 0 < len := by omega
  have hlt1 : 0 < (List.range' start len).length := by simp [hpos]
  have hlt2 : 0 < (List.range' start len).reverse.length := by simp [hpos]
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at h0
  simp only [Option.some.injEq, List.getElem_range', List.getElem_reverse, List.length_range'] at h0
  omega

lemma blockWord_mem_iff_range' {m : ℕ} {t : List ℕ} {l : Fin m → ℕ} {y : ℕ} {isSec : Bool}
    (hy : 1 ≤ y ∧ y ≤ m) (v : ℕ) :
    v ∈ blockWord m t l y isSec ↔
      v ∈ List.range' (compOffsetNat m l (y - 1)) (l ⟨y - 1, by omega⟩) := by
  unfold blockWord
  rw [dif_pos hy]
  split_ifs <;> simp

lemma expandLex_del_oneStep_iff {m n : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hm : 2 ≤ m) (hs : IsLeximinDOW m s) (ht : t ∈ genTypes m) (hl : l ∈ ValidLengths m t n)
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ m) :
    Reduces ((expandLex m s t l).filter
      (fun v => !(List.range' (compOffsetNat m l (x - 1)) (l ⟨x - 1, by omega⟩)).contains v)) [] ↔
    (skelDelRep m s x = true ∧ allOtherNe t x 2 = true) ∨
    (skelDelRet m s x = true ∧ allOtherNe t x 1 = true) := by
  rw [expandLex_filter_del_comp hs hx1 hx2]
  set rem := s.filter (· != x)
  have hrem_dow : IsDOW rem := by
    refine ⟨?_, ?_⟩
    · intro y hy
      exact hs.1.1 y (List.mem_filter.mp hy).1
    · intro y hy
      rcases List.mem_filter.mp hy with ⟨hys, hyx⟩
      have hcf : ∀ L : List ℕ, (L.filter (· != x)).count y = L.count y := by
        intro L; induction L with
        | nil => simp
        | cons a as ih =>
          simp only [List.filter_cons, List.count_cons]
          by_cases ha : (a != x) = true
          · rw [if_pos ha, List.count_cons, ih]
          · rw [if_neg ha, ih]
            have hne : (a == y) = false := by
              simp only [beq_eq_false_iff_ne]; intro heq; subst heq; exact ha hyx
            simp [hne]
      rw [hcf]; exact hs.1.2 y hys
  have hrem_mem : ∀ y, y ∈ rem ↔ 1 ≤ y ∧ y ≤ m ∧ y ≠ x := by
    intro y
    simp only [rem, List.mem_filter, hs.2.1, bne_iff_ne]
    tauto
  have hrem_len : rem.length = 2 * (m - 1) := by
    rw [isDOW_length_eq_two_mul hrem_dow]
    have hto : rem.toFinset = (Finset.Icc 1 m).erase x := by
      ext y
      simp only [List.mem_toFinset, hrem_mem, Finset.mem_erase, Finset.mem_Icc]
      tauto
    rw [hto, Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hx1, hx2⟩), Nat.card_Icc]
    omega
  set a := rem.take (m - 1)
  set b := rem.drop (m - 1)
  have hrem_ab : rem = a ++ b := (List.take_append_drop (m - 1) rem).symm
  have halen : a.length = m - 1 := by simp [a, hrem_len]; omega
  set wx := (tagOccs rem).flatMap (fun p => blockWord m t l p.1 p.2)
  have hbase_ne : ∀ y, 1 ≤ y → y ≤ m → blockWord m t l y false ≠ [] := by
    intro y hy1 hy2 hnil
    have := congrArg List.length hnil
    rw [blockWord_length m t l y false ⟨hy1, hy2⟩] at this
    have hpos := validLengths_pos hl ⟨y - 1, by omega⟩
    simp at this; omega
  constructor
  · intro hred
    rcases reduces_nil_iff.mp hred with ⟨α, _, hwx_eq⟩
    have hwx_dow : IsDOW wx := by
      have hw_dow := (expandLex_isLeximinDOW hs hl).1
      have hwx_filt : wx = (expandLex m s t l).filter
          (fun v => !(List.range' (compOffsetNat m l (x - 1)) (l ⟨x - 1, by omega⟩)).contains v) :=
        (expandLex_filter_del_comp hs hx1 hx2).symm
      rw [hwx_filt]
      refine ⟨fun v hv => hw_dow.1 v (List.mem_filter.mp hv).1, fun v hv => ?_⟩
      rcases List.mem_filter.mp hv with ⟨hvw, hvp⟩
      set p := fun v => !(List.range' (compOffsetNat m l (x - 1)) (l ⟨x - 1, by omega⟩)).contains v
      have hcf : ∀ L : List ℕ, (L.filter p).count v = L.count v := by
        intro L; induction L with
        | nil => simp
        | cons a as ih =>
          simp only [List.filter_cons, List.count_cons]
          by_cases ha : p a = true
          · rw [if_pos ha, List.count_cons, ih]
          · rw [if_neg ha, ih]
            have hne : (a == v) = false := by
              simp only [beq_eq_false_iff_ne]; intro heq; subst heq; exact ha hvp
            simp [hne]
      rw [hcf]; exact hw_dow.2 v hvw
    have hα_nodup : α.Nodup := by
      have hsplit : wx = [] ++ α ++ [] ++ (if wx = α ++ α then α else α.reverse) ++ [] := by
        rcases hwx_eq with h1 | h1
        · simp [h1]
        · by_cases h2 : wx = α ++ α <;> simp [h1]
      have hβ : (if wx = α ++ α then α else α.reverse) = α ∨
          (if wx = α ++ α then α else α.reverse) = α.reverse := by split_ifs <;> simp
      exact (isDOW_reduces_decomp hwx_dow hβ hsplit).1
    have hwx_len : wx.length = 2 * α.length := by
      rcases hwx_eq with h1 | h1
      · rw [h1, List.length_append, two_mul]
      · rw [h1, List.length_append, List.length_reverse, two_mul]
    set pLen := pieceLen (tagOccs rem) (fun p => blockWord m t l p.1 p.2)
    set pStart : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, pLen i
    have hpStart_zero : pStart 0 = 0 := by simp [pStart]
    have hpStart_succ : ∀ j, pStart (j + 1) = pStart j + pLen j := fun j =>
      Finset.sum_range_succ pLen j
    have hpStart_mono : ∀ {u v}, u ≤ v → pStart u ≤ pStart v := fun h =>
      Finset.sum_le_sum_of_subset (Finset.range_mono h)
    have hpLen_eq_bw : ∀ j (hj : j < rem.length),
        pLen j = (blockWord m t l ((tagOccs rem)[j]'(by rw [tagOccs_length]; exact hj)).1
          ((tagOccs rem)[j]'(by rw [tagOccs_length]; exact hj)).2).length := by
      intro j hj
      have hj' : j < (tagOccs rem).length := by rw [tagOccs_length]; exact hj
      dsimp only [pLen, pieceLen]
      rw [dif_pos hj']
    have hpLen_eq : ∀ j (hj : j < rem.length),
        pLen j = l ⟨rem[j]'hj - 1, by have := (hrem_mem _).mp (List.getElem_mem hj); omega⟩ := by
      intro j hj
      rw [hpLen_eq_bw j hj, tagOccs_getElem rem j hj]
      dsimp only
      have hy := (hrem_mem _).mp (List.getElem_mem hj)
      exact blockWord_length m t l _ _ ⟨hy.1, hy.2.1⟩
    have hpLen_pos : ∀ j (hj : j < rem.length), 1 ≤ pLen j := fun j hj => by
      rw [hpLen_eq j hj]; exact validLengths_pos hl _
    have hwx_len_p : wx.length = pStart rem.length := by
      dsimp only [wx, pStart, pLen]
      rw [flatMap_length_eq_sum_pieceLen, tagOccs_length]
    have hwx_get_lt : ∀ p (hp : p < α.length), wx[p]'(by omega) = α[p]'hp := by
      intro p hp
      rcases hwx_eq with h1 | h1
      · have : wx[p]'(by omega) = (α ++ α)[p]'(by simp; omega) := by simp [h1]
        rw [this, List.getElem_append_left hp]
      · have : wx[p]'(by omega) = (α ++ α.reverse)[p]'(by simp; omega) := by simp [h1]
        rw [this, List.getElem_append_left hp]
    have hwx_get_ge : ∀ p (hp : α.length ≤ p) (hpw : p < wx.length),
        wx[p]'hpw = if wx = α ++ α then α[p - α.length]'(by omega) else α[2 * α.length - 1 - p]'(by omega) := by
      intro p hp hpw
      by_cases hrep : wx = α ++ α
      · simp only [hrep, ↓reduceIte]
        exact List.getElem_append_right hp
      · have hret : wx = α ++ α.reverse := hwx_eq.resolve_left hrep
        simp only [hrep, ↓reduceIte]
        have h1 : wx[p]'hpw = (α ++ α.reverse)[p]'(hret ▸ hpw) := by simp [hret]
        rw [h1, List.getElem_append_right hp, List.getElem_reverse]
        congr 1; omega
    have hmem_piece : ∀ j (hj : j < rem.length) (v : ℕ),
        v ∈ blockWord m t l ((tagOccs rem)[j]'(by rw [tagOccs_length]; exact hj)).1
              ((tagOccs rem)[j]'(by rw [tagOccs_length]; exact hj)).2 →
        ∃ p, pStart j ≤ p ∧ p < pStart (j + 1) ∧ ∃ hp : p < wx.length, wx[p]'hp = v := by
      intro j hj v hv
      rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
      have hj' : j < (tagOccs rem).length := by rw [tagOccs_length]; exact hj
      have hlen_eq := hpLen_eq_bw j hj
      have hp_lt : pStart j + k < wx.length := by
        rw [hwx_len_p]
        have h1 : pStart (j + 1) ≤ pStart rem.length := hpStart_mono (by omega)
        rw [hpStart_succ] at h1; omega
      refine ⟨pStart j + k, by omega, by rw [hpStart_succ]; omega, hp_lt, ?_⟩
      exact flatMap_getElem_at (tagOccs rem) (fun p => blockWord m t l p.1 p.2) j hj' k hk hp_lt
    have hsame_mem : ∀ j₁ j₂ (hj₁ : j₁ < rem.length) (hj₂ : j₂ < rem.length),
        rem[j₁]'hj₁ = rem[j₂]'hj₂ →
        ∀ v, v ∈ blockWord m t l ((tagOccs rem)[j₁]'(by rw [tagOccs_length]; exact hj₁)).1
              ((tagOccs rem)[j₁]'(by rw [tagOccs_length]; exact hj₁)).2 ↔
            v ∈ blockWord m t l ((tagOccs rem)[j₂]'(by rw [tagOccs_length]; exact hj₂)).1
              ((tagOccs rem)[j₂]'(by rw [tagOccs_length]; exact hj₂)).2 := by
      intro j₁ j₂ hj₁ hj₂ hreq v
      have h1 : ((tagOccs rem)[j₁]'(by rw [tagOccs_length]; exact hj₁)).1 = rem[j₁]'hj₁ :=
        congrArg Prod.fst (tagOccs_getElem rem j₁ hj₁)
      have h2 : ((tagOccs rem)[j₂]'(by rw [tagOccs_length]; exact hj₂)).1 = rem[j₂]'hj₂ :=
        congrArg Prod.fst (tagOccs_getElem rem j₂ hj₂)
      have hy := (hrem_mem _).mp (List.getElem_mem hj₁)
      rw [h1, h2, ← hreq, blockWord_mem_iff_range' ⟨hy.1, hy.2.1⟩, blockWord_mem_iff_range' ⟨hy.1, hy.2.1⟩]
    have hnot_split : ∃ j0 ≤ rem.length, pStart j0 = α.length := by
      have hex : ∀ r ≤ rem.length, pStart r ≥ α.length →
          ∃ j0 ≤ r, pStart j0 ≤ α.length ∧ (j0 = r ∨ α.length < pStart (j0 + 1)) := by
        intro r
        induction r with
        | zero => intro _ h0; exact ⟨0, le_refl _, by omega, Or.inl rfl⟩
        | succ r' ih =>
          intro hrm hge
          by_cases hprev : pStart r' ≥ α.length
          · rcases ih (by omega) hprev with ⟨j0, hj0, hle, hor⟩
            rcases hor with rfl | hlt
            · exact ⟨j0, by omega, hle, Or.inr (by
                have hpos := hpLen_pos j0 (by omega)
                rw [hpStart_succ]; omega)⟩
            · exact ⟨j0, by omega, hle, Or.inr hlt⟩
          · by_cases heq : pStart (r' + 1) = α.length
            · exact ⟨r' + 1, le_refl _, by omega, Or.inl rfl⟩
            · exact ⟨r', by omega, by omega, Or.inr (by omega)⟩
      rcases hex rem.length (le_refl _) (by rw [← hwx_len_p, hwx_len]; omega) with
        ⟨j0, hj0_le, hle, hor⟩
      refine ⟨j0, hj0_le, ?_⟩
      by_contra hne
      have hlt : pStart j0 < α.length := by omega
      have hj0_lt : j0 < rem.length := by
        rcases hor with rfl | _
        · exfalso; rw [← hwx_len_p, hwx_len] at hle; omega
        · by_contra hge
          have heq : j0 = rem.length := by omega
          subst heq; rw [← hwx_len_p, hwx_len] at hle; omega
      have hlt_next : α.length < pStart (j0 + 1) := hor.resolve_left (by omega)
      set j1 := (mate hrem_dow ⟨j0, hj0_lt⟩).val
      have hj1_lt : j1 < rem.length := (mate hrem_dow ⟨j0, hj0_lt⟩).isLt
      have hj1_ne : j1 ≠ j0 := fun h => mate_ne hrem_dow ⟨j0, hj0_lt⟩ (Fin.ext h)
      have hj0' : j0 < (tagOccs rem).length := by rw [tagOccs_length]; exact hj0_lt
      have hbw0 := hpLen_eq_bw j0 hj0_lt
      have hpos0 : 0 < (blockWord m t l ((tagOccs rem)[j0]'hj0').1 ((tagOccs rem)[j0]'hj0').2).length := by
        rw [← hbw0]; exact hpLen_pos j0 hj0_lt
      have hmate_eq : rem[j0]'hj0_lt = rem[j1]'hj1_lt := (mate_get hrem_dow ⟨j0, hj0_lt⟩).symm
      rcases lt_or_gt_of_ne hj1_ne with hlt1 | hgt1
      · have hv_mem := (hsame_mem j0 j1 hj0_lt hj1_lt hmate_eq _).mp (List.getElem_mem hpos0)
        rcases hmem_piece j1 hj1_lt _ hv_mem with ⟨q, _, hq2, _, hq_get⟩
        have hq_lt_p0 : q < pStart j0 := lt_of_lt_of_le hq2 (hpStart_mono (by omega))
        have hp0_lt : pStart j0 + 0 < wx.length := by omega
        have hp0_get := flatMap_getElem_at (tagOccs rem) (fun p => blockWord m t l p.1 p.2) j0 hj0' 0 hpos0 hp0_lt
        have heq_v : α[q]'(by omega) = α[pStart j0]'(by omega) := by
          rw [← hwx_get_lt q (by omega), ← hwx_get_lt (pStart j0) (by omega), hq_get]
          simpa [pStart, pLen] using hp0_get.symm
        exact getElem_ne_of_nodup hα_nodup (by omega) (by omega) (by omega) heq_v
      · have hlast_lt : pLen j0 - 1 < (blockWord m t l ((tagOccs rem)[j0]'hj0').1 ((tagOccs rem)[j0]'hj0').2).length := by
          rw [← hbw0]; have := hpLen_pos j0 hj0_lt; omega
        have hv_mem := (hsame_mem j0 j1 hj0_lt hj1_lt hmate_eq _).mp (List.getElem_mem hlast_lt)
        rcases hmem_piece j1 hj1_lt _ hv_mem with ⟨q, hq1, _, hq_lt, hq_get⟩
        have hq_ge : pStart (j0 + 1) ≤ q := le_trans (hpStart_mono (by omega)) hq1
        have hpr_eq : pStart j0 + (pLen j0 - 1) = pStart (j0 + 1) - 1 := by
          rw [hpStart_succ]; have := hpLen_pos j0 hj0_lt; omega
        have hpr_lt : pStart j0 + (pLen j0 - 1) < wx.length := by
          have : pStart (j0 + 1) ≤ wx.length := by rw [hwx_len_p]; exact hpStart_mono (by omega)
          have := hpLen_pos j0 hj0_lt; omega
        have hpr_ge : α.length ≤ pStart j0 + (pLen j0 - 1) := by omega
        have hpr_get := flatMap_getElem_at (tagOccs rem) (fun p => blockWord m t l p.1 p.2) j0 hj0'
          (pLen j0 - 1) hlast_lt hpr_lt
        have heq_w : wx[q]'hq_lt = wx[pStart j0 + (pLen j0 - 1)]'hpr_lt := by
          rw [hq_get]; simpa [pStart, pLen] using hpr_get.symm
        rw [hwx_get_ge q (by omega) hq_lt, hwx_get_ge (pStart j0 + (pLen j0 - 1)) hpr_ge hpr_lt] at heq_w
        split_ifs at heq_w
        · exact getElem_ne_of_nodup hα_nodup (by omega) (by omega) (by omega) heq_w
        · exact getElem_ne_of_nodup hα_nodup (by omega) (by omega) (by omega) heq_w
    rcases hnot_split with ⟨j0, hj0_le, hpstart_eq⟩
    have hsplit_wx : wx = ((tagOccs rem).take j0).flatMap (fun p => blockWord m t l p.1 p.2) ++
        ((tagOccs rem).drop j0).flatMap (fun p => blockWord m t l p.1 p.2) := by
      dsimp only [wx]
      rw [← List.flatMap_append, List.take_append_drop]
    have htake_len : (((tagOccs rem).take j0).flatMap (fun p => blockWord m t l p.1 p.2)).length = α.length := by
      rw [flatMap_length_eq_sum_pieceLen, List.length_take, tagOccs_length, min_eq_left hj0_le, ← hpstart_eq]
      dsimp only [pStart, pLen]
      apply Finset.sum_congr rfl
      intro i hi
      have hilt : i < j0 := Finset.mem_range.mp hi
      have hi' : i < ((tagOccs rem).take j0).length := by rw [List.length_take, tagOccs_length]; omega
      have hi'' : i < (tagOccs rem).length := by rw [tagOccs_length]; omega
      dsimp only [pieceLen]
      rw [dif_pos hi', dif_pos hi'', List.getElem_take]
    have hα_eq_take : α = ((tagOccs rem).take j0).flatMap (fun p => blockWord m t l p.1 p.2) := by
      rcases hwx_eq with h1 | h1
      · rw [h1] at hsplit_wx; exact (List.append_inj hsplit_wx htake_len.symm).1
      · rw [h1] at hsplit_wx; exact (List.append_inj hsplit_wx htake_len.symm).1
    have hsecond_eq_drop : (if wx = α ++ α then α else α.reverse) =
        ((tagOccs rem).drop j0).flatMap (fun p => blockWord m t l p.1 p.2) := by
      by_cases hrep : wx = α ++ α
      · simp only [hrep, ↓reduceIte]; rw [hrep] at hsplit_wx
        exact (List.append_inj hsplit_wx htake_len.symm).2
      · have hret : wx = α ++ α.reverse := hwx_eq.resolve_left hrep
        simp only [hrep, ↓reduceIte]; rw [hret] at hsplit_wx
        exact (List.append_inj hsplit_wx htake_len.symm).2
    have htake_nodup : (rem.take j0).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i1 i2 heq
      have hi1_lt : i1.val < j0 := by have := i1.isLt; simp at this; omega
      have hi2_lt : i2.val < j0 := by have := i2.isLt; simp at this; omega
      by_contra hne
      have hval_ne : i1.val ≠ i2.val := fun h => hne (Fin.ext h)
      have hs1 : rem[i1.val]'(by omega) = rem[i2.val]'(by omega) := by
        simpa [List.getElem_take] using heq
      have hi1' : i1.val < (tagOccs rem).length := by rw [tagOccs_length]; omega
      have hpos1 : 0 < (blockWord m t l ((tagOccs rem)[i1.val]'hi1').1 ((tagOccs rem)[i1.val]'hi1').2).length := by
        rw [← hpLen_eq_bw i1.val (by omega)]; exact hpLen_pos i1.val (by omega)
      have hv_in_2 := (hsame_mem i1.val i2.val (by omega) (by omega) hs1 _).mp (List.getElem_mem hpos1)
      rcases hmem_piece i2.val (by omega) _ hv_in_2 with ⟨q2, hq2_lo, hq2_hi, hq2_lt, hq2_get⟩
      have hq1_lt_α : pStart i1.val < α.length := by
        have h1 : pStart (i1.val + 1) ≤ pStart j0 := hpStart_mono (by omega)
        rw [hpStart_succ] at h1; have := hpLen_pos i1.val (by omega); omega
      have hq2_lt_α : q2 < α.length := by
        have h1 : pStart (i2.val + 1) ≤ pStart j0 := hpStart_mono (by omega); omega
      have hq_ne : pStart i1.val ≠ q2 := by
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · have h1 : pStart (i1.val + 1) ≤ pStart i2.val := hpStart_mono (by omega)
          rw [hpStart_succ] at h1; have := hpLen_pos i1.val (by omega); omega
        · have h1 : pStart (i2.val + 1) ≤ pStart i1.val := hpStart_mono (by omega); omega
      have hq1_lt_wx : ∑ i ∈ Finset.range i1.val, pieceLen (tagOccs rem) (fun p => blockWord m t l p.1 p.2) i + 0 <
          ((tagOccs rem).flatMap (fun p => blockWord m t l p.1 p.2)).length := by
        change pStart i1.val + 0 < wx.length; omega
      have hg1 := flatMap_getElem_at (tagOccs rem) (fun p => blockWord m t l p.1 p.2)
        i1.val hi1' 0 hpos1 hq1_lt_wx
      have hαeq : α[pStart i1.val]'hq1_lt_α = α[q2]'hq2_lt_α := by
        rw [← hwx_get_lt _ hq1_lt_α, ← hwx_get_lt _ hq2_lt_α, hq2_get]
        simpa [pStart, pLen] using hg1
      exact getElem_ne_of_nodup hα_nodup hq1_lt_α hq2_lt_α hq_ne hαeq
    have hdrop_nodup : (rem.drop j0).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i1 i2 heq
      by_contra hne
      have hval_ne : i1.val ≠ i2.val := fun h => hne (Fin.ext h)
      have hi1_lt : j0 + i1.val < rem.length := by have := i1.isLt; simp at this; omega
      have hi2_lt : j0 + i2.val < rem.length := by have := i2.isLt; simp at this; omega
      have hs1 : rem[j0 + i1.val]'hi1_lt = rem[j0 + i2.val]'hi2_lt := by
        simpa [List.getElem_drop] using heq
      have hi1' : j0 + i1.val < (tagOccs rem).length := by rw [tagOccs_length]; exact hi1_lt
      have hpos1 : 0 < (blockWord m t l ((tagOccs rem)[j0 + i1.val]'hi1').1 ((tagOccs rem)[j0 + i1.val]'hi1').2).length := by
        rw [← hpLen_eq_bw (j0 + i1.val) hi1_lt]; exact hpLen_pos (j0 + i1.val) hi1_lt
      have hv_in_2 := (hsame_mem (j0 + i1.val) (j0 + i2.val) hi1_lt hi2_lt hs1 _).mp (List.getElem_mem hpos1)
      rcases hmem_piece (j0 + i2.val) hi2_lt _ hv_in_2 with ⟨q2, hq2_lo, hq2_hi, hq2_lt, hq2_get⟩
      have hq1_lt : pStart (j0 + i1.val) < wx.length := by
        rw [hwx_len_p]
        have h1 : pStart (j0 + i1.val + 1) ≤ pStart rem.length := hpStart_mono (by omega)
        rw [hpStart_succ] at h1; have := hpLen_pos (j0 + i1.val) hi1_lt; omega
      have hq1_ge : α.length ≤ pStart (j0 + i1.val) := by
        rw [← hpstart_eq]; exact hpStart_mono (by omega)
      have hq2_ge : α.length ≤ q2 := by
        rw [← hpstart_eq]; exact le_trans (hpStart_mono (by omega)) hq2_lo
      have hq_ne : pStart (j0 + i1.val) ≠ q2 := by
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · have h1 : pStart (j0 + i1.val + 1) ≤ pStart (j0 + i2.val) := hpStart_mono (by omega)
          rw [hpStart_succ] at h1; have := hpLen_pos (j0 + i1.val) hi1_lt; omega
        · have h1 : pStart (j0 + i2.val + 1) ≤ pStart (j0 + i1.val) := hpStart_mono (by omega); omega
      have hq1_lt_wx : ∑ i ∈ Finset.range (j0 + i1.val), pieceLen (tagOccs rem) (fun p => blockWord m t l p.1 p.2) i + 0 <
          ((tagOccs rem).flatMap (fun p => blockWord m t l p.1 p.2)).length := by
        change pStart (j0 + i1.val) + 0 < wx.length; omega
      have hg1 := flatMap_getElem_at (tagOccs rem) (fun p => blockWord m t l p.1 p.2)
        (j0 + i1.val) hi1' 0 hpos1 hq1_lt_wx
      have hwx_eq_v : wx[pStart (j0 + i1.val)]'hq1_lt = wx[q2]'hq2_lt := by
        rw [hq2_get]; simpa [pStart, pLen] using hg1
      rw [hwx_get_ge _ hq1_ge hq1_lt, hwx_get_ge _ hq2_ge hq2_lt] at hwx_eq_v
      split_ifs at hwx_eq_v
      · exact getElem_ne_of_nodup hα_nodup (by omega) (by omega) (by omega) hwx_eq_v
      · exact getElem_ne_of_nodup hα_nodup (by omega) (by omega) (by omega) hwx_eq_v
    have hj0_eq : j0 = m - 1 := by
      have hle1 : (rem.take j0).length ≤ m - 1 := by
        have hsub : (rem.take j0).toFinset ⊆ (Finset.Icc 1 m).erase x := by
          intro y hy
          rcases (hrem_mem y).mp (List.mem_of_mem_take (List.mem_toFinset.mp hy)) with ⟨h1, h2, h3⟩
          exact Finset.mem_erase.mpr ⟨h3, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩
        have hc := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup htake_nodup, Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hx1, hx2⟩),
          Nat.card_Icc] at hc
        omega
      have hle2 : (rem.drop j0).length ≤ m - 1 := by
        have hsub : (rem.drop j0).toFinset ⊆ (Finset.Icc 1 m).erase x := by
          intro y hy
          rcases (hrem_mem y).mp (List.mem_of_mem_drop (List.mem_toFinset.mp hy)) with ⟨h1, h2, h3⟩
          exact Finset.mem_erase.mpr ⟨h3, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩
        have hc := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hdrop_nodup, Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hx1, hx2⟩),
          Nat.card_Icc] at hc
        omega
      simp only [List.length_take, List.length_drop, hrem_len] at hle1 hle2
      omega
    subst hj0_eq
    have hb_in_a : ∀ y ∈ b, y ∈ a := by
      intro y hy
      have hrem_y : y ∈ rem := List.mem_of_mem_drop hy
      have hc2 : rem.count y = 2 := hrem_dow.2 y hrem_y
      have hcb : b.count y ≤ 1 := List.nodup_iff_count_le_one.mp hdrop_nodup y
      have hsum : rem.count y = a.count y + b.count y := by
        conv_lhs => rw [hrem_ab]
        exact List.count_append
      exact List.count_pos_iff.mp (by omega)
    have htag_rem : tagOccs rem = a.map (·, false) ++ b.map (·, true) := by
      conv_lhs => rw [hrem_ab]
      exact tagOccs_append_nodup a b htake_nodup hb_in_a
    have htake_tag : (tagOccs rem).take (m - 1) = a.map (·, false) := by
      rw [htag_rem, List.take_left' (by simp [halen])]
    have hdrop_tag : (tagOccs rem).drop (m - 1) = b.map (·, true) := by
      rw [htag_rem, List.drop_left' (by simp [halen])]
    rw [htake_tag, List.flatMap_map] at hα_eq_take
    rw [hdrop_tag, List.flatMap_map] at hsecond_eq_drop
    let compOf : ℕ → ℕ := fun v =>
      if hv : 1 ≤ v ∧ v ≤ n then
        (exists_unique_comp_of_symbol (validLengths_sum hl) hv.1 hv.2).choose.val + 1
      else 0
    have hcomp_range' : ∀ y (hy : 1 ≤ y ∧ y ≤ m) v,
        v ∈ List.range' (compOffsetNat m l (y - 1)) (l ⟨y - 1, by omega⟩) → compOf v = y := by
      intro y hy v hv
      rw [List.mem_range'] at hv
      rcases hv with ⟨k, hk, hv_eq⟩
      have hv1 : 1 ≤ v := by unfold compOffsetNat at hv_eq; omega
      have hv2 : v ≤ n := by
        have hle := compOffsetNat_mono m l (a := (y - 1) + 1) (b := m) (by omega)
        rw [compOffsetNat_succ m l ⟨y - 1, by omega⟩, compOffsetNat_m, validLengths_sum hl] at hle
        dsimp only at hle; omega
      dsimp only [compOf]
      rw [dif_pos ⟨hv1, hv2⟩]
      have hspec := (exists_unique_comp_of_symbol (validLengths_sum hl) hv1 hv2).choose_spec
      have hc := comp_eq_of_mem_range (l := l) (v := v) hspec
        (c₂ := ⟨y - 1, by omega⟩) ⟨by dsimp; omega, by dsimp; omega⟩
      have := congrArg Fin.val hc; dsimp at this; omega
    have ha_mem_all : ∀ y, 1 ≤ y → y ≤ m → y ≠ x → y ∈ a := by
      intro y hy1 hy2 hyx
      have hrem_y : y ∈ rem := (hrem_mem y).mpr ⟨hy1, hy2, hyx⟩
      have hc2 : rem.count y = 2 := hrem_dow.2 y hrem_y
      have hcb : b.count y ≤ 1 := List.nodup_iff_count_le_one.mp hdrop_nodup y
      have hsum : rem.count y = a.count y + b.count y := by
        conv_lhs => rw [hrem_ab]; exact List.count_append
      exact List.count_pos_iff.mp (by omega)
    let compOf' : ℕ → ℕ := fun v => if v ≤ n then compOf v else v - (n + 1)
    let f0' : ℕ → List ℕ := fun y => if 1 ≤ y ∧ y ≤ m then blockWord m t l y false else [n + 1 + y]
    let gRep' : ℕ → List ℕ := fun y => if 1 ≤ y ∧ y ≤ m then blockWord m t l y true else [n + 1 + y]
    let gRet' : ℕ → List ℕ := fun y => if 1 ≤ y ∧ y ≤ m then (blockWord m t l y true).reverse else [n + 1 + y]
    have hcomp_bw : ∀ y isSec v, 1 ≤ y → y ≤ m → v ∈ blockWord m t l y isSec → compOf v = y := by
      intro y isSec v hy1 hy2 hv
      exact hcomp_range' y ⟨hy1, hy2⟩ v ((blockWord_mem_iff_range' ⟨hy1, hy2⟩ v).mp hv)
    have hv_le_n : ∀ y isSec v, 1 ≤ y → y ≤ m → v ∈ blockWord m t l y isSec → v ≤ n := by
      intro y isSec v hy1 hy2 hv
      have hvr := (blockWord_mem_iff_range' ⟨hy1, hy2⟩ v).mp hv
      rw [List.mem_range'] at hvr
      rcases hvr with ⟨k, hk, hv_eq⟩
      have hle := compOffsetNat_mono m l (a := (y - 1) + 1) (b := m) (by omega)
      rw [compOffsetNat_succ m l ⟨y - 1, by omega⟩, compOffsetNat_m, validLengths_sum hl] at hle
      dsimp only at hle; omega
    have hf0'_ne : ∀ y, f0' y ≠ [] := by
      intro y; dsimp [f0']; split_ifs with h
      · exact hbase_ne y h.1 h.2
      · simp
    have hf0'_comp : ∀ y v, v ∈ f0' y → compOf' v = y := by
      intro y v hv; dsimp [f0'] at hv; split_ifs at hv with h
      · dsimp [compOf']; rw [if_pos (hv_le_n y false v h.1 h.2 hv)]
        exact hcomp_bw y false v h.1 h.2 hv
      · simp at hv; subst hv; dsimp [compOf']; rw [if_neg (by omega)]; omega
    by_cases hrep : wx = α ++ α
    · left
      simp only [hrep, ↓reduceIte] at hsecond_eq_drop
      have heq_fm : a.flatMap f0' = b.flatMap gRep' := by
        have h1 : a.flatMap f0' = a.flatMap (fun y => blockWord m t l y false) :=
          List.flatMap_congr (fun y hy => by
            have h := (hrem_mem y).mp (List.mem_of_mem_take hy); simp [f0', h.1, h.2.1])
        have h2 : b.flatMap gRep' = b.flatMap (fun y => blockWord m t l y true) :=
          List.flatMap_congr (fun y hy => by
            have h := (hrem_mem y).mp (List.mem_of_mem_drop hy); simp [gRep', h.1, h.2.1])
        rw [h1, h2]
        exact hα_eq_take.symm.trans hsecond_eq_drop
      have hres := flatMap_eq_of_compOf compOf' f0' gRep' hf0'_ne
        (fun y => by
          dsimp [f0', gRep']; split_ifs with h
          · rw [blockWord_length m t l y false h, blockWord_length m t l y true h]
          · rfl)
        hf0'_comp
        (fun y v hv => by
          dsimp [gRep'] at hv; split_ifs at hv with h
          · dsimp [compOf']; rw [if_pos (hv_le_n y true v h.1 h.2 hv)]
            exact hcomp_bw y true v h.1 h.2 hv
          · simp at hv; subst hv; dsimp [compOf']; rw [if_neg (by omega)]; omega)
        a b heq_fm
      refine ⟨by unfold skelDelRep; simp [rem, a, b, hres.1], ?_⟩
      rw [allOtherNe_iff ht]
      intro y hy1 hy2 hyx hty2
      have hya : y ∈ a := ha_mem_all y hy1 hy2 hyx
      have hfg := hres.2 y hya
      dsimp [f0', gRep'] at hfg
      rw [if_pos ⟨hy1, hy2⟩, if_pos ⟨hy1, hy2⟩] at hfg
      unfold blockWord at hfg
      rw [dif_pos ⟨hy1, hy2⟩, dif_pos ⟨hy1, hy2⟩] at hfg
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and, hty2, beq_self_eq_true] at hfg
      have hl2 : 2 ≤ l ⟨y - 1, by omega⟩ :=
        ((mem_validLengths_iff.mp hl).1 ⟨y - 1, by omega⟩).2 (by
          change typeAt t y ≠ 0; omega)
      exact range'_ne_reverse hl2 hfg
    · right
      simp only [hrep, ↓reduceIte] at hsecond_eq_drop
      have heq_fm : a.flatMap f0' = b.reverse.flatMap gRet' := by
        have h1 : a.flatMap f0' = a.flatMap (fun y => blockWord m t l y false) :=
          List.flatMap_congr (fun y hy => by
            have h := (hrem_mem y).mp (List.mem_of_mem_take hy); simp [f0', h.1, h.2.1])
        have h2 : b.reverse.flatMap gRet' = b.reverse.flatMap (fun y => (blockWord m t l y true).reverse) :=
          List.flatMap_congr (fun y hy => by
            have h := (hrem_mem y).mp (List.mem_of_mem_drop (List.mem_reverse.mp hy))
            simp [gRet', h.1, h.2.1])
        rw [h1, h2]
        have hrev := congrArg List.reverse hsecond_eq_drop
        rw [List.reverse_reverse, List.reverse_flatMap] at hrev
        exact hα_eq_take.symm.trans hrev
      have hres := flatMap_eq_of_compOf compOf' f0' gRet' hf0'_ne
        (fun y => by
          dsimp [f0', gRet']; split_ifs with h
          · simp [blockWord_length m t l y false h, blockWord_length m t l y true h]
          · rfl)
        hf0'_comp
        (fun y v hv => by
          dsimp [gRet'] at hv; split_ifs at hv with h
          · have hv' := List.mem_reverse.mp hv
            dsimp [compOf']; rw [if_pos (hv_le_n y true v h.1 h.2 hv')]
            exact hcomp_bw y true v h.1 h.2 hv'
          · simp at hv; subst hv; dsimp [compOf']; rw [if_neg (by omega)]; omega)
        a b.reverse heq_fm
      refine ⟨by unfold skelDelRet; simp [rem, a, b, hres.1], ?_⟩
      rw [allOtherNe_iff ht]
      intro y hy1 hy2 hyx hty1
      have hya : y ∈ a := ha_mem_all y hy1 hy2 hyx
      have hfg := hres.2 y hya
      dsimp [f0', gRet'] at hfg
      rw [if_pos ⟨hy1, hy2⟩, if_pos ⟨hy1, hy2⟩] at hfg
      unfold blockWord at hfg
      rw [dif_pos ⟨hy1, hy2⟩, dif_pos ⟨hy1, hy2⟩] at hfg
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and, hty1,
        Nat.reduceBEq] at hfg
      have hl2 : 2 ≤ l ⟨y - 1, by omega⟩ :=
        ((mem_validLengths_iff.mp hl).1 ⟨y - 1, by omega⟩).2 (by
          change typeAt t y ≠ 0; omega)
      exact range'_ne_reverse hl2 hfg
  · rintro (⟨hrep, hall⟩ | ⟨hret, hall⟩)
    · unfold skelDelRep at hrep
      simp only [beq_iff_eq] at hrep
      have hab : a = b := hrep
      have hrem_aa : rem = a ++ a := by rw [hrem_ab, hab]
      have ha_nodup : a.Nodup :=
        (isDOW_reduces_decomp hrem_dow (u := []) (v := []) (z := []) (Or.inl rfl) (by simpa using hrem_aa)).1
      have htag : tagOccs rem = a.map (·, false) ++ a.map (·, true) := by
        rw [hrem_aa]
        exact tagOccs_append_nodup a a ha_nodup (fun y hy => hy)
      rw [reduces_nil_iff]
      refine ⟨a.flatMap (fun y => blockWord m t l y false), ?_, Or.inl ?_⟩
      · intro hnil
        have ha_ne : a ≠ [] := by intro h; rw [h] at halen; simp at halen; omega
        rcases List.exists_cons_of_ne_nil ha_ne with ⟨y, ys, hy_eq⟩
        rw [hy_eq, List.flatMap_cons] at hnil
        have hby : blockWord m t l y false = [] := (List.append_eq_nil_iff.mp hnil).1
        have hym : y ∈ rem := List.mem_of_mem_take (by rw [hy_eq]; simp : y ∈ a)
        have hyb := (hrem_mem y).mp hym
        exact hbase_ne y hyb.1 hyb.2.1 hby
      · dsimp only [wx]
        rw [htag, List.flatMap_append, List.flatMap_map, List.flatMap_map]
        congr 1
        apply List.flatMap_congr
        intro y hy
        have hym : y ∈ rem := List.mem_of_mem_take hy
        rcases (hrem_mem y).mp hym with ⟨hy1, hy2, hyx⟩
        have hne2 : typeAt t y ≠ 2 := (allOtherNe_iff ht x 2).mp hall y hy1 hy2 hyx
        have hyb : 1 ≤ y ∧ y ≤ m := ⟨hy1, hy2⟩
        simp only [blockWord, dif_pos hyb, hne2, beq_iff_eq, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false]
    · unfold skelDelRet at hret
      simp only [beq_iff_eq] at hret
      have hab : b = a.reverse := by rw [← List.reverse_reverse b, ← hret]
      have hrem_aa : rem = a ++ a.reverse := by rw [hrem_ab, hab]
      have ha_nodup : a.Nodup :=
        (isDOW_reduces_decomp hrem_dow (u := []) (v := []) (z := []) (Or.inr rfl) (by simpa using hrem_aa)).1
      have htag : tagOccs rem = a.map (·, false) ++ a.reverse.map (·, true) := by
        rw [hrem_aa]
        exact tagOccs_append_nodup a a.reverse ha_nodup (fun y hy => List.mem_reverse.mp hy)
      rw [reduces_nil_iff]
      refine ⟨a.flatMap (fun y => blockWord m t l y false), ?_, Or.inr ?_⟩
      · intro hnil
        have ha_ne : a ≠ [] := by intro h; rw [h] at halen; simp at halen; omega
        rcases List.exists_cons_of_ne_nil ha_ne with ⟨y, ys, hy_eq⟩
        rw [hy_eq, List.flatMap_cons] at hnil
        have hby : blockWord m t l y false = [] := (List.append_eq_nil_iff.mp hnil).1
        have hym : y ∈ rem := List.mem_of_mem_take (by rw [hy_eq]; simp : y ∈ a)
        have hyb := (hrem_mem y).mp hym
        exact hbase_ne y hyb.1 hyb.2.1 hby
      · dsimp only [wx]
        rw [htag, List.flatMap_append, List.flatMap_map, List.flatMap_map, List.reverse_flatMap]
        congr 1
        apply List.flatMap_congr
        intro y hy
        have hym : y ∈ rem := List.mem_of_mem_take (List.mem_reverse.mp hy)
        rcases (hrem_mem y).mp hym with ⟨hy1, hy2, hyx⟩
        have hne1 : typeAt t y ≠ 1 := (allOtherNe_iff ht x 1).mp hall y hy1 hy2 hyx
        have hty_lt : typeAt t y < 3 := typeAt_lt_three ht hy1 hy2
        have hyb : 1 ≤ y ∧ y ≤ m := ⟨hy1, hy2⟩
        simp only [Function.comp_apply, blockWord, dif_pos hyb, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, Bool.true_and]
        interval_cases htv : typeAt t y
        · have hl1 : l ⟨y - 1, by omega⟩ = 1 :=
            ((mem_validLengths_iff.mp hl).1 ⟨y - 1, by omega⟩).1 htv
          simp [hl1]
        · exact absurd rfl hne1
        · simp

lemma expandLex_pi_eq_two_iff {m n : ℕ} {s t : List ℕ} {l : Fin m → ℕ}
    (hm : 2 ≤ m) (hs : IsLeximinDOW m s) (ht : t ∈ genTypes m) (hl : l ∈ ValidLengths m t n)
    (hno : hasExtBondB s t = false) :
    PI (expandLex m s t l) = 2 ↔ canDelOneStepB m s t = true := by
  have hw := (expandLex_isLeximinDOW hs hl).1
  have hcard : (firstBlocks hw).card = m := expandLex_card_firstBlocks_of_no_extBond hs ht hl hno hw
  rw [pi_eq_two_iff_exists_block_deletion hw (by omega)]
  unfold canDelOneStepB
  simp only [List.any_eq_true, List.mem_range'_1, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨p, hp, hred⟩
    rcases (expandLex_firstBlocks_iff_idxOf hs ht hl hno hw p).mp hp with ⟨x, hx1, hx2, rfl⟩
    rw [expandLex_extract_firstBlock hs hl hx1 hx2] at hred
    exact ⟨x, ⟨hx1, by omega⟩, (expandLex_del_oneStep_iff hm hs ht hl hx1 hx2).mp hred⟩
  · rintro ⟨x, ⟨hx1, hx2⟩, hcond⟩
    have hx2' : x ≤ m := by omega
    refine ⟨(blkStart m s l (s.idxOf x), blkStart m s l (s.idxOf x + 1) - 1),
      (expandLex_firstBlocks_iff_idxOf hs ht hl hno hw _).mpr ⟨x, hx1, hx2', rfl⟩, ?_⟩
    rw [expandLex_extract_firstBlock hs hl hx1 hx2']
    exact (expandLex_del_oneStep_iff hm hs ht hl hx1 hx2').mpr hcond

end DOWProof


/-! === Begin Part3b_Bijection.lean === -/


namespace DOWProof

/-!
## Part 3b: Bijection Between Valid Parameter Tuples and Leximin DOWs with PI = 2
-/

/-! ### Helper Lemmas on Sorted Lists and Leximin `idxOf` -/

lemma eq_of_pairwise_lt_of_mem_iff {L₁ L₂ : List ℕ}
    (h1 : L₁.Pairwise (· < ·)) (h2 : L₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b bs =>
      have := (hmem b).mpr (by simp)
      simp at this
  | cons a as ih =>
    cases L₂ with
    | nil =>
      have := (hmem a).mp (by simp)
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        have ha_in : a ∈ b :: bs := (hmem a).mp (by simp)
        have hb_in : b ∈ a :: as := (hmem b).mpr (by simp)
        rcases List.mem_cons.mp ha_in with rfl | h1'
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | h2'
          · rfl
          · have hlt1 := h2.1 a h1'
            have hlt2 := h1.1 b h2'
            omega
      subst hab
      congr 1
      apply ih h1.2 h2.2
      intro x
      constructor
      · intro hx
        have hne : a ≠ x := by have := h1.1 x hx; omega
        have hx2 := (hmem x).mp (List.mem_cons_of_mem a hx)
        exact (List.mem_cons.mp hx2).resolve_left hne.symm
      · intro hx
        have hne : a ≠ x := by have := h2.1 x hx; omega
        have hx1 := (hmem x).mpr (List.mem_cons_of_mem a hx)
        exact (List.mem_cons.mp hx1).resolve_left hne.symm

lemma list_idxOf_getElem_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {L : List α}
    (hnd : L.Nodup) (i : ℕ) (hi : i < L.length) : L.idxOf (L[i]'hi) = i := by
  have hlt : L.idxOf (L[i]'hi) < L.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  have hget : L[L.idxOf (L[i]'hi)]'hlt = L[i]'hi := List.getElem_idxOf hlt
  have hinj := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨L.idxOf (L[i]'hi), hlt⟩) (a₂ := ⟨i, hi⟩) hget
  exact congrArg Fin.val hinj

lemma flatMap_eq_of_map_eq {α β γ : Type*} {L₁ : List α} {L₂ : List β}
    {f : α → List γ} {g : β → List γ} (h : L₁.map f = L₂.map g) :
    L₁.flatMap f = L₂.flatMap g := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a as ih =>
    cases L₂ with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.flatMap_cons, h.1, ih h.2]

lemma isLeximinDOW_idxOf_strictMono {m : ℕ} {s : List ℕ} (hs : IsLeximinDOW m s)
    {x y : ℕ} (hx1 : 1 ≤ x) (hxy : x < y) (hy2 : y ≤ m) :
    s.idxOf x < s.idxOf y :=
  hs.2.2 x y hx1 hxy hy2

lemma isLeximinDOW_idxOf_lt_mate {m : ℕ} {s : List ℕ} (hs : IsLeximinDOW m s)
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ m) :
    let i := s.idxOf x
    have hi : i < s.length := List.idxOf_lt_length_of_mem ((hs.2.1 x).mpr ⟨hx1, hx2⟩)
    i < (mate hs.1 ⟨i, hi⟩).val := by
  intro i hi
  have hne := mate_ne hs.1 ⟨i, hi⟩
  have hne_val : (mate hs.1 ⟨i, hi⟩).val ≠ i := fun h => hne (Fin.ext h)
  have hget : s[(mate hs.1 ⟨i, hi⟩).val]'(mate hs.1 ⟨i, hi⟩).isLt = x := by
    rw [mate_get hs.1 ⟨i, hi⟩]
    exact List.getElem_idxOf hi
  have hle : i ≤ (mate hs.1 ⟨i, hi⟩).val := by
    have := list_idxOf_le_of_getElem (l := s) (i := (mate hs.1 ⟨i, hi⟩).val) (mate hs.1 ⟨i, hi⟩).isLt
    rwa [hget] at this
  omega

lemma isDOW_idxOf_eq_of_lt_mate {w : List ℕ} (hw : IsDOW w) {i : ℕ} (hi : i < w.length)
    (hlt : i < (mate hw ⟨i, hi⟩).val) : w.idxOf (w[i]'hi) = i := by
  have hmem : w[i]'hi ∈ w := List.getElem_mem hi
  have hidx_lt : w.idxOf (w[i]'hi) < w.length := List.idxOf_lt_length_of_mem hmem
  have hget : w[w.idxOf (w[i]'hi)]'hidx_lt = w[i]'hi := List.getElem_idxOf hidx_lt
  rcases (get_eq_iff_eq_or_eq_mate hw ⟨i, hi⟩ ⟨w.idxOf (w[i]'hi), hidx_lt⟩).mp hget with h1 | h1
  · exact congrArg Fin.val h1
  · have hval := congrArg Fin.val h1
    dsimp at hval
    have hle := list_idxOf_le_of_getElem (l := w) hi
    omega

/-! ### Parameter Space and Evaluation -/

abbrev Param := Σ m : ℕ, Σ _st : List ℕ × List ℕ, (Fin m → ℕ)

def validPairs (m : ℕ) : Finset (List ℕ × List ℕ) :=
  ((genLeximinDOWs m).toFinset ×ˢ (genTypes m).toFinset).filter
    (fun st => isValidPairB m st.1 st.2)

def ValidParams (n : ℕ) : Finset Param :=
  ({2, 3, 4} : Finset ℕ).sigma (fun m =>
    (validPairs m).sigma (fun st => ValidLengths m st.2 n))

def evalParam (p : Param) : List ℕ :=
  expandLex p.1 p.2.1.1 p.2.1.2 p.2.2

lemma mem_validParams_iff {n : ℕ} {p : Param} :
    p ∈ ValidParams n ↔
      p.1 ∈ ({2, 3, 4} : Finset ℕ) ∧
      IsLeximinDOW p.1 p.2.1.1 ∧
      p.2.1.2 ∈ genTypes p.1 ∧
      hasExtBondB p.2.1.1 p.2.1.2 = false ∧
      canDelOneStepB p.1 p.2.1.1 p.2.1.2 = true ∧
      p.2.2 ∈ ValidLengths p.1 p.2.1.2 n := by
  simp only [ValidParams, validPairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
    List.mem_toFinset, mem_genLeximinDOWs_iff, isValidPairB, Bool.and_eq_true, Bool.not_eq_true']
  tauto

lemma card_validParams (n : ℕ) :
    (ValidParams n).card =
      ∑ m ∈ ({2, 3, 4} : Finset ℕ),
        ∑ s ∈ (genLeximinDOWs m).toFinset,
          ∑ t ∈ (genTypes m).toFinset,
            if isValidPairB m s t = true then (ValidLengths m t n).card else 0 := by
  simp only [ValidParams, validPairs, Finset.card_sigma, Finset.sum_filter, Finset.sum_product]

/-! ### Maps-Into Property -/

lemma evalParam_mem_target {n : ℕ} {p : Param} (hp : p ∈ ValidParams n) :
    IsLeximinDOW n (evalParam p) ∧ PI (evalParam p) = 2 := by
  rcases mem_validParams_iff.mp hp with ⟨hm_mem, hs, ht, hno, hcan, hl⟩
  have hm : 2 ≤ p.1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_mem
    omega
  refine ⟨expandLex_isLeximinDOW hs hl, ?_⟩
  exact (expandLex_pi_eq_two_iff hm hs ht hl hno).mpr hcan

/-! ### Injectivity of `evalParam` -/

lemma isBlock_congr {w₁ w₂ : List ℕ} (h : w₁ = w₂) (h₁ : IsDOW w₁) (h₂ : IsDOW w₂) (a b : ℕ) :
    IsBlock h₁ a b ↔ IsBlock h₂ a b := by subst h; rfl

lemma firstBlocks_congr {w₁ w₂ : List ℕ} (h : w₁ = w₂) (h₁ : IsDOW w₁) (h₂ : IsDOW w₂) :
    firstBlocks h₁ = firstBlocks h₂ := by subst h; rfl

lemma getElem_congr {w₁ w₂ : List ℕ} (h : w₁ = w₂) {i j : ℕ} (hij : i = j)
    (h₁ : i < w₁.length) (h₂ : j < w₂.length) : w₁[i]'h₁ = w₂[j]'h₂ := by
  subst h; subst hij; rfl

lemma evalParam_injOn (n : ℕ) :
    Set.InjOn evalParam (ValidParams n : Set Param) := by
  intro p₁ hp₁ p₂ hp₂ heq
  rcases mem_validParams_iff.mp (Finset.mem_coe.mp hp₁) with ⟨hm₁_mem, hs₁, ht₁, hno₁, _, hl₁⟩
  rcases mem_validParams_iff.mp (Finset.mem_coe.mp hp₂) with ⟨hm₂_mem, hs₂, ht₂, hno₂, _, hl₂⟩
  rcases p₁ with ⟨m, ⟨s₁, t₁⟩, l₁⟩
  rcases p₂ with ⟨m₂, ⟨s₂, t₂⟩, l₂⟩
  dsimp only [evalParam] at heq hm₁_mem hs₁ ht₁ hno₁ hl₁ hm₂_mem hs₂ ht₂ hno₂ hl₂
  have hw₁ : IsDOW (expandLex m s₁ t₁ l₁) := (expandLex_isLeximinDOW hs₁ hl₁).1
  have hw₂ : IsDOW (expandLex m₂ s₂ t₂ l₂) := (expandLex_isLeximinDOW hs₂ hl₂).1
  have hm_eq : m = m₂ := by
    have hfb_eq := firstBlocks_congr heq hw₁ hw₂
    have hc1 := expandLex_card_firstBlocks_of_no_extBond hs₁ ht₁ hl₁ hno₁ hw₁
    have hc2 := expandLex_card_firstBlocks_of_no_extBond hs₂ ht₂ hl₂ hno₂ hw₂
    rw [hfb_eq] at hc1
    omega
  subst hm_eq
  have hs₁_len : s₁.length = 2 * m := isLeximinDOW_length_eq hs₁
  have hs₂_len : s₂.length = 2 * m := isLeximinDOW_length_eq hs₂
  have hstarts_eq : (List.range (2 * m)).map (blkStart m s₁ l₁) =
      (List.range (2 * m)).map (blkStart m s₂ l₂) := by
    apply eq_of_pairwise_lt_of_mem_iff
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_range).imp_of_mem (by
        intro i j hi hj hlt
        simp only [List.mem_range] at hi hj
        exact blkStart_strictMono hs₁ hl₁ hlt (by omega))
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_range).imp_of_mem (by
        intro i j hi hj hlt
        simp only [List.mem_range] at hi hj
        exact blkStart_strictMono hs₂ hl₂ hlt (by omega))
    · intro a
      have hiff1 : a ∈ (List.range (2 * m)).map (blkStart m s₁ l₁) ↔
          ∃ b, IsBlock hw₁ a b := by
        simp only [List.mem_map, List.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨blkStart m s₁ l₁ (j + 1) - 1,
            (expandLex_isBlock_iff_of_no_extBond hs₁ ht₁ hl₁ hno₁ hw₁ _ _).mpr
              ⟨j, by omega, rfl, rfl⟩⟩
        · rintro ⟨b, hb⟩
          rcases (expandLex_isBlock_iff_of_no_extBond hs₁ ht₁ hl₁ hno₁ hw₁ _ _).mp hb with
            ⟨j, hj, rfl, _⟩
          exact ⟨j, by omega, rfl⟩
      have hiff2 : a ∈ (List.range (2 * m)).map (blkStart m s₂ l₂) ↔
          ∃ b, IsBlock hw₂ a b := by
        simp only [List.mem_map, List.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact ⟨blkStart m s₂ l₂ (j + 1) - 1,
            (expandLex_isBlock_iff_of_no_extBond hs₂ ht₂ hl₂ hno₂ hw₂ _ _).mpr
              ⟨j, by omega, rfl, rfl⟩⟩
        · rintro ⟨b, hb⟩
          rcases (expandLex_isBlock_iff_of_no_extBond hs₂ ht₂ hl₂ hno₂ hw₂ _ _).mp hb with
            ⟨j, hj, rfl, _⟩
          exact ⟨j, by omega, rfl⟩
      rw [hiff1, hiff2]
      exact exists_congr (fun b => isBlock_congr heq hw₁ hw₂ a b)
  have hblkStart_eq : ∀ j ≤ 2 * m, blkStart m s₁ l₁ j = blkStart m s₂ l₂ j := by
    intro j hj
    by_cases hlt : j < 2 * m
    · have hget := congrArg (fun L => L[j]?) hstarts_eq
      have hj1 : j < ((List.range (2 * m)).map (blkStart m s₁ l₁)).length := by simp [hlt]
      have hj2 : j < ((List.range (2 * m)).map (blkStart m s₂ l₂)).length := by simp [hlt]
      rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at hget
      simpa using hget
    · have hj_eq : j = 2 * m := by omega
      subst hj_eq
      have hl1' : blkStart m s₁ l₁ (2 * m) = (expandLex m s₁ t₁ l₁).length := by
        rw [expandLex_length_eq_blkStart, hs₁_len]
      have hl2' : blkStart m s₂ l₂ (2 * m) = (expandLex m s₂ t₂ l₂).length := by
        rw [expandLex_length_eq_blkStart, hs₂_len]
      rw [hl1', hl2', heq]
  have hoccLen_eq : ∀ j < 2 * m, occLen m s₁ l₁ j = occLen m s₂ l₂ j := by
    intro j hj
    have h1 := hblkStart_eq j (by omega)
    have h2 := hblkStart_eq (j + 1) (by omega)
    rw [blkStart_succ, blkStart_succ] at h2
    omega
  have hfirstJs_eq : (List.range' 1 m).map (fun x => s₁.idxOf x) =
      (List.range' 1 m).map (fun x => s₂.idxOf x) := by
    apply eq_of_pairwise_lt_of_mem_iff
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_range').imp_of_mem (by
        intro x y hx hy hlt
        simp only [List.mem_range'_1] at hx hy
        exact isLeximinDOW_idxOf_strictMono hs₁ hx.1 hlt (by omega))
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_range').imp_of_mem (by
        intro x y hx hy hlt
        simp only [List.mem_range'_1] at hx hy
        exact isLeximinDOW_idxOf_strictMono hs₂ hx.1 hlt (by omega))
    · intro j
      have hiff1 : j ∈ (List.range' 1 m).map (fun x => s₁.idxOf x) ↔
          j < 2 * m ∧ ∃ b, (blkStart m s₁ l₁ j, b) ∈ firstBlocks hw₁ := by
        simp only [List.mem_map, List.mem_range'_1]
        constructor
        · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
          have hjlt : s₁.idxOf x < 2 * m := by
            rw [← hs₁_len]; exact List.idxOf_lt_length_of_mem ((hs₁.2.1 x).mpr ⟨hx1, by omega⟩)
          refine ⟨hjlt, blkStart m s₁ l₁ (s₁.idxOf x + 1) - 1, ?_⟩
          exact (expandLex_firstBlocks_iff_idxOf hs₁ ht₁ hl₁ hno₁ hw₁ _).mpr ⟨x, hx1, by omega, rfl⟩
        · rintro ⟨hjlt, b, hb⟩
          rcases (expandLex_firstBlocks_iff_idxOf hs₁ ht₁ hl₁ hno₁ hw₁ _).mp hb with
            ⟨x, hx1, hx2, hp⟩
          have hst : blkStart m s₁ l₁ j = blkStart m s₁ l₁ (s₁.idxOf x) := congrArg Prod.fst hp
          have hxlt : s₁.idxOf x < 2 * m := by
            rw [← hs₁_len]; exact List.idxOf_lt_length_of_mem ((hs₁.2.1 x).mpr ⟨hx1, hx2⟩)
          have hjeq : j = s₁.idxOf x := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := blkStart_strictMono hs₁ hl₁ hlt (by omega); omega
            · have := blkStart_strictMono hs₁ hl₁ hgt (by omega); omega
          exact ⟨x, ⟨hx1, by omega⟩, hjeq.symm⟩
      have hiff2 : j ∈ (List.range' 1 m).map (fun x => s₂.idxOf x) ↔
          j < 2 * m ∧ ∃ b, (blkStart m s₂ l₂ j, b) ∈ firstBlocks hw₂ := by
        simp only [List.mem_map, List.mem_range'_1]
        constructor
        · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
          have hjlt : s₂.idxOf x < 2 * m := by
            rw [← hs₂_len]; exact List.idxOf_lt_length_of_mem ((hs₂.2.1 x).mpr ⟨hx1, by omega⟩)
          refine ⟨hjlt, blkStart m s₂ l₂ (s₂.idxOf x + 1) - 1, ?_⟩
          exact (expandLex_firstBlocks_iff_idxOf hs₂ ht₂ hl₂ hno₂ hw₂ _).mpr ⟨x, hx1, by omega, rfl⟩
        · rintro ⟨hjlt, b, hb⟩
          rcases (expandLex_firstBlocks_iff_idxOf hs₂ ht₂ hl₂ hno₂ hw₂ _).mp hb with
            ⟨x, hx1, hx2, hp⟩
          have hst : blkStart m s₂ l₂ j = blkStart m s₂ l₂ (s₂.idxOf x) := congrArg Prod.fst hp
          have hxlt : s₂.idxOf x < 2 * m := by
            rw [← hs₂_len]; exact List.idxOf_lt_length_of_mem ((hs₂.2.1 x).mpr ⟨hx1, hx2⟩)
          have hjeq : j = s₂.idxOf x := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := blkStart_strictMono hs₂ hl₂ hlt (by omega); omega
            · have := blkStart_strictMono hs₂ hl₂ hgt (by omega); omega
          exact ⟨x, ⟨hx1, by omega⟩, hjeq.symm⟩
      rw [hiff1, hiff2]
      have hfb_eq := firstBlocks_congr heq hw₁ hw₂
      constructor <;> rintro ⟨hj, b, hb⟩
      · exact ⟨hj, b, by rw [← hblkStart_eq j (by omega), ← hfb_eq]; exact hb⟩
      · exact ⟨hj, b, by rw [hblkStart_eq j (by omega), hfb_eq]; exact hb⟩
  have hidx_eq : ∀ c : Fin m, s₁.idxOf (c.val + 1) = s₂.idxOf (c.val + 1) := by
    intro c
    have hget := congrArg (fun L => L[c.val]?) hfirstJs_eq
    have hc1 : c.val < ((List.range' 1 m).map (fun x => s₁.idxOf x)).length := by simp [c.isLt]
    have hc2 : c.val < ((List.range' 1 m).map (fun x => s₂.idxOf x)).length := by simp [c.isLt]
    rw [List.getElem?_eq_getElem hc1, List.getElem?_eq_getElem hc2] at hget
    simpa [Nat.add_comm] using hget
  have hl_eq : l₁ = l₂ := by
    funext c
    have hx1 : 1 ≤ c.val + 1 := by omega
    have hx2 : c.val + 1 ≤ m := by omega
    have hj1 : s₁.idxOf (c.val + 1) < s₁.length :=
      List.idxOf_lt_length_of_mem ((hs₁.2.1 _).mpr ⟨hx1, hx2⟩)
    have hj2 : s₂.idxOf (c.val + 1) < s₂.length :=
      List.idxOf_lt_length_of_mem ((hs₂.2.1 _).mpr ⟨hx1, hx2⟩)
    have ho1 := occLen_eq_of_isLeximinDOW (l := l₁) hs₁ hj1
    have ho2 := occLen_eq_of_isLeximinDOW (l := l₂) hs₂ hj2
    have hget1 : s₁[s₁.idxOf (c.val + 1)]'hj1 = c.val + 1 := List.getElem_idxOf hj1
    have hget2 : s₂[s₂.idxOf (c.val + 1)]'hj2 = c.val + 1 := List.getElem_idxOf hj2
    have h1 : l₁ c = occLen m s₁ l₁ (s₁.idxOf (c.val + 1)) := by
      rw [ho1]; congr 1; apply Fin.ext; dsimp; omega
    have h2 : l₂ c = occLen m s₂ l₂ (s₂.idxOf (c.val + 1)) := by
      rw [ho2]; congr 1; apply Fin.ext; dsimp; omega
    rw [h1, h2, hidx_eq c]
    exact hoccLen_eq (s₂.idxOf (c.val + 1)) (by omega)
  subst hl_eq
  have hs_eq : s₁ = s₂ := by
    apply List.ext_getElem (by omega)
    intro j hj1 hj2
    have hpos1 := occLen_pos hs₁ hl₁ hj1
    have hpos2 := occLen_pos hs₂ hl₂ hj2
    have hp1 : blkStart m s₁ l₁ j + 0 < (expandLex m s₁ t₁ l₁).length := by
      rw [expandLex_length_eq_blkStart]
      have := blkStart_mono m s₁ l₁ (a := j + 1) (b := s₁.length) (by omega)
      rw [blkStart_succ] at this; omega
    have hp2 : blkStart m s₂ l₁ j + 0 < (expandLex m s₂ t₂ l₁).length := by
      rw [← heq, ← hblkStart_eq j (by omega)]; exact hp1
    have hg1 := expandLex_getElem_at (t := t₁) (l := l₁) hs₁ j hj1 0 hpos1 hp1
    have hg2 := expandLex_getElem_at (t := t₂) (l := l₁) hs₂ j hj2 0 hpos2 hp2
    have hweq : (expandLex m s₁ t₁ l₁)[blkStart m s₁ l₁ j + 0]'hp1 =
        (expandLex m s₂ t₂ l₁)[blkStart m s₂ l₁ j + 0]'hp2 :=
      getElem_congr heq (by rw [hblkStart_eq j (by omega)]) hp1 hp2
    have hx1 := (hs₁.2.1 _).mp (List.getElem_mem hj1)
    have hx2 := (hs₂.2.1 _).mp (List.getElem_mem hj2)
    have hoc1 := occLen_eq_of_isLeximinDOW (l := l₁) hs₁ hj1
    have hoc2 := occLen_eq_of_isLeximinDOW (l := l₁) hs₂ hj2
    set v := (expandLex m s₁ t₁ l₁)[blkStart m s₁ l₁ j + 0]'hp1
    have hv1 : compOffsetNat m l₁ (s₁[j]'hj1 - 1) ≤ v ∧
        v < compOffsetNat m l₁ (s₁[j]'hj1 - 1) + l₁ ⟨s₁[j]'hj1 - 1, by omega⟩ := by
      rw [hg1, hoc1]; dsimp only; split_ifs <;> omega
    have hv2 : compOffsetNat m l₁ (s₂[j]'hj2 - 1) ≤ v ∧
        v < compOffsetNat m l₁ (s₂[j]'hj2 - 1) + l₁ ⟨s₂[j]'hj2 - 1, by omega⟩ := by
      rw [hweq, hg2, hoc2]; dsimp only; split_ifs <;> omega
    have hc := comp_eq_of_mem_range (l := l₁) (c₁ := ⟨s₁[j]'hj1 - 1, by omega⟩)
      (c₂ := ⟨s₂[j]'hj2 - 1, by omega⟩) (v := v)
      ⟨by dsimp; exact hv1.1, by dsimp; exact hv1.2⟩
      ⟨by dsimp; exact hv2.1, by dsimp; exact hv2.2⟩
    have := congrArg Fin.val hc; dsimp at this; omega
  subst hs_eq
  have ht_eq : t₁ = t₂ := by
    have ht1_len := (mem_genTypes_iff.mp ht₁).1
    have ht2_len := (mem_genTypes_iff.mp ht₂).1
    apply List.ext_getElem (by omega)
    intro i hi1 hi2
    set c : Fin m := ⟨i, by omega⟩
    set x := i + 1
    have hx1 : 1 ≤ x := by omega
    have hx2 : x ≤ m := by omega
    have hta1 : typeAt t₁ x = t₁[i]'hi1 := by
      unfold typeAt; simpa [x] using list_getD_eq_getElem (l := t₁) (d := 0) hi1
    have hta2 : typeAt t₂ x = t₂[i]'hi2 := by
      unfold typeAt; simpa [x] using list_getD_eq_getElem (l := t₂) (d := 0) hi2
    have hlt1 : typeAt t₁ x < 3 := typeAt_lt_three ht₁ hx1 hx2
    have hlt2 : typeAt t₂ x < 3 := typeAt_lt_three ht₂ hx1 hx2
    have hvl1 := (mem_validLengths_iff.mp hl₁).1 c
    have hvl2 := (mem_validLengths_iff.mp hl₂).1 c
    have htd1 : t₁.getD c.val 0 = typeAt t₁ x := by unfold typeAt; simp [c, x]
    have htd2 : t₂.getD c.val 0 = typeAt t₂ x := by unfold typeAt; simp [c, x]
    by_cases hl1c : l₁ c = 1
    · have h1 : typeAt t₁ x = 0 := by
        by_contra hne; have := hvl1.2 (by rw [htd1]; exact hne); omega
      have h2 : typeAt t₂ x = 0 := by
        by_contra hne; have := hvl2.2 (by rw [htd2]; exact hne); omega
      omega
    · have hl2c : 2 ≤ l₁ c := by have := validLengths_pos hl₁ c; omega
      have hne1 : typeAt t₁ x ≠ 0 := by
        intro h0; have := hvl1.1 (by rw [htd1]; exact h0); omega
      have hne2 : typeAt t₂ x ≠ 0 := by
        intro h0; have := hvl2.1 (by rw [htd2]; exact h0); omega
      set j₁ := s₁.idxOf x
      have hj₁ : j₁ < s₁.length := List.idxOf_lt_length_of_mem ((hs₁.2.1 x).mpr ⟨hx1, hx2⟩)
      set j₂ := (mate hs₁.1 ⟨j₁, hj₁⟩).val
      have hj₂ : j₂ < s₁.length := (mate hs₁.1 ⟨j₁, hj₁⟩).isLt
      have hlt_j : j₁ < j₂ := isLeximinDOW_idxOf_lt_mate hs₁ hx1 hx2
      have hm_j₂ : (mate hs₁.1 ⟨j₂, hj₂⟩).val = j₁ := by
        have := mate_involutive hs₁.1 ⟨j₁, hj₁⟩
        exact congrArg Fin.val this
      have hget_j₂ : s₁[j₂]'hj₂ = x := by
        rw [mate_get hs₁.1 ⟨j₁, hj₁⟩]; exact List.getElem_idxOf hj₁
      have hpos_j₂ := occLen_pos hs₁ hl₁ hj₂
      have hp1 : blkStart m s₁ l₁ j₂ + 0 < (expandLex m s₁ t₁ l₁).length := by
        rw [expandLex_length_eq_blkStart]
        have := blkStart_mono m s₁ l₁ (a := j₂ + 1) (b := s₁.length) (by omega)
        rw [blkStart_succ] at this; omega
      have hp2 : blkStart m s₁ l₁ j₂ + 0 < (expandLex m s₁ t₂ l₁).length := by
        rw [← heq]; exact hp1
      have hg1 := expandLex_getElem_at (t := t₁) (l := l₁) hs₁ j₂ hj₂ 0 hpos_j₂ hp1
      have hg2 := expandLex_getElem_at (t := t₂) (l := l₁) hs₁ j₂ hj₂ 0 hpos_j₂ hp2
      have hweq : (expandLex m s₁ t₁ l₁)[blkStart m s₁ l₁ j₂ + 0]'hp1 =
          (expandLex m s₁ t₂ l₁)[blkStart m s₁ l₁ j₂ + 0]'hp2 :=
        getElem_congr heq rfl hp1 hp2
      rw [hg1, hg2] at hweq
      have hdec : decide ((mate hs₁.1 ⟨j₂, hj₂⟩).val < j₂) = true := by
        rw [hm_j₂]; simp [hlt_j]
      have hoc_j₂ : occLen m s₁ l₁ j₂ = l₁ c := by
        rw [occLen_eq_of_isLeximinDOW hs₁ hj₂]; congr 1; apply Fin.ext; dsimp [c]; omega
      dsimp only at hweq
      simp only [hget_j₂, hdec, Bool.true_and, hoc_j₂, Nat.sub_zero] at hweq
      have ht1_12 : typeAt t₁ x = 1 ∨ typeAt t₁ x = 2 := by omega
      have ht2_12 : typeAt t₂ x = 1 ∨ typeAt t₂ x = 2 := by omega
      rcases ht1_12 with h1 | h1 <;> rcases ht2_12 with h2 | h2
      · omega
      · rw [h1, h2] at hweq
        simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hweq
        omega
      · rw [h1, h2] at hweq
        simp only [Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hweq
        omega
      · omega
  subst ht_eq
  rfl

/-! ### Surjectivity of `evalParam` -/

lemma list_extract_flatMap_contiguous {w : List ℕ} {bs : List (ℕ × ℕ)}
    (hne : bs ≠ [])
    (hstart : (bs[0]'(List.length_pos_of_ne_nil hne)).1 = 0)
    (hstep : ∀ j (hj : j + 1 < bs.length), (bs[j]'(by omega)).2 + 1 = (bs[j + 1]'hj).1)
    (hvalid : ∀ p ∈ bs, p.1 ≤ p.2 ∧ p.2 < w.length)
    (hend : (bs[bs.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)).2 + 1 = w.length) :
    bs.flatMap (fun p => w.extract p.1 (p.2 + 1)) = w := by
  have hgen : ∀ (L : List (ℕ × ℕ)) (hL : L ≠ []),
      (∀ j (hj : j + 1 < L.length), (L[j]'(by omega)).2 + 1 = (L[j + 1]'hj).1) →
      (∀ p ∈ L, p.1 ≤ p.2 ∧ p.2 < w.length) →
      L.flatMap (fun p => w.extract p.1 (p.2 + 1)) =
        w.extract (L[0]'(List.length_pos_of_ne_nil hL)).1
          ((L[L.length - 1]'(by have := List.length_pos_of_ne_nil hL; omega)).2 + 1) := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons p rest ih =>
      intro _ hst hval
      cases rest with
      | nil => simp
      | cons q rest' =>
        have hne' : q :: rest' ≠ [] := List.cons_ne_nil _ _
        have hih := ih hne'
          (fun j hj => hst (j + 1) (by simpa using hj))
          (fun r hr => hval r (List.mem_cons_of_mem p hr))
        rw [List.flatMap_cons, hih]
        have hpq : p.2 + 1 = q.1 := hst 0 (by simp)
        have hp_le : p.1 ≤ p.2 + 1 := by have := hval p (by simp); omega
        have hlast_ge : q.1 ≤ ((q :: rest')[(q :: rest').length - 1]'(by simp)).2 + 1 := by
          -- Show by induction that L[0].1 ≤ L[L.length - 1].2 + 1
          have hmono : ∀ (M : List (ℕ × ℕ)) (hM : M ≠ []),
              (∀ j (hj : j + 1 < M.length), (M[j]'(by omega)).2 + 1 = (M[j + 1]'hj).1) →
              (∀ r ∈ M, r.1 ≤ r.2 ∧ r.2 < w.length) →
              (M[0]'(List.length_pos_of_ne_nil hM)).1 ≤
                (M[M.length - 1]'(by have := List.length_pos_of_ne_nil hM; omega)).2 + 1 := by
            intro M
            induction M with
            | nil => intro h; exact absurd rfl h
            | cons a as iha =>
              intro _ hstM hvalM
              cases as with
              | nil => have := hvalM a (by simp); simp; omega
              | cons b bs' =>
                have h1 := hstM 0 (by simp)
                have h2 := iha (List.cons_ne_nil _ _)
                  (fun j hj => hstM (j + 1) (by simpa using hj))
                  (fun r hr => hvalM r (List.mem_cons_of_mem a hr))
                have h3 := hvalM a (by simp)
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2 ⊢
                have hlast_eq : (a :: b :: bs')[(a :: b :: bs').length - 1]'(by simp) =
                    (b :: bs')[(b :: bs').length - 1]'(by simp) := by
                  simp
                rw [hlast_eq]
                omega
          exact hmono (q :: rest') hne'
            (fun j hj => hst (j + 1) (by simpa using hj))
            (fun r hr => hval r (List.mem_cons_of_mem p hr))
        have hlast_eq : (p :: q :: rest')[(p :: q :: rest').length - 1]'(by simp) =
            (q :: rest')[(q :: rest').length - 1]'(by simp) := by simp
        rw [hlast_eq]
        simp only [List.getElem_cons_zero]
        rw [← hpq]
        -- w.extract a b ++ w.extract b c = w.extract a c when a ≤ b ≤ c
        simp only [List.extract_eq_take_drop]
        have hdrop : w.drop p.1 =
            (w.drop p.1).take (p.2 + 1 - p.1) ++ (w.drop p.1).drop (p.2 + 1 - p.1) :=
          (List.take_append_drop (p.2 + 1 - p.1) (w.drop p.1)).symm
        set e := ((q :: rest')[(q :: rest').length - 1]'(by simp)).2 + 1
        have htake_eq : (w.drop p.1).take (e - p.1) =
            (w.drop p.1).take (p.2 + 1 - p.1) ++ (w.drop (p.2 + 1)).take (e - (p.2 + 1)) := by
          have hsub : e - p.1 = (p.2 + 1 - p.1) + (e - (p.2 + 1)) := by omega
          rw [hsub, List.take_add, List.drop_drop]
          have hadd : p.1 + (p.2 + 1 - p.1) = p.2 + 1 := by omega
          rw [hadd]
        exact htake_eq.symm
  rw [hgen bs hne hstep hvalid, hstart, hend]
  simp [List.extract_eq_take_drop]

lemma evalParam_surjOn {n : ℕ} (hn : 1 ≤ n) {w : List ℕ}
    (hw_lex : IsLeximinDOW n w) (hpi : PI w = 2) :
    ∃ p ∈ ValidParams n, evalParam p = w := by
  classical
  have hw : IsDOW w := hw_lex.1
  have hw_len : w.length = 2 * n := isLeximinDOW_length_eq hw_lex
  have hw_ne : w ≠ [] := by intro h; rw [h] at hw_len; simp at hw_len; omega
  set m := (firstBlocks hw).card
  have hm_le : m ≤ 4 := card_firstBlocks_le_four_of_pi_two hw hpi
  have hm_ge1 : 1 ≤ m := by
    have h1 := card_blockSet_eq_succ_card_cutSet hw hw_ne
    have h2 := card_blockSet_eq_two_mul_firstBlocks hw
    omega
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    have hred : Reduces w [] := (reduces_nil_iff_card_firstBlocks_eq_one hw hw_ne).mpr hm1
    exact (pi_eq_two_iff.mp hpi).2.1 hred
  have hm_mem : m ∈ ({2, 3, 4} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  -- Helper: unique right endpoint of block starting at a
  have hex_uniq : ∀ a b₁ b₂, (a, b₁) ∈ blockSet hw → (a, b₂) ∈ blockSet hw → b₁ = b₂ := by
    intro a b₁ b₂ h1 h2
    have hb1 := (mem_blockSet_iff hw).mp h1
    have hb2 := (mem_blockSet_iff hw).mp h2
    have := isBlock_unique_of_mem hb1 hb2 (p := a) ⟨le_refl a, hb1.1⟩ ⟨le_refl a, hb2.1⟩
    exact this.2
  let allEnd : ℕ → ℕ := fun a =>
    if h : ∃ b, (a, b) ∈ blockSet hw then h.choose else 0
  have hallEnd_eq : ∀ a b, (a, b) ∈ blockSet hw → allEnd a = b := by
    intro a b hab
    have hex : ∃ b', (a, b') ∈ blockSet hw := ⟨b, hab⟩
    dsimp only [allEnd]
    rw [dif_pos hex]
    exact hex_uniq a hex.choose b hex.choose_spec hab
  -- Sorted lists of all blocks and first blocks
  let allStarts : List ℕ :=
    (List.range w.length).filter (fun a => decide (∃ b, (a, b) ∈ blockSet hw))
  let allBlocks : List (ℕ × ℕ) := allStarts.map (fun a => (a, allEnd a))
  let firstStarts : List ℕ :=
    (List.range w.length).filter (fun a => decide (∃ b, (a, b) ∈ firstBlocks hw))
  let firstBlks : List (ℕ × ℕ) := firstStarts.map (fun a => (a, allEnd a))
  have hallStarts_pw : allStarts.Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hfirstStarts_pw : firstStarts.Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hallStarts_nodup : allStarts.Nodup := hallStarts_pw.imp ne_of_lt
  have hfirstStarts_nodup : firstStarts.Nodup := hfirstStarts_pw.imp ne_of_lt
  have hmem_allStarts : ∀ a, a ∈ allStarts ↔ ∃ b, (a, b) ∈ blockSet hw := by
    intro a
    simp only [allStarts, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · exact And.right
    · rintro ⟨b, hb⟩
      have hbl := (mem_blockSet_iff hw).mp hb
      have h1 := hbl.1; have h2 := hbl.2.1
      exact ⟨by omega, b, hb⟩
  have hmem_allBlocks : ∀ p, p ∈ allBlocks ↔ p ∈ blockSet hw := by
    intro ⟨a, b⟩
    simp only [allBlocks, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨a', ha', rfl, rfl⟩
      rcases (hmem_allStarts a').mp ha' with ⟨b', hb'⟩
      rw [hallEnd_eq a' b' hb']; exact hb'
    · intro hab
      exact ⟨a, (hmem_allStarts a).mpr ⟨b, hab⟩, rfl, hallEnd_eq a b hab⟩
  have hmem_firstStarts : ∀ a, a ∈ firstStarts ↔ ∃ b, (a, b) ∈ firstBlocks hw := by
    intro a
    simp only [firstStarts, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · exact And.right
    · rintro ⟨b, hb⟩
      have hbl := (mem_blockSet_iff hw).mp (Finset.mem_of_mem_filter _ hb)
      have h1 := hbl.1; have h2 := hbl.2.1
      exact ⟨by omega, b, hb⟩
  have hmem_firstBlks : ∀ p, p ∈ firstBlks ↔ p ∈ firstBlocks hw := by
    intro ⟨a, b⟩
    simp only [firstBlks, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨a', ha', rfl, rfl⟩
      rcases (hmem_firstStarts a').mp ha' with ⟨b', hb'⟩
      rw [hallEnd_eq a' b' (Finset.mem_of_mem_filter _ hb')]; exact hb'
    · intro hab
      exact ⟨a, (hmem_firstStarts a).mpr ⟨b, hab⟩, rfl,
        hallEnd_eq a b (Finset.mem_of_mem_filter _ hab)⟩
  have hallBlocks_nodup : allBlocks.Nodup :=
    hallStarts_nodup.map (fun _ _ h => congrArg Prod.fst h)
  have hfirstBlks_nodup : firstBlks.Nodup :=
    hfirstStarts_nodup.map (fun _ _ h => congrArg Prod.fst h)
  have hallBlocks_len : allBlocks.length = 2 * m := by
    have hto : allBlocks.toFinset = blockSet hw := by
      ext p; simp [hmem_allBlocks]
    rw [← List.toFinset_card_of_nodup hallBlocks_nodup, hto, card_blockSet_eq_two_mul_firstBlocks]
  have hfirstBlks_len : firstBlks.length = m := by
    have hto : firstBlks.toFinset = firstBlocks hw := by
      ext p; simp [hmem_firstBlks]
    rw [← List.toFinset_card_of_nodup hfirstBlks_nodup, hto]
  have hallBlocks_fst_strict : ∀ j₁ j₂ (hj₁ : j₁ < allBlocks.length) (hj₂ : j₂ < allBlocks.length),
      j₁ < j₂ → (allBlocks[j₁]'hj₁).1 < (allBlocks[j₂]'hj₂).1 := by
    intro j₁ j₂ hj₁ hj₂ hlt
    have hs1 : j₁ < allStarts.length := by simpa [allBlocks] using hj₁
    have hs2 : j₂ < allStarts.length := by simpa [allBlocks] using hj₂
    simpa [allBlocks] using List.pairwise_iff_getElem.mp hallStarts_pw j₁ j₂ hs1 hs2 hlt
  have hfirstBlks_fst_strict : ∀ c₁ c₂ (hc₁ : c₁ < firstBlks.length) (hc₂ : c₂ < firstBlks.length),
      c₁ < c₂ → (firstBlks[c₁]'hc₁).1 < (firstBlks[c₂]'hc₂).1 := by
    intro c₁ c₂ hc₁ hc₂ hlt
    have hs1 : c₁ < firstStarts.length := by simpa [firstBlks] using hc₁
    have hs2 : c₂ < firstStarts.length := by simpa [firstBlks] using hc₂
    simpa [firstBlks] using List.pairwise_iff_getElem.mp hfirstStarts_pw c₁ c₂ hs1 hs2 hlt
  -- Contiguity of allBlocks
  have hallBlocks_ne : allBlocks ≠ [] := by intro h; rw [h] at hallBlocks_len; simp at hallBlocks_len; omega
  have hallBlocks_start0 : (allBlocks[0]'(List.length_pos_of_ne_nil hallBlocks_ne)).1 = 0 := by
    rcases exists_isBlock_containing hw (p := 0) (by omega) with ⟨a, b, hb, ha0, _⟩
    have ha_eq : a = 0 := by omega
    subst ha_eq
    have h0_mem : 0 ∈ allStarts := (hmem_allStarts 0).mpr ⟨b, (mem_blockSet_iff hw).mpr hb⟩
    rcases List.mem_iff_getElem.mp h0_mem with ⟨j, hj, hj0⟩
    by_cases hjeq : j = 0
    · subst hjeq; simpa [allBlocks] using hj0
    · have hlt := List.pairwise_iff_getElem.mp hallStarts_pw 0 j (by omega) hj (by omega)
      omega
  have hallBlocks_step : ∀ j (hj : j + 1 < allBlocks.length),
      (allBlocks[j]'(by omega)).2 + 1 = (allBlocks[j + 1]'hj).1 := by
    intro j hj
    set p := allBlocks[j]'(by omega)
    set q := allBlocks[j + 1]'hj
    have hp_blk : IsBlock hw p.1 p.2 := (mem_blockSet_iff hw).mp ((hmem_allBlocks p).mp (List.getElem_mem _))
    have hq_blk : IsBlock hw q.1 q.2 := (mem_blockSet_iff hw).mp ((hmem_allBlocks q).mp (List.getElem_mem _))
    have hpq_lt : p.1 < q.1 := hallBlocks_fst_strict j (j + 1) (by omega) hj (by omega)
    have hpq_disj : p.2 < q.1 := by
      rcases isBlock_eq_or_disjoint hp_blk hq_blk with ⟨h1, _⟩ | h1 | h1
      · omega
      · exact h1
      · have := hp_blk.1; have := hq_blk.1; omega
    have hp2_lt : p.2 + 1 < w.length := by have := hq_blk.1; have := hq_blk.2.1; omega
    rcases exists_isBlock_containing hw hp2_lt with ⟨a', b', hb', ha'1, ha'2⟩
    have ha'_eq : a' = p.2 + 1 := by
      rcases isBlock_eq_or_disjoint hp_blk hb' with ⟨h1, h2⟩ | h1 | h1
      · omega
      · omega
      · have := hp_blk.1; omega
    subst ha'_eq
    have hmem_s : p.2 + 1 ∈ allStarts := (hmem_allStarts _).mpr ⟨b', (mem_blockSet_iff hw).mpr hb'⟩
    rcases List.mem_iff_getElem.mp hmem_s with ⟨k, hk, hk_eq⟩
    have hk_blk : k < allBlocks.length := by simpa [allBlocks] using hk
    have hk_fst : (allBlocks[k]'hk_blk).1 = p.2 + 1 := by simpa [allBlocks] using hk_eq
    by_cases hkj : k = j + 1
    · subst hkj; exact hk_fst.symm
    · exfalso
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · by_cases hkj' : k = j
        · subst hkj'; have hpeq : (allBlocks[k]'hk_blk).1 = p.1 := rfl; have := hp_blk.1; omega
        · have hst := hallBlocks_fst_strict k j hk_blk (by omega) (by omega)
          have hpeq : (allBlocks[j]'(by omega)).1 = p.1 := rfl
          have := hp_blk.1; omega
      · have hst := hallBlocks_fst_strict (j + 1) k hj hk_blk hgt
        have hqeq : (allBlocks[j + 1]'hj).1 = q.1 := rfl
        omega
  have hallBlocks_end : (allBlocks[allBlocks.length - 1]'(by omega)).2 + 1 = w.length := by
    set p := allBlocks[allBlocks.length - 1]'(by omega)
    have hp_blk : IsBlock hw p.1 p.2 := (mem_blockSet_iff hw).mp ((hmem_allBlocks p).mp (List.getElem_mem _))
    by_contra hne_len
    have hp2_lt : p.2 + 1 < w.length := by have := hp_blk.2.1; omega
    rcases exists_isBlock_containing hw hp2_lt with ⟨a', b', hb', ha'1, _⟩
    have ha'_eq : a' = p.2 + 1 := by
      rcases isBlock_eq_or_disjoint hp_blk hb' with ⟨_, h2⟩ | h1 | h1
      · omega
      · omega
      · have := hp_blk.1; omega
    subst ha'_eq
    have hmem_s : p.2 + 1 ∈ allStarts := (hmem_allStarts _).mpr ⟨b', (mem_blockSet_iff hw).mpr hb'⟩
    rcases List.mem_iff_getElem.mp hmem_s with ⟨k, hk, hk_eq⟩
    have hk_blk : k < allBlocks.length := by simpa [allBlocks] using hk
    have hk_fst : (allBlocks[k]'hk_blk).1 = p.2 + 1 := by simpa [allBlocks] using hk_eq
    by_cases hkl : k = allBlocks.length - 1
    · subst hkl; have hpeq : (allBlocks[allBlocks.length - 1]'hk_blk).1 = p.1 := rfl; have := hp_blk.1; omega
    · have hst := hallBlocks_fst_strict k (allBlocks.length - 1) hk_blk (by omega) (by omega)
      have hpeq : (allBlocks[allBlocks.length - 1]'(by omega)).1 = p.1 := rfl
      have := hp_blk.1; omega
  -- Define l, s, t
  let l : Fin m → ℕ := fun c =>
    let p := firstBlks[c.val]'(by omega)
    p.2 - p.1 + 1
  let firstRep : ℕ × ℕ → ℕ × ℕ := fun p =>
    if p.1 < (mateBlock hw p).1 then p else mateBlock hw p
  have hfirstRep_mem : ∀ p ∈ blockSet hw, firstRep p ∈ firstBlks := by
    intro p hp
    rw [hmem_firstBlks]
    dsimp only [firstRep]
    split_ifs with hlt
    · exact Finset.mem_filter.mpr ⟨hp, hlt⟩
    · have hq := mateBlock_mem hw hp
      have hne := mateBlock_ne hw hp
      have hinv := mateBlock_involutive hw hp
      have hp_blk := (mem_blockSet_iff hw).mp hp
      have hq_blk := (mem_blockSet_iff hw).mp hq
      have hq_lt : (mateBlock hw p).1 < p.1 := by
        rcases isBlock_eq_or_disjoint hp_blk hq_blk with ⟨h1, h2⟩ | h1 | h1
        · exact absurd (Prod.ext h1 h2) hne.symm
        · have := hp_blk.1; omega
        · have := hq_blk.1; omega
      exact Finset.mem_filter.mpr ⟨hq, by rw [hinv]; exact hq_lt⟩
  have hfirstRep_mate : ∀ p ∈ blockSet hw, firstRep (mateBlock hw p) = firstRep p := by
    intro p hp
    have hinv := mateBlock_involutive hw hp
    have hq := mateBlock_mem hw hp
    have hne := mateBlock_ne hw hp
    have hp_blk := (mem_blockSet_iff hw).mp hp
    have hq_blk := (mem_blockSet_iff hw).mp hq
    dsimp only [firstRep]
    rw [hinv]
    rcases isBlock_eq_or_disjoint hp_blk hq_blk with ⟨h1, h2⟩ | h1 | h1
    · exact absurd (Prod.ext h1 h2) hne.symm
    · have hlt1 : p.1 < (mateBlock hw p).1 := by have := hp_blk.1; omega
      have hlt2 : ¬ (mateBlock hw p).1 < p.1 := by omega
      rw [if_pos hlt1, if_neg hlt2]
    · have hlt1 : ¬ p.1 < (mateBlock hw p).1 := by have := hq_blk.1; omega
      have hlt2 : (mateBlock hw p).1 < p.1 := by have := hq_blk.1; omega
      rw [if_neg hlt1, if_pos hlt2]
  have hfirstRep_of_first : ∀ p ∈ firstBlks, firstRep p = p := by
    intro p hp
    have hfilt := Finset.mem_filter.mp ((hmem_firstBlks p).mp hp)
    dsimp only [firstRep]; rw [if_pos hfilt.2]
  let blkComp : ℕ × ℕ → ℕ := fun p => firstBlks.idxOf (firstRep p) + 1
  let s : List ℕ := allBlocks.map blkComp
  let t : List ℕ := (List.range m).map (fun i =>
    if hi : i < m then
      let p := firstBlks[i]'(by omega)
      let q := mateBlock hw p
      if p.2 - p.1 + 1 = 1 then 0
      else if w.extract p.1 (p.2 + 1) = w.extract q.1 (q.2 + 1) then 1
      else 2
    else 0)
  have ht_mem : t ∈ genTypes m := by
    rw [mem_genTypes_iff]
    refine ⟨by simp [t], ?_⟩
    intro x hx
    simp only [t, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [dif_pos hi]
    split_ifs <;> omega
  -- Prove IsLeximinDOW m s
  have hblkComp_mem : ∀ p ∈ allBlocks, 1 ≤ blkComp p ∧ blkComp p ≤ m := by
    intro p hp
    have hfr := hfirstRep_mem p ((hmem_allBlocks p).mp hp)
    have hlt := List.idxOf_lt_length_of_mem hfr
    dsimp only [blkComp]; omega
  have hblkComp_eq_iff : ∀ p ∈ allBlocks, ∀ c : Fin m,
      blkComp p = c.val + 1 ↔ p = firstBlks[c.val]'(by omega) ∨ p = mateBlock hw (firstBlks[c.val]'(by omega)) := by
    intro p hp c
    have hp_bs := (hmem_allBlocks p).mp hp
    have hfr := hfirstRep_mem p hp_bs
    have hfr_lt : firstBlks.idxOf (firstRep p) < firstBlks.length := List.idxOf_lt_length_of_mem hfr
    constructor
    · intro heq
      have hidx : firstBlks.idxOf (firstRep p) = c.val := by dsimp only [blkComp] at heq; omega
      have hfr_eq : firstRep p = firstBlks[c.val]'(by omega) := by
        have hget := List.getElem_idxOf hfr_lt
        rw [← hget]; congr 1
      dsimp only [firstRep] at hfr_eq
      split_ifs at hfr_eq
      · exact Or.inl hfr_eq
      · right; rw [← hfr_eq, mateBlock_involutive hw hp_bs]
    · rintro (rfl | rfl)
      · dsimp only [blkComp]
        rw [hfirstRep_of_first _ (List.getElem_mem _),
          list_idxOf_getElem_of_nodup hfirstBlks_nodup c.val (by omega)]
      · dsimp only [blkComp]
        have hfc_bs := Finset.mem_of_mem_filter _ ((hmem_firstBlks _).mp (List.getElem_mem (n := c.val) (by omega)))
        rw [hfirstRep_mate _ hfc_bs, hfirstRep_of_first _ (List.getElem_mem _),
          list_idxOf_getElem_of_nodup hfirstBlks_nodup c.val (by omega)]
  have hs_len : s.length = 2 * m := by simp [s, hallBlocks_len]
  have hs_dow : IsDOW s := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [s, List.mem_map] at hx
      rcases hx with ⟨p, hp, rfl⟩
      exact (hblkComp_mem p hp).1
    · intro x hx
      simp only [s, List.mem_map] at hx
      rcases hx with ⟨p, hp, rfl⟩
      have hxb := hblkComp_mem p hp
      set c : Fin m := ⟨blkComp p - 1, by omega⟩
      have hcx : blkComp p = c.val + 1 := by dsimp [c]; omega
      rw [hcx]
      have hcount : s.count (c.val + 1) = (allBlocks.filter (fun q => blkComp q == c.val + 1)).length := by
        dsimp only [s]
        rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
        rfl
      rw [hcount]
      set p0 := firstBlks[c.val]'(by omega)
      set q0 := mateBlock hw p0
      have hp0_bs : p0 ∈ blockSet hw := Finset.mem_of_mem_filter _ ((hmem_firstBlks p0).mp (List.getElem_mem _))
      have hp0_ab : p0 ∈ allBlocks := (hmem_allBlocks p0).mpr hp0_bs
      have hq0_ab : q0 ∈ allBlocks := (hmem_allBlocks q0).mpr (mateBlock_mem hw hp0_bs)
      have hne0 : p0 ≠ q0 := (mateBlock_ne hw hp0_bs).symm
      have hfilt_nd : (allBlocks.filter (fun q => blkComp q == c.val + 1)).Nodup :=
        hallBlocks_nodup.filter _
      have hto : (allBlocks.filter (fun q => blkComp q == c.val + 1)).toFinset = {p0, q0} := by
        ext r
        simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hr, hrc⟩; exact (hblkComp_eq_iff r hr c).mp hrc
        · rintro (rfl | rfl)
          · exact ⟨hp0_ab, (hblkComp_eq_iff p0 hp0_ab c).mpr (Or.inl rfl)⟩
          · exact ⟨hq0_ab, (hblkComp_eq_iff q0 hq0_ab c).mpr (Or.inr rfl)⟩
      rw [← List.toFinset_card_of_nodup hfilt_nd, hto, Finset.card_pair hne0]
  have hs_range : ∀ x, x ∈ s ↔ 1 ≤ x ∧ x ≤ m := by
    intro x
    constructor
    · intro hx
      simp only [s, List.mem_map] at hx
      rcases hx with ⟨p, hp, rfl⟩
      exact hblkComp_mem p hp
    · rintro ⟨hx1, hx2⟩
      set c : Fin m := ⟨x - 1, by omega⟩
      set p0 := firstBlks[c.val]'(by omega)
      have hp0_ab : p0 ∈ allBlocks :=
        (hmem_allBlocks p0).mpr (Finset.mem_of_mem_filter _ ((hmem_firstBlks p0).mp (List.getElem_mem _)))
      have hbc : blkComp p0 = x := by
        have := (hblkComp_eq_iff p0 hp0_ab c).mpr (Or.inl rfl); dsimp [c] at this; omega
      exact List.mem_map.mpr ⟨p0, hp0_ab, hbc⟩
  have hs_idxOf : ∀ c : Fin m,
      s.idxOf (c.val + 1) = allBlocks.idxOf (firstBlks[c.val]'(by omega)) := by
    intro c
    set p0 := firstBlks[c.val]'(by omega)
    set q0 := mateBlock hw p0
    have hp0_fb : p0 ∈ firstBlocks hw := (hmem_firstBlks p0).mp (List.getElem_mem _)
    have hp0_bs : p0 ∈ blockSet hw := Finset.mem_of_mem_filter _ hp0_fb
    have hp0_ab : p0 ∈ allBlocks := (hmem_allBlocks p0).mpr hp0_bs
    have hq0_ab : q0 ∈ allBlocks := (hmem_allBlocks q0).mpr (mateBlock_mem hw hp0_bs)
    have hj_lt : allBlocks.idxOf p0 < allBlocks.length := List.idxOf_lt_length_of_mem hp0_ab
    have hget_s : s[allBlocks.idxOf p0]'(by simpa [s] using hj_lt) = c.val + 1 := by
      simp only [s, List.getElem_map, List.getElem_idxOf hj_lt]
      exact (hblkComp_eq_iff p0 hp0_ab c).mpr (Or.inl rfl)
    have hs_lt : s.idxOf (c.val + 1) < s.length :=
      List.idxOf_lt_length_of_mem ((hs_range _).mpr ⟨by omega, by omega⟩)
    have hsi_ab : s.idxOf (c.val + 1) < allBlocks.length := by simpa [s] using hs_lt
    have hget_si : blkComp (allBlocks[s.idxOf (c.val + 1)]'hsi_ab) = c.val + 1 := by
      have h1 := List.getElem_idxOf hs_lt
      simp only [s, List.getElem_map] at h1
      exact h1
    rcases (hblkComp_eq_iff _ (List.getElem_mem hsi_ab) c).mp hget_si with heq_p | heq_q
    · have h1 := list_idxOf_getElem_of_nodup hallBlocks_nodup (s.idxOf (c.val + 1)) hsi_ab
      rw [heq_p] at h1; exact h1.symm
    · exfalso
      have hle : s.idxOf (c.val + 1) ≤ allBlocks.idxOf p0 := by
        have := list_idxOf_le_of_getElem (l := s) (i := allBlocks.idxOf p0) (by simpa [s] using hj_lt)
        rwa [hget_s] at this
      have hp0_lt_q0 : p0.1 < q0.1 := (Finset.mem_filter.mp hp0_fb).2
      have hne_idx : s.idxOf (c.val + 1) ≠ allBlocks.idxOf p0 := by
        intro h
        have : allBlocks[s.idxOf (c.val + 1)]'hsi_ab = allBlocks[allBlocks.idxOf p0]'hj_lt := by
          congr 1
        rw [heq_q, List.getElem_idxOf hj_lt] at this
        exact mateBlock_ne hw hp0_bs this
      have hlt_fst := hallBlocks_fst_strict (s.idxOf (c.val + 1)) (allBlocks.idxOf p0) hsi_ab hj_lt (by omega)
      rw [heq_q, List.getElem_idxOf hj_lt] at hlt_fst
      dsimp only [p0, q0] at hp0_lt_q0 hlt_fst
      omega
  have hs_lex : IsLeximinDOW m s := by
    refine ⟨hs_dow, hs_range, ?_⟩
    intro x y hx1 hxy hy2
    set c₁ : Fin m := ⟨x - 1, by omega⟩
    set c₂ : Fin m := ⟨y - 1, by omega⟩
    have hx_eq : x = c₁.val + 1 := by dsimp [c₁]; omega
    have hy_eq : y = c₂.val + 1 := by dsimp [c₂]; omega
    rw [hx_eq, hy_eq, hs_idxOf c₁, hs_idxOf c₂]
    have hp1_lt : allBlocks.idxOf (firstBlks[c₁.val]'(by omega)) < allBlocks.length :=
      List.idxOf_lt_length_of_mem ((hmem_allBlocks _).mpr
        (Finset.mem_of_mem_filter _ ((hmem_firstBlks _).mp (List.getElem_mem (n := c₁.val) (by omega)))))
    have hp2_lt : allBlocks.idxOf (firstBlks[c₂.val]'(by omega)) < allBlocks.length :=
      List.idxOf_lt_length_of_mem ((hmem_allBlocks _).mpr
        (Finset.mem_of_mem_filter _ ((hmem_firstBlks _).mp (List.getElem_mem (n := c₂.val) (by omega)))))
    have hfst_lt := hfirstBlks_fst_strict c₁.val c₂.val (by omega) (by omega) (by dsimp [c₁, c₂]; omega)
    by_contra hge
    by_cases heq_i : allBlocks.idxOf (firstBlks[c₁.val]'(by omega)) = allBlocks.idxOf (firstBlks[c₂.val]'(by omega))
    · have hget : allBlocks[allBlocks.idxOf (firstBlks[c₁.val]'(by omega))]'hp1_lt =
          allBlocks[allBlocks.idxOf (firstBlks[c₂.val]'(by omega))]'hp2_lt := by congr 1
      rw [List.getElem_idxOf hp1_lt, List.getElem_idxOf hp2_lt] at hget
      have := congrArg Prod.fst hget; omega
    · have hlt := hallBlocks_fst_strict _ _ hp2_lt hp1_lt (by omega)
      rw [List.getElem_idxOf hp1_lt, List.getElem_idxOf hp2_lt] at hlt
      omega
  -- Prove firstPositions = (List.range' 1 n).map w.idxOf
  let firstPositions : List ℕ := firstBlks.flatMap (fun p => List.range' p.1 (p.2 - p.1 + 1))
  let idxOfList : List ℕ := (List.range' 1 n).map (fun v => w.idxOf v)
  have hfirstPos_pw : firstPositions.Pairwise (· < ·) := by
    have hgen : ∀ (L : List (ℕ × ℕ)),
        (∀ p ∈ L, p.1 ≤ p.2) →
        L.Pairwise (fun p q => p.2 < q.1) →
        (L.flatMap (fun p => List.range' p.1 (p.2 - p.1 + 1))).Pairwise (· < ·) := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons p rest ih =>
        intro hle hpw
        rw [List.pairwise_cons] at hpw
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨List.pairwise_lt_range', ih (fun q hq => hle q (List.mem_cons_of_mem p hq)) hpw.2, ?_⟩
        intro a ha b hb
        rw [List.mem_range'_1] at ha
        rw [List.mem_flatMap] at hb
        rcases hb with ⟨q, hq, hbq⟩
        rw [List.mem_range'_1] at hbq
        have hpq := hpw.1 q hq
        have hp_le := hle p (by simp)
        omega
    apply hgen
    · intro p hp
      exact ((mem_blockSet_iff hw).mp (Finset.mem_of_mem_filter _ ((hmem_firstBlks p).mp hp))).1
    · rw [List.pairwise_iff_getElem]
      intro c₁ c₂ hc₁ hc₂ hlt
      have hp1 := (mem_blockSet_iff hw).mp (Finset.mem_of_mem_filter _ ((hmem_firstBlks _).mp (List.getElem_mem hc₁)))
      have hp2 := (mem_blockSet_iff hw).mp (Finset.mem_of_mem_filter _ ((hmem_firstBlks _).mp (List.getElem_mem hc₂)))
      have hfst := hfirstBlks_fst_strict c₁ c₂ hc₁ hc₂ hlt
      rcases isBlock_eq_or_disjoint hp1 hp2 with ⟨h1, _⟩ | h1 | h1
      · omega
      · exact h1
      · have := hp1.1; have := hp2.1; omega
  have hidxOfList_pw : idxOfList.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range').imp_of_mem (by
      intro x y hx hy hlt
      simp only [List.mem_range'_1] at hx hy
      exact isLeximinDOW_idxOf_strictMono hw_lex hx.1 hlt (by omega))
  have hfirstPos_eq_idxOf : firstPositions = idxOfList := by
    apply eq_of_pairwise_lt_of_mem_iff hfirstPos_pw hidxOfList_pw
    intro i
    have hiff1 : i ∈ firstPositions ↔ ∃ hi : i < w.length, i < (mate hw ⟨i, hi⟩).val := by
      simp only [firstPositions, List.mem_flatMap, List.mem_range'_1]
      constructor
      · rintro ⟨p, hp, hi1, hi2⟩
        have hp_fb := (hmem_firstBlks p).mp hp
        have hp_bs := Finset.mem_of_mem_filter _ hp_fb
        have hp_blk := (mem_blockSet_iff hw).mp hp_bs
        have hi_lt : i < w.length := by have := hp_blk.1; have := hp_blk.2.1; omega
        refine ⟨hi_lt, ?_⟩
        have hmb := mateBlock_spec hw hp_blk
        have hq_blk := hmb.1
        have hp_lt_q : p.1 < (mateBlock hw p).1 := (Finset.mem_filter.mp hp_fb).2
        have hp_disj : p.2 < (mateBlock hw p).1 := by
          rcases isBlock_eq_or_disjoint hp_blk hq_blk with ⟨h1, _⟩ | h1 | h1
          · omega
          · exact h1
          · have := hp_blk.1; have := hq_blk.1; omega
        have hm_ge : (mateBlock hw p).1 ≤ (mate hw ⟨i, hi_lt⟩).val := by
          have hk : i - p.1 ≤ p.2 - p.1 := by omega
          rcases hmb.2.2.2 with hrep | hret
          · have h0 := hrep (i - p.1) hk
            have hfeq : (⟨p.1 + (i - p.1), by omega⟩ : Fin w.length) = ⟨i, hi_lt⟩ := Fin.ext (by dsimp; omega)
            rw [hfeq] at h0; omega
          · have h0 := hret (i - p.1) hk
            have hfeq : (⟨p.1 + (i - p.1), by omega⟩ : Fin w.length) = ⟨i, hi_lt⟩ := Fin.ext (by dsimp; omega)
            rw [hfeq] at h0; have := hmb.1.1; have := hmb.2.1; omega
        omega
      · rintro ⟨hi_lt, hlt_m⟩
        rcases exists_isBlock_containing hw hi_lt with ⟨a, b, hb, ha, hbi⟩
        have hp_bs : (a, b) ∈ blockSet hw := (mem_blockSet_iff hw).mpr hb
        have hmb := mateBlock_spec hw (p := (a, b)) hb
        have hq_blk := hmb.1
        have hm_in_q : (mateBlock hw (a, b)).1 ≤ (mate hw ⟨i, hi_lt⟩).val ∧
            (mate hw ⟨i, hi_lt⟩).val ≤ (mateBlock hw (a, b)).2 := by
          have hk : i - a ≤ b - a := by omega
          rcases hmb.2.2.2 with hrep | hret
          · have h0 := hrep (i - a) hk
            have hfeq : (⟨a + (i - a), by omega⟩ : Fin w.length) = ⟨i, hi_lt⟩ := Fin.ext (by dsimp; omega)
            rw [hfeq] at h0; have := hmb.1.1; have := hmb.2.1; omega
          · have h0 := hret (i - a) hk
            have hfeq : (⟨a + (i - a), by omega⟩ : Fin w.length) = ⟨i, hi_lt⟩ := Fin.ext (by dsimp; omega)
            rw [hfeq] at h0; have := hmb.1.1; have := hmb.2.1; omega
        have hp_lt_q : a < (mateBlock hw (a, b)).1 := by
          rcases isBlock_eq_or_disjoint hb hq_blk with ⟨h1, h2⟩ | h1 | h1
          · exact absurd (Prod.ext h1 h2) (mateBlock_ne hw hp_bs).symm
          · have := hb.1; omega
          · omega
        refine ⟨(a, b), (hmem_firstBlks _).mpr (Finset.mem_filter.mpr ⟨hp_bs, hp_lt_q⟩), ha, by have := hb.1; omega⟩
    have hiff2 : i ∈ idxOfList ↔ ∃ hi : i < w.length, i < (mate hw ⟨i, hi⟩).val := by
      simp only [idxOfList, List.mem_map, List.mem_range'_1]
      constructor
      · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
        have hi_lt : w.idxOf v < w.length := List.idxOf_lt_length_of_mem ((hw_lex.2.1 v).mpr ⟨hv1, by omega⟩)
        exact ⟨hi_lt, isLeximinDOW_idxOf_lt_mate hw_lex hv1 (by omega)⟩
      · rintro ⟨hi_lt, hlt_m⟩
        have hv := (hw_lex.2.1 _).mp (List.getElem_mem hi_lt)
        exact ⟨w[i]'hi_lt, ⟨hv.1, by omega⟩, isDOW_idxOf_eq_of_lt_mate hw hi_lt hlt_m⟩
    rw [hiff1, hiff2]
  -- Deduce sum of l = n, hence l ∈ ValidLengths m t n
  have hl_sum : ∑ c : Fin m, l c = n := by
    have hlen_eq := congrArg List.length hfirstPos_eq_idxOf
    have h1 : idxOfList.length = n := by simp [idxOfList]
    have h2 : firstPositions.length = ∑ c : Fin m, l c := by
      dsimp only [firstPositions]
      rw [flatMap_length_eq_sum_pieceLen, hfirstBlks_len, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro c _
      dsimp only [pieceLen, l]
      rw [dif_pos (by omega : c.val < firstBlks.length), List.length_range']
    omega
  have hl_mem : l ∈ ValidLengths m t n := by
    rw [mem_validLengths_iff]
    refine ⟨?_, hl_sum⟩
    intro c
    have htc : t.getD c.val 0 =
        if (firstBlks[c.val]'(by omega)).2 - (firstBlks[c.val]'(by omega)).1 + 1 = 1 then 0
        else if w.extract (firstBlks[c.val]'(by omega)).1 ((firstBlks[c.val]'(by omega)).2 + 1) =
            w.extract (mateBlock hw (firstBlks[c.val]'(by omega))).1 ((mateBlock hw (firstBlks[c.val]'(by omega))).2 + 1) then 1
        else 2 := by
      have hi : c.val < t.length := by simp [t]
      rw [list_getD_eq_getElem hi]
      simp [t, c.isLt]
    dsimp only [l]
    rw [htc]
    constructor
    · intro h0; split_ifs at h0; assumption
    · intro hne; split_ifs at hne <;> omega
  -- Deduce w.extract of each first block equals blockWord ... false
  have hfirst_extract : ∀ c : Fin m,
      let p := firstBlks[c.val]'(by omega)
      w.extract p.1 (p.2 + 1) = List.range' (compOffsetNat m l c.val) (l c) := by
    intro c
    set p := firstBlks[c.val]'(by omega)
    have hp_blk := (mem_blockSet_iff hw).mp (Finset.mem_of_mem_filter _ ((hmem_firstBlks p).mp (List.getElem_mem _)))
    have hlen1 : (w.extract p.1 (p.2 + 1)).length = l c := by
      simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
      have h1 := hp_blk.1; have h2 := hp_blk.2.1; dsimp only [l, p] at h1 h2 ⊢; omega
    apply List.ext_getElem (by rw [hlen1, List.length_range'])
    intro k hk1 hk2
    rw [List.length_range'] at hk2
    have hfp_len : firstPositions.length = n := by rw [hfirstPos_eq_idxOf]; simp [idxOfList]
    have hpLen_eq : ∀ i (hi : i < m), pieceLen firstBlks (fun q => List.range' q.1 (q.2 - q.1 + 1)) i = l ⟨i, hi⟩ := by
      intro i hi
      dsimp only [pieceLen, l]
      rw [dif_pos (by omega : i < firstBlks.length), List.length_range']
    have hsum_ind : ∀ r (hr : r ≤ m), ∑ i ∈ Finset.range r,
        pieceLen firstBlks (fun q => List.range' q.1 (q.2 - q.1 + 1)) i = compOffsetNat m l r - 1 := by
      intro r
      induction r with
      | zero => intro _; simp [compOffsetNat_zero]
      | succ r' ih =>
        intro hr
        rw [Finset.sum_range_succ, ih (by omega), hpLen_eq r' (by omega),
          compOffsetNat_succ m l ⟨r', by omega⟩]
        dsimp only
        have h1 : 1 ≤ compOffsetNat m l r' := by unfold compOffsetNat; omega
        omega
    have hsum_eq := hsum_ind c.val (le_of_lt c.isLt)
    have hidx_lt : compOffsetNat m l c.val - 1 + k < n := by
      have hle := compOffsetNat_mono m l (a := c.val + 1) (b := m) (by omega)
      rw [compOffsetNat_succ m l c, compOffsetNat_m, hl_sum] at hle
      have hc1 : 1 ≤ compOffsetNat m l c.val := by unfold compOffsetNat; omega
      omega
    have hfp_get : firstPositions[compOffsetNat m l c.val - 1 + k]'(by omega) = p.1 + k := by
      have hg := flatMap_getElem_at firstBlks (fun q => List.range' q.1 (q.2 - q.1 + 1))
        c.val (by omega) k (by simpa [l, p] using hk2) (by rw [hsum_eq, hfp_len]; exact hidx_lt)
      have heq1 : firstPositions[compOffsetNat m l c.val - 1 + k]'(by omega) =
          firstPositions[∑ i ∈ Finset.range c.val,
            pieceLen firstBlks (fun q => List.range' q.1 (q.2 - q.1 + 1)) i + k]'(by rw [hsum_eq, hfp_len]; exact hidx_lt) := by
        congr 1; omega
      rw [heq1, hg, List.getElem_range']; simp [p]
    have hidx_get : idxOfList[compOffsetNat m l c.val - 1 + k]'(by simp [idxOfList]; exact hidx_lt) =
        w.idxOf (compOffsetNat m l c.val + k) := by
      have hc1 : 1 ≤ compOffsetNat m l c.val := by unfold compOffsetNat; omega
      simp only [idxOfList, List.getElem_map, List.getElem_range']
      congr 1; omega
    have hpos_eq : p.1 + k = w.idxOf (compOffsetNat m l c.val + k) := by
      rw [← hfp_get, ← hidx_get]
      simp [hfirstPos_eq_idxOf]
    simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop, List.getElem_range']
    have hval_lt : w.idxOf (compOffsetNat m l c.val + k) < w.length := by
      rw [← hpos_eq]; have h1 := hp_blk.1; have h2 := hp_blk.2.1; dsimp only [l, p] at hk2 h1 h2 ⊢; omega
    have hget_w : w[p.1 + k]'(by have h1 := hp_blk.1; have h2 := hp_blk.2.1; dsimp only [l, p] at hk2 h1 h2 ⊢; omega) =
        w[w.idxOf (compOffsetNat m l c.val + k)]'hval_lt := by
      congr 1
    rw [hget_w, List.getElem_idxOf hval_lt]; ring
  -- Deduce w.extract of each block in allBlocks equals blockWord of corresponding tagOccs s entry
  have hpiece_eq : ∀ j (hj : j < allBlocks.length),
      w.extract (allBlocks[j]'hj).1 ((allBlocks[j]'hj).2 + 1) =
        blockWord m t l ((tagOccs s)[j]'(by rw [tagOccs_length, hs_len]; omega)).1
          ((tagOccs s)[j]'(by rw [tagOccs_length, hs_len]; omega)).2 := by
    intro j hj
    have hj_s : j < s.length := by rw [hs_len]; omega
    rw [tagOccs_getElem_snd_of_isDOW hs_dow j hj_s]
    have hfst_tag : ((tagOccs s)[j]'(by rw [tagOccs_length]; exact hj_s)).1 = s[j]'hj_s :=
      congrArg Prod.fst (tagOccs_getElem s j hj_s)
    rw [hfst_tag]
    set p := allBlocks[j]'hj
    have hp_bs : p ∈ blockSet hw := (hmem_allBlocks p).mp (List.getElem_mem hj)
    have hxb := hblkComp_mem p (List.getElem_mem hj)
    set c : Fin m := ⟨blkComp p - 1, by omega⟩
    have hsj_eq : s[j]'hj_s = c.val + 1 := by
      have h1 : s[j]'hj_s = blkComp p := by simp [s, p]
      dsimp [c]; omega
    have hcx1 : 1 ≤ s[j]'hj_s ∧ s[j]'hj_s ≤ m := by rw [hsj_eq]; omega
    have htc : typeAt t (c.val + 1) =
        if (firstBlks[c.val]'(by omega)).2 - (firstBlks[c.val]'(by omega)).1 + 1 = 1 then 0
        else if w.extract (firstBlks[c.val]'(by omega)).1 ((firstBlks[c.val]'(by omega)).2 + 1) =
            w.extract (mateBlock hw (firstBlks[c.val]'(by omega))).1 ((mateBlock hw (firstBlks[c.val]'(by omega))).2 + 1) then 1
        else 2 := by
      unfold typeAt
      have hi : c.val < t.length := by simp [t]
      rw [show c.val + 1 - 1 = c.val by omega, list_getD_eq_getElem hi]; simp [t, c.isLt]
    set p0 := firstBlks[c.val]'(by omega)
    set q0 := mateBlock hw p0
    have hp0_fb : p0 ∈ firstBlocks hw := (hmem_firstBlks p0).mp (List.getElem_mem _)
    have hp0_bs : p0 ∈ blockSet hw := Finset.mem_of_mem_filter _ hp0_fb
    have hp0_blk : IsBlock hw p0.1 p0.2 := (mem_blockSet_iff hw).mp hp0_bs
    have hj_first : allBlocks.idxOf p0 = s.idxOf (c.val + 1) := (hs_idxOf c).symm
    have hsj_bc : blkComp p = c.val + 1 := by dsimp [c]; omega
    rcases (hblkComp_eq_iff p (List.getElem_mem hj) c).mp hsj_bc with hp_eq | hp_eq
    · -- First block case: p = p0
      have hj_eq_idx : j = s.idxOf (c.val + 1) := by
        rw [← hj_first]
        have hp_eq' : p0 = allBlocks[j]'hj := hp_eq.symm
        rw [hp_eq']
        exact (list_idxOf_getElem_of_nodup hallBlocks_nodup j hj).symm
      have hnot_sec : decide ((mate hs_dow ⟨j, hj_s⟩).val < j) = false := by
        have hlt_m := isLeximinDOW_idxOf_lt_mate hs_lex (x := c.val + 1) (by omega) (by omega)
        have hfeq : (⟨j, hj_s⟩ : Fin s.length) = ⟨s.idxOf (c.val + 1), by omega⟩ := Fin.ext hj_eq_idx
        rw [hfeq]; simp; omega
      rw [hnot_sec]
      unfold blockWord
      rw [dif_pos hcx1]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsj_eq, Nat.add_sub_cancel]
      rw [hp_eq]
      exact hfirst_extract c
    · -- Second block case: p = q0 = mateBlock hw p0
      have hj_ne_idx : j ≠ s.idxOf (c.val + 1) := by
        intro heq
        have h1 : allBlocks[j]'hj = allBlocks[allBlocks.idxOf p0]'(by rw [hj_first]; omega) := by
          congr 1; omega
        rw [List.getElem_idxOf] at h1
        exact mateBlock_ne hw hp0_bs (hp_eq.symm.trans h1)
      have hj_gt : s.idxOf (c.val + 1) < j := by
        have hle := list_idxOf_le_of_getElem (l := s) hj_s
        rw [hsj_eq] at hle; omega
      have hm_eq : (mate hs_dow ⟨j, hj_s⟩).val = s.idxOf (c.val + 1) := by
        have hidx_lt : s.idxOf (c.val + 1) < s.length := by omega
        have hget1 : s[s.idxOf (c.val + 1)]'hidx_lt = s[j]'hj_s := by
          rw [hsj_eq]; exact List.getElem_idxOf hidx_lt
        have hfin := eq_mate_of_ne_of_get_eq hs_dow (i := ⟨j, hj_s⟩) (j := ⟨s.idxOf (c.val + 1), hidx_lt⟩)
          (fun h => hj_ne_idx (congrArg Fin.val h).symm) hget1
        exact (congrArg Fin.val hfin).symm
      have his_sec : decide ((mate hs_dow ⟨j, hj_s⟩).val < j) = true := by
        rw [hm_eq]; simp [hj_gt]
      rw [his_sec]
      unfold blockWord
      rw [dif_pos hcx1]
      simp only [Bool.true_and, hsj_eq, Nat.add_sub_cancel]
      rw [hp_eq]
      have hmb_ext := block_extract_mate_eq hw hp0_blk
      rw [htc]
      by_cases hl1 : p0.2 - p0.1 + 1 = 1
      · rw [if_pos hl1]
        simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        have hfe := hfirst_extract c
        have hlc1 : l c = 1 := hl1
        rw [hlc1] at hfe ⊢
        rcases hmb_ext with hrep | hret
        · exact hrep.trans hfe
        · rw [hret, hfe]; simp
      · rw [if_neg hl1]
        by_cases hrep : w.extract p0.1 (p0.2 + 1) = w.extract q0.1 (q0.2 + 1)
        · rw [if_pos hrep]
          simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          exact hrep.symm.trans (hfirst_extract c)
        · rw [if_neg hrep]
          simp only [beq_self_eq_true, ↓reduceIte]
          have hret : w.extract q0.1 (q0.2 + 1) = (w.extract p0.1 (p0.2 + 1)).reverse :=
            hmb_ext.resolve_left (Ne.symm hrep)
          rw [hret, hfirst_extract c]
  -- Deduce expandLex m s t l = w
  have hexp_eq : expandLex m s t l = w := by
    have hmap_eq : allBlocks.map (fun p => w.extract p.1 (p.2 + 1)) =
        (tagOccs s).map (fun p => blockWord m t l p.1 p.2) := by
      apply List.ext_getElem (by simp [tagOccs_length, hs_len, hallBlocks_len])
      intro j hj1 hj2
      simp only [List.getElem_map]
      exact hpiece_eq j (by simpa using hj1)
    have hfm : allBlocks.flatMap (fun p => w.extract p.1 (p.2 + 1)) =
        (tagOccs s).flatMap (fun p => blockWord m t l p.1 p.2) :=
      flatMap_eq_of_map_eq hmap_eq
    unfold expandLex
    rw [← hfm]
    exact list_extract_flatMap_contiguous hallBlocks_ne hallBlocks_start0 hallBlocks_step
      (fun p hp => by
        have h := (mem_blockSet_iff hw).mp ((hmem_allBlocks p).mp hp)
        exact ⟨h.1, h.2.1⟩)
      hallBlocks_end
  -- Show blkStart m s l j = (allBlocks[j]).1
  have hblkStart_all : ∀ j (hj : j < 2 * m),
      blkStart m s l j = (allBlocks[j]'(by omega)).1 ∧
      blkStart m s l (j + 1) - 1 = (allBlocks[j]'(by omega)).2 := by
    have hlen_occ : ∀ j (hj : j < 2 * m),
        occLen m s l j = (allBlocks[j]'(by omega)).2 - (allBlocks[j]'(by omega)).1 + 1 := by
      intro j hj
      have hpe := hpiece_eq j (by omega)
      have hlen_pe := congrArg List.length hpe
      have hj_ab : j < allBlocks.length := by omega
      have hp_blk := (mem_blockSet_iff hw).mp ((hmem_allBlocks _).mp (List.getElem_mem hj_ab))
      have hle1 : (w.extract (allBlocks[j]'hj_ab).1 ((allBlocks[j]'hj_ab).2 + 1)).length =
          (allBlocks[j]'hj_ab).2 - (allBlocks[j]'hj_ab).1 + 1 := by
        simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]
        have := hp_blk.1; have := hp_blk.2.1; omega
      have hle2 : (blockWord m t l ((tagOccs s)[j]'(by rw [tagOccs_length, hs_len]; exact hj)).1
            ((tagOccs s)[j]'(by rw [tagOccs_length, hs_len]; exact hj)).2).length = occLen m s l j := by
        have h1 : ((tagOccs s)[j]'(by rw [tagOccs_length, hs_len]; exact hj)).1 = s[j]'(by omega) :=
          congrArg Prod.fst (tagOccs_getElem s j (by omega))
        rw [h1, blockWord_length m t l _ _ ((hs_lex.2.1 _).mp (List.getElem_mem (by omega))),
          occLen_eq_of_isLeximinDOW hs_lex (by omega)]
      omega
    have hstart_eq : ∀ j (hj : j < 2 * m), blkStart m s l j = (allBlocks[j]'(by omega)).1 := by
      intro j
      induction j with
      | zero => intro _; rw [blkStart_zero, hallBlocks_start0]
      | succ k ih =>
        intro hk
        rw [blkStart_succ, ih (by omega), hlen_occ k (by omega)]
        have hstep := hallBlocks_step k (by omega)
        have hk_ab : k < allBlocks.length := by omega
        have hpk := (mem_blockSet_iff hw).mp ((hmem_allBlocks _).mp (List.getElem_mem hk_ab))
        have := hpk.1; omega
    intro j hj
    refine ⟨hstart_eq j hj, ?_⟩
    rw [blkStart_succ, hstart_eq j hj, hlen_occ j hj]
    have hj_ab : j < allBlocks.length := by omega
    have hpk := (mem_blockSet_iff hw).mp ((hmem_allBlocks _).mp (List.getElem_mem hj_ab))
    have := hpk.1; omega
  -- Deduce hasExtBondB s t = false
  have hno_ext : hasExtBondB s t = false := by
    by_contra hne
    have htrue : hasExtBondB s t = true := by cases h : hasExtBondB s t <;> simp_all
    have hw_exp : IsDOW (expandLex m s t l) := by rw [hexp_eq]; exact hw
    rcases (expandLex_hasExtBond_iff hs_lex ht_mem hl_mem hw_exp).mpr htrue with ⟨i, hi, hpb⟩
    have hpb_w : PosBonded hw (blkStart m s l (i + 1) - 1) := by
      revert hpb hw_exp; rw [hexp_eq]; intro _ h; exact h
    have hi_2m : i < 2 * m := by omega
    have hbi := (hblkStart_all i hi_2m).2
    rw [hbi] at hpb_w
    have hi_ab : i < allBlocks.length := by omega
    have hp_blk := (mem_blockSet_iff hw).mp ((hmem_allBlocks _).mp (List.getElem_mem hi_ab))
    have hp_lt : (allBlocks[i]'(by omega)).2 + 1 < w.length := hpb_w.1
    exact (hp_blk.2.2.2.1.resolve_left (by omega)) hpb_w
  -- Deduce canDelOneStepB m s t = true
  have hcan : canDelOneStepB m s t = true := by
    rw [← expandLex_pi_eq_two_iff hm_ge2 hs_lex ht_mem hl_mem hno_ext, hexp_eq]
    exact hpi
  refine ⟨⟨m, (s, t), l⟩, ?_, hexp_eq⟩
  exact mem_validParams_iff.mpr ⟨hm_mem, hs_lex, ht_mem, hno_ext, hcan, hl_mem⟩

/-! ### Main Bijection Counting Identity -/

theorem ncard_pi_two_eq (n : ℕ) (hn : 1 ≤ n) :
    {w : List ℕ | IsLeximinDOW n w ∧ PI w = 2}.ncard =
      ∑ m ∈ ({2, 3, 4} : Finset ℕ),
        ∑ s ∈ (genLeximinDOWs m).toFinset,
          ∑ t ∈ (genTypes m).toFinset,
            if isValidPairB m s t = true then (ValidLengths m t n).card else 0 := by
  have hset : {w : List ℕ | IsLeximinDOW n w ∧ PI w = 2} =
      evalParam '' (ValidParams n : Set Param) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]
    constructor
    · intro ⟨hlex, hpi⟩
      exact evalParam_surjOn hn hlex hpi
    · rintro ⟨p, hp, rfl⟩
      exact evalParam_mem_target hp
  rw [hset, Set.InjOn.ncard_image (evalParam_injOn n), Set.ncard_coe_finset, card_validParams]

end DOWProof


/-! === Begin Part4_Counting.lean === -/


namespace DOWProof

/-!
## Part 4: Stars-and-Bars Counting, Finite Certificate Summation, and Polynomial Identity
-/

def lengthCount (m k n : ℕ) : ℕ :=
  if k = 0 then (if n = m then 1 else 0)
  else if m + k ≤ n then Nat.choose (n - m - 1) (k - 1)
  else 0

def NonnegComps (k M : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.range (M + 1))).filter
    (fun g => ∑ i : Fin k, g i = M)

lemma mem_nonnegComps_iff {k M : ℕ} {g : Fin k → ℕ} :
    g ∈ NonnegComps k M ↔ ∑ i : Fin k, g i = M := by
  simp only [NonnegComps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact And.right
  · intro hsum
    refine ⟨fun i => ?_, hsum⟩
    have hle : g i ≤ ∑ j : Fin k, g j :=
      Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

lemma card_nonnegComps_succ (k : ℕ) :
    ∀ M : ℕ, (NonnegComps (k + 1) M).card = Nat.choose (M + k) k := by
  induction k with
  | zero =>
    intro M
    have heq : NonnegComps 1 M = {fun _ : Fin 1 => M} := by
      ext g
      simp only [mem_nonnegComps_iff, Finset.mem_singleton, Fin.sum_univ_one]
      constructor
      · intro h; funext i; fin_cases i; exact h
      · intro h; subst h; rfl
    rw [heq, Finset.card_singleton, Nat.add_zero, Nat.choose_zero_right]
  | succ k ih =>
    intro M
    let S : Finset (Σ a : ℕ, (Fin (k + 1) → ℕ)) :=
      (Finset.range (M + 1)).sigma (fun a => NonnegComps (k + 1) (M - a))
    let f : (Σ _a : ℕ, (Fin (k + 1) → ℕ)) → (Fin (k + 2) → ℕ) :=
      fun p => Fin.cons p.1 p.2
    have hbij : NonnegComps (k + 2) M = S.image f := by
      ext g
      simp only [mem_nonnegComps_iff, Finset.mem_image, S, Finset.mem_sigma,
        Finset.mem_range, f]
      constructor
      · intro hsum
        rw [Fin.sum_univ_succ] at hsum
        refine ⟨⟨g 0, fun i => g i.succ⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
        funext i; refine Fin.cases rfl (fun j => rfl) i
      · rintro ⟨⟨a, g'⟩, ⟨ha, hg'⟩, rfl⟩
        dsimp only at ha hg'
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
    have hinj : Set.InjOn f (S : Set _) := by
      intro p₁ _ p₂ _ heq
      rcases p₁ with ⟨a₁, g₁⟩
      rcases p₂ with ⟨a₂, g₂⟩
      dsimp only [f] at heq
      have ha : a₁ = a₂ := by
        have := congrFun heq 0
        simpa using this
      subst ha
      have hg : g₁ = g₂ := by
        funext i
        have := congrFun heq i.succ
        simpa using this
      subst hg
      rfl
    rw [hbij, Finset.card_image_of_injOn hinj]
    simp only [S, Finset.card_sigma]
    have hsum1 : ∑ a ∈ Finset.range (M + 1), (NonnegComps (k + 1) (M - a)).card =
        ∑ r ∈ Finset.range (M + 1), Nat.choose (r + k) k := by
      trans ∑ a ∈ Finset.range (M + 1), Nat.choose ((M - a) + k) k
      · apply Finset.sum_congr rfl
        intro a _
        exact ih (M - a)
      · apply Finset.sum_nbij (fun a => M - a)
        · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
        · intro a₁ ha₁ a₂ ha₂ heq
          rw [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
          dsimp only at heq; omega
        · intro r hr
          rw [Finset.mem_coe, Finset.mem_range] at hr
          exact ⟨M - r, by rw [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
        · intro _ _; rfl
    rw [hsum1]
    have hch := Nat.sum_range_add_choose M k
    have heq_rhs : Nat.choose (M + k + 1) (k + 1) = Nat.choose (M + (k + 1)) (k + 1) := by
      congr 1
    rw [← heq_rhs, ← hch]

lemma card_filter_nonzero_type {m : ℕ} {t : List ℕ} (ht : t ∈ genTypes m) :
    (Finset.univ.filter (fun c : Fin m => t.getD c.val 0 ≠ 0)).card = m - t.count 0 := by
  have ht_len : t.length = m := (mem_genTypes_iff.mp ht).1
  have hzero : (Finset.univ.filter (fun c : Fin m => t.getD c.val 0 = 0)).card = t.count 0 := by
    have h1 := card_filter_getElem_eq_count t 0
    rw [← h1]
    apply Finset.card_bij (fun (c : Fin m) _ => (⟨c.val, by omega⟩ : Fin t.length))
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rwa [← list_getD_eq_getElem (l := t) (d := 0) (by omega)]
    · intro c₁ _ c₂ _ heq
      have hv : (⟨c₁.val, by omega⟩ : Fin t.length).val = (⟨c₂.val, by omega⟩ : Fin t.length).val :=
        congrArg Fin.val heq
      exact Fin.ext hv
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [list_getD_eq_getElem (l := t) (d := 0) i.isLt]
      exact hi
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun c => t.getD c.val 0 = 0)
  rw [Finset.card_univ, Fintype.card_fin, hzero] at hcomp
  change t.count 0 + (Finset.univ.filter (fun c : Fin m => t.getD c.val 0 ≠ 0)).card = m at hcomp
  omega

lemma card_validLengths {m n : ℕ} {t : List ℕ} (ht : t ∈ genTypes m) :
    (ValidLengths m t n).card = lengthCount m (m - t.count 0) n := by
  set S : Finset (Fin m) := Finset.univ.filter (fun c : Fin m => t.getD c.val 0 ≠ 0)
  set k := m - t.count 0
  have hScard : S.card = k := card_filter_nonzero_type ht
  unfold lengthCount
  by_cases hk0 : k = 0
  · rw [if_pos hk0]
    have hSempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hall0 : ∀ c : Fin m, t.getD c.val 0 = 0 := by
      intro c
      by_contra hne
      have hc : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩
      rw [hSempty] at hc
      simp at hc
    by_cases hnm : n = m
    · rw [if_pos hnm]
      have heq : ValidLengths m t n = {fun _ : Fin m => 1} := by
        ext l
        simp only [mem_validLengths_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, _⟩
          funext c
          exact (h1 c).1 (hall0 c)
        · rintro rfl
          refine ⟨fun c => ⟨fun _ => rfl, fun hne => absurd (hall0 c) hne⟩, ?_⟩
          simp [hnm]
      rw [heq, Finset.card_singleton]
    · rw [if_neg hnm]
      apply Finset.card_eq_zero.mpr
      ext l
      simp only [mem_validLengths_iff, Finset.notMem_empty, iff_false]
      rintro ⟨h1, hsum⟩
      have hl1 : ∀ c : Fin m, l c = 1 := fun c => (h1 c).1 (hall0 c)
      have hsum1 : ∑ c : Fin m, l c = m := by simp [hl1]
      omega
  · rw [if_neg hk0]
    by_cases hle : m + k ≤ n
    · rw [if_pos hle]
      set M := n - m - k
      have hk_pos : 1 ≤ k := by omega
      have hMk : M + (k - 1) = n - m - 1 := by omega
      let e : Fin k ≃ S := (S.equivFinOfCardEq hScard).symm
      let φ : (Fin k → ℕ) → (Fin m → ℕ) := fun g c =>
        if hc : c ∈ S then g (e.symm ⟨c, hc⟩) + 2 else 1
      have hbij : ValidLengths m t n = (NonnegComps k M).image φ := by
        ext l
        simp only [mem_validLengths_iff, Finset.mem_image]
        constructor
        · rintro ⟨hcond, hsum⟩
          let g : Fin k → ℕ := fun i => l (e i).val - 2
          refine ⟨g, ?_, ?_⟩
          · rw [mem_nonnegComps_iff]
            have hsum_split : ∑ c : Fin m, l c = ∑ c ∈ S, l c + ∑ c ∈ Sᶜ, l c :=
              (Finset.sum_add_sum_compl S l).symm
            have hsum_compl : ∑ c ∈ Sᶜ, l c = m - k := by
              have h1 : ∀ c ∈ Sᶜ, l c = 1 := by
                intro c hc
                simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and,
                  not_not] at hc
                exact (hcond c).1 hc
              rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
                Finset.card_compl, Fintype.card_fin, hScard]
            have hsum_S : ∑ c ∈ S, l c = (∑ i : Fin k, g i) + 2 * k := by
              have h1 : ∑ c ∈ S, l c = ∑ i : Fin k, l (e i).val := by
                rw [← Finset.sum_coe_sort S]
                exact (Equiv.sum_comp e (fun x : S => l x.val)).symm
              rw [h1]
              have h2 : ∀ i : Fin k, l (e i).val = g i + 2 := by
                intro i
                have hne : t.getD (e i).val.val 0 ≠ 0 := (Finset.mem_filter.mp (e i).property).2
                have hge2 := (hcond (e i).val).2 hne
                dsimp only [g]; omega
              rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_add_distrib,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              ring
            omega
          · funext c
            dsimp only [φ, g]
            by_cases hc : c ∈ S
            · rw [dif_pos hc]
              have hne : t.getD c.val 0 ≠ 0 := (Finset.mem_filter.mp hc).2
              have hge2 := (hcond c).2 hne
              have hev : (e (e.symm ⟨c, hc⟩)).val = c := congrArg Subtype.val (e.apply_symm_apply ⟨c, hc⟩)
              rw [hev]; omega
            · rw [dif_neg hc]
              have h0 : t.getD c.val 0 = 0 := by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hc
                exact hc
              exact ((hcond c).1 h0).symm
        · rintro ⟨g, hg, rfl⟩
          rw [mem_nonnegComps_iff] at hg
          refine ⟨fun c => ?_, ?_⟩
          · dsimp only [φ]
            constructor
            · intro h0
              have hc : c ∉ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not]; exact h0
              rw [dif_neg hc]
            · intro hne
              have hc : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩
              rw [dif_pos hc]; omega
          · rw [← Finset.sum_add_sum_compl S (φ g)]
            have hsum_compl : ∑ c ∈ Sᶜ, φ g c = m - k := by
              have h1 : ∀ c ∈ Sᶜ, φ g c = 1 := by
                intro c hc
                have hc' : c ∉ S := Finset.mem_compl.mp hc
                dsimp only [φ]; rw [dif_neg hc']
              rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
                Finset.card_compl, Fintype.card_fin, hScard]
            have hsum_S : ∑ c ∈ S, φ g c = (∑ i : Fin k, g i) + 2 * k := by
              rw [← Finset.sum_coe_sort S]
              rw [← Equiv.sum_comp e (fun x : S => φ g x.val)]
              have h1 : ∀ i : Fin k, φ g (e i).val = g i + 2 := by
                intro i
                dsimp only [φ]
                rw [dif_pos (e i).property]
                have hsym : e.symm ⟨(e i).val, (e i).property⟩ = i := by
                  have : (⟨(e i).val, (e i).property⟩ : S) = e i := Subtype.ext rfl
                  rw [this, e.symm_apply_apply]
                rw [hsym]
              rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              ring
            have hk_le_m : k ≤ m := by omega
            rw [hsum_S, hsum_compl, hg]
            omega
      have hinj : Set.InjOn φ (NonnegComps k M : Set _) := by
        intro g₁ _ g₂ _ heq
        funext i
        have h1 := congrFun heq (e i).val
        dsimp only [φ] at h1
        rw [dif_pos (e i).property, dif_pos (e i).property] at h1
        have hsym : e.symm ⟨(e i).val, (e i).property⟩ = i := by
          have : (⟨(e i).val, (e i).property⟩ : S) = e i := Subtype.ext rfl
          rw [this, e.symm_apply_apply]
        rw [hsym] at h1
        omega
      rw [hbij, Finset.card_image_of_injOn hinj]
      have hk_eq : k = (k - 1) + 1 := by omega
      have hcard_nc : (NonnegComps k M).card = Nat.choose (M + (k - 1)) (k - 1) := by
        conv_lhs => rw [hk_eq]
        exact card_nonnegComps_succ (k - 1) M
      rw [hcard_nc, hMk]
    · rw [if_neg hle]
      apply Finset.card_eq_zero.mpr
      ext l
      simp only [mem_validLengths_iff, Finset.notMem_empty, iff_false]
      rintro ⟨hcond, hsum⟩
      have hsum_split : ∑ c : Fin m, l c = ∑ c ∈ S, l c + ∑ c ∈ Sᶜ, l c :=
        (Finset.sum_add_sum_compl S l).symm
      have hsum_S : 2 * k ≤ ∑ c ∈ S, l c := by
        calc 2 * k = ∑ _c ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, hScard]; ring
          _ ≤ ∑ c ∈ S, l c := Finset.sum_le_sum (fun c hc => (hcond c).2 (Finset.mem_filter.mp hc).2)
      have hsum_compl : m - k ≤ ∑ c ∈ Sᶜ, l c := by
        calc m - k = ∑ _c ∈ Sᶜ, 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_compl, Fintype.card_fin, hScard]
          _ ≤ ∑ c ∈ Sᶜ, l c := Finset.sum_le_sum (fun c hc => by
              simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and,
                not_not] at hc
              have := (hcond c).1 hc; omega)
      have hk_le_m : k ≤ m := by omega
      omega

lemma sum_validLengths_eq_sum_countRowList (m n : ℕ) :
    ∑ s ∈ (genLeximinDOWs m).toFinset,
      ∑ t ∈ (genTypes m).toFinset,
        (if isValidPairB m s t = true then (ValidLengths m t n).card else 0) =
    ∑ k ∈ Finset.range (m + 1),
      (countRowList m (genLeximinDOWs m)).getD k 0 * lengthCount m k n := by
  have h1 : ∀ s ∈ (genLeximinDOWs m).toFinset, ∀ t ∈ (genTypes m).toFinset,
      (if isValidPairB m s t = true then (ValidLengths m t n).card else 0) =
      ∑ k ∈ Finset.range (m + 1),
        (if isValidPairB m s t && (m - t.count 0 == k) then 1 else 0) * lengthCount m k n := by
    intro s _ t ht
    rw [card_validLengths (List.mem_toFinset.mp ht)]
    have hk_mem : m - t.count 0 ∈ Finset.range (m + 1) := by
      rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (m - t.count 0)]
    · by_cases hv : isValidPairB m s t = true <;> simp [hv]
    · intro k _ hne
      have hbeq : (m - t.count 0 == k) = false := beq_false_of_ne (Ne.symm hne)
      simp [hbeq]
    · intro hnot; exact absurd hk_mem hnot
  calc ∑ s ∈ (genLeximinDOWs m).toFinset, ∑ t ∈ (genTypes m).toFinset,
        (if isValidPairB m s t = true then (ValidLengths m t n).card else 0)
      = ∑ s ∈ (genLeximinDOWs m).toFinset, ∑ t ∈ (genTypes m).toFinset,
          ∑ k ∈ Finset.range (m + 1),
            (if isValidPairB m s t && (m - t.count 0 == k) then 1 else 0) * lengthCount m k n := by
        apply Finset.sum_congr rfl; intro s hs
        apply Finset.sum_congr rfl; intro t ht
        exact h1 s hs t ht
    _ = ∑ s ∈ (genLeximinDOWs m).toFinset, ∑ k ∈ Finset.range (m + 1),
          ∑ t ∈ (genTypes m).toFinset,
            (if isValidPairB m s t && (m - t.count 0 == k) then 1 else 0) * lengthCount m k n := by
        apply Finset.sum_congr rfl; intro s _
        exact Finset.sum_comm
    _ = ∑ k ∈ Finset.range (m + 1), ∑ s ∈ (genLeximinDOWs m).toFinset,
          ∑ t ∈ (genTypes m).toFinset,
            (if isValidPairB m s t && (m - t.count 0 == k) then 1 else 0) * lengthCount m k n :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.range (m + 1),
          (countRowList m (genLeximinDOWs m)).getD k 0 * lengthCount m k n := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [countRowList_getD m k (by omega), Finset.sum_mul]
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_mul]

lemma ncard_pi_two_formula_nat (n : ℕ) (hn : 1 ≤ n) :
    {w : List ℕ | IsLeximinDOW n w ∧ PI w = 2}.ncard =
      (1 * lengthCount 2 0 n + 8 * lengthCount 2 1 n + 10 * lengthCount 2 2 n) +
      (4 * lengthCount 3 0 n + 32 * lengthCount 3 1 n + 56 * lengthCount 3 2 n +
        28 * lengthCount 3 3 n) +
      (4 * lengthCount 4 0 n + 24 * lengthCount 4 1 n + 50 * lengthCount 4 2 n +
        44 * lengthCount 4 3 n + 14 * lengthCount 4 4 n) := by
  rw [ncard_pi_two_eq n hn]
  have hsum_m :
      (∑ m ∈ ({2, 3, 4} : Finset ℕ),
        ∑ s ∈ (genLeximinDOWs m).toFinset,
          ∑ t ∈ (genTypes m).toFinset,
            if isValidPairB m s t = true then (ValidLengths m t n).card else 0) =
      (∑ k ∈ Finset.range 3, (countRowList 2 (genLeximinDOWs 2)).getD k 0 * lengthCount 2 k n) +
      (∑ k ∈ Finset.range 4, (countRowList 3 (genLeximinDOWs 3)).getD k 0 * lengthCount 3 k n) +
      (∑ k ∈ Finset.range 5, (countRowList 4 (genLeximinDOWs 4)).getD k 0 * lengthCount 4 k n) := by
    simp only [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_singleton, sum_validLengths_eq_sum_countRowList]
    ring
  rw [hsum_m, table_m2, table_m3, table_m4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD]
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  omega

lemma choose_two_rat (k : ℕ) :
    (Nat.choose k 2 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    rw [ih]
    ring

lemma choose_three_rat (k : ℕ) :
    (Nat.choose k 3 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    rw [ih, choose_two_rat]
    ring

theorem main_result :
    ∀ n : ℕ, 3 ≤ n →
      (({w : List ℕ | IsLeximinDOW n w ∧ PI w = 2}.ncard : ℚ) =
        (7 : ℚ) / 3 * (n : ℚ) ^ 3 - 6 * (n : ℚ) ^ 2 - (7 : ℚ) / 3 * (n : ℚ) + 10) := by
  intro n hn
  rw [ncard_pi_two_formula_nat n (by omega)]
  by_cases hlt : n < 8
  · interval_cases n <;> norm_num [lengthCount, Nat.choose]
  · have hge : 8 ≤ n := by omega
    have h20 : lengthCount 2 0 n = 0 := by unfold lengthCount; simp; omega
    have h21 : lengthCount 2 1 n = 1 := by unfold lengthCount; simp [show 2 + 1 ≤ n by omega]
    have h22 : lengthCount 2 2 n = n - 3 := by
      unfold lengthCount; simp [show 2 + 2 ≤ n by omega]; omega
    have h30 : lengthCount 3 0 n = 0 := by unfold lengthCount; simp; omega
    have h31 : lengthCount 3 1 n = 1 := by unfold lengthCount; simp [show 3 + 1 ≤ n by omega]
    have h32 : lengthCount 3 2 n = n - 4 := by
      unfold lengthCount; simp [show 3 + 2 ≤ n by omega]; omega
    have h33 : lengthCount 3 3 n = Nat.choose (n - 4) 2 := by
      unfold lengthCount; simp [show 3 + 3 ≤ n by omega]; congr 1
    have h40 : lengthCount 4 0 n = 0 := by unfold lengthCount; simp; omega
    have h41 : lengthCount 4 1 n = 1 := by unfold lengthCount; simp [show 4 + 1 ≤ n by omega]
    have h42 : lengthCount 4 2 n = n - 5 := by
      unfold lengthCount; simp [show 4 + 2 ≤ n by omega]; omega
    have h43 : lengthCount 4 3 n = Nat.choose (n - 5) 2 := by
      unfold lengthCount; simp [show 4 + 3 ≤ n by omega]; congr 1
    have h44 : lengthCount 4 4 n = Nat.choose (n - 5) 3 := by
      unfold lengthCount; simp [show 4 + 4 ≤ n by omega]; congr 1
    rw [h20, h21, h22, h30, h31, h32, h33, h40, h41, h42, h43, h44]
    push_cast
    rw [choose_two_rat, choose_two_rat, choose_three_rat]
    have hs3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := Nat.cast_sub (by omega)
    have hs4 : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := Nat.cast_sub (by omega)
    have hs5 : ((n - 5 : ℕ) : ℚ) = (n : ℚ) - 5 := Nat.cast_sub (by omega)
    rw [hs3, hs4, hs5]
    ring

end DOWProof

theorem result :
    ∀ n : ℕ, 3 ≤ n →
      (({w : List ℕ | IsLeximinDOW n w ∧ PI w = 2}.ncard : ℚ) =
        (7 : ℚ) / 3 * (n : ℚ) ^ 3 - 6 * (n : ℚ) ^ 2 - (7 : ℚ) / 3 * (n : ℚ) + 10) :=
  DOWProof.main_result

#print axioms result
