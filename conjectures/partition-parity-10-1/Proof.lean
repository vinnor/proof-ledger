set_option autoImplicit false

/-- Check whether a list of natural numbers is non-increasing. -/
def isNonIncreasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (b ≤ a) && isNonIncreasing (b :: rest)

/-- Check whether all elements of a list are pairwise distinct. -/
def isDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && isDistinct xs

/-- Prepend 0 or more copies of `part` (bounded by `fuel`) to partitions produced by `rest`. -/
def addPartCopies (part : Nat) : Nat → Nat → (Nat → List (List Nat)) → List (List Nat)
  | 0, _, _ => []
  | fuel + 1, rem, rest =>
    rest rem ++
    if part ≤ rem then
      (addPartCopies part fuel (rem - part) rest).map (part :: ·)
    else []

/-- Generate all non-increasing lists of integers in `{2, ..., m}` summing to `n`. -/
def partitionsGe2UpTo : Nat → Nat → List (List Nat)
  | 0, n => if n == 0 then [[]] else []
  | 1, n => if n == 0 then [[]] else []
  | m + 2, n => addPartCopies (m + 2) (n + 1) n (partitionsGe2UpTo (m + 1))

/-- All non-unitary partitions of `n` (non-increasing lists of integers ≥ 2 summing to `n`). -/
def allPartitionsGe2 (n : Nat) : List (List Nat) :=
  partitionsGe2UpTo n n

/-- Predicate for Q_{od}^{eu}(n) under Convention (BW):
    odd parts are distinct, even parts are unrestricted, and every odd part < every even part. -/
def isOdEuBW (l : List Nat) : Bool :=
  let odds := l.filter (fun x => x % 2 == 1)
  let evens := l.filter (fun x => x % 2 == 0)
  isDistinct odds && odds.all (fun o => evens.all (fun e => decide (o < e)))

/-- Predicate for Q_{ed}^{ou}(n) under Convention (BW):
    even parts are distinct, odd parts are unrestricted, and every even part < every odd part. -/
def isEdOuBW (l : List Nat) : Bool :=
  let odds := l.filter (fun x => x % 2 == 1)
  let evens := l.filter (fun x => x % 2 == 0)
  isDistinct evens && evens.all (fun e => odds.all (fun o => decide (e < o)))

/-- Predicate for Q_{od}^{eu}(n) under Convention (A):
    same as BW plus at least one odd part (lower class od). -/
def isOdEuA (l : List Nat) : Bool :=
  isOdEuBW l && l.any (fun x => x % 2 == 1)

/-- Predicate for Q_{ed}^{ou}(n) under Convention (A):
    same as BW plus at least one even part (lower class ed). -/
def isEdOuA (l : List Nat) : Bool :=
  isEdOuBW l && l.any (fun x => x % 2 == 0)

/-- Counting function q_{od}^{eu,(BW)}(n). -/
def qOdEuBW (n : Nat) : Nat := ((allPartitionsGe2 n).filter isOdEuBW).length

/-- Counting function q_{ed}^{ou,(BW)}(n). -/
def qEdOuBW (n : Nat) : Nat := ((allPartitionsGe2 n).filter isEdOuBW).length

/-- Counting function q_{od}^{eu,(A)}(n). -/
def qOdEuA (n : Nat) : Nat := ((allPartitionsGe2 n).filter isOdEuA).length

/-- Counting function q_{ed}^{ou,(A)}(n). -/
def qEdOuA (n : Nat) : Nat := ((allPartitionsGe2 n).filter isEdOuA).length

theorem check_convBW_n6_boundary : qOdEuBW 6 = 3 ∧ qEdOuBW 6 = 3 := ⟨rfl, rfl⟩
theorem check_convBW_n8 : qOdEuBW 8 = 6 ∧ qEdOuBW 8 = 4 := ⟨rfl, rfl⟩
theorem check_convBW_n10 : qOdEuBW 10 = 8 ∧ qEdOuBW 10 = 6 := ⟨rfl, rfl⟩
theorem check_convA_n15_boundary : qEdOuA 15 = 7 ∧ qOdEuA 15 = 8 := ⟨rfl, rfl⟩
theorem check_convA_n17 : qEdOuA 17 = 11 ∧ qOdEuA 17 = 9 := ⟨rfl, rfl⟩

#check (show Prop from
  (∀ n : Nat, n % 2 = 0 → n > 6 → qOdEuBW n > qEdOuBW n) ∧
  (∀ n : Nat, n % 2 = 1 → n > 15 → qEdOuA n > qOdEuA n))

/-! ## Section 1: List cardinality helpers and enumeration correctness -/

section Helpers

private theorem nodup_filter_of_nodup {α : Type} {p : α → Bool} {l : List α}
    (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at h
    simp only [List.filter]
    cases hp : p a
    · exact ih h.2
    · simp only [List.nodup_cons, List.mem_filter]
      exact ⟨fun ⟨ha, _⟩ => h.1 ha, ih h.2⟩

private theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (h : l.Nodup) (hinj : ∀ a b, a ∈ l → b ∈ l → f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih h.2 (fun x y hx hy => hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy))⟩
    rintro ⟨b, hb, hfab⟩
    have := hinj b a (List.mem_cons_of_mem a hb) (List.mem_cons_self ..) hfab
    subst this
    exact h.1 hb

private theorem nodup_append_iff {α : Type} {l₁ l₂ : List α} :
    (l₁ ++ l₂).Nodup ↔ l₁.Nodup ∧ l₂.Nodup ∧ ∀ x ∈ l₁, x ∉ l₂ := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, ih]
    constructor
    · rintro ⟨hnot, ht, hl₂, hdisj⟩
      refine ⟨⟨fun h => hnot (Or.inl h), ht⟩, hl₂, ?_⟩
      rintro x (rfl | hx)
      · exact fun h => hnot (Or.inr h)
      · exact hdisj x hx
    · rintro ⟨⟨hat, ht⟩, hl₂, hdisj⟩
      refine ⟨?_, ht, hl₂, fun x hx => hdisj x (Or.inr hx)⟩
      rintro (h | h)
      · exact hat h
      · exact hdisj a (Or.inl rfl) h

private theorem length_le_of_subset_nodup {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hlen : (ys.erase a).length + 1 = ys.length := by
      have h1 := List.length_erase_of_mem ha
      have h2 : 0 < ys.length := List.length_pos_of_mem ha
      omega
    have hsub' : ∀ x ∈ t, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    simp only [List.length_cons]
    omega

private theorem card_le_of_left_inv {α β : Type} [DecidableEq β]
    {xs : List α} {ys : List β} (f : α → β) (g : β → Option α)
    (hnd : xs.Nodup)
    (hmem : ∀ x ∈ xs, f x ∈ ys)
    (hinv : ∀ x ∈ xs, g (f x) = some x) :
    xs.length ≤ ys.length := by
  have hnd_map : (xs.map f).Nodup := by
    apply nodup_map_of_inj hnd
    intro a b ha hb hfab
    have h1 := hinv a ha
    have h2 := hinv b hb
    rw [hfab] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  have hsub : ∀ y ∈ xs.map f, y ∈ ys := by
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact hmem x hx
  have := length_le_of_subset_nodup hnd_map hsub
  simpa using this

private theorem card_lt_of_left_inv_witness {α β : Type} [DecidableEq β]
    {xs : List α} {ys : List β} (f : α → β) (g : β → Option α) (w : β)
    (hnd : xs.Nodup)
    (hmem : ∀ x ∈ xs, f x ∈ ys)
    (hinv : ∀ x ∈ xs, g (f x) = some x)
    (hw : w ∈ ys) (hwnone : g w = none) :
    xs.length < ys.length := by
  have hnd_map : (xs.map f).Nodup := by
    apply nodup_map_of_inj hnd
    intro a b ha hb hfab
    have h1 := hinv a ha
    have h2 := hinv b hb
    rw [hfab] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  have hwnot : w ∉ xs.map f := by
    rw [List.mem_map]
    rintro ⟨x, hx, hfx⟩
    have := hinv x hx
    rw [hfx, hwnone] at this
    cases this
  have hnd_w : (w :: xs.map f).Nodup := List.nodup_cons.2 ⟨hwnot, hnd_map⟩
  have hsub : ∀ y ∈ w :: xs.map f, y ∈ ys := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hw
    · rw [List.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact hmem x hx
  have := length_le_of_subset_nodup hnd_w hsub
  simp only [List.length_cons, List.length_map] at this
  omega

private theorem isNonIncreasing_cons_iff {a : Nat} {l : List Nat} :
    isNonIncreasing (a :: l) = true ↔ (∀ x ∈ l, x ≤ a) ∧ isNonIncreasing l = true := by
  induction l generalizing a with
  | nil => simp [isNonIncreasing]
  | cons b rest ih =>
    simp only [isNonIncreasing, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    rw [ih]
    constructor
    · rintro ⟨hba, hrest, hni⟩
      refine ⟨?_, hrest, hni⟩
      rintro x (rfl | hx)
      · exact hba
      · exact Nat.le_trans (hrest x hx) hba
    · rintro ⟨hall, hrest, hni⟩
      exact ⟨hall b (Or.inl rfl), hrest, hni⟩

private theorem isNonIncreasing_append_iff {l₁ l₂ : List Nat} :
    isNonIncreasing (l₁ ++ l₂) = true ↔
      isNonIncreasing l₁ = true ∧ isNonIncreasing l₂ = true ∧
      ∀ x ∈ l₁, ∀ y ∈ l₂, y ≤ x := by
  induction l₁ with
  | nil => simp [isNonIncreasing]
  | cons a t ih =>
    simp only [List.cons_append, isNonIncreasing_cons_iff, ih, List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨hall, ht, hl₂, hcross⟩
      refine ⟨⟨fun x hx => hall x (Or.inl hx), ht⟩, hl₂, ?_⟩
      rintro x (rfl | hx) y hy
      · exact hall y (Or.inr hy)
      · exact hcross x hx y hy
    · rintro ⟨⟨hat, ht⟩, hl₂, hcross⟩
      refine ⟨?_, ht, hl₂, fun x hx y hy => hcross x (Or.inr hx) y hy⟩
      rintro z (hz | hz)
      · exact hat z hz
      · exact hcross a (Or.inl rfl) z hz

private theorem sum_le_of_mem {l : List Nat} {x : Nat} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := ih hx; omega

private theorem mem_addPartCopies {part : Nat} (hpart : 2 ≤ part)
    (rest : Nat → List (List Nat))
    (hrest : ∀ n l, l ∈ rest n ↔ isNonIncreasing l = true ∧ (∀ x ∈ l, 2 ≤ x ∧ x < part) ∧ l.sum = n) :
    ∀ fuel rem l, rem < fuel →
      (l ∈ addPartCopies part fuel rem rest ↔
        isNonIncreasing l = true ∧ (∀ x ∈ l, 2 ≤ x ∧ x ≤ part) ∧ l.sum = rem) := by
  intro fuel
  induction fuel with
  | zero => intro rem _ h; omega
  | succ f ih =>
    intro rem l hlt
    simp only [addPartCopies, List.mem_append]
    constructor
    · rintro (hl | hl)
      · rw [hrest] at hl
        exact ⟨hl.1, fun x hx => ⟨(hl.2.1 x hx).1, Nat.le_of_lt (hl.2.1 x hx).2⟩, hl.2.2⟩
      · split at hl
        · next hle =>
          rw [List.mem_map] at hl
          rcases hl with ⟨l', hl', rfl⟩
          rw [ih (rem - part) l' (by omega)] at hl'
          refine ⟨?_, ?_, ?_⟩
          · rw [isNonIncreasing_cons_iff]
            exact ⟨fun x hx => (hl'.2.1 x hx).2, hl'.1⟩
          · intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · omega
            · exact hl'.2.1 x hx
          · simp only [List.sum_cons, hl'.2.2]; omega
        · cases hl
    · rintro ⟨hni, hall, hsum⟩
      cases l with
      | nil =>
        left
        rw [hrest]
        exact ⟨hni, by simp, hsum⟩
      | cons a t =>
        have ha := hall a (List.mem_cons_self ..)
        by_cases hap : a = part
        · subst hap
          right
          have hle : a ≤ rem := by simp only [List.sum_cons] at hsum; omega
          simp only [hle, ↓reduceIte, List.mem_map]
          refine ⟨t, ?_, rfl⟩
          rw [ih (rem - a) t (by omega)]
          rw [isNonIncreasing_cons_iff] at hni
          refine ⟨hni.2, fun x hx => hall x (List.mem_cons_of_mem a hx), ?_⟩
          simp only [List.sum_cons] at hsum; omega
        · left
          rw [hrest]
          rw [isNonIncreasing_cons_iff] at hni
          refine ⟨isNonIncreasing_cons_iff.2 hni, ?_, hsum⟩
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨ha.1, by omega⟩
          · have hxa := hni.1 x hx
            have hx2 := (hall x (List.mem_cons_of_mem a hx)).1
            exact ⟨hx2, by omega⟩

private theorem nodup_addPartCopies {part : Nat}
    (rest : Nat → List (List Nat))
    (hrest_mem : ∀ n l, l ∈ rest n → ∀ x ∈ l, x < part)
    (hrest_nd : ∀ n, (rest n).Nodup) :
    ∀ fuel rem, (addPartCopies part fuel rem rest).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro _; simp [addPartCopies]
  | succ f ih =>
    intro rem
    simp only [addPartCopies, nodup_append_iff]
    refine ⟨hrest_nd rem, ?_, ?_⟩
    · split
      · exact nodup_map_of_inj (ih _) (fun _ _ _ _ h => List.cons.inj h |>.2)
      · simp
    · intro l hl
      split
      · rw [List.mem_map]
        rintro ⟨l', _, rfl⟩
        have := hrest_mem rem (part :: l') hl part (List.mem_cons_self ..)
        omega
      · simp

private theorem mem_partitionsGe2UpTo (m n : Nat) (l : List Nat) :
    l ∈ partitionsGe2UpTo m n ↔
      isNonIncreasing l = true ∧ (∀ x ∈ l, 2 ≤ x ∧ x ≤ m) ∧ l.sum = n := by
  induction m generalizing n l with
  | zero =>
    simp only [partitionsGe2UpTo]
    cases n with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton]
      constructor
      · rintro rfl; simp [isNonIncreasing]
      · rintro ⟨_, hall, _⟩
        cases l with
        | nil => rfl
        | cons a _ => have := hall a (List.mem_cons_self ..); omega
    | succ k =>
      simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨_, hall, hsum⟩
      cases l with
      | nil => simp at hsum
      | cons a _ => have := hall a (List.mem_cons_self ..); omega
  | succ m' ih =>
    cases m' with
    | zero =>
      simp only [partitionsGe2UpTo]
      cases n with
      | zero =>
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton]
        constructor
        · rintro rfl; simp [isNonIncreasing]
        · rintro ⟨_, hall, _⟩
          cases l with
          | nil => rfl
          | cons a _ => have := hall a (List.mem_cons_self ..); omega
      | succ k =>
        simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, List.not_mem_nil, false_iff]
        rintro ⟨_, hall, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons a _ => have := hall a (List.mem_cons_self ..); omega
    | succ k =>
      simp only [partitionsGe2UpTo]
      have hrest : ∀ r l', l' ∈ partitionsGe2UpTo (k + 1) r ↔
          isNonIncreasing l' = true ∧ (∀ x ∈ l', 2 ≤ x ∧ x < k + 2) ∧ l'.sum = r := by
        intro r l'
        rw [ih r l']
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, h3⟩ <;> intro x hx <;>
          have := h2 x hx <;> omega
      exact mem_addPartCopies (by omega) (partitionsGe2UpTo (k + 1)) hrest (n + 1) n l (by omega)

private theorem nodup_partitionsGe2UpTo (m n : Nat) : (partitionsGe2UpTo m n).Nodup := by
  induction m generalizing n with
  | zero =>
    simp only [partitionsGe2UpTo]
    split <;> simp
  | succ m' ih =>
    cases m' with
    | zero =>
      simp only [partitionsGe2UpTo]
      split <;> simp
    | succ k =>
      simp only [partitionsGe2UpTo]
      apply nodup_addPartCopies
      · intro r l hl x hx
        have := ((mem_partitionsGe2UpTo (k + 1) r l).1 hl).2.1 x hx
        omega
      · exact ih

private theorem mem_allPartitionsGe2 (n : Nat) (l : List Nat) :
    l ∈ allPartitionsGe2 n ↔ isNonIncreasing l = true ∧ (∀ x ∈ l, 2 ≤ x) ∧ l.sum = n := by
  rw [allPartitionsGe2, mem_partitionsGe2UpTo]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun x hx => (h2 x hx).1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun x hx => ⟨h2 x hx, ?_⟩, h3⟩
    have := sum_le_of_mem hx
    omega

private theorem nodup_allPartitionsGe2 (n : Nat) : (allPartitionsGe2 n).Nodup :=
  nodup_partitionsGe2UpTo n n

end Helpers

/-! ## Section 2: `pLe`, `weakDecLists`, telescoping, and elementary bounds -/

section PLe

/-- Helper for `pLe`: counts partitions of `s` into parts ≤ `k`, given `prev` for parts ≤ `k - 1`. -/
def pLeAux (k : Nat) (prev : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, s =>
    prev s + if k ≤ s then pLeAux k prev fuel (s - k) else 0

/-- `pLe k s` is the number of partitions of `s` into parts ≤ `k`
    (equivalently, non-increasing lists of `k` natural numbers summing to `s`). -/
def pLe : Nat → Nat → Nat
  | 0, s => if s == 0 then 1 else 0
  | k + 1, s => pLeAux (k + 1) (pLe k) (s + 1) s

/-- Shifted version: `pLeShift k m e = pLe k (m - e)` if `e ≤ m`, else `0`. -/
def pLeShift (k m e : Nat) : Nat :=
  if e ≤ m then pLe k (m - e) else 0

private theorem pLeAux_eq_of_lt {k : Nat} (hk : 1 ≤ k) (prev : Nat → Nat) :
    ∀ f₁ f₂ s, s < f₁ → s < f₂ → pLeAux k prev f₁ s = pLeAux k prev f₂ s := by
  intro f₁
  induction f₁ with
  | zero => intro _ s h; omega
  | succ f₁ ih =>
    intro f₂ s h1 h2
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      simp only [pLeAux]
      split
      · next hle =>
        congr 1
        exact ih f₂ (s - k) (by omega) (by omega)
      · rfl

private theorem pLe_succ (k s : Nat) :
    pLe (k + 1) s = pLe k s + if k + 1 ≤ s then pLe (k + 1) (s - (k + 1)) else 0 := by
  simp only [pLe, pLeAux]
  split
  · next hle =>
    congr 1
    exact pLeAux_eq_of_lt (by omega) (pLe k) s (s - (k + 1) + 1) (s - (k + 1)) (by omega) (by omega)
  · rfl

private theorem pLe_zero_zero : pLe 0 0 = 1 := rfl
private theorem pLe_zero_succ (s : Nat) : pLe 0 (s + 1) = 0 := rfl

private theorem pLe_one (s : Nat) : pLe 1 s = 1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [pLe_succ]
    simp only [pLe_zero_succ, Nat.zero_add, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte,
      Nat.succ_sub_one, ih]

private theorem pLe_mono_right : ∀ k s₁ s₂, 1 ≤ k → s₁ ≤ s₂ → pLe k s₁ ≤ pLe k s₂ := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    cases k with
    | zero =>
      intro s₁ s₂ _ _
      simp [pLe_one]
    | succ k' =>
      intro s₁ s₂ _ hle
      -- strong induction on s₂
      induction s₂ using Nat.strongRecOn generalizing s₁ with
      | _ s₂ ihs =>
        rw [pLe_succ (k' + 1) s₁, pLe_succ (k' + 1) s₂]
        have h1 : pLe (k' + 1) s₁ ≤ pLe (k' + 1) s₂ := ih s₁ s₂ (by omega) hle
        have h2 : (if k' + 1 + 1 ≤ s₁ then pLe (k' + 1 + 1) (s₁ - (k' + 1 + 1)) else 0) ≤
            (if k' + 1 + 1 ≤ s₂ then pLe (k' + 1 + 1) (s₂ - (k' + 1 + 1)) else 0) := by
          split
          · next h1' =>
            have h2' : k' + 1 + 1 ≤ s₂ := by omega
            simp only [h2', ↓reduceIte]
            exact ihs (s₂ - (k' + 1 + 1)) (by omega) (s₁ - (k' + 1 + 1)) (by omega)
          · exact Nat.zero_le _
        omega

private theorem pLeShift_anti {k m e₁ e₂ : Nat} (hk : 1 ≤ k) (h : e₁ ≤ e₂) :
    pLeShift k m e₂ ≤ pLeShift k m e₁ := by
  simp only [pLeShift]
  split
  · next h2 =>
    have h1 : e₁ ≤ m := by omega
    simp only [h1, ↓reduceIte]
    exact pLe_mono_right k (m - e₂) (m - e₁) hk (by omega)
  · exact Nat.zero_le _

private theorem pLeShift_succ (k m e : Nat) :
    pLeShift (k + 1) m e = pLeShift k m e + pLeShift (k + 1) m (e + k + 1) := by
  simp only [pLeShift]
  by_cases h1 : e ≤ m
  · simp only [h1, ↓reduceIte]
    rw [pLe_succ]
    by_cases h2 : e + k + 1 ≤ m
    · have h2' : k + 1 ≤ m - e := by omega
      simp only [h2, h2', ↓reduceIte]
      have heq : m - e - (k + 1) = m - (e + k + 1) := by omega
      rw [heq]
    · have h2' : ¬ (k + 1 ≤ m - e) := by omega
      simp only [h2, h2', ↓reduceIte]
  · have h2 : ¬ (e + k + 1 ≤ m) := by omega
    simp only [h1, h2, ↓reduceIte]

/-- All non-increasing lists of `N` natural numbers summing to `s`. -/
def weakDecListsAux (N : Nat) (prev : Nat → List (List Nat)) : Nat → Nat → List (List Nat)
  | 0, _ => []
  | fuel + 1, s =>
    (prev s).map (· ++ [0]) ++
    if N ≤ s then
      (weakDecListsAux N prev fuel (s - N)).map (List.map (· + 1))
    else []

def weakDecLists : Nat → Nat → List (List Nat)
  | 0, s => if s == 0 then [[]] else []
  | N + 1, s => weakDecListsAux (N + 1) (weakDecLists N) (s + 1) s

private theorem weakDecListsAux_length {N : Nat} (prev : Nat → List (List Nat))
    (f : Nat → Nat) (hprev : ∀ s, (prev s).length = f s) :
    ∀ fuel s, (weakDecListsAux N prev fuel s).length = pLeAux N f fuel s := by
  intro fuel
  induction fuel with
  | zero => intro _; rfl
  | succ fuel ih =>
    intro s
    simp only [weakDecListsAux, pLeAux, List.length_append, List.length_map, hprev]
    split <;> simp [ih]

private theorem weakDecLists_length (N s : Nat) :
    (weakDecLists N s).length = pLe N s := by
  induction N generalizing s with
  | zero =>
    simp only [weakDecLists, pLe]
    split <;> rfl
  | succ N ih =>
    exact weakDecListsAux_length (weakDecLists N) (pLe N) ih (s + 1) s

private theorem isNonIncreasing_append_zero {l : List Nat} :
    isNonIncreasing (l ++ [0]) = true ↔ isNonIncreasing l = true := by
  rw [isNonIncreasing_append_iff]
  simp [isNonIncreasing]

private theorem isNonIncreasing_map_succ {l : List Nat} :
    isNonIncreasing (l.map (· + 1)) = true ↔ isNonIncreasing l = true := by
  induction l with
  | nil => simp [isNonIncreasing]
  | cons a t ih =>
    simp only [List.map_cons, isNonIncreasing_cons_iff, List.mem_map, ih]
    constructor
    · rintro ⟨hall, hni⟩
      exact ⟨fun x hx => by have := hall (x + 1) ⟨x, hx, rfl⟩; omega, hni⟩
    · rintro ⟨hall, hni⟩
      refine ⟨?_, hni⟩
      rintro _ ⟨x, hx, rfl⟩
      have := hall x hx
      omega

private theorem sum_map_succ (l : List Nat) : (l.map (· + 1)).sum = l.sum + l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private theorem exists_snoc_of_ne_nil {α : Type} {l : List α} (h : l ≠ []) :
    ∃ p x, l = p ++ [x] := by
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih =>
    cases t with
    | nil => exact ⟨[], a, rfl⟩
    | cons b t' =>
      rcases ih (List.cons_ne_nil b t') with ⟨p, x, hp⟩
      exact ⟨a :: p, x, by simp [hp]⟩

private theorem mem_weakDecListsAux {N : Nat}
    (prev : Nat → List (List Nat))
    (hprev : ∀ s l, l ∈ prev s ↔ l.length = N ∧ isNonIncreasing l = true ∧ l.sum = s) :
    ∀ fuel s l, s < fuel →
      (l ∈ weakDecListsAux (N + 1) prev fuel s ↔
        l.length = N + 1 ∧ isNonIncreasing l = true ∧ l.sum = s) := by
  intro fuel
  induction fuel with
  | zero => intro s _ h; omega
  | succ fuel ih =>
    intro s l hlt
    simp only [weakDecListsAux, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨l', hl', rfl⟩ | hl)
      · rw [hprev] at hl'
        refine ⟨by simp [hl'.1], isNonIncreasing_append_zero.2 hl'.2.1, by simp [hl'.2.2]⟩
      · split at hl
        · next hle =>
          rw [List.mem_map] at hl
          rcases hl with ⟨l', hl', rfl⟩
          rw [ih (s - (N + 1)) l' (by omega)] at hl'
          refine ⟨by simp [hl'.1], isNonIncreasing_map_succ.2 hl'.2.1, ?_⟩
          rw [sum_map_succ, hl'.1, hl'.2.2]; omega
        · cases hl
    · rintro ⟨hlen, hni, hsum⟩
      by_cases hallpos : ∀ x ∈ l, 1 ≤ x
      · right
        have hle : N + 1 ≤ s := by
          have hsumge : l.length ≤ l.sum := by
            clear hlen hni hsum
            induction l with
            | nil => simp
            | cons a t ihl =>
              simp only [List.length_cons, List.sum_cons]
              have ha := hallpos a (List.mem_cons_self ..)
              have ht := ihl (fun x hx => hallpos x (List.mem_cons_of_mem a hx))
              omega
          omega
        simp only [hle, ↓reduceIte, List.mem_map]
        refine ⟨l.map (· - 1), ?_, ?_⟩
        · rw [ih (s - (N + 1)) (l.map (· - 1)) (by omega)]
          have hmap_back : (l.map (· - 1)).map (· + 1) = l := by
            clear hlen hni hsum hle
            induction l with
            | nil => rfl
            | cons a t ihl =>
              simp only [List.map_cons]
              have ha := hallpos a (List.mem_cons_self ..)
              rw [ihl (fun x hx => hallpos x (List.mem_cons_of_mem a hx))]
              congr 1; omega
          refine ⟨by simp [hlen], ?_, ?_⟩
          · rw [← isNonIncreasing_map_succ, hmap_back]; exact hni
          · have hsm := sum_map_succ (l.map (· - 1))
            rw [hmap_back, List.length_map, hlen, hsum] at hsm
            omega
        · clear hlen hni hsum hle
          induction l with
          | nil => rfl
          | cons a t ihl =>
            simp only [List.map_cons]
            have ha := hallpos a (List.mem_cons_self ..)
            rw [ihl (fun x hx => hallpos x (List.mem_cons_of_mem a hx))]
            congr 1; omega
      · left
        have hne : l ≠ [] := by intro h; subst h; simp at hlen
        rcases exists_snoc_of_ne_nil hne with ⟨p, z, rfl⟩
        have hz0 : z = 0 := by
          have hni' := isNonIncreasing_append_iff.1 hni
          cases z with
          | zero => rfl
          | succ z' =>
            exfalso
            apply hallpos
            intro x hx
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · have := hni'.2.2 x hx (z' + 1) (List.mem_singleton_self _)
              omega
            · omega
        subst hz0
        refine ⟨p, ?_, rfl⟩
        rw [hprev]
        have hlen_p : p.length = N := by
          simp only [List.length_append, List.length_singleton] at hlen; omega
        have hni_p : isNonIncreasing p = true := isNonIncreasing_append_zero.1 hni
        have hsum_p : p.sum = s := by
          simp only [List.sum_append, List.sum_singleton, Nat.add_zero] at hsum; exact hsum
        exact ⟨hlen_p, hni_p, hsum_p⟩

private theorem mem_weakDecLists (N s : Nat) (l : List Nat) :
    l ∈ weakDecLists N s ↔ l.length = N ∧ isNonIncreasing l = true ∧ l.sum = s := by
  induction N generalizing s l with
  | zero =>
    simp only [weakDecLists]
    cases s with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton]
      constructor
      · rintro rfl; simp [isNonIncreasing]
      · rintro ⟨hlen, _, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    | succ k =>
      simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨hlen, _, hsum⟩
      have := List.eq_nil_of_length_eq_zero hlen
      subst this; simp at hsum
  | succ N ih =>
    exact mem_weakDecListsAux (weakDecLists N) ih (s + 1) s l (by omega)

private theorem nodup_weakDecListsAux {N : Nat} (prev : Nat → List (List Nat))
    (hnd : ∀ s, (prev s).Nodup) :
    ∀ fuel s, (weakDecListsAux N prev fuel s).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro _; simp [weakDecListsAux]
  | succ fuel ih =>
    intro s
    simp only [weakDecListsAux, nodup_append_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_inj (hnd s) (fun _ _ _ _ h => List.append_cancel_right h)
    · split
      · exact nodup_map_of_inj (ih _) (fun a b _ _ h => by
          have h1 : (a.map (· + 1)).map (· - 1) = (b.map (· + 1)).map (· - 1) := congrArg (List.map (· - 1)) h
          have h2 : ∀ l : List Nat, (l.map (· + 1)).map (· - 1) = l := by
            intro l; induction l with | nil => rfl | cons x xs ihx => simp [ihx]
          rw [h2, h2] at h1; exact h1)
      · simp
    · intro l hl
      rw [List.mem_map] at hl
      rcases hl with ⟨l', _, rfl⟩
      split
      · rw [List.mem_map]
        rintro ⟨l'', _, h⟩
        have h0 : 0 ∈ l' ++ [0] := List.mem_append_right l' (List.mem_singleton_self 0)
        rw [← h, List.mem_map] at h0
        rcases h0 with ⟨x, _, hx⟩
        omega
      · simp

private theorem nodup_weakDecLists (N s : Nat) : (weakDecLists N s).Nodup := by
  induction N generalizing s with
  | zero => simp only [weakDecLists]; split <;> simp
  | succ N ih => exact nodup_weakDecListsAux (weakDecLists N) ih (s + 1) s

end PLe

/-! ## Section 3: Staircase normalization and complete proof of Part 1 (Convention BW, even n > 6) -/

section StairAndPart1

/-- Sum of `f 0 + f 1 + ... + f (n - 1)`. -/
def sumUpTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumUpTo n f + f n

private theorem sumUpTo_le {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i ≤ g i) :
    sumUpTo n f ≤ sumUpTo n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumUpTo]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

private theorem sumUpTo_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    sumUpTo n f = sumUpTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumUpTo]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sumUpTo_add (n : Nat) (f g : Nat → Nat) :
    sumUpTo n (fun i => f i + g i) = sumUpTo n f + sumUpTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumUpTo, ih]; omega

private theorem length_flatMap_range {α : Type} (n : Nat) (f : Nat → List α) :
    ((List.range n).flatMap f).length = sumUpTo n (fun i => (f i).length) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [sumUpTo]

private theorem contains_eq_false_iff {l : List Nat} {a : Nat} :
    l.contains a = false ↔ a ∉ l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.contains, List.elem, List.mem_cons, not_or]
    by_cases h : a = x
    · subst h; simp
    · have hne : (a == x) = false := by simp [h]
      simp [hne, h]

/-- Triangular number `r * (r + 1) / 2`. -/
def tri (r : Nat) : Nat := r * (r + 1) / 2

private theorem tri_succ (r : Nat) : tri (r + 1) = tri r + (r + 1) := by
  simp only [tri]
  have h1 : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by
    have : (r + 1) * (r + 2) = (r + 1) * r + (r + 1) * 2 := Nat.mul_add (r + 1) r 2
    rw [this, Nat.mul_comm (r + 1) r, Nat.mul_comm (r + 1) 2]
  rw [h1, Nat.add_mul_div_left _ _ (by omega)]

/-- Strictly decreasing predicate on `List Nat`. -/
def isStrictDec : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (b < a) && isStrictDec (b :: rest)

private theorem isStrictDec_cons_iff {a : Nat} {l : List Nat} :
    isStrictDec (a :: l) = true ↔ (∀ x ∈ l, x < a) ∧ isStrictDec l = true := by
  induction l generalizing a with
  | nil => simp [isStrictDec]
  | cons b rest ih =>
    simp only [isStrictDec, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    rw [ih]
    constructor
    · rintro ⟨hba, hrest, hsd⟩
      refine ⟨?_, hrest, hsd⟩
      rintro x (rfl | hx)
      · exact hba
      · exact Nat.lt_trans (hrest x hx) hba
    · rintro ⟨hall, hrest, hsd⟩
      exact ⟨hall b (Or.inl rfl), hrest, hsd⟩

private theorem isStrictDec_of_nonInc_distinct {l : List Nat}
    (hni : isNonIncreasing l = true) (hd : isDistinct l = true) :
    isStrictDec l = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [isNonIncreasing_cons_iff] at hni
    simp only [isDistinct, Bool.and_eq_true, Bool.not_eq_true', contains_eq_false_iff] at hd
    rw [isStrictDec_cons_iff]
    refine ⟨?_, ih hni.2 hd.2⟩
    intro x hx
    have hle := hni.1 x hx
    have hne : x ≠ a := fun h => hd.1 (h ▸ hx)
    omega

private theorem isNonIncreasing_of_strictDec {l : List Nat} (h : isStrictDec l = true) :
    isNonIncreasing l = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [isStrictDec_cons_iff] at h
    rw [isNonIncreasing_cons_iff]
    exact ⟨fun x hx => Nat.le_of_lt (h.1 x hx), ih h.2⟩

private theorem isDistinct_of_strictDec {l : List Nat} (h : isStrictDec l = true) :
    isDistinct l = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [isStrictDec_cons_iff] at h
    simp only [isDistinct, Bool.and_eq_true, Bool.not_eq_true', contains_eq_false_iff]
    exact ⟨fun ha => Nat.lt_irrefl a (h.1 a ha), ih h.2⟩

private theorem head_ge_length_of_strictDec {a : Nat} {t : List Nat}
    (hsd : isStrictDec (a :: t) = true) (hpos : ∀ x ∈ a :: t, 1 ≤ x) :
    t.length + 1 ≤ a := by
  induction t generalizing a with
  | nil => exact hpos a (List.mem_cons_self ..)
  | cons b rest ih =>
    rw [isStrictDec_cons_iff] at hsd
    have hba : b < a := hsd.1 b (List.mem_cons_self ..)
    have hb := ih hsd.2 (fun x hx => hpos x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons]
    omega

/-- Subtract `r, r - 1, ..., 1` from a list of length `r`. -/
def subStair : List Nat → List Nat
  | [] => []
  | a :: t => (a - (t.length + 1)) :: subStair t

/-- Add `r, r - 1, ..., 1` to a list of length `r`. -/
def addStair : List Nat → List Nat
  | [] => []
  | y :: t => (y + (t.length + 1)) :: addStair t

private theorem subStair_length (l : List Nat) : (subStair l).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [subStair, ih]

private theorem addStair_length (l : List Nat) : (addStair l).length = l.length := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [addStair, ih]

private theorem subStair_addStair (y : List Nat) : subStair (addStair y) = y := by
  induction y with
  | nil => rfl
  | cons a t ih =>
    simp only [addStair, subStair, addStair_length, Nat.add_sub_cancel, ih]

private theorem addStair_subStair {l : List Nat}
    (hsd : isStrictDec l = true) (hpos : ∀ x ∈ l, 1 ≤ x) :
    addStair (subStair l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hge := head_ge_length_of_strictDec hsd hpos
    rw [isStrictDec_cons_iff] at hsd
    simp only [subStair, addStair, subStair_length]
    rw [ih hsd.2 (fun x hx => hpos x (List.mem_cons_of_mem a hx))]
    congr 1; omega

private theorem subStair_nonInc {l : List Nat}
    (hsd : isStrictDec l = true) (hpos : ∀ x ∈ l, 1 ≤ x) :
    isNonIncreasing (subStair l) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => simp [subStair, isNonIncreasing]
    | cons b rest =>
      have hsd' := hsd
      rw [isStrictDec_cons_iff] at hsd'
      have hba : b < a := hsd'.1 b (List.mem_cons_self ..)
      have hbge := head_ge_length_of_strictDec hsd'.2 (fun x hx => hpos x (List.mem_cons_of_mem a hx))
      have iht := ih hsd'.2 (fun x hx => hpos x (List.mem_cons_of_mem a hx))
      simp only [subStair, isNonIncreasing, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at iht ⊢
      refine ⟨by omega, iht⟩

private theorem subStair_sum {l : List Nat}
    (hsd : isStrictDec l = true) (hpos : ∀ x ∈ l, 1 ≤ x) :
    (subStair l).sum + tri l.length = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hge := head_ge_length_of_strictDec hsd hpos
    rw [isStrictDec_cons_iff] at hsd
    have iht := ih hsd.2 (fun x hx => hpos x (List.mem_cons_of_mem a hx))
    simp only [subStair, List.sum_cons, List.length_cons, tri_succ]
    omega

private theorem addStair_strictDec {y : List Nat} (hni : isNonIncreasing y = true) :
    isStrictDec (addStair y) = true := by
  induction y with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => simp [addStair, isStrictDec]
    | cons b rest =>
      simp only [isNonIncreasing, Bool.and_eq_true, decide_eq_true_eq] at hni
      have iht := ih hni.2
      simp only [addStair, isStrictDec, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at iht ⊢
      exact ⟨by omega, iht⟩

private theorem addStair_pos (y : List Nat) : ∀ x ∈ addStair y, 1 ≤ x := by
  induction y with
  | nil => simp [addStair]
  | cons a t ih =>
    intro x hx
    simp only [addStair, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact ih x hx

private theorem addStair_sum (y : List Nat) : (addStair y).sum = y.sum + tri y.length := by
  induction y with
  | nil => rfl
  | cons a t ih =>
    simp only [addStair, List.sum_cons, List.length_cons, tri_succ, ih]
    omega

private theorem filter_nonInc {p : Nat → Bool} {l : List Nat}
    (h : isNonIncreasing l = true) : isNonIncreasing (l.filter p) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [isNonIncreasing_cons_iff] at h
    simp only [List.filter]
    cases p a
    · exact ih h.2
    · rw [isNonIncreasing_cons_iff]
      refine ⟨fun x hx => h.1 x (List.mem_filter.1 hx).1, ih h.2⟩

private theorem sum_filter_even_odd (l : List Nat) :
    (l.filter (fun x => x % 2 == 1)).sum + (l.filter (fun x => x % 2 == 0)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter, List.sum_cons]
    have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp only [h0]
      have hf : (0 == 1) = false := rfl
      have ht : (0 == 0) = true := rfl
      rw [hf, ht]
      simp only [List.sum_cons]
      omega
    · simp only [h1]
      have hf : (1 == 0) = false := rfl
      have ht : (1 == 1) = true := rfl
      rw [hf, ht]
      simp only [List.sum_cons]
      omega

private theorem filter_eq_self_of_all {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = true) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter, h a (List.mem_cons_self ..)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem filter_eq_nil_of_none {α : Type} {p : α → Bool} {l : List α}
    (h : ∀ x ∈ l, p x = false) : l.filter p = [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter, h a (List.mem_cons_self ..)]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem split_append_of_gt {l : List Nat} {p : Nat → Bool}
    (hni : isNonIncreasing l = true)
    (hgt : ∀ x ∈ l, p x = true → ∀ y ∈ l, p y = false → y < x) :
    l = l.filter p ++ l.filter (fun x => !p x) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [isNonIncreasing_cons_iff] at hni
    simp only [List.filter]
    cases hpa : p a
    · have hall_false : ∀ x ∈ t, p x = false := by
        intro x hx
        cases hpx : p x
        · rfl
        · exfalso
          have hxa := hni.1 x hx
          have hax := hgt x (List.mem_cons_of_mem a hx) hpx a (List.mem_cons_self ..) hpa
          omega
      rw [filter_eq_nil_of_none hall_false]
      rw [filter_eq_self_of_all (fun x hx => by simp [hall_false x hx])]
      simp
    · simp only [Bool.not_true, List.cons_append, List.cons.injEq, true_and]
      exact ih hni.2 (fun x hx hpx y hy hpy =>
        hgt x (List.mem_cons_of_mem a hx) hpx y (List.mem_cons_of_mem a hy) hpy)

private theorem odd_sum_parity {l : List Nat} (hodd : ∀ x ∈ l, x % 2 = 1) :
    l.sum % 2 = l.length % 2 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := hodd a (List.mem_cons_self ..)
    have ht := ih (fun x hx => hodd x (List.mem_cons_of_mem a hx))
    simp only [List.sum_cons, List.length_cons]; omega

private theorem even_sum_parity {l : List Nat} (heven : ∀ x ∈ l, x % 2 = 0) :
    l.sum % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := heven a (List.mem_cons_self ..)
    have ht := ih (fun x hx => heven x (List.mem_cons_of_mem a hx))
    simp only [List.sum_cons]; omega

private theorem map_double_succ_nonInc {y : List Nat} (hni : isNonIncreasing y = true) :
    isNonIncreasing (y.map (fun v => 2 * (v + 1))) = true := by
  induction y with
  | nil => rfl
  | cons a t ih =>
    rw [isNonIncreasing_cons_iff] at hni
    simp only [List.map_cons, isNonIncreasing_cons_iff, List.mem_map]
    refine ⟨?_, ih hni.2⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hni.1 x hx; omega

private theorem map_double_succ_back (y : List Nat) :
    (y.map (fun v => 2 * (v + 1))).map (fun x => x / 2 - 1) = y := by
  induction y with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, ih, List.cons.injEq, and_true]; omega

private theorem map_double_succ_sum (y : List Nat) :
    (y.map (fun v => 2 * (v + 1))).sum = 2 * (y.sum + y.length) := by
  induction y with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- Lower bound on `qOdEuBW (2 * m)` for `m ≥ 4`:
    all-even partitions give `sumUpTo (m + 1) (fun L => pLeShift L m L)`, plus witness `[2*m - 3, 3]`. -/
private theorem part1_lower (m : Nat) (hm : 4 ≤ m) :
    sumUpTo (m + 1) (fun L => pLeShift L m L) < qOdEuBW (2 * m) := by
  let dom : List (Nat × List Nat) :=
    (List.range (m + 1)).flatMap (fun L =>
      (weakDecLists L (m - L)).map (fun y => (L, y)))
  have hdom_len : dom.length = sumUpTo (m + 1) (fun L => pLeShift L m L) := by
    simp only [dom, length_flatMap_range]
    apply sumUpTo_congr
    intro L hL
    simp only [List.length_map, weakDecLists_length, pLeShift]
    have hle : L ≤ m := by omega
    simp [hle]
  have hdom_nd : dom.Nodup := by
    have hgen : ∀ n, ((List.range n).flatMap (fun L =>
        (weakDecLists L (m - L)).map (fun y => (L, y)))).Nodup := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, nodup_append_iff]
        refine ⟨ih, ?_, ?_⟩
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact nodup_map_of_inj (nodup_weakDecLists n (m - n)) (fun _ _ _ _ h => (Prod.mk.inj h).2)
        · intro p hp hp2
          rw [List.mem_flatMap] at hp hp2
          rcases hp with ⟨L₁, hL₁, hp₁⟩
          rcases hp2 with ⟨L₂, hL₂, hp₂⟩
          rw [List.mem_range] at hL₁
          rw [List.mem_singleton] at hL₂
          rw [List.mem_map] at hp₁ hp₂
          rcases hp₁ with ⟨y₁, _, rfl⟩
          rcases hp₂ with ⟨y₂, _, heq⟩
          have := (Prod.mk.inj heq).1
          omega
    exact hgen (m + 1)
  let f : Nat × List Nat → List Nat := fun p => p.2.map (fun v => 2 * (v + 1))
  let g : List Nat → Option (Nat × List Nat) := fun l =>
    if l.all (fun x => x % 2 == 0) then some (l.length, l.map (fun x => x / 2 - 1)) else none
  let w : List Nat := [2 * m - 3, 3]
  have hlt := card_lt_of_left_inv_witness f g w hdom_nd
    (ys := (allPartitionsGe2 (2 * m)).filter isOdEuBW)
    ?_ ?_ ?_ ?_
  · rw [hdom_len] at hlt; exact hlt
  · intro p hp
    simp only [dom, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    rcases hp with ⟨L, hL, y, hy, rfl⟩
    rw [mem_weakDecLists] at hy
    rw [List.mem_filter, mem_allPartitionsGe2]
    refine ⟨⟨map_double_succ_nonInc hy.2.1, ?_, ?_⟩, ?_⟩
    · intro x hx
      simp only [f, List.mem_map] at hx
      rcases hx with ⟨v, _, rfl⟩; omega
    · have h1 := hy.1; have h2 := hy.2.2; simp only [f, map_double_succ_sum]; omega
    · have hno_odd : (f (L, y)).filter (fun x => x % 2 == 1) = [] := by
        apply filter_eq_nil_of_none
        intro x hx
        simp only [f, List.mem_map] at hx
        rcases hx with ⟨v, _, rfl⟩
        have h0 : 2 * (v + 1) % 2 = 0 := by omega
        simp [h0]
      simp [isOdEuBW, hno_odd, isDistinct]
  · intro p hp
    simp only [dom, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    rcases hp with ⟨L, hL, y, hy, rfl⟩
    rw [mem_weakDecLists] at hy
    have hall : (f (L, y)).all (fun x => x % 2 == 0) = true := by
      simp only [f, List.all_eq_true, List.mem_map, beq_iff_eq]
      rintro _ ⟨v, _, rfl⟩; omega
    simp only [g, hall, ↓reduceIte, f, map_double_succ_back, List.length_map, hy.1]
  · rw [List.mem_filter, mem_allPartitionsGe2]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [w, isNonIncreasing, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, trivial⟩
    · intro x hx; simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · simp only [w, List.sum_cons, List.sum_nil]; omega
    · have h1 : (2 * m - 3) % 2 = 1 := by omega
      have hne : 2 * m - 3 ≠ 3 := by omega
      simp [w, isOdEuBW, h1, isDistinct, hne]
  · have h1 : (2 * m - 3) % 2 = 1 := by omega
    simp [g, w, h1]

/-- Minimum sum for Part 1 class `(L, k)` where `r = L - 3 * k`. -/
def sPart1 (L k : Nat) : Nat :=
  let r := L - 3 * k
  if r == 0 then 3 * k else tri r + 2 * k * r + k

/-- Telescoping identity for `pLeShift L m L` over `K ≤ L`. -/
private theorem pLeShift_telescope (L m : Nat) :
    ∀ K, K ≤ L →
      pLeShift L m L = pLeShift (L - K) m L + sumUpTo K (fun k => pLeShift (L - k) m (2 * L - k)) := by
  intro K
  induction K with
  | zero => intro _; simp [sumUpTo]
  | succ K ih =>
    intro hle
    have h1 := ih (by omega)
    have heq1 : L - K = (L - (K + 1)) + 1 := by omega
    have heq2 : L + (L - (K + 1)) + 1 = 2 * L - K := by omega
    have hstep : pLeShift (L - K) m L = pLeShift (L - (K + 1)) m L + pLeShift (L - K) m (2 * L - K) := by
      have hs := pLeShift_succ (L - (K + 1)) m L
      rw [← heq1, heq2] at hs
      exact hs
    rw [h1, hstep]
    simp only [sumUpTo]
    omega

/-- Algebraic inequality `sPart1 L k ≥ 2 * L - k` when `k < L / 3` (so `r = L - 3 * k ≥ 3`). -/
private theorem sPart1_ge_twoL_sub_k {L k : Nat} (hk : k < L / 3) :
    2 * L - k ≤ sPart1 L k := by
  simp only [sPart1]
  have hr : 3 ≤ L - 3 * k := by omega
  have hr0 : (L - 3 * k == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  simp only [hr0, Bool.false_eq_true, ↓reduceIte]
  let r := L - 3 * k
  have hL : L = r + 3 * k := by omega
  have htri : 2 * r ≤ tri r := by
    simp only [tri]
    have : r * 4 ≤ r * (r + 1) := Nat.mul_le_mul_left r (by omega)
    omega
  have hkr : 4 * k ≤ 2 * k * r := by
    have : 2 * k * 2 ≤ 2 * k * r := Nat.mul_le_mul_left (2 * k) (by omega)
    omega
  change 2 * L - k ≤ tri r + 2 * k * r + k
  omega

/-- Algebraic inequality `L ≤ sPart1 L (L / 3)`. -/
private theorem sPart1_ge_L (L : Nat) : L ≤ sPart1 L (L / 3) := by
  simp only [sPart1]
  let k := L / 3
  let r := L - 3 * k
  have hL : L = r + 3 * k := by omega
  by_cases hr0 : r = 0
  · change L ≤ if (r == 0) = true then 3 * k else tri r + 2 * k * r + k
    simp [hr0, hL]
  · change L ≤ if (r == 0) = true then 3 * k else tri r + 2 * k * r + k
    have hbf : (r == 0) = false := by simp [hr0]
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    have htri : r ≤ tri r := by
      simp only [tri]
      have : r * 2 ≤ r * (r + 1) := Nat.mul_le_mul_left r (by omega)
      omega
    have hkr : 2 * k ≤ 2 * k * r := by
      have : 2 * k * 1 ≤ 2 * k * r := Nat.mul_le_mul_left (2 * k) (by omega)
      omega
    omega

/-- Per-`L` dominance: `sumUpTo (L/3 + 1) (fun k => pLeShift (L - k) m (sPart1 L k)) ≤ pLeShift L m L`. -/
private theorem part1_per_L (L m : Nat) :
    sumUpTo (L / 3 + 1) (fun k => pLeShift (L - k) m (sPart1 L k)) ≤ pLeShift L m L := by
  rw [pLeShift_telescope L m (L / 3) (by omega)]
  simp only [sumUpTo]
  have hlast : pLeShift (L - L / 3) m (sPart1 L (L / 3)) ≤ pLeShift (L - L / 3) m L := by
    by_cases hL0 : L = 0
    · subst hL0; simp [sPart1]
    · exact pLeShift_anti (by omega) (sPart1_ge_L L)
  have hsum : sumUpTo (L / 3) (fun k => pLeShift (L - k) m (sPart1 L k)) ≤
      sumUpTo (L / 3) (fun k => pLeShift (L - k) m (2 * L - k)) := by
    apply sumUpTo_le
    intro k hk
    exact pLeShift_anti (by omega) (sPart1_ge_twoL_sub_k hk)
  omega

/-- Helper: mapping `(· / 2)` on a strictly decreasing list of even numbers preserves strict decrease. -/
private theorem half_strictDec_of_even {l : List Nat}
    (hsd : isStrictDec l = true) (heven : ∀ x ∈ l, x % 2 = 0) :
    isStrictDec (l.map (· / 2)) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [isStrictDec_cons_iff] at hsd
    simp only [List.map_cons, isStrictDec_cons_iff, List.mem_map]
    refine ⟨?_, ih hsd.2 (fun x hx => heven x (List.mem_cons_of_mem a hx))⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxa := hsd.1 x hx
    have ha0 := heven a (List.mem_cons_self ..)
    have hx0 := heven x (List.mem_cons_of_mem a hx)
    omega

private theorem double_half_sum_of_even {l : List Nat} (heven : ∀ x ∈ l, x % 2 = 0) :
    2 * (l.map (· / 2)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha0 := heven a (List.mem_cons_self ..)
    have iht := ih (fun x hx => heven x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons]; omega

private theorem double_half_eq_of_even {l : List Nat} (heven : ∀ x ∈ l, x % 2 = 0) :
    (l.map (· / 2)).map (2 * ·) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha0 := heven a (List.mem_cons_self ..)
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by omega, ih (fun x hx => heven x (List.mem_cons_of_mem a hx))⟩

private theorem odd_shift_nonInc {l : List Nat} (c : Nat) (hni : isNonIncreasing l = true) :
    isNonIncreasing (l.map (fun o => (o - 1) / 2 - c)) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [isNonIncreasing_cons_iff] at hni
    simp only [List.map_cons, isNonIncreasing_cons_iff, List.mem_map]
    refine ⟨?_, ih hni.2⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hni.1 x hx; omega

private theorem odd_shift_sum {l : List Nat} (c : Nat)
    (hodd : ∀ o ∈ l, o % 2 = 1 ∧ 2 * c + 1 ≤ o) :
    2 * (l.map (fun o => (o - 1) / 2 - c)).sum + (2 * c + 1) * l.length = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := hodd a (List.mem_cons_self ..)
    have iht := ih (fun x hx => hodd x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hmul : (2 * c + 1) * (t.length + 1) = (2 * c + 1) * t.length + (2 * c + 1) :=
      Nat.mul_succ (2 * c + 1) t.length
    omega

private theorem odd_shift_back {l : List Nat} (c : Nat)
    (hodd : ∀ o ∈ l, o % 2 = 1 ∧ 2 * c + 1 ≤ o) :
    (l.map (fun o => (o - 1) / 2 - c)).map (fun v => 2 * (v + c) + 1) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := hodd a (List.mem_cons_self ..)
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by omega, ih (fun x hx => hodd x (List.mem_cons_of_mem a hx))⟩

private theorem filter_not_odd_eq_even (l : List Nat) :
    l.filter (fun x => !(x % 2 == 1)) = l.filter (fun x => x % 2 == 0) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter]
    have : (!(a % 2 == 1)) = (a % 2 == 0) := by
      have : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [this]; cases a % 2 == 0 <;> simp [ih]

/-- Upper bound on `qEdOuBW (2 * m)` via normalization to `(L, k, y)`. -/
private theorem part1_upper (m : Nat) :
    qEdOuBW (2 * m) ≤
      sumUpTo (m + 1) (fun L => sumUpTo (L / 3 + 1) (fun k => pLeShift (L - k) m (sPart1 L k))) := by
  let cell (L k : Nat) : List (Nat × Nat × List Nat) :=
    if sPart1 L k ≤ m then (weakDecLists (L - k) (m - sPart1 L k)).map (fun y => (L, k, y)) else []
  let dom : List (Nat × Nat × List Nat) :=
    (List.range (m + 1)).flatMap (fun L =>
      (List.range (L / 3 + 1)).flatMap (fun k => cell L k))
  have hdom_len : dom.length =
      sumUpTo (m + 1) (fun L => sumUpTo (L / 3 + 1) (fun k => pLeShift (L - k) m (sPart1 L k))) := by
    have hcell : ∀ L k, (cell L k).length = pLeShift (L - k) m (sPart1 L k) := by
      intro L k
      simp only [cell, pLeShift]
      split <;> simp [weakDecLists_length]
    simp only [dom, length_flatMap_range]
    apply sumUpTo_congr
    intro L _
    apply sumUpTo_congr
    intro k _
    exact hcell L k
  let f : List Nat → Nat × Nat × List Nat := fun l =>
    let odds := l.filter (fun x => x % 2 == 1)
    let evens := l.filter (fun x => x % 2 == 0)
    let r := evens.length
    let k := odds.length / 2
    let L := r + 3 * k
    let y :=
      if r == 0 then odds.map (fun o => (o - 1) / 2 - 1)
      else odds.map (fun o => (o - 1) / 2 - r) ++ subStair (evens.map (· / 2))
    (L, k, y)
  let g : Nat × Nat × List Nat → Option (List Nat) := fun ⟨L, k, y⟩ =>
    let r := L - 3 * k
    let yO := y.take (2 * k)
    let yE := y.drop (2 * k)
    if r == 0 then
      some (yO.map (fun v => 2 * (v + 1) + 1))
    else
      some (yO.map (fun v => 2 * (v + r) + 1) ++ (addStair yE).map (2 * ·))
  have hle := card_le_of_left_inv f g (nodup_filter_of_nodup (p := isEdOuBW) (nodup_allPartitionsGe2 (2 * m)))
    (ys := dom) ?_ ?_
  · rw [hdom_len] at hle; exact hle
  · intro l hl
    rw [List.mem_filter, mem_allPartitionsGe2] at hl
    rcases hl with ⟨⟨hni, hge2, hsum⟩, hed⟩
    simp only [isEdOuBW, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hed
    let odds := l.filter (fun x => x % 2 == 1)
    let evens := l.filter (fun x => x % 2 == 0)
    let r := evens.length
    let k := odds.length / 2
    let L := r + 3 * k
    have hodd_all : ∀ x ∈ odds, x % 2 = 1 ∧ 3 ≤ x := by
      intro x hx
      have hx' := List.mem_filter.1 hx
      have h2 := hge2 x hx'.1
      have h1 : x % 2 = 1 := by simpa using hx'.2
      exact ⟨h1, by omega⟩
    have heven_all : ∀ x ∈ evens, x % 2 = 0 ∧ 2 ≤ x := by
      intro x hx
      have hx' := List.mem_filter.1 hx
      have h2 := hge2 x hx'.1
      have h0 : x % 2 = 0 := by simpa using hx'.2
      exact ⟨h0, h2⟩
    have hsum_split : odds.sum + evens.sum = 2 * m := by
      have hsf : odds.sum + evens.sum = l.sum := sum_filter_even_odd l
      omega
    have hodd_len_even : odds.length = 2 * k := by
      have hev_par : evens.sum % 2 = 0 := even_sum_parity (fun x hx => (heven_all x hx).1)
      have hod_par : odds.sum % 2 = odds.length % 2 := odd_sum_parity (fun x hx => (hodd_all x hx).1)
      omega
    have hrk : L - 3 * k = r := by omega
    have hni_odds : isNonIncreasing odds = true := filter_nonInc hni
    have hni_evens : isNonIncreasing evens = true := filter_nonInc hni
    have hsd_ev : isStrictDec evens = true := isStrictDec_of_nonInc_distinct hni_evens hed.1
    have h_evens_half_sd : isStrictDec (evens.map (· / 2)) = true :=
      half_strictDec_of_even hsd_ev (fun x hx => (heven_all x hx).1)
    have h_evens_half_pos : ∀ x ∈ evens.map (· / 2), 1 ≤ x := by
      intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨e, he, rfl⟩
      have := (heven_all e he).2; omega
    have h_evens_sum : 2 * (evens.map (· / 2)).sum = evens.sum :=
      double_half_sum_of_even (fun x hx => (heven_all x hx).1)
    have hy_mem : sPart1 L k ≤ m ∧ (f l).2.2 ∈ weakDecLists (L - k) (m - sPart1 L k) := by
      rw [mem_weakDecLists]
      by_cases hr0 : r = 0
      · have hev_nil : evens = [] := List.eq_nil_of_length_eq_zero hr0
        have hsP : sPart1 L k = 3 * k := by simp [sPart1, hrk, hr0]
        have hy_eq : (f l).2.2 = odds.map (fun o => (o - 1) / 2 - 1) := by
          simp [f, odds, evens, r, hr0]
        have hsum_y := odd_shift_sum 1 hodd_all
        have hni_y := odd_shift_nonInc 1 hni_odds
        rw [hev_nil] at hsum_split
        simp only [List.sum_nil, Nat.add_zero] at hsum_split
        rw [hsP, hy_eq]
        refine ⟨by omega, ?_, hni_y, by omega⟩
        simp only [List.length_map]; omega
      · have hrf : (r == 0) = false := by simp [hr0]
        have hsP : sPart1 L k = tri r + 2 * k * r + k := by simp [sPart1, hrk, hrf]
        have hy_eq : (f l).2.2 = odds.map (fun o => (o - 1) / 2 - r) ++ subStair (evens.map (· / 2)) := by
          simp [f, odds, evens, r, hrf]
        have h_ev_ne : evens ≠ [] := fun h => hr0 (by simp [r, h])
        cases hev_cons : evens with
        | nil => exact absurd hev_cons h_ev_ne
        | cons e0 et =>
          have he0_ge : r ≤ e0 / 2 := by
            have hsd0 : isStrictDec ((e0 / 2) :: et.map (· / 2)) = true := by
              simpa [hev_cons] using h_evens_half_sd
            have hpos0 : ∀ x ∈ (e0 / 2) :: et.map (· / 2), 1 ≤ x := by
              simpa [hev_cons] using h_evens_half_pos
            have := head_ge_length_of_strictDec hsd0 hpos0
            simp only [List.length_map] at this
            have hr_eq : r = et.length + 1 := by simp [r, hev_cons]
            omega
          have h_odd_ge_e0 : ∀ o ∈ odds, e0 / 2 ≤ (o - 1) / 2 := by
            intro o ho
            have he0_mem : e0 ∈ evens := by rw [hev_cons]; exact List.mem_cons_self ..
            have heo : e0 < o := hed.2 e0 he0_mem o ho
            have he0_0 := (heven_all e0 (by rw [hev_cons]; exact List.mem_cons_self ..)).1
            have ho_1 := (hodd_all o ho).1
            omega
          have h_odd_ge_r : ∀ o ∈ odds, o % 2 = 1 ∧ 2 * r + 1 ≤ o := by
            intro o ho
            have h1 := (hodd_all o ho).1
            have h2 := h_odd_ge_e0 o ho
            omega
          have h_odd_sum := odd_shift_sum r h_odd_ge_r
          rw [hodd_len_even] at h_odd_sum
          have h_ev_stair_sum : (subStair (evens.map (· / 2))).sum + tri r = (evens.map (· / 2)).sum := by
            have := subStair_sum h_evens_half_sd h_evens_half_pos
            simpa [List.length_map, r] using this
          have hni_yO := odd_shift_nonInc r hni_odds
          have hni_yE := subStair_nonInc h_evens_half_sd h_evens_half_pos
          have hcross : ∀ x ∈ odds.map (fun o => (o - 1) / 2 - r),
              ∀ z ∈ subStair (evens.map (· / 2)), z ≤ x := by
            intro x hx z hz
            rw [List.mem_map] at hx
            rcases hx with ⟨o, ho, rfl⟩
            have hze : z ≤ e0 / 2 - r := by
              have hhead : subStair (evens.map (· / 2)) = (e0 / 2 - r) :: subStair (et.map (· / 2)) := by
                have hr_eq : r = et.length + 1 := by simp [r, hev_cons]
                simp [hev_cons, subStair, List.length_map, hr_eq]
              rw [hhead] at hni_yE hz
              rw [isNonIncreasing_cons_iff] at hni_yE
              rcases List.mem_cons.1 hz with rfl | hz
              · exact Nat.le_refl _
              · exact hni_yE.1 z hz
            have ho_ge := h_odd_ge_e0 o ho
            omega
          have hmul_k : (2 * r + 1) * (2 * k) = 2 * (2 * k * r + k) := by
            have h1 : (2 * r + 1) * (2 * k) = 2 * r * (2 * k) + 1 * (2 * k) := Nat.add_mul (2 * r) 1 (2 * k)
            have h2 : 2 * r * (2 * k) = 2 * (2 * k * r) := by
              have : 2 * r * (2 * k) = 2 * (r * (2 * k)) := Nat.mul_assoc 2 r (2 * k)
              rw [this, Nat.mul_comm r (2 * k)]
            omega
          rw [hsP, hy_eq]
          refine ⟨by omega, ?_, isNonIncreasing_append_iff.2 ⟨hni_yO, hni_yE, hcross⟩, ?_⟩
          · simp only [List.length_append, List.length_map, subStair_length]; omega
          · simp only [List.sum_append]; omega
    have hL_le_m : L ≤ m := Nat.le_trans (by
      by_cases hkl : k < L / 3
      · have := sPart1_ge_twoL_sub_k hkl; omega
      · have hkeq : k = L / 3 := by omega
        rw [hkeq]; exact sPart1_ge_L L) hy_mem.1
    simp only [dom, List.mem_flatMap, List.mem_range]
    refine ⟨L, by omega, k, by omega, ?_⟩
    simp only [cell, hy_mem.1, ↓reduceIte, List.mem_map]
    exact ⟨(f l).2.2, hy_mem.2, rfl⟩
  · intro l hl
    rw [List.mem_filter, mem_allPartitionsGe2] at hl
    rcases hl with ⟨⟨hni, hge2, hsum⟩, hed⟩
    simp only [isEdOuBW, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hed
    let odds := l.filter (fun x => x % 2 == 1)
    let evens := l.filter (fun x => x % 2 == 0)
    let r := evens.length
    let k := odds.length / 2
    let L := r + 3 * k
    have hodd_all : ∀ x ∈ odds, x % 2 = 1 ∧ 3 ≤ x := by
      intro x hx
      have hx' := List.mem_filter.1 hx
      have h2 := hge2 x hx'.1
      have h1 : x % 2 = 1 := by simpa using hx'.2
      exact ⟨h1, by omega⟩
    have heven_all : ∀ x ∈ evens, x % 2 = 0 ∧ 2 ≤ x := by
      intro x hx
      have hx' := List.mem_filter.1 hx
      have h2 := hge2 x hx'.1
      have h0 : x % 2 = 0 := by simpa using hx'.2
      exact ⟨h0, h2⟩
    have hsum_split : odds.sum + evens.sum = 2 * m := by
      have hsf : odds.sum + evens.sum = l.sum := sum_filter_even_odd l
      omega
    have hodd_len_even : odds.length = 2 * k := by
      have hev_par : evens.sum % 2 = 0 := even_sum_parity (fun x hx => (heven_all x hx).1)
      have hod_par : odds.sum % 2 = odds.length % 2 := odd_sum_parity (fun x hx => (hodd_all x hx).1)
      omega
    have hl_split : l = odds ++ evens := by
      have h1 := split_append_of_gt (p := fun x => x % 2 == 1) hni (by
        intro x hx hpx y hy hpy
        have hy0 : y % 2 = 0 := by simp at hpy; omega
        exact hed.2 y (List.mem_filter.2 ⟨hy, by simp [hy0]⟩) x (List.mem_filter.2 ⟨hx, hpx⟩))
      rw [filter_not_odd_eq_even] at h1
      exact h1
    have hrk : L - 3 * k = r := by omega
    change g (L, k, if r == 0 then odds.map (fun o => (o - 1) / 2 - 1)
      else odds.map (fun o => (o - 1) / 2 - r) ++ subStair (evens.map (· / 2))) = some l
    simp only [g, hrk]
    by_cases hr0 : r = 0
    · have hev_nil : evens = [] := List.eq_nil_of_length_eq_zero hr0
      simp only [hr0, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      have htake : (odds.map (fun o => (o - 1) / 2 - 1)).take (2 * k) = odds.map (fun o => (o - 1) / 2 - 1) := by
        apply List.take_of_length_le; simp [hodd_len_even]
      rw [htake, odd_shift_back 1 hodd_all, hl_split, hev_nil, List.append_nil]
    · have hrf : (r == 0) = false := by simp [hr0]
      simp only [hrf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      have hlen_m : (odds.map (fun o => (o - 1) / 2 - r)).length = 2 * k := by simp [hodd_len_even]
      have htake : (odds.map (fun o => (o - 1) / 2 - r) ++ subStair (evens.map (· / 2))).take (2 * k) =
          odds.map (fun o => (o - 1) / 2 - r) := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hdrop : (odds.map (fun o => (o - 1) / 2 - r) ++ subStair (evens.map (· / 2))).drop (2 * k) =
          subStair (evens.map (· / 2)) := by
        rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
      rw [htake, hdrop, hl_split]
      have hni_evens : isNonIncreasing evens = true := filter_nonInc hni
      have hsd_ev : isStrictDec evens = true := isStrictDec_of_nonInc_distinct hni_evens hed.1
      have h_evens_half_sd : isStrictDec (evens.map (· / 2)) = true :=
        half_strictDec_of_even hsd_ev (fun x hx => (heven_all x hx).1)
      have h_evens_half_pos : ∀ x ∈ evens.map (· / 2), 1 ≤ x := by
        intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨e, he, rfl⟩
        have := (heven_all e he).2; omega
      congr 1
      · have h_ev_ne : evens ≠ [] := fun h => hr0 (by simp [r, h])
        cases hev_cons : evens with
        | nil => exact absurd hev_cons h_ev_ne
        | cons e0 et =>
          have he0_ge : r ≤ e0 / 2 := by
            have hsd0 : isStrictDec ((e0 / 2) :: et.map (· / 2)) = true := by
              simpa [hev_cons] using h_evens_half_sd
            have hpos0 : ∀ x ∈ (e0 / 2) :: et.map (· / 2), 1 ≤ x := by
              simpa [hev_cons] using h_evens_half_pos
            have := head_ge_length_of_strictDec hsd0 hpos0
            simp only [List.length_map] at this
            have hr_eq : r = et.length + 1 := by simp [r, hev_cons]
            omega
          have hge : ∀ o ∈ odds, o % 2 = 1 ∧ 2 * r + 1 ≤ o := by
            intro o ho
            have he0_mem : e0 ∈ evens := by rw [hev_cons]; exact List.mem_cons_self ..
            have heo : e0 < o := hed.2 e0 he0_mem o ho
            have he0_0 := (heven_all e0 (by rw [hev_cons]; exact List.mem_cons_self ..)).1
            have ho_1 := (hodd_all o ho).1
            omega
          exact odd_shift_back r hge
      · rw [addStair_subStair h_evens_half_sd h_evens_half_pos]
        exact double_half_eq_of_even (fun x hx => (heven_all x hx).1)

/-- Complete proof of Part 1 of Conjecture 10.1:
    In Convention (BW), q_{od}^{eu}(n) > q_{ed}^{ou}(n) for all even n > 6. -/
theorem part1_result : ∀ n : Nat, n % 2 = 0 → n > 6 → qOdEuBW n > qEdOuBW n := by
  intro n hpar hgt
  have hm : 4 ≤ n / 2 := by omega
  have hn : n = 2 * (n / 2) := by omega
  rw [hn]
  have h1 := part1_upper (n / 2)
  have h2 : sumUpTo (n / 2 + 1) (fun L => sumUpTo (L / 3 + 1) (fun k => pLeShift (L - k) (n / 2) (sPart1 L k))) ≤
      sumUpTo (n / 2 + 1) (fun L => pLeShift L (n / 2) L) :=
    sumUpTo_le (fun L _ => part1_per_L L (n / 2))
  have h3 := part1_lower (n / 2) hm
  omega

end StairAndPart1

/-! ## Section 4: Part 2 reduction to `pLeShift` sums (`qOdEuA ≤ F_od` and `F_ed ≤ qEdOuA`) -/

section Part2Reduction

/-- Minimum sum (in `m` where `n = 2*m + 1`) for `Q_{od}^{eu,(A)}` with `N` total parts and `2*r + 1` odd parts. -/
def eOd (N r : Nat) : Nat :=
  let u := 2 * r + 1
  let s := N - u
  tri u + s * (u + 1) + r

/-- Minimum sum (in `m` where `n = 2*m + 1`) for `Q_{ed}^{ou,(A)}` with `N` total parts and `2*k + 1` odd parts. -/
def eEd (N k : Nat) : Nat :=
  let t := N - (2 * k + 1)
  tri t + (2 * k + 1) * t + k

/-- Exact sum formula for `qOdEuA (2 * m + 1)`. -/
def fOd (m : Nat) : Nat :=
  sumUpTo (m + 1) (fun i =>
    let N := i + 1
    sumUpTo ((N - 1) / 2 + 1) (fun r => pLeShift N m (eOd N r)))

/-- Exact sum formula for `qEdOuA (2 * m + 1)`. -/
def fEd (m : Nat) : Nat :=
  sumUpTo m (fun i =>
    let N := i + 2
    sumUpTo ((N - 2) / 2 + 1) (fun k => pLeShift N m (eEd N k)))

private theorem eOd_ge_N_sub_one {N r : Nat} (hN : 1 ≤ N) (hr : 2 * r + 1 ≤ N) :
    N - 1 ≤ eOd N r := by
  simp only [eOd]
  let u := 2 * r + 1
  let s := N - u
  have htri : u ≤ tri u := by
    simp only [tri]
    have : u * 2 ≤ u * (u + 1) := Nat.mul_le_mul_left u (by omega)
    omega
  have hs : s ≤ s * (u + 1) := by
    have : s * 1 ≤ s * (u + 1) := Nat.mul_le_mul_left s (by omega)
    omega
  change N - 1 ≤ tri u + s * (u + 1) + r
  omega

private theorem even_shift_nonInc {l : List Nat} (c : Nat) (hni : isNonIncreasing l = true) :
    isNonIncreasing (l.map (fun e => e / 2 - c)) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [isNonIncreasing_cons_iff] at hni
    simp only [List.map_cons, isNonIncreasing_cons_iff, List.mem_map]
    refine ⟨?_, ih hni.2⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hni.1 x hx; omega

private theorem even_shift_sum {l : List Nat} (c : Nat)
    (heven : ∀ e ∈ l, e % 2 = 0 ∧ 2 * c ≤ e) :
    2 * (l.map (fun e => e / 2 - c)).sum + 2 * c * l.length = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := heven a (List.mem_cons_self ..)
    have iht := ih (fun x hx => heven x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hmul : 2 * c * (t.length + 1) = 2 * c * t.length + 2 * c := Nat.mul_succ (2 * c) t.length
    omega

private theorem even_shift_back {l : List Nat} (c : Nat)
    (heven : ∀ e ∈ l, e % 2 = 0 ∧ 2 * c ≤ e) :
    (l.map (fun e => e / 2 - c)).map (fun v => 2 * (v + c)) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := heven a (List.mem_cons_self ..)
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by omega, ih (fun x hx => heven x (List.mem_cons_of_mem a hx))⟩

private theorem odd_half_strictDec {l : List Nat}
    (hsd : isStrictDec l = true) (hodd : ∀ x ∈ l, x % 2 = 1) :
    isStrictDec (l.map (fun o => (o - 1) / 2)) = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [isStrictDec_cons_iff] at hsd
    simp only [List.map_cons, isStrictDec_cons_iff, List.mem_map]
    refine ⟨?_, ih hsd.2 (fun x hx => hodd x (List.mem_cons_of_mem a hx))⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxa := hsd.1 x hx
    have ha1 := hodd a (List.mem_cons_self ..)
    have hx1 := hodd x (List.mem_cons_of_mem a hx)
    omega

private theorem odd_half_sum {l : List Nat} (hodd : ∀ x ∈ l, x % 2 = 1) :
    2 * (l.map (fun o => (o - 1) / 2)).sum + l.length = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha1 := hodd a (List.mem_cons_self ..)
    have iht := ih (fun x hx => hodd x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private theorem odd_half_back {l : List Nat} (hodd : ∀ x ∈ l, x % 2 = 1) :
    (l.map (fun o => (o - 1) / 2)).map (fun a => 2 * a + 1) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha1 := hodd a (List.mem_cons_self ..)
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by omega, ih (fun x hx => hodd x (List.mem_cons_of_mem a hx))⟩

private theorem filter_not_even_eq_odd (l : List Nat) :
    l.filter (fun x => !(x % 2 == 0)) = l.filter (fun x => x % 2 == 1) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter]
    have : (!(a % 2 == 0)) = (a % 2 == 1) := by
      have : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    rw [this]; cases a % 2 == 1 <;> simp [ih]

/-- Upper bound `qOdEuA (2 * m + 1) ≤ fOd m`. -/
private theorem part2_od_upper (m : Nat) : qOdEuA (2 * m + 1) ≤ fOd m := by
  let cell (i r : Nat) : List (Nat × Nat × List Nat) :=
    let N := i + 1
    if eOd N r ≤ m then (weakDecLists N (m - eOd N r)).map (fun y => (i, r, y)) else []
  let dom : List (Nat × Nat × List Nat) :=
    (List.range (m + 1)).flatMap (fun i =>
      (List.range (i / 2 + 1)).flatMap (fun r => cell i r))
  have hdom_len : dom.length = fOd m := by
    have hcell : ∀ i r, (cell i r).length = pLeShift (i + 1) m (eOd (i + 1) r) := by
      intro i r; simp only [cell, pLeShift]; split <;> simp [weakDecLists_length]
    simp only [dom, fOd, length_flatMap_range]
    apply sumUpTo_congr
    intro i _
    have hdiv : ((i + 1) - 1) / 2 = i / 2 := by omega
    rw [hdiv]
    apply sumUpTo_congr
    intro r _
    exact hcell i r
  let f : List Nat → Nat × Nat × List Nat := fun l =>
    let odds := l.filter (fun x => x % 2 == 1)
    let evens := l.filter (fun x => x % 2 == 0)
    let u := odds.length
    let r := (u - 1) / 2
    let N := l.length
    let y := evens.map (fun e => e / 2 - (u + 1)) ++ subStair (odds.map (fun o => (o - 1) / 2))
    (N - 1, r, y)
  let g : Nat × Nat × List Nat → Option (List Nat) := fun ⟨i, r, y⟩ =>
    let N := i + 1
    let u := 2 * r + 1
    let s := N - u
    let yE := y.take s
    let yO := y.drop s
    some (yE.map (fun v => 2 * (v + u + 1)) ++ (addStair yO).map (fun a => 2 * a + 1))
  have hle := card_le_of_left_inv f g (nodup_filter_of_nodup (p := isOdEuA) (nodup_allPartitionsGe2 (2 * m + 1)))
    (ys := dom) ?_ ?_
  · rw [hdom_len] at hle; exact hle
  · intro l hl
    rw [List.mem_filter, mem_allPartitionsGe2] at hl
    rcases hl with ⟨⟨hni, hge2, hsum⟩, hodA⟩
    simp only [isOdEuA, isOdEuBW, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq] at hodA
    rcases hodA with ⟨⟨hdist_odd, hcross_oe⟩, ⟨o_wit, ho_wit_mem, ho_wit_odd⟩⟩
    let odds := l.filter (fun x => x % 2 == 1)
    let evens := l.filter (fun x => x % 2 == 0)
    let u := odds.length
    let r := (u - 1) / 2
    let N := l.length
    have hodd_all : ∀ x ∈ odds, x % 2 = 1 ∧ 3 ≤ x := by
      intro x hx
      have hx' := List.mem_filter.1 hx
      have h2 := hge2 x hx'.1
      have h1 : x % 2 = 1 := by simpa using hx'.2
      exact ⟨h1, by omega⟩
    have heven_all : ∀ x ∈ evens, x % 2 = 0 ∧ 2 ≤ x := by
      intro x hx
      have hx' := List.mem_filter.1 hx
      have h2 := hge2 x hx'.1
      have h0 : x % 2 = 0 := by simpa using hx'.2
      exact ⟨h0, h2⟩
    have hsum_split : odds.sum + evens.sum = 2 * m + 1 := by
      have hsf : odds.sum + evens.sum = l.sum := sum_filter_even_odd l
      omega
    have hu_odd : u = 2 * r + 1 := by
      have hev_par : evens.sum % 2 = 0 := even_sum_parity (fun x hx => (heven_all x hx).1)
      have hod_par : odds.sum % 2 = odds.length % 2 := odd_sum_parity (fun x hx => (hodd_all x hx).1)
      omega
    have hl_split : l = evens ++ odds := by
      have h1 := split_append_of_gt (p := fun x => x % 2 == 0) hni (by
        intro x hx hpx y hy hpy
        have hy1 : y % 2 = 1 := by simp at hpy; omega
        exact hcross_oe y (List.mem_filter.2 ⟨hy, by simp [hy1]⟩) x (List.mem_filter.2 ⟨hx, hpx⟩))
      rw [filter_not_even_eq_odd] at h1
      exact h1
    have hlen_split : N = evens.length + u := by
      have := congrArg List.length hl_split
      simp only [List.length_append] at this
      exact this
    have hni_odds : isNonIncreasing odds = true := filter_nonInc hni
    have hni_evens : isNonIncreasing evens = true := filter_nonInc hni
    have hsd_odd : isStrictDec odds = true := isStrictDec_of_nonInc_distinct hni_odds hdist_odd
    have h_odd_half_sd : isStrictDec (odds.map (fun o => (o - 1) / 2)) = true :=
      odd_half_strictDec hsd_odd (fun x hx => (hodd_all x hx).1)
    have h_odd_half_pos : ∀ x ∈ odds.map (fun o => (o - 1) / 2), 1 ≤ x := by
      intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨o, ho, rfl⟩
      have := (hodd_all o ho).2; omega
    have h_odd_ne : odds ≠ [] := by
      intro h; have : o_wit ∈ odds := List.mem_filter.2 ⟨ho_wit_mem, ho_wit_odd⟩
      rw [h] at this; cases this
    cases hodd_cons : odds with
    | nil => exact absurd hodd_cons h_odd_ne
    | cons o0 ot =>
      have ho0_ge : u ≤ (o0 - 1) / 2 := by
        have hsd0 : isStrictDec (((o0 - 1) / 2) :: ot.map (fun o => (o - 1) / 2)) = true := by
          simpa [hodd_cons] using h_odd_half_sd
        have hpos0 : ∀ x ∈ ((o0 - 1) / 2) :: ot.map (fun o => (o - 1) / 2), 1 ≤ x := by
          simpa [hodd_cons] using h_odd_half_pos
        have := head_ge_length_of_strictDec hsd0 hpos0
        simp only [List.length_map] at this
        have hu_eq : u = ot.length + 1 := by simp [u, hodd_cons]
        omega
      have h_ev_ge_o0 : ∀ e ∈ evens, (o0 - 1) / 2 + 1 ≤ e / 2 := by
        intro e he
        have ho0_mem : o0 ∈ odds := by rw [hodd_cons]; exact List.mem_cons_self ..
        have hoe : o0 < e := hcross_oe o0 ho0_mem e he
        have ho0_1 := (hodd_all o0 ho0_mem).1
        have he_0 := (heven_all e he).1
        omega
      have h_ev_ge_u1 : ∀ e ∈ evens, e % 2 = 0 ∧ 2 * (u + 1) ≤ e := by
        intro e he
        have h0 := (heven_all e he).1
        have hge := h_ev_ge_o0 e he
        omega
      have h_ev_sum := even_shift_sum (u + 1) h_ev_ge_u1
      have h_odd_sum := odd_half_sum (fun x hx => (hodd_all x hx).1)
      have h_odd_stair_sum : (subStair (odds.map (fun o => (o - 1) / 2))).sum + tri u =
          (odds.map (fun o => (o - 1) / 2)).sum := by
        have := subStair_sum h_odd_half_sd h_odd_half_pos
        simpa [List.length_map, u] using this
      have hni_yE := even_shift_nonInc (u + 1) hni_evens
      have hni_yO := subStair_nonInc h_odd_half_sd h_odd_half_pos
      have hcross_y : ∀ x ∈ evens.map (fun e => e / 2 - (u + 1)),
          ∀ z ∈ subStair (odds.map (fun o => (o - 1) / 2)), z ≤ x := by
        intro x hx z hz
        rw [List.mem_map] at hx
        rcases hx with ⟨e, he, rfl⟩
        have hzo : z ≤ (o0 - 1) / 2 - u := by
          have hhead : subStair (odds.map (fun o => (o - 1) / 2)) =
              ((o0 - 1) / 2 - u) :: subStair (ot.map (fun o => (o - 1) / 2)) := by
            have hu_eq : u = ot.length + 1 := by simp [u, hodd_cons]
            simp [hodd_cons, subStair, List.length_map, hu_eq]
          rw [hhead] at hni_yO hz
          rw [isNonIncreasing_cons_iff] at hni_yO
          rcases List.mem_cons.1 hz with rfl | hz
          · exact Nat.le_refl _
          · exact hni_yO.1 z hz
        have he_ge := h_ev_ge_o0 e he
        omega
      have heOd_eq : eOd N r = tri u + evens.length * (u + 1) + r := by
        simp only [eOd]
        have hs_eq : N - u = evens.length := by omega
        rw [← hu_odd, hs_eq]
      have hmul_ev : 2 * (u + 1) * evens.length = 2 * (evens.length * (u + 1)) := by
        rw [Nat.mul_assoc, Nat.mul_comm (u + 1) evens.length]
      have heOd_le : eOd N r ≤ m := by omega
      have hN_le : N - 1 < m + 1 := by
        have := eOd_ge_N_sub_one (N := N) (r := r) (by omega) (by omega)
        omega
      have hr_lt : r < (N - 1) / 2 + 1 := by omega
      simp only [dom, List.mem_flatMap, List.mem_range]
      refine ⟨N - 1, hN_le, r, hr_lt, ?_⟩
      have hN1 : (N - 1) + 1 = N := by omega
      simp only [cell, hN1, heOd_le, ↓reduceIte, List.mem_map]
      refine ⟨(f l).2.2, ?_, rfl⟩
      rw [mem_weakDecLists]
      refine ⟨?_, isNonIncreasing_append_iff.2 ⟨hni_yE, hni_yO, hcross_y⟩, ?_⟩
      · change (evens.map (fun e => e / 2 - (u + 1)) ++ subStair (odds.map (fun o => (o - 1) / 2))).length = N
        simp only [List.length_append, List.length_map, subStair_length]; omega
      · change (evens.map (fun e => e / 2 - (u + 1)) ++ subStair (odds.map (fun o => (o - 1) / 2))).sum = m - eOd N r
        simp only [List.sum_append]; omega
  · intro l hl
    rw [List.mem_filter, mem_allPartitionsGe2] at hl
    rcases hl with ⟨⟨hni, hge2, hsum⟩, hodA⟩
    simp only [isOdEuA, isOdEuBW, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq] at hodA
    rcases hodA with ⟨⟨hdist_odd, hcross_oe⟩, ⟨o_wit, ho_wit_mem, ho_wit_odd⟩⟩
    let odds := l.filter (fun x => x % 2 == 1)
    let evens := l.filter (fun x => x % 2 == 0)
    let u := odds.length
    let r := (u - 1) / 2
    let N := l.length
    have hodd_all : ∀ x ∈ odds, x % 2 = 1 ∧ 3 ≤ x := by
      intro x hx
      have hx' := List.mem_filter.1 hx
      have h2 := hge2 x hx'.1
      have h1 : x % 2 = 1 := by simpa using hx'.2
      exact ⟨h1, by omega⟩
    have heven_all : ∀ x ∈ evens, x % 2 = 0 ∧ 2 ≤ x := by
      intro x hx
      have hx' := List.mem_filter.1 hx
      have h2 := hge2 x hx'.1
      have h0 : x % 2 = 0 := by simpa using hx'.2
      exact ⟨h0, h2⟩
    have hsum_split : odds.sum + evens.sum = 2 * m + 1 := by
      have hsf : odds.sum + evens.sum = l.sum := sum_filter_even_odd l
      omega
    have hu_odd : u = 2 * r + 1 := by
      have hev_par : evens.sum % 2 = 0 := even_sum_parity (fun x hx => (heven_all x hx).1)
      have hod_par : odds.sum % 2 = odds.length % 2 := odd_sum_parity (fun x hx => (hodd_all x hx).1)
      omega
    have hl_split : l = evens ++ odds := by
      have h1 := split_append_of_gt (p := fun x => x % 2 == 0) hni (by
        intro x hx hpx y hy hpy
        have hy1 : y % 2 = 1 := by simp at hpy; omega
        exact hcross_oe y (List.mem_filter.2 ⟨hy, by simp [hy1]⟩) x (List.mem_filter.2 ⟨hx, hpx⟩))
      rw [filter_not_even_eq_odd] at h1
      exact h1
    have hlen_split : N = evens.length + u := by
      have := congrArg List.length hl_split
      simp only [List.length_append] at this
      exact this
    have hN1 : (N - 1) + 1 = N := by omega
    have hs_eq : N - u = evens.length := by omega
    have hni_odds : isNonIncreasing odds = true := filter_nonInc hni
    have hsd_odd : isStrictDec odds = true := isStrictDec_of_nonInc_distinct hni_odds hdist_odd
    have h_odd_half_sd : isStrictDec (odds.map (fun o => (o - 1) / 2)) = true :=
      odd_half_strictDec hsd_odd (fun x hx => (hodd_all x hx).1)
    have h_odd_half_pos : ∀ x ∈ odds.map (fun o => (o - 1) / 2), 1 ≤ x := by
      intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨o, ho, rfl⟩
      have := (hodd_all o ho).2; omega
    have h_ev_ge_u1 : ∀ e ∈ evens, e % 2 = 0 ∧ 2 * (u + 1) ≤ e := by
      have h_odd_ne : odds ≠ [] := by
        intro h; have : o_wit ∈ odds := List.mem_filter.2 ⟨ho_wit_mem, ho_wit_odd⟩
        rw [h] at this; cases this
      cases hodd_cons : odds with
      | nil => exact absurd hodd_cons h_odd_ne
      | cons o0 ot =>
        have ho0_ge : u ≤ (o0 - 1) / 2 := by
          have hsd0 : isStrictDec (((o0 - 1) / 2) :: ot.map (fun o => (o - 1) / 2)) = true := by
            simpa [hodd_cons] using h_odd_half_sd
          have hpos0 : ∀ x ∈ ((o0 - 1) / 2) :: ot.map (fun o => (o - 1) / 2), 1 ≤ x := by
            simpa [hodd_cons] using h_odd_half_pos
          have := head_ge_length_of_strictDec hsd0 hpos0
          simp only [List.length_map] at this
          have hu_eq : u = ot.length + 1 := by simp [u, hodd_cons]
          omega
        intro e he
        have ho0_mem : o0 ∈ odds := by rw [hodd_cons]; exact List.mem_cons_self ..
        have hoe : o0 < e := hcross_oe o0 ho0_mem e he
        have ho0_1 := (hodd_all o0 ho0_mem).1
        have he_0 := (heven_all e he).1
        exact ⟨he_0, by omega⟩
    change g (N - 1, r, evens.map (fun e => e / 2 - (u + 1)) ++ subStair (odds.map (fun o => (o - 1) / 2))) = some l
    simp only [g, hN1, ← hu_odd, hs_eq, Option.some.injEq]
    have hlen_m : (evens.map (fun e => e / 2 - (u + 1))).length = evens.length := by simp
    have htake : (evens.map (fun e => e / 2 - (u + 1)) ++ subStair (odds.map (fun o => (o - 1) / 2))).take evens.length =
        evens.map (fun e => e / 2 - (u + 1)) := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop : (evens.map (fun e => e / 2 - (u + 1)) ++ subStair (odds.map (fun o => (o - 1) / 2))).drop evens.length =
        subStair (odds.map (fun o => (o - 1) / 2)) := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
    rw [htake, hdrop, hl_split]
    congr 1
    · have hfn : (fun v => 2 * (v + u + 1)) = (fun v => 2 * (v + (u + 1))) := by
        funext v; omega
      rw [hfn]
      exact even_shift_back (u + 1) h_ev_ge_u1
    · rw [addStair_subStair h_odd_half_sd h_odd_half_pos]
      exact odd_half_back (fun x hx => (hodd_all x hx).1)

private theorem double_strictDec {l : List Nat} (hsd : isStrictDec l = true) :
    isStrictDec (l.map (2 * ·)) = true := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [isStrictDec_cons_iff] at hsd
    simp only [List.map_cons, isStrictDec_cons_iff, List.mem_map]
    refine ⟨?_, ih hsd.2⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hsd.1 x hx; omega

private theorem odd_shift_up_nonInc (t : Nat) {l : List Nat} (hni : isNonIncreasing l = true) :
    isNonIncreasing (l.map (fun v => 2 * (v + t) + 1)) = true := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [isNonIncreasing_cons_iff] at hni
    simp only [List.map_cons, isNonIncreasing_cons_iff, List.mem_map]
    refine ⟨?_, ih hni.2⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hni.1 x hx; omega

/-- Lower bound `fEd m ≤ qEdOuA (2 * m + 1)`. -/
private theorem part2_ed_lower (m : Nat) : fEd m ≤ qEdOuA (2 * m + 1) := by
  let cell (i k : Nat) : List (Nat × Nat × List Nat) :=
    let N := i + 2
    if eEd N k ≤ m then (weakDecLists N (m - eEd N k)).map (fun y => (i, k, y)) else []
  let dom : List (Nat × Nat × List Nat) :=
    (List.range m).flatMap (fun i =>
      (List.range (i / 2 + 1)).flatMap (fun k => cell i k))
  have hdom_len : dom.length = fEd m := by
    have hcell : ∀ i k, (cell i k).length = pLeShift (i + 2) m (eEd (i + 2) k) := by
      intro i k; simp only [cell, pLeShift]; split <;> simp [weakDecLists_length]
    simp only [dom, fEd, length_flatMap_range]
    apply sumUpTo_congr
    intro i _
    have hdiv : ((i + 2) - 2) / 2 = i / 2 := by omega
    rw [hdiv]
    apply sumUpTo_congr
    intro k _
    exact hcell i k
  have hdom_nd : dom.Nodup := by
    have hcell_nd : ∀ i k, (cell i k).Nodup := by
      intro i k; simp only [cell]
      split
      · exact nodup_map_of_inj (nodup_weakDecLists _ _) (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)
      · simp
    have hinner_nd : ∀ i n, ((List.range n).flatMap (fun k => cell i k)).Nodup := by
      intro i n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, nodup_append_iff]
        refine ⟨ih, by simpa using hcell_nd i n, ?_⟩
        intro p hp1 hp2
        rw [List.mem_flatMap] at hp1 hp2
        rcases hp1 with ⟨k₁, hk₁, h1⟩
        rcases hp2 with ⟨k₂, hk₂, h2⟩
        rw [List.mem_range] at hk₁
        rw [List.mem_singleton] at hk₂
        simp only [cell] at h1 h2
        split at h1
        · split at h2
          · rw [List.mem_map] at h1 h2
            rcases h1 with ⟨y₁, _, rfl⟩
            rcases h2 with ⟨y₂, _, heq⟩
            have := (Prod.mk.inj (Prod.mk.inj heq).2).1
            omega
          · cases h2
        · cases h1
    have houter_nd : ∀ n, ((List.range n).flatMap (fun i =>
        (List.range (i / 2 + 1)).flatMap (fun k => cell i k))).Nodup := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.flatMap_append, nodup_append_iff]
        refine ⟨ih, by simpa using hinner_nd n (n / 2 + 1), ?_⟩
        intro p hp1 hp2
        rw [List.mem_flatMap] at hp1 hp2
        rcases hp1 with ⟨i₁, hi₁, h1⟩
        rcases hp2 with ⟨i₂, hi₂, h2⟩
        rw [List.mem_range] at hi₁
        rw [List.mem_singleton] at hi₂
        rw [List.mem_flatMap] at h1 h2
        rcases h1 with ⟨k₁, _, h1⟩
        rcases h2 with ⟨k₂, _, h2⟩
        simp only [cell] at h1 h2
        split at h1
        · split at h2
          · rw [List.mem_map] at h1 h2
            rcases h1 with ⟨y₁, _, rfl⟩
            rcases h2 with ⟨y₂, _, heq⟩
            have := (Prod.mk.inj heq).1
            omega
          · cases h2
        · cases h1
    exact houter_nd m
  let f : Nat × Nat × List Nat → List Nat := fun ⟨i, k, y⟩ =>
    let N := i + 2
    let t := N - (2 * k + 1)
    let yO := y.take (2 * k + 1)
    let yE := y.drop (2 * k + 1)
    yO.map (fun v => 2 * (v + t) + 1) ++ (addStair yE).map (2 * ·)
  let g : List Nat → Option (Nat × Nat × List Nat) := fun l =>
    let odds := l.filter (fun x => x % 2 == 1)
    let evens := l.filter (fun x => x % 2 == 0)
    let t := evens.length
    let k := (odds.length - 1) / 2
    let y := odds.map (fun o => (o - 1) / 2 - t) ++ subStair (evens.map (· / 2))
    some (l.length - 2, k, y)
  have hle := card_le_of_left_inv f g hdom_nd
    (ys := (allPartitionsGe2 (2 * m + 1)).filter isEdOuA) ?_ ?_
  · rw [hdom_len] at hle; exact hle
  · intro p hp
    simp only [dom, List.mem_flatMap, List.mem_range] at hp
    rcases hp with ⟨i, hi, k, hk, hp⟩
    simp only [cell] at hp
    split at hp
    · next heEd_le =>
      rw [List.mem_map] at hp
      rcases hp with ⟨y, hy, rfl⟩
      rw [mem_weakDecLists] at hy
      rcases hy with ⟨hylen, hyni, hysum⟩
      let N := i + 2
      let t := N - (2 * k + 1)
      let yO := y.take (2 * k + 1)
      let yE := y.drop (2 * k + 1)
      have ht_pos : 1 ≤ t := by omega
      have hy_split : y = yO ++ yE := (List.take_append_drop (2 * k + 1) y).symm
      have hyO_len : yO.length = 2 * k + 1 := by simp [yO, hylen]; omega
      have hyE_len : yE.length = t := by simp [yE, hylen]; omega
      have hy_ni_split := isNonIncreasing_append_iff.1 (hy_split ▸ hyni)
      let O := yO.map (fun v => 2 * (v + t) + 1)
      let E := (addStair yE).map (2 * ·)
      have hO_odd : ∀ x ∈ O, x % 2 = 1 ∧ 2 * t + 1 ≤ x := by
        intro x hx; simp only [O, List.mem_map] at hx; rcases hx with ⟨v, _, rfl⟩; omega
      have hE_even : ∀ x ∈ E, x % 2 = 0 ∧ 2 ≤ x := by
        intro x hx; simp only [E, List.mem_map] at hx; rcases hx with ⟨a, ha, rfl⟩
        have := addStair_pos yE a ha; omega
      have hE_sd : isStrictDec E = true := double_strictDec (addStair_strictDec hy_ni_split.2.1)
      have hE_ni : isNonIncreasing E = true := isNonIncreasing_of_strictDec hE_sd
      have hO_ni : isNonIncreasing O = true := odd_shift_up_nonInc t hy_ni_split.1
      have hcross_EO : ∀ e ∈ E, ∀ o ∈ O, e < o := by
        intro e he o ho
        simp only [O, List.mem_map] at ho
        rcases ho with ⟨v, hv, rfl⟩
        simp only [E, List.mem_map] at he
        rcases he with ⟨a, ha, rfl⟩
        -- Since yE is non-empty (t ≥ 1), its head yE0 satisfies a ≤ yE0 + t and yE0 ≤ v!
        have hyE_ne : yE ≠ [] := by intro h; rw [h] at hyE_len; simp at hyE_len; omega
        cases hyE_cons : yE with
        | nil => exact absurd hyE_cons hyE_ne
        | cons b bs =>
          have hbv : b ≤ v := hy_ni_split.2.2 v hv b (by rw [hyE_cons]; exact List.mem_cons_self ..)
          have ha_le : a ≤ b + t := by
            have hsd := addStair_strictDec hy_ni_split.2.1
            have hhead : addStair yE = (b + t) :: addStair bs := by
              have ht_eq : t = bs.length + 1 := by simp [← hyE_len, hyE_cons]
              simp [hyE_cons, addStair, ht_eq]
            rw [hhead] at hsd ha
            rw [isStrictDec_cons_iff] at hsd
            rcases List.mem_cons.1 ha with rfl | ha
            · exact Nat.le_refl _
            · exact Nat.le_of_lt (hsd.1 a ha)
          omega
      have hsum_O : O.sum = 2 * yO.sum + (2 * t + 1) * (2 * k + 1) := by
        have hgen : ∀ l : List Nat, (l.map (fun v => 2 * (v + t) + 1)).sum = 2 * l.sum + (2 * t + 1) * l.length := by
          intro l; induction l with
          | nil => rfl
          | cons a rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
            have hmul : (2 * t + 1) * (rest.length + 1) = (2 * t + 1) * rest.length + (2 * t + 1) :=
              Nat.mul_succ (2 * t + 1) rest.length
            omega
        rw [hgen yO, hyO_len]
      have hsum_E : E.sum = 2 * (yE.sum + tri t) := by
        have hgen : ∀ l : List Nat, (l.map (2 * ·)).sum = 2 * l.sum := by
          intro l; induction l with | nil => rfl | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega
        rw [hgen, addStair_sum, hyE_len]
      have heEd_le' : eEd N k ≤ m := heEd_le
      have hysum' : y.sum = m - eEd N k := hysum
      have hysum_split : yO.sum + yE.sum = m - eEd N k := by
        have := congrArg List.sum hy_split
        simp only [List.sum_append] at this
        omega
      have hmul_tk : (2 * t + 1) * (2 * k + 1) = 2 * ((2 * k + 1) * t + k) + 1 := by
        have h1 : (2 * t + 1) * (2 * k + 1) = 2 * t * (2 * k + 1) + 1 * (2 * k + 1) :=
          Nat.add_mul (2 * t) 1 (2 * k + 1)
        have h2 : 2 * t * (2 * k + 1) = 2 * ((2 * k + 1) * t) := by
          rw [Nat.mul_assoc, Nat.mul_comm t (2 * k + 1)]
        omega
      have hF_O : (O ++ E).filter (fun x => x % 2 == 1) = O := by
        rw [List.filter_append]
        rw [filter_eq_self_of_all (fun x hx => by have := (hO_odd x hx).1; simp [this])]
        rw [filter_eq_nil_of_none (fun x hx => by have := (hE_even x hx).1; simp [this])]
        simp
      have hF_E : (O ++ E).filter (fun x => x % 2 == 0) = E := by
        rw [List.filter_append]
        rw [filter_eq_nil_of_none (fun x hx => by have := (hO_odd x hx).1; simp [this])]
        rw [filter_eq_self_of_all (fun x hx => by have := (hE_even x hx).1; simp [this])]
        simp
      rw [List.mem_filter, mem_allPartitionsGe2]
      change (isNonIncreasing (O ++ E) = true ∧ (∀ x ∈ O ++ E, 2 ≤ x) ∧ (O ++ E).sum = 2 * m + 1) ∧
        isEdOuA (O ++ E) = true
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · exact isNonIncreasing_append_iff.2 ⟨hO_ni, hE_ni, fun x hx z hz => Nat.le_of_lt (hcross_EO z hz x hx)⟩
      · intro x hx; rw [List.mem_append] at hx
        rcases hx with hx | hx
        · have := (hO_odd x hx).2; omega
        · exact (hE_even x hx).2
      · simp only [List.sum_append, hsum_O, hsum_E, hmul_tk]
        have heEd_def : eEd N k = tri t + (2 * k + 1) * t + k := rfl
        omega
      · simp only [isEdOuA, isEdOuBW, hF_O, hF_E, Bool.and_eq_true, List.all_eq_true,
          List.any_eq_true, decide_eq_true_eq]
        refine ⟨⟨isDistinct_of_strictDec hE_sd, fun e he o ho => hcross_EO e he o ho⟩, ?_⟩
        have hE_ne : E ≠ [] := by
          intro h
          have hlenE : E.length = t := by simp [E, addStair_length, hyE_len]
          rw [h] at hlenE; simp at hlenE; omega
        cases hE_cons : E with
        | nil => exact absurd hE_cons hE_ne
        | cons e0 et =>
          refine ⟨e0, List.mem_append_right O (List.mem_cons_self ..), ?_⟩
          have := (hE_even e0 (by rw [hE_cons]; exact List.mem_cons_self ..)).1
          simp [this]
    · cases hp
  · intro p hp
    simp only [dom, List.mem_flatMap, List.mem_range] at hp
    rcases hp with ⟨i, hi, k, hk, hp⟩
    simp only [cell] at hp
    split at hp
    · rw [List.mem_map] at hp
      rcases hp with ⟨y, hy, rfl⟩
      rw [mem_weakDecLists] at hy
      rcases hy with ⟨hylen, hyni, hysum⟩
      let N := i + 2
      let t := N - (2 * k + 1)
      let yO := y.take (2 * k + 1)
      let yE := y.drop (2 * k + 1)
      let O := yO.map (fun v => 2 * (v + t) + 1)
      let E := (addStair yE).map (2 * ·)
      have hyO_len : yO.length = 2 * k + 1 := by simp [yO, hylen]; omega
      have hyE_len : yE.length = t := by simp [yE, hylen]; omega
      have hF_O : (O ++ E).filter (fun x => x % 2 == 1) = O := by
        rw [List.filter_append]
        rw [filter_eq_self_of_all (fun x hx => by simp only [O, List.mem_map] at hx; rcases hx with ⟨v, _, rfl⟩; simp)]
        rw [filter_eq_nil_of_none (fun x hx => by simp only [E, List.mem_map] at hx; rcases hx with ⟨a, _, rfl⟩; simp)]
        simp
      have hF_E : (O ++ E).filter (fun x => x % 2 == 0) = E := by
        rw [List.filter_append]
        rw [filter_eq_nil_of_none (fun x hx => by simp only [O, List.mem_map] at hx; rcases hx with ⟨v, _, rfl⟩; simp)]
        rw [filter_eq_self_of_all (fun x hx => by simp only [E, List.mem_map] at hx; rcases hx with ⟨a, _, rfl⟩; simp)]
        simp
      have hO_len : O.length = 2 * k + 1 := by simp [O, hyO_len]
      have hE_len : E.length = t := by simp [E, addStair_length, hyE_len]
      have hlen_OE : (O ++ E).length - 2 = i := by simp [hO_len, hE_len]; omega
      have hk_rec : (O.length - 1) / 2 = k := by omega
      have hO_back : O.map (fun o => (o - 1) / 2 - t) = yO := by
        have hgen : ∀ l : List Nat, (l.map (fun v => 2 * (v + t) + 1)).map (fun o => (o - 1) / 2 - t) = l := by
          intro l; induction l with
          | nil => rfl
          | cons v vs ih => simp only [List.map_cons, List.cons.injEq]; exact ⟨by omega, ih⟩
        exact hgen yO
      have hE_back : subStair (E.map (· / 2)) = yE := by
        have hgen : ∀ l : List Nat, (l.map (2 * ·)).map (· / 2) = l := by
          intro l; induction l with
          | nil => rfl
          | cons a as ih => simp only [List.map_cons, List.cons.injEq]; exact ⟨by omega, ih⟩
        rw [hgen (addStair yE), subStair_addStair]
      have hy_rejoin : yO ++ yE = y := List.take_append_drop (2 * k + 1) y
      change g (O ++ E) = some (i, k, y)
      simp only [g, hF_O, hF_E, hE_len, hlen_OE, hk_rec, hO_back, hE_back, hy_rejoin]
    · cases hp

end Part2Reduction

/-! ## Section 5a: Term-by-term dominance for `r ≥ 1` and exact `pLe 4` cubic bounds -/

section Part2Algebra

private theorem eOd_zero (N : Nat) (hN : 1 ≤ N) : eOd N 0 = 2 * N - 1 := by
  simp only [eOd, tri]
  omega

private theorem eEd_t_one (j : Nat) (hj : 1 ≤ j) : eEd (2 * j) (j - 1) = 3 * j - 1 := by
  simp only [eEd]
  have ht : 2 * j - (2 * (j - 1) + 1) = 1 := by omega
  rw [ht]
  have htri1 : tri 1 = 1 := rfl
  rw [htri1]
  omega

private theorem eEd_le_eOd_even (j r : Nat) (hr1 : 1 ≤ r) (hrj : r < j) :
    eEd (2 * j) (j - 1 - r) ≤ eOd (2 * j) r := by
  simp only [eEd, eOd]
  have ht : 2 * j - (2 * (j - 1 - r) + 1) = 2 * r + 1 := by omega
  rw [ht]
  have h1 : (2 * (j - 1 - r) + 1) * (2 * r + 1) + (j - 1 - r) ≤
      (2 * j - (2 * r + 1)) * (2 * r + 1 + 1) + r := by
    have ha : 2 * (j - 1 - r) + 1 = 2 * j - (2 * r + 1) := by omega
    rw [ha]
    have hmul : (2 * j - (2 * r + 1)) * (2 * r + 1) + (2 * j - (2 * r + 1)) =
        (2 * j - (2 * r + 1)) * (2 * r + 1 + 1) := (Nat.mul_succ _ _).symm
    omega
  omega

private theorem eEd_le_eOd_odd (j r : Nat) (hr1 : 1 ≤ r) (hrj : r ≤ j) :
    eEd (2 * j + 1) (j - r) ≤ eOd (2 * j + 1) r := by
  simp only [eEd, eOd]
  have ht : 2 * j + 1 - (2 * (j - r) + 1) = 2 * r := by omega
  rw [ht]
  have htri : tri (2 * r + 1) = tri (2 * r) + (2 * r + 1) := tri_succ (2 * r)
  rw [htri]
  have hmul1 : (2 * (j - r) + 1) * (2 * r) = (2 * j + 1 - (2 * r + 1)) * (2 * r) + 2 * r := by
    have hsub : 2 * (j - r) + 1 = (2 * j + 1 - (2 * r + 1)) + 1 := by omega
    rw [hsub, Nat.add_mul, Nat.one_mul]
  have hmul2 : (2 * j + 1 - (2 * r + 1)) * (2 * r + 1 + 1) =
      (2 * j + 1 - (2 * r + 1)) * (2 * r) + (2 * j + 1 - (2 * r + 1)) * 2 := by
    exact Nat.mul_add _ (2 * r) 2
  rw [hmul1, hmul2]
  omega

private theorem pLe_two (s : Nat) : pLe 2 s = s / 2 + 1 := by
  induction s using Nat.strongRecOn with
  | _ s ih =>
    rw [pLe_succ, pLe_one]
    by_cases h : 2 ≤ s
    · simp only [h, ↓reduceIte]
      have h2 := ih (s - 2) (by omega)
      change pLe 2 (s - 2) = (s - 2) / 2 + 1 at h2
      change 1 + pLe 2 (s - 2) = s / 2 + 1
      omega
    · simp only [h, ↓reduceIte]; omega

private theorem pLe_three_step (s : Nat) : pLe 3 (s + 2) ≥ pLe 3 s + 1 := by
  have h1 : pLe 3 (s + 2) = pLe 2 (s + 2) + (if 3 ≤ s + 2 then pLe 3 (s + 2 - 3) else 0) := pLe_succ 2 (s + 2)
  have h2 : pLe 3 s = pLe 2 s + (if 3 ≤ s then pLe 3 (s - 3) else 0) := pLe_succ 2 s
  rw [h1, h2, pLe_two, pLe_two]
  have hmono : (if 3 ≤ s then pLe 3 (s - 3) else 0) ≤ (if 3 ≤ s + 2 then pLe 3 (s + 2 - 3) else 0) := by
    split
    · next hs =>
      have hs2 : 3 ≤ s + 2 := by omega
      simp only [hs2, ↓reduceIte]
      exact pLe_mono_right 3 (s - 3) (s + 2 - 3) (by omega) (by omega)
    · exact Nat.zero_le _
  omega

private theorem pLeShift_three_strict (m : Nat) (hm : 5 ≤ m) :
    pLeShift 3 m 7 + 1 ≤ pLeShift 3 m 5 := by
  simp only [pLeShift, hm, ↓reduceIte]
  by_cases h7 : 7 ≤ m
  · simp only [h7, ↓reduceIte]
    have heq : m - 5 = (m - 7) + 2 := by omega
    rw [heq]
    exact pLe_three_step (m - 7)
  · simp only [h7, ↓reduceIte]
    have h0 : 1 ≤ pLe 3 (m - 5) := by
      have := pLe_mono_right 3 0 (m - 5) (by omega) (Nat.zero_le _)
      exact this
    omega

/-- Splitting `sumUpTo` into its `0`-th term and the rest. -/
private theorem sumUpTo_succ_left (n : Nat) (f : Nat → Nat) :
    sumUpTo (n + 1) f = f 0 + sumUpTo n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih =>
    change sumUpTo (n + 1) f + f (n + 1) = f 0 + (sumUpTo n (fun i => f (i + 1)) + f (n + 1))
    rw [ih]; omega

/-- Splitting `sumUpTo` over `2 * q` into even and odd indices. -/
private theorem sumUpTo_even_odd (q : Nat) (f : Nat → Nat) :
    sumUpTo (2 * q) f = sumUpTo q (fun j => f (2 * j)) + sumUpTo q (fun j => f (2 * j + 1)) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h2 : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
    rw [h2]
    simp only [sumUpTo, ih]
    omega

/-- Reversing `sumUpTo n f`. -/
private theorem sumUpTo_rev (n : Nat) (f : Nat → Nat) :
    sumUpTo n f = sumUpTo n (fun i => f (n - 1 - i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sumUpTo_succ_left]
    simp only [sumUpTo]
    have h0 : n + 1 - 1 - n = 0 := by omega
    rw [h0]
    have htail : sumUpTo n (fun i => f (n + 1 - 1 - i)) = sumUpTo n (fun i => f (n - 1 - i + 1)) := by
      apply sumUpTo_congr; intro i hi
      have : n + 1 - 1 - i = n - 1 - i + 1 := by omega
      rw [this]
    rw [htail, ← ih (fun i => f (i + 1))]
    omega

/-- Key reduction for Part 2: for all `m ≥ 5`, if the `r = 0` sum is dominated by the `t = 1` sum
    (at `M = m + 1`), then `fOd m < fEd m`. -/
private theorem fOd_lt_fEd_of_main (m : Nat) (hm : 5 ≤ m)
    (hmain : sumUpTo (m + 1) (fun i => pLeShift (i + 1) (m + 1) (2 * (i + 1))) ≤
             sumUpTo ((m + 1) / 2) (fun i => pLeShift (2 * (i + 1)) (m + 1) (3 * (i + 1)))) :
    fOd m < fEd m := by
  -- 1. Split fOd m into r = 0 and r ≥ 1
  have hfOd_split : fOd m =
      sumUpTo (m + 1) (fun i => pLeShift (i + 1) (m + 1) (2 * (i + 1))) +
      sumUpTo (m + 1) (fun i =>
        let N := i + 1
        sumUpTo ((N - 1) / 2) (fun r => pLeShift N m (eOd N (r + 1)))) := by
    simp only [fOd, ← sumUpTo_add]
    apply sumUpTo_congr
    intro i _
    rw [sumUpTo_succ_left]
    congr 1
    rw [eOd_zero (i + 1) (by omega)]
    simp only [pLeShift]
    by_cases h : 2 * (i + 1) - 1 ≤ m
    · have h' : 2 * (i + 1) ≤ m + 1 := by omega
      have hsub : m - (2 * (i + 1) - 1) = m + 1 - 2 * (i + 1) := by omega
      simp [h, h', hsub]
    · have h' : ¬ (2 * (i + 1) ≤ m + 1) := by omega
      simp [h, h']
  -- 2. Split fEd m into t = 1 (even N = 2*(j+1), k = j) and t ≥ 2!
  -- Actually pair each i in fOd's r ≥ 1 sum with i - 1 in fEd!
  -- Notice in fOd's r ≥ 1 sum, i = 0 (N = 1) has (1 - 1)/2 = 0, so it contributes 0!
  -- For i = idx + 1 (N = idx + 2, idx < m):
  --   fOd's r ≥ 1 inner sum has ((idx + 1) / 2) terms: r = 0..(idx+1)/2 - 1 (representing r+1)
  --   fEd's idx-th term (N = idx + 2) has (idx / 2 + 1) terms: k = 0..idx/2!
  --     - If idx = 2*j (even, N = 2*j + 2):
  --         fEd has k = 0..j (j + 1 terms): k = j is t = 1 (`pLeShift (2*(j+1)) (m+1) (3*(j+1))`),
  --         and k = 0..j-1 (j terms) dominate fOd's r = 1..j (j terms)!
  --     - If idx = 2*j + 1 (odd, N = 2*j + 3):
  --         fEd has k = 0..j (j + 1 terms), which dominate fOd's r = 1..j+1 (j + 1 terms)!
  --         And at idx = 1 (N = 3, j = 0), fEd has k = 0 (eEd 3 0 = 5) vs fOd r = 1 (eOd 3 1 = 7), strict +1!
  have hfOd_r1 : sumUpTo (m + 1) (fun i =>
      let N := i + 1
      sumUpTo ((N - 1) / 2) (fun r => pLeShift N m (eOd N (r + 1)))) =
      sumUpTo m (fun idx =>
        sumUpTo ((idx + 1) / 2) (fun r => pLeShift (idx + 2) m (eOd (idx + 2) (r + 1)))) := by
    rw [sumUpTo_succ_left]
    have h0 : sumUpTo ((1 - 1) / 2) (fun r => pLeShift 1 m (eOd 1 (r + 1))) = 0 := rfl
    rw [h0, Nat.zero_add]
    apply sumUpTo_congr
    intro idx _
    dsimp only
    have hdiv : (idx + 1 + 1 - 1) / 2 = (idx + 1) / 2 := by omega
    rw [hdiv]
  -- Define for each idx < m the t = 1 contribution in fEd:
  let t1Term (idx : Nat) : Nat :=
    if idx % 2 == 0 then
      let j := idx / 2 + 1
      pLeShift (2 * j) (m + 1) (3 * j)
    else 0
  have ht1_sum : sumUpTo m t1Term =
      sumUpTo ((m + 1) / 2) (fun i => pLeShift (2 * (i + 1)) (m + 1) (3 * (i + 1))) := by
    have hgen : ∀ n, sumUpTo n t1Term =
        sumUpTo ((n + 1) / 2) (fun i => pLeShift (2 * (i + 1)) (m + 1) (3 * (i + 1))) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [sumUpTo, ih]
        by_cases hpar : n % 2 = 0
        · have hdiv : (n + 1 + 1) / 2 = (n + 1) / 2 + 1 := by omega
          have hidx : (n + 1) / 2 = n / 2 := by omega
          rw [hdiv]
          simp only [sumUpTo, t1Term, hpar, beq_self_eq_true, ↓reduceIte, hidx]
        · have hdiv : (n + 1 + 1) / 2 = (n + 1) / 2 := by omega
          have hbf : (n % 2 == 0) = false := by simp [hpar]
          rw [hdiv]
          simp only [t1Term, hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact hgen m
  -- Now prove per-idx dominance: for idx < m,
  --   fOd_r1(idx) + t1Term(idx) + (if idx == 1 then 1 else 0) ≤ fEd_term(idx)
  have hper : ∀ idx < m,
      sumUpTo ((idx + 1) / 2) (fun r => pLeShift (idx + 2) m (eOd (idx + 2) (r + 1))) +
      t1Term idx + (if idx == 1 then 1 else 0) ≤
      sumUpTo (idx / 2 + 1) (fun k => pLeShift (idx + 2) m (eEd (idx + 2) k)) := by
    intro idx _
    by_cases hpar : idx % 2 = 0
    · -- Even idx = 2 * q, N = 2 * (q + 1)
      let q := idx / 2
      have hidx : idx = 2 * q := by omega
      have hN : idx + 2 = 2 * (q + 1) := by omega
      have hdiv1 : (idx + 1) / 2 = q := by omega
      have hne1 : (idx == 1) = false := by simp; omega
      simp only [t1Term, hpar, beq_self_eq_true, ↓reduceIte, hne1, Bool.false_eq_true, Nat.add_zero]
      rw [hdiv1]
      change sumUpTo q (fun r => pLeShift (idx + 2) m (eOd (idx + 2) (r + 1))) +
          pLeShift (2 * (q + 1)) (m + 1) (3 * (q + 1)) ≤
          sumUpTo (q + 1) (fun k => pLeShift (idx + 2) m (eEd (idx + 2) k))
      simp only [sumUpTo]
      -- k = q term of RHS equals t1Term
      have hlast : pLeShift (2 * (q + 1)) (m + 1) (3 * (q + 1)) =
          pLeShift (idx + 2) m (eEd (idx + 2) q) := by
        rw [hN]
        have heq := eEd_t_one (q + 1) (by omega)
        simp only [Nat.add_sub_cancel] at heq
        rw [heq]
        simp only [pLeShift]
        by_cases h : 3 * (q + 1) ≤ m + 1
        · have h' : 3 * (q + 1) - 1 ≤ m := by omega
          have hsub : m + 1 - 3 * (q + 1) = m - (3 * (q + 1) - 1) := by omega
          simp [h, h', hsub]
        · have h' : ¬ (3 * (q + 1) - 1 ≤ m) := by omega
          simp [h, h']
      rw [hlast]
      -- Remaining q terms: reverse RHS sumUpTo q so r pairs with q - 1 - r
      have hrev := sumUpTo_rev q (fun k => pLeShift (idx + 2) m (eEd (idx + 2) k))
      rw [hrev]
      have hle : sumUpTo q (fun r => pLeShift (idx + 2) m (eOd (idx + 2) (r + 1))) ≤
          sumUpTo q (fun r => pLeShift (idx + 2) m (eEd (idx + 2) (q - 1 - r))) := by
        apply sumUpTo_le
        intro r hr
        rw [hN]
        apply pLeShift_anti (by omega)
        have := eEd_le_eOd_even (q + 1) (r + 1) (by omega) (by omega)
        have hsub : q + 1 - 1 - (r + 1) = q - 1 - r := by omega
        rw [hsub] at this
        exact this
      omega
    · -- Odd idx = 2 * q + 1, N = 2 * (q + 1) + 1
      let q := idx / 2
      have hidx : idx = 2 * q + 1 := by omega
      have hN : idx + 2 = 2 * (q + 1) + 1 := by omega
      have hdiv1 : (idx + 1) / 2 = q + 1 := by omega
      have hbf : (idx % 2 == 0) = false := by simp [hpar]
      simp only [t1Term, hbf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [hdiv1]
      by_cases h1 : idx = 1
      · subst h1
        have h12 : (1 : Nat) / 2 = 0 := rfl
        have hq0 : q = 0 := rfl
        simp only [hq0, h12, beq_self_eq_true, ↓reduceIte, sumUpTo, Nat.zero_add]
        have he1 : eOd 3 1 = 7 := rfl
        have he2 : eEd 3 0 = 5 := rfl
        change pLeShift 3 m (eOd 3 1) + 1 ≤ pLeShift 3 m (eEd 3 0)
        rw [he1, he2]
        exact pLeShift_three_strict m hm
      · have hne1 : (idx == 1) = false := by simp [h1]
        simp only [hne1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hrev := sumUpTo_rev (q + 1) (fun k => pLeShift (idx + 2) m (eEd (idx + 2) k))
        rw [hrev]
        apply sumUpTo_le
        intro r hr
        rw [hN]
        apply pLeShift_anti (by omega)
        have := eEd_le_eOd_odd (q + 1) (r + 1) (by omega) (by omega)
        have hsub : q + 1 - (r + 1) = q + 1 - 1 - r := by omega
        rw [hsub] at this
        exact this
  -- Sum hper over idx = 0..m-1!
  have hsum_per :
      sumUpTo m (fun idx =>
        sumUpTo ((idx + 1) / 2) (fun r => pLeShift (idx + 2) m (eOd (idx + 2) (r + 1))) +
        t1Term idx + (if idx == 1 then 1 else 0)) ≤ fEd m := by
    simp only [fEd]
    apply sumUpTo_le
    intro idx hidx
    have hdiv : (idx + 2 - 2) / 2 = idx / 2 := by omega
    rw [hdiv]
    exact hper idx hidx
  have h1_in_sum : sumUpTo m (fun idx => if idx == 1 then 1 else 0) = 1 := by
    have hgen : ∀ n, 2 ≤ n → sumUpTo n (fun idx => if idx == 1 then 1 else 0) = 1 := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases h2 : n = 1
        · subst h2; rfl
        · simp only [sumUpTo]
          have hne : (n == 1) = false := by simp [h2]
          rw [ih (by omega)]; simp [hne]
    exact hgen m (by omega)
  rw [sumUpTo_add, sumUpTo_add, h1_in_sum, ht1_sum] at hsum_per
  rw [hfOd_split, hfOd_r1]
  omega

/-! ### Exact `pLe 3` and `pLe 4` formulas and cubic bounds -/

def rem3 (r : Nat) : Nat :=
  match r with
  | 0 => 12
  | 1 => 5
  | 2 => 8
  | 3 => 9
  | 4 => 8
  | _ => 5

private theorem pLe_three_formula (s : Nat) :
    12 * pLe 3 s = s * s + 6 * s + rem3 (s % 6) := by
  induction s using Nat.strongRecOn with
  | _ s ih =>
    match s with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | s + 3 =>
      rw [pLe_succ, pLe_two]
      have hge : 3 ≤ s + 3 := by omega
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel]
      have ihs := ih s (by omega)
      have hmod : (s + 3) % 6 = (s % 6 + 3) % 6 := by omega
      have hrem : 12 * ((s + 3) / 2 + 1) + rem3 (s % 6) = 6 * s + 27 + rem3 ((s + 3) % 6) := by
        have hlt : s % 6 < 6 := Nat.mod_lt s (by omega)
        have hdiv : (s + 3) / 2 = 3 * (s / 6) + (s % 6 + 3) / 2 := by omega
        have hs_eq : s = 6 * (s / 6) + s % 6 := (Nat.div_add_mod s 6).symm
        rw [hmod, hdiv]
        -- Case split on s % 6 ∈ {0..5}
        match hm6 : s % 6 with
        | 0 => simp [rem3]; omega
        | 1 => simp [rem3]; omega
        | 2 => simp [rem3]; omega
        | 3 => simp [rem3]; omega
        | 4 => simp [rem3]; omega
        | 5 => simp [rem3]; omega
        | _ + 6 => omega
      have hsq : (s + 3) * (s + 3) = s * s + 6 * s + 9 := by
        have h1 : (s + 3) * (s + 3) = (s + 3) * s + (s + 3) * 3 := Nat.mul_add (s + 3) s 3
        have h2 : (s + 3) * s = s * s + 3 * s := Nat.add_mul s 3 s
        omega
      have h3eq : pLe (2 + 1) s = pLe 3 s := rfl
      rw [h3eq]
      omega

def rem4 (r : Nat) : Nat :=
  match r with
  | 0 => 288
  | 1 => 130
  | 2 => 152
  | 3 => 162
  | 4 => 256
  | 5 => 98
  | 6 => 216
  | 7 => 130
  | 8 => 224
  | 9 => 162
  | 10 => 184
  | _ => 98

private theorem pLe_four_formula (s : Nat) :
    288 * pLe 4 s = 2 * s * s * s + 30 * s * s + (if s % 2 == 0 then 144 else 126) * s + rem4 (s % 12) := by
  induction s using Nat.strongRecOn with
  | _ s ih =>
    match s with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | s + 4 =>
      have hstep : pLe 4 (s + 4) = pLe 3 (s + 4) + pLe 4 s := by
        have := pLe_succ 3 (s + 4)
        have hge : 4 ≤ s + 4 := by omega
        simpa [hge] using this
      rw [hstep]
      have ihs := ih s (by omega)
      have h3 := pLe_three_formula (s + 4)
      have hpar : (s + 4) % 2 = s % 2 := by omega
      have hmod12 : (s + 4) % 12 = (s % 12 + 4) % 12 := by omega
      have hmod6 : (s + 4) % 6 = (s % 12 + 4) % 6 := by omega
      have h288 : 288 * (pLe 3 (s + 4) + pLe 4 s) = 24 * (12 * pLe 3 (s + 4)) + 288 * pLe 4 s := by omega
      rw [h288, h3, ihs, hpar]
      clear ih ihs h3 hstep h288
      have hsq : (s + 4) * (s + 4) = s * s + 8 * s + 16 := by
        have h1 := Nat.mul_add (s + 4) s 4; have h2 := Nat.add_mul s 4 s; omega
      have hcube : 2 * (s + 4) * (s + 4) * (s + 4) = 2 * s * s * s + 24 * (s * s) + 96 * s + 128 := by
        have h1 : (s + 4) * (s + 4) * (s + 4) = (s * s + 8 * s + 16) * (s + 4) := by rw [hsq]
        have h2 := Nat.mul_add (s * s + 8 * s + 16) s 4
        have h3' := Nat.add_mul (s * s + 8 * s) 16 s
        have h4 := Nat.add_mul (s * s) (8 * s) s
        have h5 : 8 * s * s = 8 * (s * s) := Nat.mul_assoc 8 s s
        have h6 : 2 * (s + 4) * (s + 4) * (s + 4) = 2 * ((s + 4) * (s + 4) * (s + 4)) := by
          rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (s + 4)]
        have h7 : 2 * s * s * s = 2 * (s * s * s) := by rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc s]
        rw [h6, h1, h2, h3', h4, h5, h7]
        omega
      have h30 : 30 * (s + 4) * (s + 4) = 30 * (s * s) + 240 * s + 480 := by
        have h1 : 30 * (s + 4) * (s + 4) = 30 * ((s + 4) * (s + 4)) := Nat.mul_assoc 30 _ _
        rw [h1, hsq, Nat.mul_add, Nat.mul_add]; omega
      have h30s : 30 * s * s = 30 * (s * s) := Nat.mul_assoc 30 s s
      have hrem : 24 * rem3 ((s + 4) % 6) + rem4 (s % 12) =
          (if s % 2 == 0 then 224 else 152) + rem4 ((s + 4) % 12) := by
        have hlt : s % 12 < 12 := Nat.mod_lt s (by omega)
        have hpar12 : s % 2 = (s % 12) % 2 := by omega
        rw [hmod6, hmod12, hpar12]
        match hm12 : s % 12 with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl
        | 4 => rfl
        | 5 => rfl
        | 6 => rfl
        | 7 => rfl
        | 8 => rfl
        | 9 => rfl
        | 10 => rfl
        | 11 => rfl
        | _ + 12 => omega
      rw [hcube, h30, h30s, hsq]
      by_cases hp : s % 2 = 0
      · simp only [hp, beq_self_eq_true, ↓reduceIte] at hrem ⊢
        omega
      · have hbf : (s % 2 == 0) = false := by simp [hp]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hrem ⊢
        omega

/-- Lower and upper cubic bounds on `288 * pLe 4 s`. -/
def L4 (s : Nat) : Nat := 2 * s * s * s + 30 * s * s + 126 * s + 72
def U4 (s : Nat) : Nat := 2 * s * s * s + 30 * s * s + 144 * s + 288

private theorem pLe_four_bounds (s : Nat) : L4 s ≤ 288 * pLe 4 s ∧ 288 * pLe 4 s ≤ U4 s := by
  rw [pLe_four_formula]
  have hrem_bounds : 72 ≤ rem4 (s % 12) ∧ rem4 (s % 12) ≤ 288 := by
    have hlt : s % 12 < 12 := Nat.mod_lt s (by omega)
    match hm : s % 12 with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | 4 => decide
    | 5 => decide
    | 6 => decide
    | 7 => decide
    | 8 => decide
    | 9 => decide
    | 10 => decide
    | 11 => decide
    | _ + 12 => omega
  simp only [L4, U4]
  split <;> omega

end Part2Algebra

/-! ## Section 5b: Tail dominance (`j ≥ 11`) and elementary `pLe` polynomial bounds -/

section TailAndBounds

private theorem sq_abc (a b c t u : Nat) :
    (a * t + b * u + c) * (a * t + b * u + c) =
    (a * a) * (t * t) + (2 * a * b) * (t * u) + (b * b) * (u * u) +
    (2 * a * c) * t + (2 * b * c) * u + c * c := by
  have h1 : a * t * (a * t) = a * a * (t * t) := by ac_rfl
  have h2 : a * t * (b * u) = a * b * (t * u) := by ac_rfl
  have h3 : b * u * (a * t) = a * b * (t * u) := by ac_rfl
  have h4 : b * u * (b * u) = b * b * (u * u) := by ac_rfl
  have h5 : a * t * c = a * c * t := by ac_rfl
  have h6 : c * (a * t) = a * c * t := by ac_rfl
  have h7 : b * u * c = b * c * u := by ac_rfl
  have h8 : c * (b * u) = b * c * u := by ac_rfl
  have h9 : 2 * a * b * (t * u) = a * b * (t * u) + a * b * (t * u) := by
    rw [Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.two_mul]
  have h10 : 2 * a * c * t = a * c * t + a * c * t := by
    rw [Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.two_mul]
  have h11 : 2 * b * c * u = b * c * u + b * c * u := by
    rw [Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.two_mul]
  simp only [Nat.add_mul, Nat.mul_add, h1, h2, h3, h4, h5, h6, h7, h8]
  omega

private theorem cub_abc (a b c t u : Nat) :
    (a * t + b * u + c) * (a * t + b * u + c) * (a * t + b * u + c) =
    (a * a * a) * (t * t * t) + (3 * a * a * b) * (t * t * u) +
    (3 * a * b * b) * (t * u * u) + (b * b * b) * (u * u * u) +
    (3 * a * a * c) * (t * t) + (6 * a * b * c) * (t * u) + (3 * b * b * c) * (u * u) +
    (3 * a * c * c) * t + (3 * b * c * c) * u + c * c * c := by
  rw [sq_abc]
  simp only [Nat.add_mul, Nat.mul_add]
  have e1 : a * a * (t * t) * (a * t) = a * a * a * (t * t * t) := by ac_rfl
  have e2 : 2 * a * b * (t * u) * (a * t) = 2 * (a * a * b * (t * t * u)) := by ac_rfl
  have e3 : b * b * (u * u) * (a * t) = a * b * b * (t * u * u) := by ac_rfl
  have e4 : 2 * a * c * t * (a * t) = 2 * (a * a * c * (t * t)) := by ac_rfl
  have e5 : 2 * b * c * u * (a * t) = 2 * (a * b * c * (t * u)) := by ac_rfl
  have e6 : c * c * (a * t) = a * c * c * t := by ac_rfl
  have e7 : a * a * (t * t) * (b * u) = a * a * b * (t * t * u) := by ac_rfl
  have e8 : 2 * a * b * (t * u) * (b * u) = 2 * (a * b * b * (t * u * u)) := by ac_rfl
  have e9 : b * b * (u * u) * (b * u) = b * b * b * (u * u * u) := by ac_rfl
  have e10 : 2 * a * c * t * (b * u) = 2 * (a * b * c * (t * u)) := by ac_rfl
  have e11 : 2 * b * c * u * (b * u) = 2 * (b * b * c * (u * u)) := by ac_rfl
  have e12 : c * c * (b * u) = b * c * c * u := by ac_rfl
  have e13 : a * a * (t * t) * c = a * a * c * (t * t) := by ac_rfl
  have e14 : 2 * a * b * (t * u) * c = 2 * (a * b * c * (t * u)) := by ac_rfl
  have e15 : b * b * (u * u) * c = b * b * c * (u * u) := by ac_rfl
  have e16 : 2 * a * c * t * c = 2 * (a * c * c * t) := by ac_rfl
  have e17 : 2 * b * c * u * c = 2 * (b * c * c * u) := by ac_rfl
  have f1 : 3 * a * a * b * (t * t * u) = 3 * (a * a * b * (t * t * u)) := by ac_rfl
  have f2 : 3 * a * b * b * (t * u * u) = 3 * (a * b * b * (t * u * u)) := by ac_rfl
  have f3 : 3 * a * a * c * (t * t) = 3 * (a * a * c * (t * t)) := by ac_rfl
  have f4 : 6 * a * b * c * (t * u) = 6 * (a * b * c * (t * u)) := by ac_rfl
  have f5 : 3 * b * b * c * (u * u) = 3 * (b * b * c * (u * u)) := by ac_rfl
  have f6 : 3 * a * c * c * t = 3 * (a * c * c * t) := by ac_rfl
  have f7 : 3 * b * c * c * u = 3 * (b * c * c * u) := by ac_rfl
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17,
      f1, f2, f3, f4, f5, f6, f7]
  omega

private theorem four_L4 (x : Nat) :
    4 * L4 x = (2 * x) * (2 * x) * (2 * x) + 30 * ((2 * x) * (2 * x)) + 252 * (2 * x) + 288 := by
  simp only [L4]
  have h1 : 2 * x * (2 * x) = 4 * (x * x) := by
    have : 2 * x * (2 * x) = (2 * 2) * (x * x) := by ac_rfl
    exact this
  have h2 : 2 * x * (2 * x) * (2 * x) = 8 * (x * x * x) := by
    have : 2 * x * (2 * x) * (2 * x) = (2 * 2 * 2) * (x * x * x) := by ac_rfl
    exact this
  have h3 : 4 * (2 * x * x * x) = 8 * (x * x * x) := by
    have : 4 * (2 * x * x * x) = (4 * 2) * (x * x * x) := by ac_rfl
    exact this
  have h4 : 4 * (30 * x * x) = 120 * (x * x) := by
    have : 4 * (30 * x * x) = (4 * 30) * (x * x) := by ac_rfl
    exact this
  have h5 : 30 * (4 * (x * x)) = 120 * (x * x) := by
    have : 30 * (4 * (x * x)) = (30 * 4) * (x * x) := by ac_rfl
    exact this
  rw [h2, h1, h5, Nat.mul_add, Nat.mul_add, Nat.mul_add, h3, h4]
  omega

private theorem four_U4 (x : Nat) :
    4 * U4 x = (2 * x) * (2 * x) * (2 * x) + 30 * ((2 * x) * (2 * x)) + 288 * (2 * x) + 1152 := by
  simp only [U4]
  have h1 : 2 * x * (2 * x) = 4 * (x * x) := by
    have : 2 * x * (2 * x) = (2 * 2) * (x * x) := by ac_rfl
    exact this
  have h2 : 2 * x * (2 * x) * (2 * x) = 8 * (x * x * x) := by
    have : 2 * x * (2 * x) * (2 * x) = (2 * 2 * 2) * (x * x * x) := by ac_rfl
    exact this
  have h3 : 4 * (2 * x * x * x) = 8 * (x * x * x) := by
    have : 4 * (2 * x * x * x) = (4 * 2) * (x * x * x) := by ac_rfl
    exact this
  have h4 : 4 * (30 * x * x) = 120 * (x * x) := by
    have : 4 * (30 * x * x) = (4 * 30) * (x * x) := by ac_rfl
    exact this
  have h5 : 30 * (4 * (x * x)) = 120 * (x * x) := by
    have : 30 * (4 * (x * x)) = (30 * 4) * (x * x) := by ac_rfl
    exact this
  rw [h2, h1, h5, Nat.mul_add, Nat.mul_add, Nat.mul_add, h3, h4]
  omega

set_option maxRecDepth 2000 in
private theorem interval3_ineq (t u : Nat) (h18 : 18 ≤ t + u) :
    (2 * t + 0 * u + 4) * (2 * t + 0 * u + 4) * (2 * t + 0 * u + 4) +
      30 * ((2 * t + 0 * u + 4) * (2 * t + 0 * u + 4)) + 288 * (2 * t + 4) + 1152 +
    ((2 * t + 0 * u + 0) * (2 * t + 0 * u + 0) * (2 * t + 0 * u + 0) +
      30 * ((2 * t + 0 * u + 0) * (2 * t + 0 * u + 0)) + 288 * (2 * t) + 1152) ≤
    (3 * t + 1 * u + 0) * (3 * t + 1 * u + 0) * (3 * t + 1 * u + 0) +
      30 * ((3 * t + 1 * u + 0) * (3 * t + 1 * u + 0)) + 252 * (3 * t + u) + 288 := by
  rw [cub_abc 2 0 4 t u, cub_abc 2 0 0 t u, cub_abc 3 1 0 t u,
      sq_abc 2 0 4 t u, sq_abc 2 0 0 t u, sq_abc 3 1 0 t u]
  have hb1 : 5832 ≤ (1 * t + 1 * u + 0) * (1 * t + 1 * u + 0) * (1 * t + 1 * u + 0) := by
    have heq : 1 * t + 1 * u + 0 = t + u := by omega
    rw [heq]
    have hsq := Nat.mul_le_mul h18 h18
    have hcb := Nat.mul_le_mul hsq h18
    omega
  rw [cub_abc 1 1 0 t u] at hb1
  have hb2 : 324 * t ≤ t * ((1 * t + 1 * u + 0) * (1 * t + 1 * u + 0)) := by
    have heq : 1 * t + 1 * u + 0 = t + u := by omega
    rw [heq]
    have hsq : 324 ≤ (t + u) * (t + u) := by have := Nat.mul_le_mul h18 h18; omega
    have := Nat.mul_le_mul_left t hsq
    omega
  rw [sq_abc 1 1 0 t u] at hb2
  have hb2' : 324 * t ≤ t * t * t + 2 * (t * t * u) + t * u * u := by
    have e1 : t * (t * t) = t * t * t := by ac_rfl
    have e2 : t * (2 * (t * u)) = 2 * (t * t * u) := by ac_rfl
    have e3 : t * (u * u) = t * u * u := by ac_rfl
    simp only [Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_add, e1, e2, e3] at hb2
    exact hb2
  have hb3 : 18 * (t * t) ≤ t * t * t + t * t * u := by
    have := Nat.mul_le_mul_left (t * t) h18
    rw [Nat.mul_add] at this
    omega
  clear hb2
  simp only [Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at hb1 hb2' hb3 ⊢
  generalize t * t * t = m1 at hb1 hb2' hb3 ⊢
  generalize t * t * u = m2 at hb1 hb2' hb3 ⊢
  generalize t * u * u = m3 at hb1 hb2' hb3 ⊢
  generalize u * u * u = m4 at hb1 hb2' hb3 ⊢
  generalize t * t = m5 at hb1 hb2' hb3 ⊢
  generalize t * u = m6 at hb1 hb2' hb3 ⊢
  generalize u * u = m7 at hb1 hb2' hb3 ⊢
  have hcomb : 3712 + 972 * t + 18 * m5 ≤ 11 * m1 + 27 * m2 + 9 * m3 + m4 := by omega
  clear hb1 hb2' hb3 h18
  refine Nat.le_trans ?_ (Nat.le_trans (show 16 * m1 + 288 * m5 + 1728 * t + 4000 ≤
      27 * m1 + 27 * m2 + 9 * m3 + m4 + 270 * m5 + 180 * m6 + 30 * m7 + 756 * t + 252 * u + 288 by omega) ?_)
  · clear hcomb; omega
  · clear hcomb; omega

private theorem interval4a_ineq (k d : Nat) (hd : d ≤ 2) :
    U4 (2 * k + 21 + d) + U4 (2 * k + 19 + d) ≤ L4 (3 * k + 28 + d) + 72 := by
  have hstep : ∀ a c : Nat,
      2 * (a * k + 0 * 0 + c) * (a * k + 0 * 0 + c) * (a * k + 0 * 0 + c) =
      2 * ((a * k + 0 * 0 + c) * (a * k + 0 * 0 + c) * (a * k + 0 * 0 + c)) := fun a c => by ac_rfl
  have hstep2 : ∀ a c : Nat,
      30 * (a * k + 0 * 0 + c) * (a * k + 0 * 0 + c) =
      30 * ((a * k + 0 * 0 + c) * (a * k + 0 * 0 + c)) := fun a c => by ac_rfl
  have hgo : ∀ c1 c2 c3 : Nat,
      c1 = 21 + d → c2 = 19 + d → c3 = 28 + d →
      U4 (2 * k + 0 * 0 + c1) + U4 (2 * k + 0 * 0 + c2) ≤ L4 (3 * k + 0 * 0 + c3) + 72 := by
    intro c1 c2 c3 hc1 hc2 hc3
    simp only [U4, L4, hstep, hstep2]
    rw [cub_abc 2 0 c1 k 0, cub_abc 2 0 c2 k 0, cub_abc 3 0 c3 k 0,
        sq_abc 2 0 c1 k 0, sq_abc 2 0 c2 k 0, sq_abc 3 0 c3 k 0]
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    match d with
    | 0 | 1 | 2 => subst hc1 hc2 hc3; omega
    | _ + 3 => omega
  have e1 : 2 * k + 21 + d = 2 * k + 0 * 0 + (21 + d) := by omega
  have e2 : 2 * k + 19 + d = 2 * k + 0 * 0 + (19 + d) := by omega
  have e3 : 3 * k + 28 + d = 3 * k + 0 * 0 + (28 + d) := by omega
  rw [e1, e2, e3]
  exact hgo (21 + d) (19 + d) (28 + d) rfl rfl rfl

set_option maxRecDepth 2000 in
private theorem interval4b_ineq (t u : Nat) (hS22 : 22 ≤ t + u) :
    (4 * t + 2 * u + 12) * (4 * t + 2 * u + 12) * (4 * t + 2 * u + 12) +
      30 * ((4 * t + 2 * u + 12) * (4 * t + 2 * u + 12)) + 288 * (4 * t + 2 * u + 12) + 1152 +
    ((4 * t + 2 * u + 8) * (4 * t + 2 * u + 8) * (4 * t + 2 * u + 8) +
      30 * ((4 * t + 2 * u + 8) * (4 * t + 2 * u + 8)) + 288 * (4 * t + 2 * u + 8) + 1152) ≤
    (5 * t + 3 * u + 8) * (5 * t + 3 * u + 8) * (5 * t + 3 * u + 8) +
      30 * ((5 * t + 3 * u + 8) * (5 * t + 3 * u + 8)) + 252 * (5 * t + 3 * u + 8) + 288 +
    ((2 * t + 0 * u + 6) * (2 * t + 0 * u + 6) * (2 * t + 0 * u + 6) +
      30 * ((2 * t + 0 * u + 6) * (2 * t + 0 * u + 6)) + 252 * (2 * t + 6) + 288) +
    ((2 * t + 0 * u + 4) * (2 * t + 0 * u + 4) * (2 * t + 0 * u + 4) +
      30 * ((2 * t + 0 * u + 4) * (2 * t + 0 * u + 4)) + 252 * (2 * t + 4) + 288) +
    ((2 * t + 0 * u + 0) * (2 * t + 0 * u + 0) * (2 * t + 0 * u + 0) +
      30 * ((2 * t + 0 * u + 0) * (2 * t + 0 * u + 0)) + 252 * (2 * t) + 288) := by
  rw [cub_abc 4 2 12 t u, cub_abc 4 2 8 t u, cub_abc 5 3 8 t u,
      cub_abc 2 0 6 t u, cub_abc 2 0 4 t u, cub_abc 2 0 0 t u,
      sq_abc 4 2 12 t u, sq_abc 4 2 8 t u, sq_abc 5 3 8 t u,
      sq_abc 2 0 6 t u, sq_abc 2 0 4 t u, sq_abc 2 0 0 t u]
  simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  have hquad : 90 * (t * t) + 300 * (t * u) ≤ 108 * (t * t + 2 * (t * u) + u * u) := by
    have ham : 42 * (t * u) ≤ 9 * (t * t) + 49 * (u * u) := by
      by_cases hcmp : 3 * t ≤ 7 * u
      · have hsub : 7 * u = (7 * u - 3 * t) + 3 * t := by omega
        have hexp : ((7 * u - 3 * t) + 3 * t) * ((7 * u - 3 * t) + 3 * t) =
            (7 * u - 3 * t) * (7 * u - 3 * t) + 2 * ((7 * u - 3 * t) * (3 * t)) + (3 * t) * (3 * t) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (3 * t) (7 * u - 3 * t)]; omega
        have hsq1 : (7 * u) * (7 * u) = 49 * (u * u) := by
          have : 7 * u * (7 * u) = (7 * 7) * (u * u) := by ac_rfl
          exact this
        have hsq2 : (3 * t) * (3 * t) = 9 * (t * t) := by
          have : 3 * t * (3 * t) = (3 * 3) * (t * t) := by ac_rfl
          exact this
        have hmul : (7 * u - 3 * t) * (3 * t) + 9 * (t * t) = 21 * (t * u) := by
          rw [← hsq2, ← Nat.add_mul, ← hsub]
          have : 7 * u * (3 * t) = (7 * 3) * (t * u) := by ac_rfl
          exact this
        rw [← hsub, hsq1, hsq2] at hexp
        omega
      · have hsub : 3 * t = (3 * t - 7 * u) + 7 * u := by omega
        have hexp : ((3 * t - 7 * u) + 7 * u) * ((3 * t - 7 * u) + 7 * u) =
            (3 * t - 7 * u) * (3 * t - 7 * u) + 2 * ((3 * t - 7 * u) * (7 * u)) + (7 * u) * (7 * u) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (7 * u) (3 * t - 7 * u)]; omega
        have hsq1 : (7 * u) * (7 * u) = 49 * (u * u) := by
          have : 7 * u * (7 * u) = (7 * 7) * (u * u) := by ac_rfl
          exact this
        have hsq2 : (3 * t) * (3 * t) = 9 * (t * t) := by
          have : 3 * t * (3 * t) = (3 * 3) * (t * t) := by ac_rfl
          exact this
        have hmul : (3 * t - 7 * u) * (7 * u) + 49 * (u * u) = 21 * (t * u) := by
          rw [← hsq1, ← Nat.add_mul, ← hsub]
          have : 3 * t * (7 * u) = (3 * 7) * (t * u) := by ac_rfl
          exact this
        rw [← hsub, hsq1, hsq2] at hexp
        omega
    omega
  have hS_cub : 108 * ((t + u) * (t + u)) + 2028 * (t + u) + 6584 ≤ 11 * ((t + u) * (t + u) * (t + u)) := by
    have s2 : 22 * (t + u) ≤ (t + u) * (t + u) := Nat.mul_le_mul_right (t + u) hS22
    have s3 : 22 * ((t + u) * (t + u)) ≤ (t + u) * (t + u) * (t + u) := by
      have := Nat.mul_le_mul_left ((t + u) * (t + u)) hS22
      rw [Nat.mul_comm ((t + u) * (t + u)) 22] at this; exact this
    omega
  have hS_sq : (t + u) * (t + u) = t * t + 2 * (t * u) + u * u := by
    have := sq_abc 1 1 0 t u
    simpa using this
  have hS_cb : (t + u) * (t + u) * (t + u) = t * t * t + 3 * (t * t * u) + 3 * (t * u * u) + u * u * u := by
    have := cub_abc 1 1 0 t u
    simpa using this
  rw [hS_cb, hS_sq] at hS_cub
  clear hS_sq hS_cb
  generalize t * t * t = m1 at hquad hS_cub ⊢
  generalize t * t * u = m2 at hquad hS_cub ⊢
  generalize t * u * u = m3 at hquad hS_cub ⊢
  generalize u * u * u = m4 at hquad hS_cub ⊢
  generalize t * t = m5 at hquad hS_cub ⊢
  generalize t * u = m6 at hquad hS_cub ⊢
  generalize u * u = m7 at hquad hS_cub ⊢
  have hcomb : 90 * m5 + 300 * m6 + 2028 * t + 2028 * u + 6584 ≤ 11 * m1 + 33 * m2 + 33 * m3 + 11 * m4 := by omega
  clear hquad hS_cub hS22
  refine Nat.le_trans ?_ (Nat.le_trans (show
      128 * m1 + 192 * m2 + 96 * m3 + 16 * m4 + 1920 * m5 + 1920 * m6 + 480 * m7 + 9600 * t + 4800 * u + 16544 ≤
      149 * m1 + 225 * m2 + 135 * m3 + 27 * m4 + 1830 * m5 + 1620 * m6 + 486 * m7 + 7644 * t + 2772 * u + 9960 by omega) ?_)
  · clear hcomb; omega
  · clear hcomb; omega

private theorem interval5_ineq (k t : Nat) :
    U4 (4 * k + 1 * t + 43) + U4 (4 * k + 1 * t + 41) + U4 (0 * k + 1 * t + 0) ≤
    L4 (5 * k + 1 * t + 50) + L4 (2 * k + 1 * t + 22) + L4 (2 * k + 1 * t + 21) + L4 (2 * k + 1 * t + 19) := by
  simp only [U4, L4]
  have h2a : ∀ x, 2 * x * x * x = 2 * (x * x * x) := fun x => by ac_rfl
  have h30a : ∀ x, 30 * x * x = 30 * (x * x) := fun x => by ac_rfl
  rw [h2a, h2a, h2a, h2a, h2a, h2a, h2a, h30a, h30a, h30a, h30a, h30a, h30a, h30a]
  rw [cub_abc 4 1 43 k t, cub_abc 4 1 41 k t, cub_abc 0 1 0 k t,
      cub_abc 5 1 50 k t, cub_abc 2 1 22 k t, cub_abc 2 1 21 k t, cub_abc 2 1 19 k t,
      sq_abc 4 1 43 k t, sq_abc 4 1 41 k t, sq_abc 0 1 0 k t,
      sq_abc 5 1 50 k t, sq_abc 2 1 22 k t, sq_abc 2 1 21 k t, sq_abc 2 1 19 k t]
  simp only [Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
  omega

/-- Non-negativity of `Q_j(x) / (x; x)_4` for all `j ≥ 11` and all `s : Nat`. -/
private theorem qPoly_pLe4_nonneg (j : Nat) (hj : 11 ≤ j) (s : Nat) :
    pLeShift 4 s (j - 4) + pLeShift 4 s (j - 2) + pLeShift 4 s (5 * j - 5) ≤
    pLeShift 4 s 0 + pLeShift 4 s (3 * j - 5) + pLeShift 4 s (3 * j - 4) + pLeShift 4 s (3 * j - 2) := by
  by_cases h1 : s < j - 4
  · simp only [pLeShift]
    have ha : ¬ (j - 4 ≤ s) := by omega
    have hb : ¬ (j - 2 ≤ s) := by omega
    have hc : ¬ (5 * j - 5 ≤ s) := by omega
    simp [ha, hb, hc]
  · by_cases h2 : s < j - 2
    · simp only [pLeShift]
      have ha : j - 4 ≤ s := by omega
      have hb : ¬ (j - 2 ≤ s) := by omega
      have hc : ¬ (5 * j - 5 ≤ s) := by omega
      have h0 : 0 ≤ s := Nat.zero_le s
      simp only [ha, hb, hc, h0, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
      have hmono := pLe_mono_right 4 (s - (j - 4)) s (by omega) (by omega)
      omega
    · suffices h288 :
          288 * pLeShift 4 s (j - 4) + 288 * pLeShift 4 s (j - 2) + 288 * pLeShift 4 s (5 * j - 5) ≤
          288 * pLeShift 4 s 0 + 288 * pLeShift 4 s (3 * j - 5) +
          288 * pLeShift 4 s (3 * j - 4) + 288 * pLeShift 4 s (3 * j - 2) by omega
      have hU : ∀ e, e ≤ s → 288 * pLeShift 4 s e ≤ U4 (s - e) := by
        intro e he; simp only [pLeShift, he, ↓reduceIte]; exact (pLe_four_bounds (s - e)).2
      have hL : ∀ e, e ≤ s → L4 (s - e) ≤ 288 * pLeShift 4 s e := by
        intro e he; simp only [pLeShift, he, ↓reduceIte]; exact (pLe_four_bounds (s - e)).1
      have hZ : ∀ e, ¬ (e ≤ s) → 288 * pLeShift 4 s e = 0 := by
        intro e he; simp only [pLeShift, he, ↓reduceIte, Nat.mul_zero]
      have hL0 : L4 s ≤ 288 * pLeShift 4 s 0 := by
        have := hL 0 (Nat.zero_le s); simpa using this
      have hU1 := hU (j - 4) (by omega)
      have hU2 := hU (j - 2) (by omega)
      by_cases h3 : s ≤ 3 * j - 6
      · rw [hZ (5 * j - 5) (by omega)]
        let t := s - (j - 2)
        let u := (3 * j - 6) - s
        have h4ineq : 4 * U4 (s - (j - 4)) + 4 * U4 (s - (j - 2)) ≤ 4 * L4 s := by
          rw [four_U4, four_U4, four_L4]
          have h2s : 2 * s = 3 * t + 1 * u + 0 := by omega
          have h2a : 2 * (s - (j - 4)) = 2 * t + 0 * u + 4 := by omega
          have h2b : 2 * (s - (j - 2)) = 2 * t + 0 * u + 0 := by omega
          have h2a' : 2 * t + 4 = 2 * (s - (j - 4)) := by omega
          have h2b' : 2 * t = 2 * (s - (j - 2)) := by omega
          have h2s' : 3 * t + u = 2 * s := by omega
          have hmain := interval3_ineq t u (by omega)
          rw [← h2a, ← h2b, ← h2s, h2a', h2b', h2s'] at hmain
          exact hmain
        omega
      · have hL3 := hL (3 * j - 5) (by omega)
        by_cases h4a : s ≤ 3 * j - 3
        · rw [hZ (5 * j - 5) (by omega)]
          have hL3_0 : 72 ≤ L4 (s - (3 * j - 5)) := by simp only [L4]; omega
          let k := j - 11
          let d := s - (3 * j - 5)
          have hmain := interval4a_ineq k d (by omega)
          have e1 : 2 * k + 21 + d = s - (j - 4) := by omega
          have e2 : 2 * k + 19 + d = s - (j - 2) := by omega
          have e3 : 3 * k + 28 + d = s := by omega
          rw [e1, e2, e3] at hmain
          omega
        · have hL4 := hL (3 * j - 4) (by omega)
          have hL5 := hL (3 * j - 2) (by omega)
          by_cases h4b : s ≤ 5 * j - 6
          · rw [hZ (5 * j - 5) (by omega)]
            by_cases hj12 : j ≤ 12
            · have hdec : (List.range 60).all (fun x =>
                  if (3 * 11 - 2 ≤ x && x ≤ 5 * 11 - 6) then
                    decide (U4 (x - (11 - 4)) + U4 (x - (11 - 2)) ≤
                      L4 x + L4 (x - (3 * 11 - 5)) + L4 (x - (3 * 11 - 4)) + L4 (x - (3 * 11 - 2)))
                  else true) = true ∧
                (List.range 60).all (fun x =>
                  if (3 * 12 - 2 ≤ x && x ≤ 5 * 12 - 6) then
                    decide (U4 (x - (12 - 4)) + U4 (x - (12 - 2)) ≤
                      L4 x + L4 (x - (3 * 12 - 5)) + L4 (x - (3 * 12 - 4)) + L4 (x - (3 * 12 - 2)))
                  else true) = true := by decide
              have hj_cases : j = 11 ∨ j = 12 := by omega
              rcases hj_cases with rfl | rfl
              · have hmem : s ∈ List.range 60 := List.mem_range.2 (by omega)
                have hall := List.all_eq_true.1 hdec.1 s hmem
                have hcond : (3 * 11 - 2 ≤ s && s ≤ 5 * 11 - 6) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
                rw [hcond] at hall
                have hineq : U4 (s - (11 - 4)) + U4 (s - (11 - 2)) ≤
                    L4 s + L4 (s - (3 * 11 - 5)) + L4 (s - (3 * 11 - 4)) + L4 (s - (3 * 11 - 2)) := by
                  simpa using hall
                omega
              · have hmem : s ∈ List.range 60 := List.mem_range.2 (by omega)
                have hall := List.all_eq_true.1 hdec.2 s hmem
                have hcond : (3 * 12 - 2 ≤ s && s ≤ 5 * 12 - 6) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
                rw [hcond] at hall
                have hineq : U4 (s - (12 - 4)) + U4 (s - (12 - 2)) ≤
                    L4 s + L4 (s - (3 * 12 - 5)) + L4 (s - (3 * 12 - 4)) + L4 (s - (3 * 12 - 2)) := by
                  simpa using hall
                omega
            · let t := s - (3 * j - 2)
              let u := (5 * j - 6) - s
              have h4ineq : 4 * U4 (s - (j - 4)) + 4 * U4 (s - (j - 2)) ≤
                  4 * L4 s + 4 * L4 (s - (3 * j - 5)) + 4 * L4 (s - (3 * j - 4)) + 4 * L4 (s - (3 * j - 2)) := by
                rw [four_U4, four_U4, four_L4, four_L4, four_L4, four_L4]
                have h2s : 2 * s = 5 * t + 3 * u + 8 := by omega
                have h2u1 : 2 * (s - (j - 4)) = 4 * t + 2 * u + 12 := by omega
                have h2u2 : 2 * (s - (j - 2)) = 4 * t + 2 * u + 8 := by omega
                have h2l1 : 2 * (s - (3 * j - 5)) = 2 * t + 0 * u + 6 := by omega
                have h2l2 : 2 * (s - (3 * j - 4)) = 2 * t + 0 * u + 4 := by omega
                have h2l3 : 2 * (s - (3 * j - 2)) = 2 * t + 0 * u + 0 := by omega
                have h2l1' : 2 * t + 6 = 2 * (s - (3 * j - 5)) := by omega
                have h2l2' : 2 * t + 4 = 2 * (s - (3 * j - 4)) := by omega
                have h2l3' : 2 * t = 2 * (s - (3 * j - 2)) := by omega
                have hmain := interval4b_ineq t u (by omega)
                rw [← h2s, ← h2u1, ← h2u2, ← h2l1, ← h2l2, ← h2l3, h2l1', h2l2', h2l3'] at hmain
                exact hmain
              omega
          · have hU3 := hU (5 * j - 5) (by omega)
            let k := j - 11
            let t := s - (5 * j - 5)
            have hmain := interval5_ineq k t
            have es  : 5 * k + 1 * t + 50 = s := by omega
            have eu1 : 4 * k + 1 * t + 43 = s - (j - 4) := by omega
            have eu2 : 4 * k + 1 * t + 41 = s - (j - 2) := by omega
            have eu3 : 0 * k + 1 * t + 0 = s - (5 * j - 5) := by omega
            have el1 : 2 * k + 1 * t + 22 = s - (3 * j - 5) := by omega
            have el2 : 2 * k + 1 * t + 21 = s - (3 * j - 4) := by omega
            have el3 : 2 * k + 1 * t + 19 = s - (3 * j - 2) := by omega
            rw [es, eu1, eu2, eu3, el1, el2, el3] at hmain
            omega

/-- Linearity & monotonicity of convolving with `1 / (1 - x^k)` (`pLeAux`). -/
private theorem pLeAux_add {k : Nat} (f g : Nat → Nat) :
    ∀ fuel s, pLeAux k (fun x => f x + g x) fuel s = pLeAux k f fuel s + pLeAux k g fuel s := by
  intro fuel
  induction fuel with
  | zero => intro _; rfl
  | succ fuel ih =>
    intro s
    simp only [pLeAux]
    split
    · rw [ih]; omega
    · omega

private theorem pLeAux_mono {k : Nat} {f g : Nat → Nat} (h : ∀ x, f x ≤ g x) :
    ∀ fuel s, pLeAux k f fuel s ≤ pLeAux k g fuel s := by
  intro fuel
  induction fuel with
  | zero => intro _; exact Nat.le_refl 0
  | succ fuel ih =>
    intro s
    simp only [pLeAux]
    have h1 := h s
    split
    · have h2 := ih (s - k); omega
    · omega

private theorem pLeAux_shift {k e : Nat} (hk : 1 ≤ k) (f : Nat → Nat) :
    ∀ fuel s, s < fuel →
      pLeAux k (fun x => if e ≤ x then f (x - e) else 0) fuel s =
      if e ≤ s then pLeAux k f fuel (s - e) else 0 := by
  intro fuel
  induction fuel with
  | zero => intro s h; omega
  | succ fuel ih =>
    intro s hlt
    simp only [pLeAux]
    by_cases he : e ≤ s
    · simp only [he, ↓reduceIte]
      by_cases hks : k ≤ s
      · by_cases hkse : k ≤ s - e
        · have he' : e ≤ s - k := by omega
          have hsub : s - k - e = s - e - k := by omega
          simp only [hks, hkse, ↓reduceIte]
          rw [ih (s - k) (by omega)]
          simp only [he', ↓reduceIte, hsub]
        · have he' : ¬ (e ≤ s - k) := by omega
          simp only [hks, hkse, ↓reduceIte]
          rw [ih (s - k) (by omega)]
          simp only [he', ↓reduceIte]
      · have hkse : ¬ (k ≤ s - e) := by omega
        simp only [hks, hkse, ↓reduceIte]
    · simp only [he, ↓reduceIte, Nat.zero_add]
      split
      · rw [ih (s - k) (by omega)]
        have he' : ¬ (e ≤ s - k) := by omega
        simp [he']
      · rfl

/-- Lift a `pLeShift k` inequality from `k` to `k + 1`. -/
private theorem pLeShift_lift_step {k : Nat} {a₁ a₂ a₃ b₁ b₂ b₃ b₄ : Nat}
    (h : ∀ s, pLeShift k s a₁ + pLeShift k s a₂ + pLeShift k s a₃ ≤
              pLeShift k s b₁ + pLeShift k s b₂ + pLeShift k s b₃ + pLeShift k s b₄) :
    ∀ s, pLeShift (k + 1) s a₁ + pLeShift (k + 1) s a₂ + pLeShift (k + 1) s a₃ ≤
         pLeShift (k + 1) s b₁ + pLeShift (k + 1) s b₂ + pLeShift (k + 1) s b₃ + pLeShift (k + 1) s b₄ := by
  intro s
  have hconv := pLeAux_mono (k := k + 1) h (s + 1) s
  have hsh : ∀ e, pLeAux (k + 1) (fun x => pLeShift k x e) (s + 1) s = pLeShift (k + 1) s e := by
    intro e
    simp only [pLeShift]
    rw [pLeAux_shift (by omega) (pLe k) (s + 1) s (by omega)]
    split
    · next he =>
      simp only [pLe]
      exact pLeAux_eq_of_lt (by omega) (pLe k) (s + 1) (s - e + 1) (s - e) (by omega) (by omega)
    · rfl
  rw [pLeAux_add, pLeAux_add, pLeAux_add, pLeAux_add, pLeAux_add] at hconv
  rw [hsh, hsh, hsh, hsh, hsh, hsh, hsh] at hconv
  exact hconv

/-- Tail dominance for ALL `j ≥ 11` and ALL `M : Nat`:
    `pLeShift (2*j - 2) M (4*j - 4) + pLeShift (2*j - 1) M (4*j - 2) ≤ pLeShift (2*j) M (3*j)`. -/
private theorem tail_dom_step (j : Nat) (hj : 11 ≤ j) (M : Nat) :
    pLeShift (2 * j - 2) M (4 * j - 4) + pLeShift (2 * j - 1) M (4 * j - 2) ≤
    pLeShift (2 * j) M (3 * j) := by
  have h4 : ∀ s, pLeShift 4 s (j - 4) + pLeShift 4 s (j - 2) + pLeShift 4 s (5 * j - 5) ≤
      pLeShift 4 s 0 + pLeShift 4 s (3 * j - 5) + pLeShift 4 s (3 * j - 4) + pLeShift 4 s (3 * j - 2) :=
    qPoly_pLe4_nonneg j hj
  have hlift : ∀ d s,
      pLeShift (4 + d) s (j - 4) + pLeShift (4 + d) s (j - 2) + pLeShift (4 + d) s (5 * j - 5) ≤
      pLeShift (4 + d) s 0 + pLeShift (4 + d) s (3 * j - 5) +
      pLeShift (4 + d) s (3 * j - 4) + pLeShift (4 + d) s (3 * j - 2) := by
    intro d
    induction d with
    | zero => exact h4
    | succ d ih => exact pLeShift_lift_step ih
  by_cases hM : 3 * j ≤ M
  · have h2j := hlift (2 * j - 4) (M - 3 * j)
    have h4d : 4 + (2 * j - 4) = 2 * j := by omega
    rw [h4d] at h2j
    have hsh : ∀ e, pLeShift (2 * j) (M - 3 * j) e = pLeShift (2 * j) M (3 * j + e) := by
      intro e
      simp only [pLeShift]
      by_cases h : e ≤ M - 3 * j
      · have h' : 3 * j + e ≤ M := by omega
        have hsub : M - 3 * j - e = M - (3 * j + e) := by omega
        simp [h, h', hsub]
      · have h' : ¬ (3 * j + e ≤ M) := by omega
        simp [h, h']
    simp only [hsh] at h2j
    have hstep1 : pLeShift (2 * j) M (4 * j - 4) =
        pLeShift (2 * j - 1) M (4 * j - 4) + pLeShift (2 * j) M (6 * j - 4) := by
      have h1 : 2 * j = (2 * j - 1) + 1 := by omega
      have h2 : (4 * j - 4) + (2 * j - 1) + 1 = 6 * j - 4 := by omega
      have hs := pLeShift_succ (2 * j - 1) M (4 * j - 4)
      rw [← h1, h2] at hs; exact hs
    have hstep2 : pLeShift (2 * j - 1) M (4 * j - 4) =
        pLeShift (2 * j - 2) M (4 * j - 4) + pLeShift (2 * j - 1) M (6 * j - 5) := by
      have h1 : 2 * j - 1 = (2 * j - 2) + 1 := by omega
      have h2 : (4 * j - 4) + (2 * j - 2) + 1 = 6 * j - 5 := by omega
      have hs := pLeShift_succ (2 * j - 2) M (4 * j - 4)
      rw [← h1, h2] at hs; exact hs
    have hstep3 : pLeShift (2 * j) M (6 * j - 5) =
        pLeShift (2 * j - 1) M (6 * j - 5) + pLeShift (2 * j) M (8 * j - 5) := by
      have h1 : 2 * j = (2 * j - 1) + 1 := by omega
      have h2 : (6 * j - 5) + (2 * j - 1) + 1 = 8 * j - 5 := by omega
      have hs := pLeShift_succ (2 * j - 1) M (6 * j - 5)
      rw [← h1, h2] at hs; exact hs
    have hstep4 : pLeShift (2 * j) M (4 * j - 2) =
        pLeShift (2 * j - 1) M (4 * j - 2) + pLeShift (2 * j) M (6 * j - 2) := by
      have h1 : 2 * j = (2 * j - 1) + 1 := by omega
      have h2 : (4 * j - 2) + (2 * j - 1) + 1 = 6 * j - 2 := by omega
      have hs := pLeShift_succ (2 * j - 1) M (4 * j - 2)
      rw [← h1, h2] at hs; exact hs
    have e1 : 3 * j + (j - 4) = 4 * j - 4 := by omega
    have e2 : 3 * j + (j - 2) = 4 * j - 2 := by omega
    have e3 : 3 * j + (5 * j - 5) = 8 * j - 5 := by omega
    have e4 : 3 * j + 0 = 3 * j := by omega
    have e5 : 3 * j + (3 * j - 5) = 6 * j - 5 := by omega
    have e6 : 3 * j + (3 * j - 4) = 6 * j - 4 := by omega
    have e7 : 3 * j + (3 * j - 2) = 6 * j - 2 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7] at h2j
    omega
  · simp only [pLeShift]
    have ha : ¬ (4 * j - 4 ≤ M) := by omega
    have hb : ¬ (4 * j - 2 ≤ M) := by omega
    simp [ha, hb]

/-! ### Elementary lower & upper polynomial bounds on `pLe k n` -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem pow_diff_bounds (a d : Nat) : ∀ k, 1 ≤ k →
    k * d * a ^ (k - 1) + a ^ k ≤ (a + d) ^ k ∧
    (a + d) ^ k ≤ k * d * (a + d) ^ (k - 1) + a ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp; omega
    | succ k' =>
      have ⟨hlo, hhi⟩ := ih (by omega)
      simp only [Nat.add_sub_cancel] at hlo hhi ⊢
      have h1 : (a + d) ^ (k' + 2) = (a + d) ^ (k' + 1) * (a + d) := Nat.pow_succ (a + d) (k' + 1)
      have h2 : a ^ (k' + 2) = a ^ (k' + 1) * a := Nat.pow_succ a (k' + 1)
      constructor
      · have hstep1 : ((k' + 1) * d * a ^ k' + a ^ (k' + 1)) * (a + d) ≤ (a + d) ^ (k' + 1) * (a + d) :=
          Nat.mul_le_mul_right (a + d) hlo
        have hstep2 : (k' + 1) * d * a ^ k' * a + a ^ (k' + 1) * a + a ^ (k' + 1) * d ≤
            ((k' + 1) * d * a ^ k' + a ^ (k' + 1)) * (a + d) := by
          rw [Nat.mul_add _ a d, Nat.add_mul _ (a ^ (k' + 1)) a, Nat.add_mul _ (a ^ (k' + 1)) d]; omega
        have heq1 : (k' + 1) * d * a ^ k' * a = (k' + 1) * d * a ^ (k' + 1) := by
          rw [Nat.mul_assoc, Nat.pow_succ]
        have heq2 : a ^ (k' + 1) * d = d * a ^ (k' + 1) := Nat.mul_comm _ d
        have heq3 : (k' + 2) * d * a ^ (k' + 1) = (k' + 1) * d * a ^ (k' + 1) + d * a ^ (k' + 1) := by
          rw [Nat.succ_mul (k' + 1) d, Nat.add_mul]
        rw [h1, h2, heq3]
        omega
      · have hstep1 : (a + d) ^ (k' + 1) * a ≤ ((k' + 1) * d * (a + d) ^ k' + a ^ (k' + 1)) * a :=
          Nat.mul_le_mul_right a hhi
        have hstep2 : (k' + 1) * d * (a + d) ^ k' * a ≤ (k' + 1) * d * (a + d) ^ (k' + 1) := by
          rw [Nat.mul_assoc, Nat.pow_succ]
          exact Nat.mul_le_mul_left ((k' + 1) * d) (Nat.mul_le_mul_left ((a + d) ^ k') (by omega))
        have heq1 : (a + d) ^ (k' + 1) * (a + d) = (a + d) ^ (k' + 1) * a + (a + d) ^ (k' + 1) * d :=
          Nat.mul_add _ a d
        have heq2 : (a + d) ^ (k' + 1) * d = d * (a + d) ^ (k' + 1) := Nat.mul_comm _ d
        have heq3 : (k' + 2) * d * (a + d) ^ (k' + 1) =
            (k' + 1) * d * (a + d) ^ (k' + 1) + d * (a + d) ^ (k' + 1) := by
          rw [Nat.succ_mul (k' + 1) d, Nat.add_mul]
        rw [h1, heq1, heq2, h2, heq3]
        rw [Nat.add_mul] at hstep1
        omega

private theorem fact_pair_step (k : Nat) :
    fact (k + 2) * fact (k + 1) = (k + 1) * (k + 2) * (fact (k + 1) * fact k) := by
  have h1 : fact (k + 2) = (k + 2) * fact (k + 1) := rfl
  have h2 : fact (k + 1) = (k + 1) * fact k := rfl
  rw [h1, h2]
  ac_rfl

/-- Elementary lower bound: `n^(k-1) ≤ pLe k n * (fact k * fact (k - 1))` for all `k ≥ 1`, `n ≥ 0`. -/
private theorem pLe_lower_bound : ∀ k n, 1 ≤ k → n ^ (k - 1) ≤ pLe k n * (fact k * fact (k - 1)) := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    cases k with
    | zero => intro n _; simp [pLe_one, fact]
    | succ k' =>
      intro n _
      induction n using Nat.strongRecOn with
      | _ n ihn =>
        have hstep : pLe (k' + 2) n = pLe (k' + 1) n + if k' + 2 ≤ n then pLe (k' + 2) (n - (k' + 2)) else 0 :=
          pLe_succ (k' + 1) n
        change n ^ (k' + 1) ≤ pLe (k' + 2) n * (fact (k' + 2) * fact (k' + 1))
        rw [hstep]
        have hih_k : n ^ k' ≤ pLe (k' + 1) n * (fact (k' + 1) * fact k') := ih n (by omega)
        have hmul : (k' + 1) * (k' + 2) * n ^ k' ≤
            pLe (k' + 1) n * (fact (k' + 2) * fact (k' + 1)) := by
          rw [fact_pair_step k']
          have h1 : pLe (k' + 1) n * ((k' + 1) * (k' + 2) * (fact (k' + 1) * fact k')) =
              (k' + 1) * (k' + 2) * (pLe (k' + 1) n * (fact (k' + 1) * fact k')) := by ac_rfl
          rw [h1]
          exact Nat.mul_le_mul_left ((k' + 1) * (k' + 2)) hih_k
        by_cases hle : k' + 2 ≤ n
        · simp only [hle, ↓reduceIte, Nat.add_mul]
          have hih_n : (n - (k' + 2)) ^ (k' + 1) ≤ pLe (k' + 2) (n - (k' + 2)) * (fact (k' + 2) * fact (k' + 1)) :=
            ihn (n - (k' + 2)) (by omega)
          have hpd := (pow_diff_bounds (n - (k' + 2)) (k' + 2) (k' + 1) (by omega)).2
          have hadd : n - (k' + 2) + (k' + 2) = n := by omega
          simp only [hadd, Nat.add_sub_cancel] at hpd
          omega
        · simp only [hle, ↓reduceIte, Nat.add_zero]
          have hmul1 : n ^ (k' + 1) ≤ (k' + 1) * (k' + 2) * n ^ k' := by
            rw [Nat.pow_succ, Nat.mul_comm (n ^ k') n]
            have hle' : n ≤ (k' + 1) * (k' + 2) := by
              have : 1 * (k' + 2) ≤ (k' + 1) * (k' + 2) := Nat.mul_le_mul_right (k' + 2) (by omega)
              omega
            exact Nat.mul_le_mul_right (n ^ k') hle'
          omega

/-- Elementary upper bound: `pLe k n * (fact k * fact (k - 1)) ≤ (n + tri k)^(k - 1)` for all `k ≥ 1`, `n ≥ 0`. -/
private theorem pLe_upper_bound : ∀ k n, 1 ≤ k → pLe k n * (fact k * fact (k - 1)) ≤ (n + tri k) ^ (k - 1) := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    cases k with
    | zero => intro n _; simp [pLe_one, fact]
    | succ k' =>
      intro n _
      induction n using Nat.strongRecOn with
      | _ n ihn =>
        have hstep : pLe (k' + 2) n = pLe (k' + 1) n + if k' + 2 ≤ n then pLe (k' + 2) (n - (k' + 2)) else 0 :=
          pLe_succ (k' + 1) n
        change pLe (k' + 2) n * (fact (k' + 2) * fact (k' + 1)) ≤ (n + tri (k' + 2)) ^ (k' + 1)
        rw [hstep]
        have hih_k : pLe (k' + 1) n * (fact (k' + 1) * fact k') ≤ (n + tri (k' + 1)) ^ k' := ih n (by omega)
        have hmul_k : pLe (k' + 1) n * (fact (k' + 2) * fact (k' + 1)) ≤
            (k' + 1) * (k' + 2) * (n + tri (k' + 1)) ^ k' := by
          rw [fact_pair_step k']
          have h1 : pLe (k' + 1) n * ((k' + 1) * (k' + 2) * (fact (k' + 1) * fact k')) =
              (k' + 1) * (k' + 2) * (pLe (k' + 1) n * (fact (k' + 1) * fact k')) := by ac_rfl
          rw [h1]
          exact Nat.mul_le_mul_left ((k' + 1) * (k' + 2)) hih_k
        have htri_s : tri (k' + 2) = tri (k' + 1) + (k' + 2) := tri_succ (k' + 1)
        have hpd := (pow_diff_bounds (n + tri (k' + 1)) (k' + 2) (k' + 1) (by omega)).1
        have hadd : n + tri (k' + 1) + (k' + 2) = n + tri (k' + 2) := by omega
        simp only [hadd, Nat.add_sub_cancel] at hpd
        by_cases hle : k' + 2 ≤ n
        · simp only [hle, ↓reduceIte, Nat.add_mul]
          have hih_n : pLe (k' + 2) (n - (k' + 2)) * (fact (k' + 2) * fact (k' + 1)) ≤
              (n - (k' + 2) + tri (k' + 2)) ^ (k' + 1) := ihn (n - (k' + 2)) (by omega)
          have hsub : n - (k' + 2) + tri (k' + 2) = n + tri (k' + 1) := by omega
          rw [hsub] at hih_n
          omega
        · simp only [hle, ↓reduceIte, Nat.add_zero]
          omega

end TailAndBounds

/-! ### Section 5c: Head Dominance, Fast DP Verification, Part 2 & Main Result -/

section HeadAndFinal

private theorem pow_le_pow_left' {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul (pow_le_pow_left' h k) h

private theorem mul_pow' (a b : Nat) : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, mul_pow' a b k]
    ac_rfl

private theorem sumUpTo_mul_right (n : Nat) (f : Nat → Nat) (c : Nat) :
    sumUpTo n f * c = sumUpTo n (fun i => f i * c) := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => simp only [sumUpTo, Nat.add_mul, ih]

private theorem sumUpTo_split (a b : Nat) (f : Nat → Nat) :
    sumUpTo (a + b) f = sumUpTo a f + sumUpTo b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumUpTo]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h, sumUpTo, sumUpTo, ih]
    omega

private theorem le_sumUpTo_of_lt {n i : Nat} (hi : i < n) (f : Nat → Nat) :
    f i ≤ sumUpTo n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumUpTo]
    by_cases h : i < n
    · have := ih h; omega
    · have : i = n := by omega
      subst this; omega

def aCoeff (N : Nat) : Nat :=
  if N = 19 then 380 else if N = 18 then 54 else if N = 17 then 7 else 1

private theorem head_coeff_check :
    ∀ i < 19,
      let N := i + 1
      let q := (fact 20 * fact 19) / (fact N * fact (N - 1))
      fact 20 * fact 19 = q * (fact N * fact (N - 1)) ∧
      q ≤ aCoeff N * 2452 ^ (19 - N) ∧
      tri N ≤ 2 * N + 152 := by
  decide

private theorem head_aCoeff_sum : sumUpTo 19 (fun i => aCoeff (i + 1)) = 457 := rfl

private theorem head_const_ineq : 457 * 13 ^ 18 ≤ 2270 * 12 ^ 18 := by decide

private theorem head_term_bound (i M : Nat) (hi : i < 19) (hM : 2300 ≤ M) :
    pLeShift (i + 1) M (2 * (i + 1)) * (fact 20 * fact 19) ≤
    aCoeff (i + 1) * (M + 152) ^ 18 := by
  let N := i + 1
  have hchk := head_coeff_check i hi
  change fact 20 * fact 19 = ((fact 20 * fact 19) / (fact N * fact (N - 1))) * (fact N * fact (N - 1)) ∧
    (fact 20 * fact 19) / (fact N * fact (N - 1)) ≤ aCoeff N * 2452 ^ (19 - N) ∧
    tri N ≤ 2 * N + 152 at hchk
  generalize (fact 20 * fact 19) / (fact N * fact (N - 1)) = q at hchk
  have hdiv : fact 20 * fact 19 = q * (fact N * fact (N - 1)) := hchk.1
  have hq : q ≤ aCoeff N * 2452 ^ (19 - N) := hchk.2.1
  have htri : tri N ≤ 2 * N + 152 := hchk.2.2
  have h2N : 2 * N ≤ M := by omega
  have hsh : pLeShift N M (2 * N) = pLe N (M - 2 * N) := by simp [pLeShift, h2N]
  change pLeShift N M (2 * N) * (fact 20 * fact 19) ≤ aCoeff N * (M + 152) ^ 18
  rw [hsh, hdiv]
  have hassoc : pLe N (M - 2 * N) * (q * (fact N * fact (N - 1))) =
      q * (pLe N (M - 2 * N) * (fact N * fact (N - 1))) := Nat.mul_left_comm _ _ _
  rw [hassoc]
  have hub : pLe N (M - 2 * N) * (fact N * fact (N - 1)) ≤ (M - 2 * N + tri N) ^ (N - 1) :=
    pLe_upper_bound N (M - 2 * N) (by omega)
  have hbase : M - 2 * N + tri N ≤ M + 152 := by omega
  have hpow1 : (M - 2 * N + tri N) ^ (N - 1) ≤ (M + 152) ^ (N - 1) :=
    pow_le_pow_left' hbase (N - 1)
  have hstep1 : q * (pLe N (M - 2 * N) * (fact N * fact (N - 1))) ≤
      (aCoeff N * 2452 ^ (19 - N)) * (M + 152) ^ (N - 1) :=
    Nat.mul_le_mul hq (Nat.le_trans hub hpow1)
  have hpow2 : 2452 ^ (19 - N) ≤ (M + 152) ^ (19 - N) :=
    pow_le_pow_left' (by omega) (19 - N)
  have hstep2 : (aCoeff N * 2452 ^ (19 - N)) * (M + 152) ^ (N - 1) ≤
      (aCoeff N * (M + 152) ^ (19 - N)) * (M + 152) ^ (N - 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow2)
  have hexp : (19 - N) + (N - 1) = 18 := by omega
  have hcomb : (aCoeff N * (M + 152) ^ (19 - N)) * (M + 152) ^ (N - 1) =
      aCoeff N * (M + 152) ^ 18 := by
    rw [Nat.mul_assoc, ← Nat.pow_add, hexp]
  rw [hcomb] at hstep2
  exact Nat.le_trans hstep1 hstep2

/-- Head dominance for all `M ≥ 2300` via polynomial bounds. -/
private theorem head_dom_large (M : Nat) (hM : 2300 ≤ M) :
    sumUpTo 19 (fun i => pLeShift (i + 1) M (2 * (i + 1))) ≤
    sumUpTo 10 (fun i => pLeShift (2 * (i + 1)) M (3 * (i + 1))) := by
  have hrhs : pLeShift 20 M 30 ≤ sumUpTo 10 (fun i => pLeShift (2 * (i + 1)) M (3 * (i + 1))) :=
    le_sumUpTo_of_lt (n := 10) (i := 9) (by omega) (fun i => pLeShift (2 * (i + 1)) M (3 * (i + 1)))
  refine Nat.le_trans ?_ hrhs
  have hpos : 0 < fact 20 * fact 19 := by decide
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  rw [sumUpTo_mul_right]
  have hsum : sumUpTo 19 (fun i => pLeShift (i + 1) M (2 * (i + 1)) * (fact 20 * fact 19)) ≤
      sumUpTo 19 (fun i => aCoeff (i + 1) * (M + 152) ^ 18) :=
    sumUpTo_le (fun i hi => head_term_bound i M hi hM)
  have hsum_eq : sumUpTo 19 (fun i => aCoeff (i + 1) * (M + 152) ^ 18) = 457 * (M + 152) ^ 18 := by
    rw [← sumUpTo_mul_right, head_aCoeff_sum]
  rw [hsum_eq] at hsum
  have hlow : (M - 30) ^ 19 ≤ pLeShift 20 M 30 * (fact 20 * fact 19) := by
    have h30 : 30 ≤ M := by omega
    simp only [pLeShift, h30, ↓reduceIte]
    exact pLe_lower_bound 20 (M - 30) (by omega)
  have hpoly : 457 * (M + 152) ^ 18 ≤ (M - 30) ^ 19 := by
    have h12pos : 0 < 12 ^ 18 := by decide
    refine Nat.le_of_mul_le_mul_left ?_ h12pos
    have h12 : 12 * (M + 152) ≤ 13 * (M - 30) := by omega
    have h12p : (12 * (M + 152)) ^ 18 ≤ (13 * (M - 30)) ^ 18 := pow_le_pow_left' h12 18
    rw [mul_pow', mul_pow'] at h12p
    have h1 : 12 ^ 18 * (457 * (M + 152) ^ 18) = 457 * (12 ^ 18 * (M + 152) ^ 18) := Nat.mul_left_comm _ _ _
    have h2 : 457 * (12 ^ 18 * (M + 152) ^ 18) ≤ 457 * (13 ^ 18 * (M - 30) ^ 18) :=
      Nat.mul_le_mul_left 457 h12p
    have h3 : 457 * (13 ^ 18 * (M - 30) ^ 18) = (457 * 13 ^ 18) * (M - 30) ^ 18 := (Nat.mul_assoc _ _ _).symm
    have h4 : (457 * 13 ^ 18) * (M - 30) ^ 18 ≤ (2270 * 12 ^ 18) * (M - 30) ^ 18 :=
      Nat.mul_le_mul_right _ head_const_ineq
    have h5 : (2270 * 12 ^ 18) * (M - 30) ^ 18 ≤ ((M - 30) * 12 ^ 18) * (M - 30) ^ 18 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have h6 : ((M - 30) * 12 ^ 18) * (M - 30) ^ 18 = 12 ^ 18 * (M - 30) ^ 19 := by
      rw [Nat.pow_succ (M - 30) 18, Nat.mul_comm (M - 30) (12 ^ 18), Nat.mul_assoc, Nat.mul_comm (M - 30) ((M - 30) ^ 18)]
    rw [h1]
    exact Nat.le_trans h2 (h3 ▸ Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_of_eq h6)))
  exact Nat.le_trans hsum (Nat.le_trans hpoly hlow)

/-! ### Fast O(1)-amortized Queue DP Table for `pLe` -/

def pLeRowQ (prev : List Nat) (front backRev acc : List Nat) : List Nat :=
  match prev with
  | [] => acc.reverse
  | a :: rest =>
    match front with
    | b :: bs =>
      let v := a + b
      pLeRowQ rest bs (v :: backRev) (v :: acc)
    | [] =>
      match backRev.reverse with
      | [] => pLeRowQ rest [] [] (a :: acc)
      | b :: bs =>
        let v := a + b
        pLeRowQ rest bs [v] (v :: acc)

def pLeNextRow (k : Nat) (prev : List Nat) : List Nat :=
  pLeRowQ prev (List.replicate k 0) [] []

def pLeTableAux (k : Nat) (cur : List Nat) : Nat → List (List Nat)
  | 0 => []
  | rem + 1 =>
    let nxt := pLeNextRow k cur
    nxt :: pLeTableAux (k + 1) nxt rem

def pLeTable (K M : Nat) : List (List Nat) :=
  let row0 := 1 :: List.replicate M 0
  row0 :: pLeTableAux 1 row0 K

private theorem getD_append_left {α : Type} (l₁ l₂ : List α) (i : Nat) (d : α) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  induction l₁ generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih i (by simp at h; omega)

private theorem getD_append_right {α : Type} (l₁ l₂ : List α) (i : Nat) (d : α) (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  induction l₁ generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp at h
    | succ i =>
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact ih i (by simp at h; omega)

private theorem getD_replicate_eq {α : Type} (n i : Nat) (x d : α) (h : i < n) :
    (List.replicate n x).getD i d = x := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.replicate_succ, List.getD_cons_succ]
      exact ih i (by omega)

private theorem getD_reverse_cons {α : Type} (acc : List α) (v d : α) (r : Nat) :
    (v :: acc).reverse.getD r d =
    if r < acc.length then acc.reverse.getD r d
    else if r = acc.length then v else d := by
  rw [List.reverse_cons]
  by_cases h1 : r < acc.length
  · have hlen : r < acc.reverse.length := by rw [List.length_reverse]; exact h1
    rw [getD_append_left _ _ _ _ hlen]
    simp [h1]
  · have hlen : acc.reverse.length ≤ r := by rw [List.length_reverse]; omega
    rw [getD_append_right _ _ _ _ hlen, List.length_reverse]
    by_cases h2 : r = acc.length
    · subst h2; simp
    · have hsub : r - acc.length = (r - acc.length - 1) + 1 := by omega
      rw [hsub]
      simp [h1, h2]

private theorem pLeRowQ_spec (k : Nat) (hk : 1 ≤ k) :
    ∀ (prev front backRev acc : List Nat),
      (front ++ backRev.reverse).length = k →
      (∀ r < prev.length, prev.getD r 0 = pLe (k - 1) (acc.length + r)) →
      (∀ r < acc.length, acc.reverse.getD r 0 = pLe k r) →
      (∀ r < k, (front ++ backRev.reverse).getD r 0 = if acc.length + r < k then 0 else pLe k (acc.length + r - k)) →
      (pLeRowQ prev front backRev acc).length = acc.length + prev.length ∧
      (∀ r < acc.length + prev.length, (pLeRowQ prev front backRev acc).getD r 0 = pLe k r) := by
  intro prev
  induction prev with
  | nil =>
    intro front backRev acc _ _ hacc _
    simp only [pLeRowQ, List.length_nil, Nat.add_zero, List.length_reverse]
    exact ⟨trivial, hacc⟩
  | cons a rest ih =>
    intro front backRev acc hqlen hprev hacc hq
    have ha : a = pLe (k - 1) acc.length := by
      have := hprev 0 (by simp)
      simpa using this
    have hq0 : (front ++ backRev.reverse).getD 0 0 =
        if acc.length < k then 0 else pLe k (acc.length - k) := by
      have := hq 0 (by omega)
      simpa using this
    have hstep_val : a + (front ++ backRev.reverse).getD 0 0 = pLe k acc.length := by
      rw [ha, hq0]
      have hk1 : k = (k - 1) + 1 := by omega
      have hp := pLe_succ (k - 1) acc.length
      rw [← hk1] at hp
      rw [hp]
      by_cases hlt : acc.length < k
      · have hge : ¬ (k ≤ acc.length) := by omega
        simp [hlt, hge]
      · have hge : k ≤ acc.length := by omega
        simp [hlt, hge]
    cases front with
    | cons b bs =>
      have hb : b = (b :: bs ++ backRev.reverse).getD 0 0 := rfl
      have hv : a + b = pLe k acc.length := by rw [hb]; exact hstep_val
      have hq'eq : bs ++ ((a + b) :: backRev).reverse = (bs ++ backRev.reverse) ++ [a + b] := by
        rw [List.reverse_cons, List.append_assoc]
      have hq'len : (bs ++ ((a + b) :: backRev).reverse).length = k := by
        rw [hq'eq, List.length_append, List.length_singleton]
        simp only [List.cons_append, List.length_cons] at hqlen
        omega
      have hprev' : ∀ r < rest.length, rest.getD r 0 = pLe (k - 1) (((a + b) :: acc).length + r) := by
        intro r hr
        have := hprev (r + 1) (by simp; omega)
        simp only [List.getD_cons_succ, List.length_cons] at this ⊢
        have hidx : acc.length + (r + 1) = acc.length + 1 + r := by omega
        rw [← hidx]; exact this
      have hacc' : ∀ r < ((a + b) :: acc).length, ((a + b) :: acc).reverse.getD r 0 = pLe k r := by
        intro r hr
        rw [getD_reverse_cons]
        simp only [List.length_cons] at hr
        by_cases hlt : r < acc.length
        · simp only [hlt, ↓reduceIte]; exact hacc r hlt
        · have heq : r = acc.length := by omega
          subst heq; simp [hv]
      have hq' : ∀ r < k, (bs ++ ((a + b) :: backRev).reverse).getD r 0 =
          if ((a + b) :: acc).length + r < k then 0 else pLe k (((a + b) :: acc).length + r - k) := by
        intro r hr
        rw [hq'eq]
        have hblen : (bs ++ backRev.reverse).length = k - 1 := by
          simp only [List.cons_append, List.length_cons] at hqlen; omega
        by_cases hlt : r < k - 1
        · rw [getD_append_left _ _ _ _ (by omega)]
          have hshift := hq (r + 1) (by omega)
          simp only [List.cons_append, List.getD_cons_succ] at hshift
          simp only [List.length_cons]
          have hidx : acc.length + (r + 1) = acc.length + 1 + r := by omega
          rw [← hidx]; exact hshift
        · have hrk : r = k - 1 := by omega
          subst hrk
          rw [getD_append_right _ _ _ _ (by omega), hblen, Nat.sub_self]
          simp only [List.getD_cons_zero, List.length_cons]
          have hge : ¬ (acc.length + 1 + (k - 1) < k) := by omega
          have hsub : acc.length + 1 + (k - 1) - k = acc.length := by omega
          simp [hge, hsub, hv]
      have hrec := ih bs ((a + b) :: backRev) ((a + b) :: acc) hq'len hprev' hacc' hq'
      simp only [pLeRowQ, List.length_cons] at hrec ⊢
      have hlen : acc.length + 1 + rest.length = acc.length + (rest.length + 1) := by omega
      rw [hlen] at hrec
      exact hrec
    | nil =>
      simp only [List.nil_append] at hqlen hq0 hq hstep_val
      cases hrev : backRev.reverse with
      | nil =>
        rw [hrev] at hqlen
        simp at hqlen; omega
      | cons b bs =>
        have hb : b = backRev.reverse.getD 0 0 := by rw [hrev]; rfl
        have hv : a + b = pLe k acc.length := by rw [hb]; exact hstep_val
        have hq'eq : bs ++ [a + b].reverse = bs ++ [a + b] := rfl
        have hq'len : (bs ++ [a + b].reverse).length = k := by
          rw [hq'eq, List.length_append, List.length_singleton]
          rw [hrev, List.length_cons] at hqlen; omega
        have hprev' : ∀ r < rest.length, rest.getD r 0 = pLe (k - 1) (((a + b) :: acc).length + r) := by
          intro r hr
          have := hprev (r + 1) (by simp; omega)
          simp only [List.getD_cons_succ, List.length_cons] at this ⊢
          have hidx : acc.length + (r + 1) = acc.length + 1 + r := by omega
          rw [← hidx]; exact this
        have hacc' : ∀ r < ((a + b) :: acc).length, ((a + b) :: acc).reverse.getD r 0 = pLe k r := by
          intro r hr
          rw [getD_reverse_cons]
          simp only [List.length_cons] at hr
          by_cases hlt : r < acc.length
          · simp only [hlt, ↓reduceIte]; exact hacc r hlt
          · have heq : r = acc.length := by omega
            subst heq; simp [hv]
        have hq' : ∀ r < k, (bs ++ [a + b].reverse).getD r 0 =
            if ((a + b) :: acc).length + r < k then 0 else pLe k (((a + b) :: acc).length + r - k) := by
          intro r hr
          rw [hq'eq]
          have hblen : bs.length = k - 1 := by rw [hrev, List.length_cons] at hqlen; omega
          by_cases hlt : r < k - 1
          · rw [getD_append_left _ _ _ _ (by omega)]
            have hshift := hq (r + 1) (by omega)
            rw [hrev] at hshift
            simp only [List.getD_cons_succ] at hshift
            simp only [List.length_cons]
            have hidx : acc.length + (r + 1) = acc.length + 1 + r := by omega
            rw [← hidx]; exact hshift
          · have hrk : r = k - 1 := by omega
            subst hrk
            rw [getD_append_right _ _ _ _ (by omega), hblen, Nat.sub_self]
            simp only [List.getD_cons_zero, List.length_cons]
            have hge : ¬ (acc.length + 1 + (k - 1) < k) := by omega
            have hsub : acc.length + 1 + (k - 1) - k = acc.length := by omega
            simp [hge, hsub, hv]
        have hrec := ih bs [a + b] ((a + b) :: acc) hq'len hprev' hacc' hq'
        simp only [pLeRowQ, hrev, List.length_cons] at hrec ⊢
        have hlen : acc.length + 1 + rest.length = acc.length + (rest.length + 1) := by omega
        rw [hlen] at hrec
        exact hrec

private theorem pLeNextRow_spec (k : Nat) (hk : 1 ≤ k) (prev : List Nat)
    (hprev : ∀ r < prev.length, prev.getD r 0 = pLe (k - 1) r) :
    (pLeNextRow k prev).length = prev.length ∧
    (∀ r < prev.length, (pLeNextRow k prev).getD r 0 = pLe k r) := by
  have h := pLeRowQ_spec k hk prev (List.replicate k 0) [] []
    (by simp)
    (by intro r hr; simpa using hprev r hr)
    (by intro r hr; simp at hr)
    (by
      intro r hr
      simp only [List.reverse_nil, List.append_nil, List.length_nil, Nat.zero_add, hr, ↓reduceIte]
      exact getD_replicate_eq k r 0 0 hr)
  simpa [pLeNextRow] using h

private theorem pLeTableAux_spec (M : Nat) :
    ∀ (rem k : Nat) (cur : List Nat),
      1 ≤ k →
      cur.length = M + 1 →
      (∀ r ≤ M, cur.getD r 0 = pLe (k - 1) r) →
      ∀ j < rem,
        ((pLeTableAux k cur rem).getD j []).length = M + 1 ∧
        (∀ r ≤ M, ((pLeTableAux k cur rem).getD j []).getD r 0 = pLe (k + j) r) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ j hj; omega
  | succ rem ih =>
    intro k cur hk hlen hcur j hj
    have hnxt := pLeNextRow_spec k hk cur (fun r hr => hcur r (by omega))
    cases j with
    | zero =>
      simp only [pLeTableAux, List.getD_cons_zero, Nat.add_zero]
      exact ⟨by rw [hnxt.1, hlen], fun r hr => hnxt.2 r (by omega)⟩
    | succ j =>
      simp only [pLeTableAux, List.getD_cons_succ]
      have hrec := ih (k + 1) (pLeNextRow k cur) (by omega)
        (by rw [hnxt.1, hlen])
        (fun r hr => by simpa using hnxt.2 r (by omega))
        j (by omega)
      have hidx : k + 1 + j = k + (j + 1) := by omega
      rw [hidx] at hrec
      exact hrec

private theorem pLeTable_spec (K M k : Nat) (hk : k ≤ K) :
    ((pLeTable K M).getD k []).length = M + 1 ∧
    (∀ r ≤ M, ((pLeTable K M).getD k []).getD r 0 = pLe k r) := by
  have hrow0_len : (1 :: List.replicate M 0).length = M + 1 := by simp
  have hrow0_get : ∀ r ≤ M, (1 :: List.replicate M 0).getD r 0 = pLe 0 r := by
    intro r hr
    cases r with
    | zero => simp [pLe]
    | succ r =>
      simp only [List.getD_cons_succ, pLe]
      exact getD_replicate_eq M r 0 0 (by omega)
  cases k with
  | zero =>
    simp only [pLeTable, List.getD_cons_zero]
    exact ⟨hrow0_len, hrow0_get⟩
  | succ k' =>
    simp only [pLeTable, List.getD_cons_succ]
    have h := pLeTableAux_spec M K 1 (1 :: List.replicate M 0) (by omega) hrow0_len
      (by simpa using hrow0_get) k' (by omega)
    have hidx : 1 + k' = k' + 1 := by omega
    rw [hidx] at h
    exact h

def zipAddAux : List Nat → List Nat → List Nat → List Nat
  | a :: as, b :: bs, acc => zipAddAux as bs ((a + b) :: acc)
  | _, _, acc => acc.reverse

private theorem zipAddAux_spec :
    ∀ (a b acc : List Nat),
      a.length ≤ b.length →
      (zipAddAux a b acc).length = acc.length + a.length ∧
      (∀ r < acc.length, (zipAddAux a b acc).getD r 0 = acc.reverse.getD r 0) ∧
      (∀ r < a.length, (zipAddAux a b acc).getD (acc.length + r) 0 = a.getD r 0 + b.getD r 0) := by
  intro a
  induction a with
  | nil =>
    intro b acc _
    cases b <;> simp [zipAddAux]
  | cons x xs ih =>
    intro b acc hlen
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hrec := ih ys ((x + y) :: acc) (by simp at hlen; omega)
      simp only [zipAddAux, List.length_cons] at hrec ⊢
      refine ⟨by omega, ?_, ?_⟩
      · intro r hr
        rw [hrec.2.1 r (by omega), getD_reverse_cons]
        simp [hr]
      · intro r hr
        cases r with
        | zero =>
          simp only [Nat.add_zero, List.getD_cons_zero]
          rw [hrec.2.1 acc.length (by omega), getD_reverse_cons]
          simp
        | succ r =>
          simp only [List.getD_cons_succ]
          have hidx : acc.length + (r + 1) = acc.length + 1 + r := by omega
          rw [hidx]
          exact hrec.2.2 r (by omega)

def addShiftedRow (acc row : List Nat) (shift : Nat) : List Nat :=
  zipAddAux acc (List.replicate shift 0 ++ row) []

private theorem addShiftedRow_spec (M shift k : Nat) (acc row : List Nat)
    (hacc : acc.length = M + 1)
    (hrow_len : row.length = M + 1)
    (hrow : ∀ r ≤ M, row.getD r 0 = pLe k r) :
    (addShiftedRow acc row shift).length = M + 1 ∧
    (∀ r ≤ M, (addShiftedRow acc row shift).getD r 0 = acc.getD r 0 + pLeShift k r shift) := by
  have hlen : acc.length ≤ (List.replicate shift 0 ++ row).length := by
    rw [hacc, List.length_append, List.length_replicate, hrow_len]; omega
  have hz := zipAddAux_spec acc (List.replicate shift 0 ++ row) [] hlen
  refine ⟨by rw [addShiftedRow, hz.1, List.length_nil, Nat.zero_add, hacc], ?_⟩
  intro r hr
  rw [addShiftedRow]
  have hget := hz.2.2 r (by omega)
  simp only [List.length_nil, Nat.zero_add] at hget
  rw [hget]
  congr 1
  simp only [pLeShift]
  by_cases hs : shift ≤ r
  · rw [getD_append_right _ _ _ _ (by rw [List.length_replicate]; exact hs), List.length_replicate]
    simp only [hs, ↓reduceIte]
    exact hrow (r - shift) (by omega)
  · rw [getD_append_left _ _ _ _ (by rw [List.length_replicate]; omega)]
    simp only [hs, ↓reduceIte]
    exact getD_replicate_eq shift r 0 0 (by omega)

def sumShiftedRows (tbl : List (List Nat)) (M : Nat) (kFn sFn : Nat → Nat) : Nat → List Nat
  | 0 => List.replicate (M + 1) 0
  | n + 1 => addShiftedRow (sumShiftedRows tbl M kFn sFn n) (tbl.getD (kFn n) []) (sFn n)

private theorem sumShiftedRows_spec (K M : Nat) (kFn sFn : Nat → Nat) :
    ∀ n : Nat,
      (∀ i < n, kFn i ≤ K) →
      (sumShiftedRows (pLeTable K M) M kFn sFn n).length = M + 1 ∧
      (∀ r ≤ M, (sumShiftedRows (pLeTable K M) M kFn sFn n).getD r 0 =
        sumUpTo n (fun i => pLeShift (kFn i) r (sFn i))) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨by simp [sumShiftedRows], fun r hr => ?_⟩
    simp only [sumShiftedRows, sumUpTo]
    exact getD_replicate_eq (M + 1) r 0 0 (by omega)
  | succ n ih =>
    intro hk
    have hprev := ih (fun i hi => hk i (by omega))
    have hrow := pLeTable_spec K M (kFn n) (hk n (by omega))
    have hadd := addShiftedRow_spec M (sFn n) (kFn n)
      (sumShiftedRows (pLeTable K M) M kFn sFn n) ((pLeTable K M).getD (kFn n) [])
      hprev.1 hrow.1 hrow.2
    refine ⟨hadd.1, fun r hr => ?_⟩
    simp only [sumShiftedRows, sumUpTo]
    rw [hadd.2 r hr, hprev.2 r hr]

def checkPairsAux : List Nat → List Nat → Bool
  | a :: as, b :: bs => if a < b then false else checkPairsAux as bs
  | _, _ => true

private theorem checkPairsAux_spec :
    ∀ (a b : List Nat),
      checkPairsAux a b = true →
      ∀ i, i < a.length → i < b.length → b.getD i 0 ≤ a.getD i 0 := by
  intro a
  induction a with
  | nil => intro b _ i hi; simp at hi
  | cons x xs ih =>
    intro b hchk i hi1 hi2
    cases b with
    | nil => simp at hi2
    | cons y ys =>
      simp only [checkPairsAux] at hchk
      by_cases hlt : x < y
      · simp [hlt] at hchk
      · simp only [hlt, ↓reduceIte] at hchk
        cases i with
        | zero => simp only [List.getD_cons_zero]; omega
        | succ i =>
          simp only [List.getD_cons_succ]
          exact ih ys hchk i (by simp at hi1; omega) (by simp at hi2; omega)

private theorem getD_drop_eq {α : Type} (l : List α) (d i : Nat) (x : α) :
    (l.drop d).getD i x = l.getD (d + i) x := by
  induction d generalizing l with
  | zero => simp
  | succ d ih =>
    cases l with
    | nil => simp
    | cons a as =>
      simp only [List.drop_succ_cons]
      rw [ih as]
      have h : d + 1 + i = (d + i) + 1 := by omega
      rw [h]; rfl

def checkHeadRange2299 : Bool :=
  let tbl := pLeTable 20 2299
  let rhs := sumShiftedRows tbl 2299 (fun i => 2 * (i + 1)) (fun i => 3 * (i + 1)) 10
  let lhs := sumShiftedRows tbl 2299 (fun i => i + 1) (fun i => 2 * (i + 1)) 19
  checkPairsAux (rhs.drop 23) (lhs.drop 23)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem checkHeadRange2299_eq_true : checkHeadRange2299 = true := by decide

/-- Head dominance for `23 ≤ M ≤ 2299` via verified DP table. -/
private theorem head_dom_small (M : Nat) (hM1 : 23 ≤ M) (hM2 : M ≤ 2299) :
    sumUpTo 19 (fun i => pLeShift (i + 1) M (2 * (i + 1))) ≤
    sumUpTo 10 (fun i => pLeShift (2 * (i + 1)) M (3 * (i + 1))) := by
  let tbl := pLeTable 20 2299
  let rhs := sumShiftedRows tbl 2299 (fun i => 2 * (i + 1)) (fun i => 3 * (i + 1)) 10
  let lhs := sumShiftedRows tbl 2299 (fun i => i + 1) (fun i => 2 * (i + 1)) 19
  have hrhs := sumShiftedRows_spec 20 2299 (fun i => 2 * (i + 1)) (fun i => 3 * (i + 1)) 10 (fun i hi => by omega)
  have hlhs := sumShiftedRows_spec 20 2299 (fun i => i + 1) (fun i => 2 * (i + 1)) 19 (fun i hi => by omega)
  have hchk := checkPairsAux_spec (rhs.drop 23) (lhs.drop 23) checkHeadRange2299_eq_true (M - 23)
    (by rw [List.length_drop, hrhs.1]; omega)
    (by rw [List.length_drop, hlhs.1]; omega)
  rw [getD_drop_eq, getD_drop_eq] at hchk
  have hadd : 23 + (M - 23) = M := by omega
  rw [hadd, hlhs.2 M hM2, hrhs.2 M hM2] at hchk
  exact hchk

private theorem head_dom (M : Nat) (hM : 23 ≤ M) :
    sumUpTo 19 (fun i => pLeShift (i + 1) M (2 * (i + 1))) ≤
    sumUpTo 10 (fun i => pLeShift (2 * (i + 1)) M (3 * (i + 1))) := by
  by_cases h : M ≤ 2299
  · exact head_dom_small M hM h
  · exact head_dom_large M (by omega)

/-- Main `r = 0` vs `t = 1` inequality for all `M ≥ 23`. -/
private theorem main_r0_vs_t1 (M : Nat) (hM : 23 ≤ M) :
    sumUpTo M (fun i => pLeShift (i + 1) M (2 * (i + 1))) ≤
    sumUpTo (M / 2) (fun i => pLeShift (2 * (i + 1)) M (3 * (i + 1))) := by
  let q := M / 2
  have hq11 : 11 ≤ q := by omega
  have h2qM : 2 * q - 1 ≤ M := by omega
  -- Terms with i ≥ 2*q - 1 vanish because 2*(i + 1) ≥ 4*q > M
  have htrim : sumUpTo M (fun i => pLeShift (i + 1) M (2 * (i + 1))) =
      sumUpTo (2 * q - 1) (fun i => pLeShift (i + 1) M (2 * (i + 1))) := by
    have hsplit : M = (2 * q - 1) + (M - (2 * q - 1)) := by omega
    have hsp := sumUpTo_split (2 * q - 1) (M - (2 * q - 1)) (fun i => pLeShift (i + 1) M (2 * (i + 1)))
    rw [← hsplit] at hsp
    rw [hsp]
    have hzero : sumUpTo (M - (2 * q - 1)) (fun i => pLeShift (2 * q - 1 + i + 1) M (2 * (2 * q - 1 + i + 1))) = 0 := by
      have hz : ∀ i < M - (2 * q - 1), pLeShift (2 * q - 1 + i + 1) M (2 * (2 * q - 1 + i + 1)) = 0 := by
        intro i _
        simp only [pLeShift]
        have hgt : ¬ (2 * (2 * q - 1 + i + 1) ≤ M) := by omega
        simp [hgt]
      have h0 := sumUpTo_congr (n := M - (2 * q - 1)) (g := fun _ => 0) hz
      rw [h0]
      clear h0 hz
      induction (M - (2 * q - 1)) with
      | zero => rfl
      | succ k ih => simp [sumUpTo, ih]
    omega
  rw [htrim]
  -- Split LHS at 19 and RHS at 10
  have hlhs_split : 2 * q - 1 = 19 + 2 * (q - 10) := by omega
  have hrhs_split : q = 10 + (q - 10) := by omega
  rw [hlhs_split, sumUpTo_split, sumUpTo_even_odd]
  change _ ≤ sumUpTo q (fun i => pLeShift (2 * (i + 1)) M (3 * (i + 1)))
  rw [hrhs_split, sumUpTo_split]
  refine Nat.add_le_add (head_dom M hM) ?_
  have hq_sub : 10 + (q - 10) - 10 = q - 10 := by omega
  rw [hq_sub, ← sumUpTo_add]
  apply sumUpTo_le
  intro r _
  have ht := tail_dom_step (11 + r) (by omega) M
  have e1 : 2 * (11 + r) - 2 = 19 + 2 * r + 1 := by omega
  have e2 : 4 * (11 + r) - 4 = 2 * (19 + 2 * r + 1) := by omega
  have e3 : 2 * (11 + r) - 1 = 19 + (2 * r + 1) + 1 := by omega
  have e4 : 4 * (11 + r) - 2 = 2 * (19 + (2 * r + 1) + 1) := by omega
  have e5 : 2 * (11 + r) = 2 * (10 + r + 1) := by omega
  have e6 : 3 * (11 + r) = 3 * (10 + r + 1) := by omega
  rw [e1, e2, e3, e4, e5, e6] at ht
  exact ht

/-! ### Small cases `8 ≤ m ≤ 21` via DP table -/

def pLeShiftFast (tbl : List (List Nat)) (k m e : Nat) : Nat :=
  if e ≤ m then (tbl.getD k []).getD (m - e) 0 else 0

private theorem pLeShiftFast_eq (K M k m e : Nat) (hk : k ≤ K) (hm : m ≤ M) :
    pLeShiftFast (pLeTable K M) k m e = pLeShift k m e := by
  simp only [pLeShiftFast, pLeShift]
  split
  · next he => exact (pLeTable_spec K M k hk).2 (m - e) (by omega)
  · rfl

def fOdFast (tbl : List (List Nat)) (m : Nat) : Nat :=
  sumUpTo (m + 1) (fun i =>
    let N := i + 1
    sumUpTo ((N - 1) / 2 + 1) (fun r => pLeShiftFast tbl N m (eOd N r)))

def fEdFast (tbl : List (List Nat)) (m : Nat) : Nat :=
  sumUpTo m (fun i =>
    let N := i + 2
    sumUpTo ((N - 2) / 2 + 1) (fun k => pLeShiftFast tbl N m (eEd N k)))

private theorem fOdFast_eq (m : Nat) (hm : m ≤ 21) :
    fOdFast (pLeTable 22 22) m = fOd m := by
  simp only [fOdFast, fOd]
  apply sumUpTo_congr; intro i hi
  apply sumUpTo_congr; intro r _
  exact pLeShiftFast_eq 22 22 (i + 1) m (eOd (i + 1) r) (by omega) (by omega)

private theorem fEdFast_eq (m : Nat) (hm : m ≤ 21) :
    fEdFast (pLeTable 22 22) m = fEd m := by
  simp only [fEdFast, fEd]
  apply sumUpTo_congr; intro i hi
  apply sumUpTo_congr; intro k _
  exact pLeShiftFast_eq 22 22 (i + 2) m (eEd (i + 2) k) (by omega) (by omega)

private theorem fOd_lt_fEd_small_check :
    let tbl := pLeTable 22 22
    ∀ m < 22, 8 ≤ m → fOdFast tbl m < fEdFast tbl m := by
  decide

private theorem fOd_lt_fEd_small (m : Nat) (hm1 : 8 ≤ m) (hm2 : m ≤ 21) :
    fOd m < fEd m := by
  rw [← fOdFast_eq m hm2, ← fEdFast_eq m hm2]
  exact fOd_lt_fEd_small_check m (by omega) hm1

/-- Complete Part 2: `qEdOuA n > qOdEuA n` for all odd `n > 15`. -/
theorem part2_result : ∀ n : Nat, n % 2 = 1 → n > 15 → qEdOuA n > qOdEuA n := by
  intro n hodd hgt
  let m := n / 2
  have hn : n = 2 * m + 1 := by omega
  have hm : 8 ≤ m := by omega
  rw [hn]
  have h1 : qOdEuA (2 * m + 1) ≤ fOd m := part2_od_upper m
  have h2 : fEd m ≤ qEdOuA (2 * m + 1) := part2_ed_lower m
  have h3 : fOd m < fEd m := by
    by_cases hsmall : m ≤ 21
    · exact fOd_lt_fEd_small m hm hsmall
    · exact fOd_lt_fEd_of_main m (by omega) (main_r0_vs_t1 (m + 1) (by omega))
  omega

end HeadAndFinal

/-- Main theorem resolving Conjecture 10.1 (both Convention BW and Convention A). -/
theorem result :
    (∀ n : Nat, n % 2 = 0 → n > 6 → qOdEuBW n > qEdOuBW n) ∧
    (∀ n : Nat, n % 2 = 1 → n > 15 → qEdOuA n > qOdEuA n) :=
  ⟨part1_result, part2_result⟩

#print axioms result
