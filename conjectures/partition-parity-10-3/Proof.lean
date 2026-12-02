set_option autoImplicit false

/-- Helper for `partitionsWithMax`: prepend `k` copies of `v` to partitions of `rem`
    produced by `next`, then try `k + 1` copies if `v ≤ rem`. -/
def addCopies (v : Nat) (next : Nat → List (List Nat)) :
    Nat → Nat → Nat → List (List Nat)
  | 0, k, rem => (next rem).map (List.replicate k v ++ ·)
  | bound + 1, k, rem =>
    let here := (next rem).map (List.replicate k v ++ ·)
    if v ≤ rem then
      here ++ addCopies v next bound (k + 1) (rem - v)
    else here

/-- Enumerate all partitions of `n` (as non-increasing lists of positive integers)
    with every part at most `m`, by structural recursion on `m`. -/
def partitionsWithMax : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, 0 => []
  | n + 1, m + 1 => addCopies (m + 1) (fun rem => partitionsWithMax rem m) (n + 1) 0 (n + 1)

/-- All partitions of `n` as non-increasing lists of positive integers summing to `n`. -/
def allPartitions (n : Nat) : List (List Nat) :=
  partitionsWithMax n n

/-- Check whether a list of natural numbers is strictly decreasing. -/
def isStrictlyDecreasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a > b) && isStrictlyDecreasing (b :: rest)

/-- Membership predicate for Andrews' separated-parity partition classes `P_{yx}^{wz}(n)`
    and their non-unitary analogues `Q_{yx}^{wz}(n)` under Convention (A) or Convention (BW). -/
def inSeparatedClass
    (subEven subDistinct supEven supDistinct : Bool)
    (minPart : Nat) (requireSubNonempty : Bool)
    (l : List Nat) : Bool :=
  let subParts := l.filter (fun x => (x % 2 == 0) == subEven)
  let supParts := l.filter (fun x => (x % 2 == 0) == supEven)
  l.all (fun x => decide (x ≥ minPart)) &&
  supParts.all (fun x => subParts.all (fun y => decide (x > y))) &&
  (!subDistinct || isStrictlyDecreasing subParts) &&
  (!supDistinct || isStrictlyDecreasing supParts) &&
  (!requireSubNonempty || !subParts.isEmpty)

/-- `q_{eu}^{od,(A)}(n)`: non-unitary partitions (parts `≥ 2`) with unrestricted even parts
    strictly below distinct odd parts; under Convention (A), the `eu` class may be empty. -/
def q_eu_od_A (n : Nat) : Nat :=
  ((allPartitions n).filter (inSeparatedClass true false false true 2 false)).length

/-- `q_{od}^{eu,(A)}(n)`: non-unitary partitions (parts `≥ 2`) with distinct odd parts
    strictly below unrestricted even parts; under Convention (A), the `od` class must be nonempty. -/
def q_od_eu_A (n : Nat) : Nat :=
  ((allPartitions n).filter (inSeparatedClass false true true false 2 true)).length

/-- `p_{ou}^{ed,(BW)}(n)`: partitions (parts `≥ 1`) with unrestricted odd parts strictly below
    distinct even parts; under Convention (BW), either class may be empty. -/
def p_ou_ed_BW (n : Nat) : Nat :=
  ((allPartitions n).filter (inSeparatedClass false false true true 1 false)).length

/-- `p_{ed}^{ou,(BW)}(n)`: partitions (parts `≥ 1`) with distinct even parts strictly below
    unrestricted odd parts; under Convention (BW), either class may be empty. -/
def p_ed_ou_BW (n : Nat) : Nat :=
  ((allPartitions n).filter (inSeparatedClass true true false false 1 false)).length

/-- Conjecture 10.3 of Alanazi–Kalita–Mahanta–Saikia (arXiv:2611.38934v1). -/
def Conjecture10_3 : Prop :=
  (∀ n : Nat, n ≥ 2 → n % 2 = 0 → q_eu_od_A n > 5 * q_od_eu_A n) ∧
  (p_ou_ed_BW 23 > 2 * p_ed_ou_BW 23 ∧
   ∀ n : Nat, n ≥ 25 → p_ou_ed_BW n > 2 * p_ed_ou_BW n)

theorem check_convA_n8 : q_eu_od_A 8 = 6 ∧ q_od_eu_A 8 = 1 := by
  decide

theorem check_convA_n12 : q_eu_od_A 12 = 15 ∧ q_od_eu_A 12 = 2 := by
  decide

#check (show Prop from Conjecture10_3)

/-! ## Section 1: List Counting, Injections, and `allPartitions` Characterization -/

namespace PartitionParityProof

/-- A list of natural numbers is non-increasing. -/
def NonInc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≥ b ∧ NonInc (b :: rest)

/-- `l` is a valid partition of `n` with all parts in `[1, m]`. -/
def ValidPart (n m : Nat) (l : List Nat) : Prop :=
  NonInc l ∧ (∀ x ∈ l, 1 ≤ x ∧ x ≤ m) ∧ l.sum = n

theorem le_sum_of_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => nomatch h
  | a :: as, x, h => by
    cases h with
    | head => simp only [List.sum_cons]; omega
    | tail _ h' =>
      have := le_sum_of_mem h'
      simp only [List.sum_cons]; omega

theorem nonInc_iff_pairwise : ∀ l : List Nat, NonInc l ↔ l.Pairwise (· ≥ ·)
  | [] => by simp [NonInc]
  | [_] => by simp [NonInc]
  | a :: b :: rest => by
    constructor
    · rintro ⟨hab, hrest⟩
      have hp := (nonInc_iff_pairwise (b :: rest)).mp hrest
      rw [List.pairwise_cons]
      refine ⟨?_, hp⟩
      rw [List.pairwise_cons] at hp
      rintro x hx
      cases hx with
      | head => exact hab
      | tail _ hx' => exact Nat.le_trans (hp.1 x hx') hab
    · intro hp
      rw [List.pairwise_cons] at hp
      exact ⟨hp.1 b (List.Mem.head _), (nonInc_iff_pairwise (b :: rest)).mpr hp.2⟩

theorem nonInc_replicate_append (k v : Nat) {l : List Nat}
    (hl : NonInc l) (hbound : ∀ x ∈ l, x ≤ v) :
    NonInc (List.replicate k v ++ l) := by
  induction k with
  | zero => exact hl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    cases hk : List.replicate k v ++ l with
    | nil => trivial
    | cons y ys =>
      refine ⟨?_, by rw [← hk]; exact ih⟩
      have hy : y ∈ List.replicate k v ++ l := by rw [hk]; exact List.Mem.head _
      rw [List.mem_append] at hy
      cases hy with
      | inl h1 =>
        have := List.eq_of_mem_replicate h1
        omega
      | inr h2 => exact hbound y h2

theorem sum_replicate (k v : Nat) : (List.replicate k v).sum = k * v := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul]
    omega

theorem mem_addCopies_iff (v : Nat) (hv : v ≥ 1) (next : Nat → List (List Nat))
    (_hnext : ∀ rem l, l ∈ next rem → (∀ x ∈ l, x < v) ∧ l.sum = rem) :
    ∀ (bound k rem : Nat) (_hrem : rem ≤ bound) (l : List Nat),
      l ∈ addCopies v next bound k rem ↔
      ∃ j : Nat, k ≤ j ∧ (j - k) * v ≤ rem ∧
        ∃ rest ∈ next (rem - (j - k) * v), l = List.replicate j v ++ rest := by
  intro bound
  induction bound with
  | zero =>
    intro k rem hrem l
    have hrem0 : rem = 0 := Nat.eq_zero_of_le_zero hrem
    subst hrem0
    simp only [addCopies, List.mem_map]
    constructor
    · rintro ⟨rest, hrest, rfl⟩
      exact ⟨k, Nat.le_refl k, by simp, rest, by simpa using hrest, rfl⟩
    · rintro ⟨j, hkj, hjle, rest, hrest, rfl⟩
      have hjk : j - k = 0 := by
        cases h : j - k with
        | zero => rfl
        | succ d =>
          rw [h] at hjle
          have : (d + 1) * v ≥ 1 := Nat.mul_pos (Nat.succ_pos d) hv
          omega
      have hj : j = k := by omega
      subst hj
      exact ⟨rest, by simpa using hrest, rfl⟩
  | succ bound ih =>
    intro k rem hrem l
    simp only [addCopies]
    split
    · next hle =>
      rw [List.mem_append, List.mem_map, ih (k + 1) (rem - v) (by omega) l]
      constructor
      · rintro (⟨rest, hrest, rfl⟩ | ⟨j, hkj, hjle, rest, hrest, rfl⟩)
        · exact ⟨k, Nat.le_refl k, by simp, rest, by simpa using hrest, rfl⟩
        · refine ⟨j, by omega, ?_, rest, ?_, rfl⟩
          · have : (j - k) * v = v + (j - (k + 1)) * v := by
              have h1 : j - k = (j - (k + 1)) + 1 := by omega
              rw [h1, Nat.add_mul, Nat.one_mul]; omega
            omega
          · have : rem - (j - k) * v = rem - v - (j - (k + 1)) * v := by
              have h1 : j - k = (j - (k + 1)) + 1 := by omega
              rw [h1, Nat.add_mul, Nat.one_mul]; omega
            rw [this]; exact hrest
      · rintro ⟨j, hkj, hjle, rest, hrest, rfl⟩
        by_cases hjk : j = k
        · subst hjk
          exact Or.inl ⟨rest, by simpa using hrest, rfl⟩
        · right
          refine ⟨j, by omega, ?_, rest, ?_, rfl⟩
          · have : (j - k) * v = v + (j - (k + 1)) * v := by
              have h1 : j - k = (j - (k + 1)) + 1 := by omega
              rw [h1, Nat.add_mul, Nat.one_mul]; omega
            omega
          · have : rem - v - (j - (k + 1)) * v = rem - (j - k) * v := by
              have h1 : j - k = (j - (k + 1)) + 1 := by omega
              rw [h1, Nat.add_mul, Nat.one_mul]; omega
            rw [this]; exact hrest
    · next hgt =>
      simp only [List.mem_map]
      constructor
      · rintro ⟨rest, hrest, rfl⟩
        exact ⟨k, Nat.le_refl k, by simp, rest, by simpa using hrest, rfl⟩
      · rintro ⟨j, hkj, hjle, rest, hrest, rfl⟩
        have hjk : j = k := by
          cases Nat.eq_or_lt_of_le hkj with
          | inl h => exact h.symm
          | inr hlt =>
            have h1 : j - k ≥ 1 := by omega
            have h2 : (j - k) * v ≥ 1 * v := Nat.mul_le_mul_right v h1
            omega
        subst hjk
        exact ⟨rest, by simpa using hrest, rfl⟩

theorem count_replicate_append (v : Nat) (k : Nat) (rest : List Nat) (hrest : ∀ x ∈ rest, x ≠ v) :
    (List.replicate k v ++ rest).count v = k := by
  rw [List.count_append, List.count_replicate_self]
  have h0 : rest.count v = 0 := List.count_eq_zero.mpr (fun hm => hrest v hm rfl)
  omega

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hf : ∀ a b, f a = f b → a = b) (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨b, hb, hba⟩
    exact hnd.1 (hf b a hba ▸ hb)

theorem nodup_addCopies (v : Nat) (hv : v ≥ 1) (next : Nat → List (List Nat))
    (hnext : ∀ rem l, l ∈ next rem → (∀ x ∈ l, x < v) ∧ l.sum = rem)
    (hnd : ∀ rem, (next rem).Nodup) :
    ∀ (bound k rem : Nat) (_hrem : rem ≤ bound), (addCopies v next bound k rem).Nodup := by
  intro bound
  induction bound with
  | zero =>
    intro k rem _
    simp only [addCopies]
    exact nodup_map_inj (fun _ _ h => List.append_cancel_left h) (hnd rem)
  | succ bound ih =>
    intro k rem hrem
    simp only [addCopies]
    split
    · next hle =>
      rw [List.nodup_append]
      refine ⟨nodup_map_inj (fun _ _ h => List.append_cancel_left h) (hnd rem),
              ih (k + 1) (rem - v) (by omega), ?_⟩
      intro a ha b hb hab
      subst hab
      rw [List.mem_map] at ha
      rcases ha with ⟨r1, hr1, rfl⟩
      rw [mem_addCopies_iff v hv next hnext bound (k + 1) (rem - v) (by omega)] at hb
      rcases hb with ⟨j, hkj, _, r2, hr2, heq⟩
      have hc1 : (List.replicate k v ++ r1).count v = k :=
        count_replicate_append v k r1 (fun x hx => Nat.ne_of_lt ((hnext rem r1 hr1).1 x hx))
      have hc2 : (List.replicate j v ++ r2).count v = j :=
        count_replicate_append v j r2 (fun x hx => Nat.ne_of_lt ((hnext _ r2 hr2).1 x hx))
      rw [heq] at hc1
      omega
    · next _ =>
      exact nodup_map_inj (fun _ _ h => List.append_cancel_left h) (hnd rem)

theorem split_max_part (v : Nat) :
    ∀ (l : List Nat), NonInc l → (∀ x ∈ l, 1 ≤ x ∧ x ≤ v) →
      ∃ (k : Nat) (rest : List Nat),
        l = List.replicate k v ++ rest ∧ NonInc rest ∧ (∀ x ∈ rest, 1 ≤ x ∧ x < v)
  | [], _, _ => ⟨0, [], rfl, trivial, fun _ h => nomatch h⟩
  | x :: xs, hni, hbd => by
    have hx := hbd x (List.Mem.head _)
    have hxs_bd : ∀ y ∈ xs, 1 ≤ y ∧ y ≤ v := fun y hy => hbd y (List.Mem.tail _ hy)
    have hxs_ni : NonInc xs := by
      cases xs with
      | nil => trivial
      | cons y ys => exact hni.2
    by_cases hxv : x = v
    · rcases split_max_part v xs hxs_ni hxs_bd with ⟨k, rest, heq, hrni, hrbd⟩
      refine ⟨k + 1, rest, ?_, hrni, hrbd⟩
      rw [List.replicate_succ, List.cons_append, ← heq, hxv]
    · have hlt : x < v := by omega
      refine ⟨0, x :: xs, rfl, hni, ?_⟩
      intro y hy
      cases hy with
      | head => exact ⟨hx.1, hlt⟩
      | tail _ hy' =>
        have hpw := (nonInc_iff_pairwise (x :: xs)).mp hni
        rw [List.pairwise_cons] at hpw
        exact ⟨(hxs_bd y hy').1, Nat.lt_of_le_of_lt (hpw.1 y hy') hlt⟩

theorem mem_partitionsWithMax_and_nodup :
    ∀ (m n : Nat),
      (∀ l, l ∈ partitionsWithMax n m ↔ ValidPart n m l) ∧ (partitionsWithMax n m).Nodup := by
  intro m
  induction m with
  | zero =>
    intro n
    cases n with
    | zero =>
      refine ⟨fun l => ?_, by simp [partitionsWithMax]⟩
      simp only [partitionsWithMax, List.mem_singleton, ValidPart]
      constructor
      · rintro rfl; exact ⟨trivial, (fun _ h => nomatch h), rfl⟩
      · rintro ⟨_, hbd, _⟩
        cases l with
        | nil => rfl
        | cons x xs => have := hbd x (List.Mem.head _); omega
    | succ n =>
      refine ⟨fun l => ?_, by simp [partitionsWithMax]⟩
      simp only [partitionsWithMax, List.not_mem_nil, false_iff, ValidPart]
      rintro ⟨_, hbd, hsum⟩
      cases l with
      | nil => simp at hsum
      | cons x xs => have := hbd x (List.Mem.head _); omega
  | succ m ih =>
    intro n
    cases n with
    | zero =>
      refine ⟨fun l => ?_, by simp [partitionsWithMax]⟩
      simp only [partitionsWithMax, List.mem_singleton, ValidPart]
      constructor
      · rintro rfl; exact ⟨trivial, (fun _ h => nomatch h), rfl⟩
      · rintro ⟨_, hbd, hsum⟩
        cases l with
        | nil => rfl
        | cons x xs =>
          have := hbd x (List.Mem.head _)
          simp only [List.sum_cons] at hsum
          omega
    | succ n =>
      have hnext : ∀ rem l, l ∈ partitionsWithMax rem m → (∀ x ∈ l, x < m + 1) ∧ l.sum = rem := by
        intro rem l hl
        have hv := ((ih rem).1 l).mp hl
        exact ⟨fun x hx => Nat.lt_succ_of_le (hv.2.1 x hx).2, hv.2.2⟩
      have hnd_next : ∀ rem, (partitionsWithMax rem m).Nodup := fun rem => (ih rem).2
      refine ⟨fun l => ?_, ?_⟩
      · simp only [partitionsWithMax]
        rw [mem_addCopies_iff (m + 1) (Nat.succ_pos m) (fun rem => partitionsWithMax rem m) hnext
              (n + 1) 0 (n + 1) (Nat.le_refl _)]
        constructor
        · rintro ⟨j, _, hjle, rest, hrest, rfl⟩
          have hv := ((ih _).1 rest).mp hrest
          refine ⟨nonInc_replicate_append j (m + 1) hv.1 (fun x hx => Nat.le_succ_of_le (hv.2.1 x hx).2),
                  ?_, ?_⟩
          · intro x hx
            rw [List.mem_append] at hx
            cases hx with
            | inl h1 => have := List.eq_of_mem_replicate h1; omega
            | inr h2 => have := hv.2.1 x h2; omega
          · rw [List.sum_append, sum_replicate, hv.2.2]
            simp only [Nat.sub_zero] at hjle ⊢
            omega
        · rintro ⟨hni, hbd, hsum⟩
          rcases split_max_part (m + 1) l hni hbd with ⟨k, rest, rfl, hrni, hrbd⟩
          have hsum' : k * (m + 1) + rest.sum = n + 1 := by
            rw [List.sum_append, sum_replicate] at hsum; exact hsum
          refine ⟨k, Nat.zero_le k, by simp; omega, rest, ?_, rfl⟩
          apply ((ih _).1 rest).mpr
          refine ⟨hrni, fun x hx => ⟨(hrbd x hx).1, Nat.le_of_lt_succ (hrbd x hx).2⟩, ?_⟩
          simp only [Nat.sub_zero]; omega
      · simp only [partitionsWithMax]
        exact nodup_addCopies (m + 1) (Nat.succ_pos m) (fun rem => partitionsWithMax rem m)
                hnext hnd_next (n + 1) 0 (n + 1) (Nat.le_refl _)

def IsPartition (n : Nat) (l : List Nat) : Prop :=
  NonInc l ∧ (∀ x ∈ l, 1 ≤ x) ∧ l.sum = n

theorem mem_allPartitions (n : Nat) (l : List Nat) :
    l ∈ allPartitions n ↔ IsPartition n l := by
  simp only [allPartitions]
  rw [(mem_partitionsWithMax_and_nodup n n).1 l]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun x hx => (h2 x hx).1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun x hx => ⟨h2 x hx, ?_⟩, h3⟩
    have hle : x ≤ l.sum := le_sum_of_mem hx
    omega

theorem nodup_allPartitions (n : Nat) : (allPartitions n).Nodup :=
  (mem_partitionsWithMax_and_nodup n n).2

/-- Pigeonhole / injection counting lemma on duplicate-free lists. -/
theorem length_le_of_inj {α β : Type} [DecidableEq β]
    {L1 : List α} {L2 : List β} (hnd1 : L1.Nodup) (f : α → β)
    (hmem : ∀ x ∈ L1, f x ∈ L2)
    (hinj : ∀ x ∈ L1, ∀ y ∈ L1, f x = f y → x = y) :
    L1.length ≤ L2.length := by
  induction L1 generalizing L2 with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    rw [List.nodup_cons] at hnd1
    have ha_mem : f a ∈ L2 := hmem a (List.Mem.head _)
    have hle : as.length ≤ (L2.erase (f a)).length := by
      apply ih hnd1.2
      · intro x hx
        have hne : f x ≠ f a := fun heq =>
          hnd1.1 (hinj x (List.Mem.tail _ hx) a (List.Mem.head _) heq ▸ hx)
        exact List.mem_erase_of_ne hne |>.mpr (hmem x (List.Mem.tail _ hx))
      · intro x hx y hy hxy
        exact hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) hxy
    have herase : (L2.erase (f a)).length + 1 = L2.length := by
      have hpos : 0 < L2.length := List.length_pos_of_mem ha_mem
      rw [List.length_erase_of_mem ha_mem]; omega
    simp only [List.length_cons]
    omega

theorem length_eq_of_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    {L1 : List α} {L2 : List β} (hnd1 : L1.Nodup) (hnd2 : L2.Nodup)
    (f : α → β) (g : β → α)
    (hf : ∀ x ∈ L1, f x ∈ L2 ∧ g (f x) = x)
    (hg : ∀ y ∈ L2, g y ∈ L1 ∧ f (g y) = y) :
    L1.length = L2.length := by
  apply Nat.le_antisymm
  · exact length_le_of_inj hnd1 f (fun x hx => (hf x hx).1)
      (fun x hx y hy hxy => by rw [← (hf x hx).2, ← (hf y hy).2, hxy])
  · exact length_le_of_inj hnd2 g (fun y hy => (hg y hy).1)
      (fun x hx y hy hxy => by rw [← (hg x hx).2, ← (hg y hy).2, hxy])

theorem length_filter_split {α : Type} (L : List α) (P : α → Bool) :
    L.length = (L.filter P).length + (L.filter (fun x => !P x)).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    cases h : P a <;> simp [h, ih] <;> omega

/-! ## Section 2: `pGe`, `pOddGe`, `eEven`, Recurrences, and 2-Term Tail Bounds -/

def pGeList (L n : Nat) : List (List Nat) :=
  (allPartitions n).filter (fun l => l.all (fun x => decide (x ≥ L)))

def pGe (L n : Nat) : Nat := (pGeList L n).length

def p (n : Nat) : Nat := (allPartitions n).length

def pOddGeList (L n : Nat) : List (List Nat) :=
  (allPartitions n).filter (fun l => l.all (fun x => decide (x % 2 = 1 ∧ x ≥ L)))

def pOddGe (L n : Nat) : Nat := (pOddGeList L n).length

def pOdd (n : Nat) : Nat := pOddGe 1 n

def eEvenList (n : Nat) : List (List Nat) :=
  (allPartitions n).filter (fun l => l.all (fun x => decide (x % 2 = 1)) && decide (l.count 1 % 2 = 0))

def eEven (n : Nat) : Nat := (eEvenList n).length

theorem p_eq_pGe1 (n : Nat) : p n = pGe 1 n := by
  simp only [p, pGe, pGeList]
  congr 1
  symm
  apply List.filter_eq_self.mpr
  intro l hl
  rw [List.all_eq_true]
  intro x hx
  exact decide_eq_true (((mem_allPartitions n l).mp hl).2.1 x hx)

/-- Helper: inserting a value `v` into a non-increasing list in sorted (descending) order. -/
def insertDesc (v : Nat) : List Nat → List Nat
  | [] => [v]
  | a :: as => if v ≥ a then v :: a :: as else a :: insertDesc v as

theorem mem_insertDesc (v : Nat) (l : List Nat) (x : Nat) :
    x ∈ insertDesc v l ↔ x = v ∨ x ∈ l := by
  induction l with
  | nil => simp [insertDesc]
  | cons a as ih =>
    simp only [insertDesc]
    split
    · simp
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => by rcases h with rfl | rfl | hm <;> simp [*],
             fun h => by rcases h with rfl | rfl | hm <;> simp [*]⟩

theorem sum_insertDesc (v : Nat) (l : List Nat) : (insertDesc v l).sum = v + l.sum := by
  induction l with
  | nil => simp [insertDesc]
  | cons a as ih =>
    simp only [insertDesc]
    split
    · simp
    · simp only [List.sum_cons, ih]; omega

theorem nonInc_insertDesc (v : Nat) : ∀ {l : List Nat}, NonInc l → NonInc (insertDesc v l)
  | [], _ => trivial
  | [a], _ => by
    simp only [insertDesc]
    split
    · exact ⟨by assumption, trivial⟩
    · exact ⟨by omega, trivial⟩
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    simp only [insertDesc]
    split
    · next hv => exact ⟨hv, hab, hrest⟩
    · next hlt =>
      have ih := nonInc_insertDesc v hrest
      simp only [insertDesc] at ih ⊢
      split
      · next hvb =>
        simp only [hvb, ↓reduceIte] at ih
        exact ⟨by omega, ih⟩
      · next hltb =>
        simp only [hltb, ↓reduceIte] at ih
        exact ⟨hab, ih⟩

theorem count_insertDesc (v x : Nat) (l : List Nat) :
    (insertDesc v l).count x = l.count x + if v = x then 1 else 0 := by
  induction l with
  | nil =>
    simp only [insertDesc, List.count_cons, List.count_nil, Nat.zero_add]
    by_cases h : v = x
    · subst h; simp
    · have h' : (v == x) = false := beq_false_of_ne h
      simp [h, h']
  | cons a as ih =>
    simp only [insertDesc]
    split
    · simp only [List.count_cons]
      by_cases h : v = x
      · subst h; simp
      · have h' : (v == x) = false := beq_false_of_ne h
        simp [h, h']
    · simp only [List.count_cons, ih]; omega

theorem insertDesc_erase_of_mem {v : Nat} :
    ∀ {l : List Nat}, NonInc l → v ∈ l → insertDesc v (l.erase v) = l
  | [], _, h => nomatch h
  | [a], _, h => by
    have ha : v = a := List.mem_singleton.mp h
    subst ha; simp [insertDesc]
  | a :: b :: rest, ⟨hab, hrest⟩, h => by
    by_cases hva : v = a
    · subst hva
      simp only [List.erase_cons_head, insertDesc]
      split
      · rfl
      · omega
    · have hne : (a == v) = false := beq_false_of_ne (Ne.symm hva)
      have hv_in : v ∈ b :: rest := by
        cases h with
        | head => exact absurd rfl hva
        | tail _ hm => exact hm
      have hvb : v ≤ b := by
        have hpw := (nonInc_iff_pairwise (b :: rest)).mp hrest
        cases hv_in with
        | head => exact Nat.le_refl _
        | tail _ hm => exact (List.pairwise_cons.mp hpw).1 v hm
      have hlt : ¬ (v ≥ a) := by
        have : v ≤ a := Nat.le_trans hvb hab
        omega
      have her : (a :: b :: rest).erase v = a :: (b :: rest).erase v := by
        simp [hne]
      rw [her]
      simp only [insertDesc, hlt, ↓reduceIte]
      rw [insertDesc_erase_of_mem hrest hv_in]

theorem erase_insertDesc (v : Nat) : ∀ (l : List Nat), NonInc l → (insertDesc v l).erase v = l
  | [], _ => by simp [insertDesc]
  | a :: as, hni => by
    simp only [insertDesc]
    split
    · simp
    · next hlt =>
      have hne : (a == v) = false := beq_false_of_ne (by omega)
      have hni' : NonInc as := by
        cases as with
        | nil => trivial
        | cons _ _ => exact hni.2
      have her : (a :: insertDesc v as).erase v = a :: (insertDesc v as).erase v := by
        simp [hne]
      rw [her, erase_insertDesc v as hni']

theorem nonInc_erase (v : Nat) : ∀ {l : List Nat}, NonInc l → NonInc (l.erase v) := by
  intro l hni
  rw [nonInc_iff_pairwise] at hni ⊢
  exact hni.sublist List.erase_sublist

theorem sum_erase_of_mem {v : Nat} {l : List Nat} (hv : v ∈ l) : (l.erase v).sum + v = l.sum := by
  induction l with
  | nil => exact nomatch hv
  | cons a as ih =>
    by_cases hav : a = v
    · subst hav; simp; omega
    · have hne : (a == v) = false := beq_false_of_ne hav
      have hv' : v ∈ as := by
        cases hv with
        | head => exact absurd rfl hav
        | tail _ hm => exact hm
      have her : (a :: as).erase v = a :: as.erase v := by
        simp [hne]
      rw [her, List.sum_cons, List.sum_cons]
      have := ih hv'
      omega

theorem nonInc_append_singleton {l : List Nat} {v : Nat}
    (hni : NonInc l) (hle : ∀ x ∈ l, v ≤ x) : NonInc (l ++ [v]) := by
  rw [nonInc_iff_pairwise] at hni ⊢
  rw [List.pairwise_append]
  refine ⟨hni, by simp, fun x hx y hy => ?_⟩
  have hy' : y = v := List.mem_singleton.mp hy
  subst hy'
  exact hle x hx

/-- Recurrence for `pGe`: `pGe L n = (if n ≥ L then pGe L (n - L) else 0) + pGe (L + 1) n` for `L ≥ 1`. -/
theorem pGe_rec (L : Nat) (hL : L ≥ 1) (n : Nat) :
    pGe L n = (if n ≥ L then pGe L (n - L) else 0) + pGe (L + 1) n := by
  simp only [pGe]
  rw [length_filter_split (pGeList L n) (fun l => decide (L ∈ l))]
  congr 1
  · split
    · next hge =>
      apply length_eq_of_bij
        (((nodup_allPartitions n).filter _).filter _)
        ((nodup_allPartitions (n - L)).filter _)
        (fun l => l.erase L)
        (fun l => insertDesc L l)
      · intro l hl
        simp only [List.mem_filter, mem_allPartitions, List.all_eq_true, decide_eq_true_eq] at hl ⊢
        rcases hl with ⟨⟨⟨hni, hpos, hsum⟩, hall⟩, hmemL⟩
        refine ⟨⟨⟨nonInc_erase L hni,
                  fun x hx => hpos x (List.mem_of_mem_erase hx),
                  by have := sum_erase_of_mem hmemL; omega⟩,
                 fun x hx => hall x (List.mem_of_mem_erase hx)⟩,
                insertDesc_erase_of_mem hni hmemL⟩
      · intro l hl
        simp only [List.mem_filter, mem_allPartitions, List.all_eq_true, decide_eq_true_eq] at hl ⊢
        rcases hl with ⟨⟨hni, hpos, hsum⟩, hall⟩
        refine ⟨⟨⟨⟨nonInc_insertDesc L hni,
                   fun x hx => by
                     rw [mem_insertDesc] at hx
                     cases hx with | inl h => omega | inr h => exact hpos x h,
                   by rw [sum_insertDesc, hsum]; omega⟩,
                  fun x hx => by
                    rw [mem_insertDesc] at hx
                    cases hx with | inl h => omega | inr h => exact hall x h⟩,
                 (mem_insertDesc L l L).mpr (Or.inl rfl)⟩,
                erase_insertDesc L l hni⟩
    · next hlt =>
      have hempty : ((pGeList L n).filter (fun l => decide (L ∈ l))) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro l hl
        simp only [pGeList, List.mem_filter, mem_allPartitions, decide_eq_true_eq] at hl
        have hsum := hl.1.1.2.2
        have := le_sum_of_mem hl.2
        omega
      rw [hempty]; rfl
  · congr 1
    unfold pGeList
    rw [List.filter_filter]
    apply List.filter_congr
    intro l _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
               List.all_eq_true]
    constructor
    · rintro ⟨hnot, hall⟩ x hx
      have hxge := hall x hx
      have hne : x ≠ L := fun h => hnot (h ▸ hx)
      omega
    · intro hall
      exact ⟨fun hmem => by have := hall L hmem; omega,
             fun x hx => by have := hall x hx; omega⟩

/-- Recurrence for `pOddGe`: for odd `L ≥ 1`,
    `pOddGe L n = (if n ≥ L then pOddGe L (n - L) else 0) + pOddGe (L + 2) n`. -/
theorem pOddGe_rec (L : Nat) (hLodd : L % 2 = 1) (n : Nat) :
    pOddGe L n = (if n ≥ L then pOddGe L (n - L) else 0) + pOddGe (L + 2) n := by
  have hL : L ≥ 1 := by omega
  simp only [pOddGe]
  rw [length_filter_split (pOddGeList L n) (fun l => decide (L ∈ l))]
  congr 1
  · split
    · next hge =>
      apply length_eq_of_bij
        (((nodup_allPartitions n).filter _).filter _)
        ((nodup_allPartitions (n - L)).filter _)
        (fun l => l.erase L)
        (fun l => insertDesc L l)
      · intro l hl
        simp only [List.mem_filter, mem_allPartitions, List.all_eq_true, decide_eq_true_eq] at hl ⊢
        rcases hl with ⟨⟨⟨hni, hpos, hsum⟩, hall⟩, hmemL⟩
        refine ⟨⟨⟨nonInc_erase L hni,
                  fun x hx => hpos x (List.mem_of_mem_erase hx),
                  by have := sum_erase_of_mem hmemL; omega⟩,
                 fun x hx => hall x (List.mem_of_mem_erase hx)⟩,
                insertDesc_erase_of_mem hni hmemL⟩
      · intro l hl
        simp only [List.mem_filter, mem_allPartitions, List.all_eq_true, decide_eq_true_eq] at hl ⊢
        rcases hl with ⟨⟨hni, hpos, hsum⟩, hall⟩
        refine ⟨⟨⟨⟨nonInc_insertDesc L hni,
                   fun x hx => by
                     rw [mem_insertDesc] at hx
                     cases hx with | inl h => omega | inr h => exact hpos x h,
                   by rw [sum_insertDesc, hsum]; omega⟩,
                  fun x hx => by
                    rw [mem_insertDesc] at hx
                    cases hx with | inl h => subst h; exact ⟨hLodd, Nat.le_refl _⟩ | inr h => exact hall x h⟩,
                 (mem_insertDesc L l L).mpr (Or.inl rfl)⟩,
                erase_insertDesc L l hni⟩
    · next hlt =>
      have hempty : ((pOddGeList L n).filter (fun l => decide (L ∈ l))) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro l hl
        simp only [pOddGeList, List.mem_filter, mem_allPartitions, decide_eq_true_eq] at hl
        have hsum := hl.1.1.2.2
        have := le_sum_of_mem hl.2
        omega
      rw [hempty]; rfl
  · congr 1
    unfold pOddGeList
    rw [List.filter_filter]
    apply List.filter_congr
    intro l _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
               List.all_eq_true]
    constructor
    · rintro ⟨hnot, hall⟩ x hx
      have ⟨hodd, hxge⟩ := hall x hx
      have hne : x ≠ L := fun h => hnot (h ▸ hx)
      exact ⟨hodd, by omega⟩
    · intro hall
      exact ⟨fun hmem => by have := (hall L hmem).2; omega,
             fun x hx => ⟨(hall x hx).1, by have := (hall x hx).2; omega⟩⟩

/-- Recurrence for `eEven`: `eEven n = (if n ≥ 2 then eEven (n - 2) else 0) + pOddGe 3 n`. -/
theorem eEven_rec (n : Nat) :
    eEven n = (if n ≥ 2 then eEven (n - 2) else 0) + pOddGe 3 n := by
  simp only [eEven, pOddGe]
  rw [length_filter_split (eEvenList n) (fun l => decide (l.count 1 ≥ 2))]
  congr 1
  · split
    · next hge =>
      apply length_eq_of_bij
        (((nodup_allPartitions n).filter _).filter _)
        ((nodup_allPartitions (n - 2)).filter _)
        (fun l => (l.erase 1).erase 1)
        (fun l => insertDesc 1 (insertDesc 1 l))
      · intro l hl
        simp only [List.mem_filter, mem_allPartitions, Bool.and_eq_true,
                   List.all_eq_true, decide_eq_true_eq] at hl ⊢
        rcases hl with ⟨⟨⟨hni, hpos, hsum⟩, hall, hev⟩, hc2⟩
        have hm1 : 1 ∈ l := List.count_pos_iff.mp (by omega)
        have hc_er1 : (l.erase 1).count 1 = l.count 1 - 1 := List.count_erase_self
        have hm2 : 1 ∈ l.erase 1 := List.count_pos_iff.mp (by omega)
        have hc_er2 : ((l.erase 1).erase 1).count 1 = l.count 1 - 2 := by
          rw [List.count_erase_self, hc_er1]; omega
        refine ⟨⟨⟨nonInc_erase 1 (nonInc_erase 1 hni),
                  fun x hx => hpos x (List.mem_of_mem_erase (List.mem_of_mem_erase hx)),
                  by have h1 := sum_erase_of_mem hm1
                     have h2 := sum_erase_of_mem hm2; omega⟩,
                 fun x hx => hall x (List.mem_of_mem_erase (List.mem_of_mem_erase hx)),
                 by omega⟩, ?_⟩
        rw [insertDesc_erase_of_mem (nonInc_erase 1 hni) hm2, insertDesc_erase_of_mem hni hm1]
      · intro l hl
        simp only [List.mem_filter, mem_allPartitions, Bool.and_eq_true,
                   List.all_eq_true, decide_eq_true_eq] at hl ⊢
        rcases hl with ⟨⟨hni, hpos, hsum⟩, hall, hev⟩
        have hc : (insertDesc 1 (insertDesc 1 l)).count 1 = l.count 1 + 2 := by
          rw [count_insertDesc, count_insertDesc]; simp
        refine ⟨⟨⟨⟨nonInc_insertDesc 1 (nonInc_insertDesc 1 hni),
                   fun x hx => by
                     rw [mem_insertDesc, mem_insertDesc] at hx
                     rcases hx with rfl | rfl | hx'
                     · omega
                     · omega
                     · exact hpos x hx',
                   by rw [sum_insertDesc, sum_insertDesc, hsum]; omega⟩,
                  fun x hx => by
                    rw [mem_insertDesc, mem_insertDesc] at hx
                    rcases hx with rfl | rfl | hx'
                    · rfl
                    · rfl
                    · exact hall x hx',
                  by omega⟩, by omega⟩, ?_⟩
        rw [erase_insertDesc 1 _ (nonInc_insertDesc 1 hni), erase_insertDesc 1 l hni]
    · next hlt =>
      have hempty : ((eEvenList n).filter (fun l => decide (l.count 1 ≥ 2))) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro l hl
        simp only [eEvenList, List.mem_filter, mem_allPartitions, decide_eq_true_eq] at hl
        have hsum := hl.1.1.2.2
        have hm1 : 1 ∈ l := List.count_pos_iff.mp (by omega)
        have hc_er1 : (l.erase 1).count 1 = l.count 1 - 1 := List.count_erase_self
        have hm2 : 1 ∈ l.erase 1 := List.count_pos_iff.mp (by omega)
        have h1 := sum_erase_of_mem hm1
        have h2 := sum_erase_of_mem hm2
        omega
      rw [hempty]; rfl
  · congr 1
    unfold eEvenList pOddGeList
    rw [List.filter_filter]
    apply List.filter_congr
    intro l _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
               List.all_eq_true]
    constructor
    · rintro ⟨hlt2, ⟨hall, hev⟩⟩ x hx
      have hodd := hall x hx
      have hc0 : l.count 1 = 0 := by omega
      have hne1 : x ≠ 1 := fun h => by
        subst h
        have := List.count_pos_iff.mpr hx
        omega
      exact ⟨hodd, by omega⟩
    · intro hall
      have hnot1 : 1 ∉ l := fun h => by have := (hall 1 h).2; omega
      have hc0 : l.count 1 = 0 := List.count_eq_zero.mpr hnot1
      exact ⟨by omega, ⟨fun x hx => (hall x hx).1, by omega⟩⟩

/-- `pOdd n = eEven n + (if n ≥ 1 then eEven (n - 1) else 0)`. -/
theorem pOdd_eq_eEven (n : Nat) :
    pOdd n = eEven n + (if n ≥ 1 then eEven (n - 1) else 0) := by
  simp only [pOdd, pOddGe, eEven]
  rw [length_filter_split (pOddGeList 1 n) (fun l => decide (l.count 1 % 2 = 0))]
  congr 1
  · congr 1
    unfold pOddGeList eEvenList
    rw [List.filter_filter]
    apply List.filter_congr
    intro l hl
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    have hpos := ((mem_allPartitions n l).mp hl).2.1
    constructor
    · rintro ⟨hev, hall⟩; exact ⟨fun x hx => (hall x hx).1, hev⟩
    · rintro ⟨hall, hev⟩; exact ⟨hev, fun x hx => ⟨hall x hx, hpos x hx⟩⟩
  · split
    · next hge =>
      apply length_eq_of_bij
        (((nodup_allPartitions n).filter _).filter _)
        ((nodup_allPartitions (n - 1)).filter _)
        (fun l => l.erase 1)
        (fun l => insertDesc 1 l)
      · intro l hl
        simp only [List.mem_filter, mem_allPartitions, Bool.and_eq_true,
                   Bool.not_eq_true', List.all_eq_true, decide_eq_false_iff_not, decide_eq_true_eq] at hl ⊢
        rcases hl with ⟨⟨⟨hni, hpos, hsum⟩, hall⟩, hodd1⟩
        have hm1 : 1 ∈ l := List.count_pos_iff.mp (by omega)
        have hce : (l.erase 1).count 1 = l.count 1 - 1 := List.count_erase_self
        refine ⟨⟨⟨nonInc_erase 1 hni,
                  fun x hx => hpos x (List.mem_of_mem_erase hx),
                  by have := sum_erase_of_mem hm1; omega⟩,
                 fun x hx => (hall x (List.mem_of_mem_erase hx)).1,
                 by omega⟩,
                insertDesc_erase_of_mem hni hm1⟩
      · intro l hl
        simp only [List.mem_filter, mem_allPartitions, Bool.and_eq_true,
                   Bool.not_eq_true', List.all_eq_true, decide_eq_false_iff_not, decide_eq_true_eq] at hl ⊢
        rcases hl with ⟨⟨hni, hpos, hsum⟩, hall, hev⟩
        have hci : (insertDesc 1 l).count 1 = l.count 1 + 1 := by
          rw [count_insertDesc]; simp
        refine ⟨⟨⟨⟨nonInc_insertDesc 1 hni,
                   fun x hx => by
                     rw [mem_insertDesc] at hx
                     cases hx with | inl h => omega | inr h => exact hpos x h,
                   by rw [sum_insertDesc, hsum]; omega⟩,
                  fun x hx => by
                    rw [mem_insertDesc] at hx
                    cases hx with
                    | inl h => subst h; exact ⟨rfl, Nat.le_refl 1⟩
                    | inr h => exact ⟨hall x h, hpos x h⟩⟩,
                 by omega⟩,
                erase_insertDesc 1 l hni⟩
    · next hlt =>
      have hempty : ((pOddGeList 1 n).filter (fun l => !decide (l.count 1 % 2 = 0))) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro l hl
        simp only [pOddGeList, List.mem_filter, mem_allPartitions, Bool.not_eq_true',
                   decide_eq_false_iff_not] at hl
        have hsum := hl.1.1.2.2
        have hm1 : 1 ∈ l := List.count_pos_iff.mp (by omega)
        have := le_sum_of_mem hm1
        omega
      rw [hempty]; rfl

/-- Helper: decrement the last element of a non-empty list by `d`. -/
def decLast (d : Nat) : List Nat → List Nat
  | [] => []
  | [x] => [x - d]
  | a :: b :: rest => a :: decLast d (b :: rest)

def incLast (d : Nat) : List Nat → List Nat
  | [] => []
  | [x] => [x + d]
  | a :: b :: rest => a :: incLast d (b :: rest)

theorem decLast_ne_nil (d : Nat) : ∀ {l : List Nat}, l ≠ [] → decLast d l ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [decLast]
  | _ :: _ :: _, _ => by simp [decLast]

theorem incLast_cons_of_ne_nil (d a : Nat) {l : List Nat} (hl : l ≠ []) :
    incLast d (a :: l) = a :: incLast d l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

theorem incLast_decLast (d : Nat) :
    ∀ (l : List Nat), (∀ x ∈ l, x ≥ d) → incLast d (decLast d l) = l
  | [], _ => rfl
  | [x], hx => by
    have := hx x (List.Mem.head _)
    simp only [decLast, incLast]; congr 1; omega
  | a :: b :: rest, hx => by
    simp only [decLast]
    rw [incLast_cons_of_ne_nil d a (decLast_ne_nil d (by simp))]
    congr 1
    exact incLast_decLast d (b :: rest) (fun x h => hx x (List.Mem.tail _ h))

theorem sum_decLast (d : Nat) :
    ∀ (l : List Nat), l ≠ [] → (∀ x ∈ l, x ≥ d) → (decLast d l).sum + d = l.sum
  | [], h, _ => absurd rfl h
  | [x], _, hx => by
    have := hx x (List.Mem.head _)
    simp only [decLast, List.sum_cons, List.sum_nil]; omega
  | a :: b :: rest, _, hx => by
    simp only [decLast, List.sum_cons]
    have ih := sum_decLast d (b :: rest) (by simp) (fun x h => hx x (List.Mem.tail _ h))
    simp only [List.sum_cons] at ih
    omega

theorem nonInc_decLast (d : Nat) :
    ∀ {l : List Nat}, NonInc l → NonInc (decLast d l)
  | [], _ => trivial
  | [_], _ => trivial
  | [a, b], ⟨hab, _⟩ => ⟨by omega, trivial⟩
  | a :: b :: c :: rest, ⟨hab, hbc, hrest⟩ => by
    simp only [decLast]
    exact ⟨hab, nonInc_decLast d (l := b :: c :: rest) ⟨hbc, hrest⟩⟩

theorem mem_decLast (d : Nat) :
    ∀ {l : List Nat} {x : Nat}, x ∈ decLast d l →
      x ∈ l ∨ ∃ y ∈ l, x = y - d
  | [], _, h => nomatch h
  | [a], x, h => by
    simp only [decLast, List.mem_singleton] at h
    exact Or.inr ⟨a, List.Mem.head _, h⟩
  | a :: b :: rest, x, h => by
    simp only [decLast, List.mem_cons] at h
    cases h with
    | inl hxa => exact Or.inl (hxa ▸ List.Mem.head _)
    | inr hx =>
      cases mem_decLast d hx with
      | inl hm => exact Or.inl (List.Mem.tail _ hm)
      | inr hex =>
        rcases hex with ⟨y, hy, hxy⟩
        exact Or.inr ⟨y, List.Mem.tail _ hy, hxy⟩

/-- 2-term tail bound for `pGe`: for `L ≥ 2` and `n ≥ 1`,
    `pGe L n ≤ pGe L (n - 1) + (if n ≥ L then pGe L (n - L) else 0)`. -/
theorem pGe_le_step (L : Nat) (hL : L ≥ 2) (n : Nat) (hn : n ≥ 1) :
    pGe L n ≤ pGe L (n - 1) + (if n ≥ L then pGe L (n - L) else 0) := by
  rw [pGe_rec L (by omega) n]
  have hle : pGe (L + 1) n ≤ pGe L (n - 1) := by
    apply length_le_of_inj ((nodup_allPartitions n).filter _) (decLast 1)
    · intro l hl
      simp only [pGeList, List.mem_filter, mem_allPartitions, List.all_eq_true, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨⟨hni, _, hsum⟩, hall⟩
      have hne : l ≠ [] := fun h => by subst h; simp at hsum; omega
      have hge1 : ∀ x ∈ l, x ≥ 1 := fun x hx => by have := hall x hx; omega
      refine ⟨⟨nonInc_decLast 1 hni,
               (fun x hx => by
                 cases mem_decLast 1 hx with
                 | inl hm => have := hall x hm; omega
                 | inr hex => rcases hex with ⟨y, hy, rfl⟩; have := hall y hy; omega),
               by have := sum_decLast 1 l hne hge1; omega⟩,
              fun x hx => by
                cases mem_decLast 1 hx with
                | inl hm => have := hall x hm; omega
                | inr hex => rcases hex with ⟨y, hy, rfl⟩; have := hall y hy; omega⟩
    · intro l1 hl1 l2 hl2 heq
      simp only [List.mem_filter, List.all_eq_true, decide_eq_true_eq] at hl1 hl2
      have h1 := incLast_decLast 1 l1 (fun x hx => by have := hl1.2 x hx; omega)
      have h2 := incLast_decLast 1 l2 (fun x hx => by have := hl2.2 x hx; omega)
      rw [← h1, ← h2, heq]
  omega

/-- 2-term tail bound for `pOddGe`: for odd `L ≥ 3` and `n ≥ 1`,
    `pOddGe L n ≤ (if n ≥ 2 then pOddGe L (n - 2) else 0) + (if n ≥ L then pOddGe L (n - L) else 0)`. -/
theorem pOddGe_le_step (L : Nat) (hLodd : L % 2 = 1) (hL : L ≥ 3) (n : Nat) (hn : n ≥ 1) :
    pOddGe L n ≤ (if n ≥ 2 then pOddGe L (n - 2) else 0) + (if n ≥ L then pOddGe L (n - L) else 0) := by
  rw [pOddGe_rec L hLodd n]
  have hle : pOddGe (L + 2) n ≤ (if n ≥ 2 then pOddGe L (n - 2) else 0) := by
    split
    · next hge2 =>
      apply length_le_of_inj ((nodup_allPartitions n).filter _) (decLast 2)
      · intro l hl
        simp only [pOddGeList, List.mem_filter, mem_allPartitions, List.all_eq_true, decide_eq_true_eq] at hl ⊢
        rcases hl with ⟨⟨hni, _, hsum⟩, hall⟩
        have hne : l ≠ [] := fun h => by subst h; simp at hsum; omega
        have hge2' : ∀ x ∈ l, x ≥ 2 := fun x hx => by have := (hall x hx).2; omega
        refine ⟨⟨nonInc_decLast 2 hni,
                 (fun x hx => by
                   cases mem_decLast 2 hx with
                   | inl hm => have := (hall x hm).2; omega
                   | inr hex => rcases hex with ⟨y, hy, rfl⟩; have := (hall y hy).2; omega),
                 by have := sum_decLast 2 l hne hge2'; omega⟩,
                fun x hx => by
                  cases mem_decLast 2 hx with
                  | inl hm => exact ⟨(hall x hm).1, by have := (hall x hm).2; omega⟩
                  | inr hex => rcases hex with ⟨y, hy, rfl⟩
                               exact ⟨by have := (hall y hy).1; have := (hall y hy).2; omega,
                                      by have := (hall y hy).2; omega⟩⟩
      · intro l1 hl1 l2 hl2 heq
        simp only [List.mem_filter, List.all_eq_true, decide_eq_true_eq] at hl1 hl2
        have h1 := incLast_decLast 2 l1 (fun x hx => by have := (hl1.2 x hx).2; omega)
        have h2 := incLast_decLast 2 l2 (fun x hx => by have := (hl2.2 x hx).2; omega)
        rw [← h1, ← h2, heq]
    · next hlt2 =>
      have hempty : pOddGeList (L + 2) n = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro l hl
        simp only [pOddGeList, List.mem_filter, mem_allPartitions, List.all_eq_true, decide_eq_true_eq] at hl
        cases l with
        | nil => have := hl.1.2.2; simp at this; omega
        | cons x xs =>
          have hx := (hl.2 x (List.Mem.head _)).2
          have hsum := hl.1.2.2
          simp only [List.sum_cons] at hsum
          omega
      simp only [pOddGe, hempty, List.length_nil]
      exact Nat.le_refl 0
  omega

/-! ## Section 3: Finite Algebraic Convolution & 2-Term Sweep Framework -/

/-- Sum `f 0 + f 1 + ... + f (n - 1)` in `Int`. -/
def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

theorem sumInt_congr {f g : Nat → Int} {n : Nat} (h : ∀ j, j < n → f j = g j) :
    sumInt f n = sumInt g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem sumInt_add (f g : Nat → Int) (n : Nat) :
    sumInt (fun j => f j + g j) n = sumInt f n + sumInt g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih]; omega

theorem sumInt_nonneg {f : Nat → Int} {n : Nat} (h : ∀ j, j < n → f j ≥ 0) :
    sumInt f n ≥ 0 := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt]
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumInt_shift (f : Nat → Int) (d n : Nat) :
    sumInt (fun j => if j ≥ d then f (j - d) else 0) (n + 1) =
    if n ≥ d then sumInt f (n - d + 1) else 0 := by
  induction n with
  | zero =>
    by_cases hd : 0 ≥ d
    · have hd0 : d = 0 := by omega
      subst hd0; simp [sumInt]
    · simp [sumInt, hd]
  | succ n ih =>
    rw [sumInt, ih]
    by_cases h1 : n + 1 ≥ d
    · by_cases h2 : n ≥ d
      · have hsub : n + 1 - d = (n - d) + 1 := by omega
        simp only [h1, h2, ↓reduceIte, hsub]
        rfl
      · have heq : n + 1 = d := by omega
        subst heq
        simp only [h1, h2, ↓reduceIte, Nat.sub_self]
        rfl
    · have h2 : ¬ (n ≥ d) := by omega
      simp [h1, h2]

/-- Discrete convolution `(f * g)(n) = ∑_{j=0}^n f(j) * g(n - j)`. -/
def conv (f g : Nat → Int) (n : Nat) : Int :=
  sumInt (fun j => f j * g (n - j)) (n + 1)

/-- Dividing a power series `s` by `(1 - q^d)`:
    `divStep d s n = s n + s (n - d) + s (n - 2d) + ...` (using structural recursion on `fuel`). -/
def divStepAux (d : Nat) (s : Nat → Int) : Nat → Nat → Int
  | 0, n => s n
  | fuel + 1, n => if n ≥ d then s n + divStepAux d s fuel (n - d) else s n

def divStep (d : Nat) (s : Nat → Int) (n : Nat) : Int :=
  divStepAux d s n n

theorem divStepAux_eq_of_ge (d : Nat) (hd : d ≥ 1) (s : Nat → Int) :
    ∀ (f1 f2 n : Nat), f1 ≥ n → f2 ≥ n → divStepAux d s f1 n = divStepAux d s f2 n := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n h1 h2
    have hn : n = 0 := by omega
    subst hn
    cases f2 with
    | zero => rfl
    | succ f2 => simp only [divStepAux]; split; omega; rfl
  | succ f1 ih =>
    intro f2 n h1 h2
    cases f2 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      simp only [divStepAux]; split; omega; rfl
    | succ f2 =>
      simp only [divStepAux]
      split
      · next hge =>
        congr 1
        exact ih f2 (n - d) (by omega) (by omega)
      · rfl

theorem divStep_rec (d : Nat) (hd : d ≥ 1) (s : Nat → Int) (n : Nat) :
    divStep d s n = (if n ≥ d then divStep d s (n - d) else 0) + s n := by
  cases n with
  | zero =>
    have hlt : ¬ (0 ≥ d) := by omega
    simp [divStep, divStepAux, hlt]
  | succ n =>
    simp only [divStep, divStepAux]
    split
    · next hge =>
      rw [divStepAux_eq_of_ge d hd s n (n + 1 - d) (n + 1 - d) (by omega) (Nat.le_refl _)]
      omega
    · omega

/-- Key convolution identity: if `gPrev n = (if n ≥ d then gPrev (n - d) else 0) + gNext n`,
    then `conv s gPrev n = conv (divStep d s) gNext n` for all `n`. -/
theorem conv_divStep (d : Nat) (hd : d ≥ 1) (s gPrev gNext : Nat → Int)
    (hg : ∀ n, gPrev n = (if n ≥ d then gPrev (n - d) else 0) + gNext n) :
    ∀ n, conv s gPrev n = conv (divStep d s) gNext n := by
  intro n
  have hstrong : ∀ m, m ≤ n → conv s gPrev m = conv (divStep d s) gNext m := by
    induction n with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [conv, sumInt, Nat.sub_zero]
      have h0 : ¬ (0 ≥ d) := by omega
      have hg0 : gPrev 0 = gNext 0 := by have := hg 0; simp [h0] at this; exact this
      have hs0 : divStep d s 0 = s 0 := by have := divStep_rec d hd s 0; simp [h0] at this; exact this
      rw [hg0, hs0]
    | succ n ih =>
      intro m hm
      by_cases hle : m ≤ n
      · exact ih m hle
      · have hmeq : m = n + 1 := by omega
        subst hmeq
        -- Expand `conv (divStep d s) gNext (n + 1)` using `divStep_rec`:
        have hstep : conv (divStep d s) gNext (n + 1) =
            (if n + 1 ≥ d then conv (divStep d s) gNext (n + 1 - d) else 0) + conv s gNext (n + 1) := by
          simp only [conv]
          have h1 : sumInt (fun j => divStep d s j * gNext (n + 1 - j)) (n + 1 + 1) =
              sumInt (fun j => (if j ≥ d then divStep d s (j - d) * gNext (n + 1 - j) else 0) +
                               s j * gNext (n + 1 - j)) (n + 1 + 1) := by
            apply sumInt_congr
            intro j _
            rw [divStep_rec d hd s j]
            split
            · rw [Int.add_mul]
            · simp
          rw [h1, sumInt_add]
          congr 1
          have h2 : sumInt (fun j => if j ≥ d then divStep d s (j - d) * gNext (n + 1 - j) else 0) (n + 1 + 1) =
              sumInt (fun j => if j ≥ d then divStep d s (j - d) * gNext (n + 1 - d - (j - d)) else 0) (n + 1 + 1) := by
            apply sumInt_congr
            intro j _
            split
            · next hj =>
              have : n + 1 - j = n + 1 - d - (j - d) := by omega
              rw [this]
            · rfl
          rw [h2]
          exact sumInt_shift (fun j => divStep d s j * gNext (n + 1 - d - j)) d (n + 1)
        -- Expand `conv s gPrev (n + 1)` using `hg`:
        have hprev : conv s gPrev (n + 1) =
            (if n + 1 ≥ d then conv s gPrev (n + 1 - d) else 0) + conv s gNext (n + 1) := by
          simp only [conv]
          have h1 : sumInt (fun j => s j * gPrev (n + 1 - j)) (n + 1 + 1) =
              sumInt (fun j => (if n + 1 - j ≥ d then s j * gPrev (n + 1 - j - d) else 0) +
                               s j * gNext (n + 1 - j)) (n + 1 + 1) := by
            apply sumInt_congr
            intro j _
            rw [hg (n + 1 - j)]
            split
            · rw [Int.mul_add]
            · simp
          rw [h1, sumInt_add]
          congr 1
          by_cases hge : n + 1 ≥ d
          · simp only [hge, ↓reduceIte]
            -- Split sum at n + 1 - d + 1
            have hsplit : ∀ k, k ≤ n + 1 + 1 → k ≥ n + 1 - d + 1 →
                sumInt (fun j => if n + 1 - j ≥ d then s j * gPrev (n + 1 - j - d) else 0) k =
                sumInt (fun j => s j * gPrev (n + 1 - d - j)) (n + 1 - d + 1) := by
              intro k hk1 hk2
              induction k with
              | zero => omega
              | succ k ihk =>
                by_cases hkeq : k = n + 1 - d
                · subst hkeq
                  apply sumInt_congr
                  intro j hj
                  have hj' : n + 1 - j ≥ d := by omega
                  have hsub : n + 1 - j - d = n + 1 - d - j := by omega
                  simp [hj', hsub]
                · rw [sumInt]
                  have hkge : k ≥ n + 1 - d + 1 := by omega
                  rw [ihk (by omega) hkge]
                  have hnot : ¬ (n + 1 - k ≥ d) := by omega
                  simp [hnot]
            exact hsplit (n + 1 + 1) (Nat.le_refl _) (by omega)
          · simp only [hge, ↓reduceIte]
            have hzero : sumInt (fun j => if n + 1 - j ≥ d then s j * gPrev (n + 1 - j - d) else 0) (n + 1 + 1) =
                sumInt (fun _ => 0) (n + 1 + 1) := by
              apply sumInt_congr
              intro j _
              have hnot : ¬ (n + 1 - j ≥ d) := by omega
              simp [hnot]
            rw [hzero]
            clear hzero
            induction (n + 1 + 1) with
            | zero => rfl
            | succ k ihk => simp [sumInt, ihk]
        rw [hprev, hstep]
        split
        · next hge => rw [ih (n + 1 - d) (by omega)]
        · rfl
  exact hstrong n (Nat.le_refl n)

/-- Stepwise eventual positivity: if `s j ≥ 0` for all `j ≥ M` and `divStep d s j > 0`
    for `M ≤ j < M + d`, then `divStep d s j > 0` for all `j ≥ M`. -/
theorem divStep_pos_from (d : Nat) (hd : d ≥ 1) (s : Nat → Int) (M : Nat)
    (hs : ∀ j, j ≥ M → s j ≥ 0)
    (hbase : ∀ j, M ≤ j → j < M + d → divStep d s j > 0) :
    ∀ j, j ≥ M → divStep d s j > 0 := by
  intro j
  have hstrong : ∀ k, k ≤ j → k ≥ M → divStep d s k > 0 := by
    induction j with
    | zero =>
      intro k hk1 hk2
      have hk0 : k = 0 := by omega
      subst hk0
      exact hbase 0 hk2 (by omega)
    | succ j ih =>
      intro k hk1 hk2
      by_cases hle : k ≤ j
      · exact ih k hle hk2
      · have hkeq : k = j + 1 := by omega
        subst hkeq
        by_cases hwin : j + 1 < M + d
        · exact hbase (j + 1) hk2 hwin
        · rw [divStep_rec d hd s (j + 1)]
          have hge : j + 1 ≥ d := by omega
          simp only [hge, ↓reduceIte]
          have h1 := ih (j + 1 - d) (by omega) (by omega)
          have h2 := hs (j + 1) hk2
          omega
  exact hstrong j (Nat.le_refl j)

/-- 2-Term Sweep Positivity Theorem:
    If `g 0 = 1`, `g m ≥ 0`, and `g m ≤ g(m-d) + g(m-L)` for all `m ≥ 1`,
    and `a` is supported on `0..U` with `t j = s j + a j - a(j-d) - a(j-L)`
    satisfying `t j ≥ 0` for all `j` and `t j > 0` for all `j > U`,
    then `conv s g n > 0` for all `n > U`. -/
theorem conv_pos_of_sweep (d L U : Nat) (s g : Nat → Int) (a : Nat → Nat)
    (hg0 : g 0 = 1)
    (hg_nonneg : ∀ m, g m ≥ 0)
    (hg_step : ∀ m, m ≥ 1 →
      (if m ≥ d then g (m - d) else 0) + (if m ≥ L then g (m - L) else 0) - g m ≥ 0)
    (ha_supp : ∀ j, j > U → a j = 0)
    (t : Nat → Int)
    (ht_def : ∀ j, t j = s j + (a j : Int)
      - (if j ≥ d then (a (j - d) : Int) else 0)
      - (if j ≥ L then (a (j - L) : Int) else 0))
    (ht_nonneg : ∀ j, t j ≥ 0)
    (ht_pos : ∀ j, j > U → t j > 0) :
    ∀ n, n > U → conv s g n > 0 := by
  intro n hn
  let err : Nat → Int := fun j =>
    (a j : Int) * ((if n - j ≥ d then g (n - j - d) else 0) +
                   (if n - j ≥ L then g (n - j - L) else 0) - g (n - j))
  -- First show `conv t g n + sumInt err (n + 1) = conv s g n`? Actually `conv s g n = conv t g n + sumInt err (n + 1)`!
  -- Wait: t j * g(n-j) = s j * g(n-j) + a j * g(n-j) - a(j-d)*g(n-j) - a(j-L)*g(n-j)
  -- Summing over j = 0..n:
  --   ∑ a(j-d) * g(n-j) = ∑_{j=0}^{n-d} a j * g(n - d - j) = ∑_{j=0}^n a j * (if n-j ≥ d then g(n-j-d) else 0)!
  have hshift_mul : ∀ (k : Nat),
      sumInt (fun j => (if j ≥ k then (a (j - k) : Int) else 0) * g (n - j)) (n + 1) =
      sumInt (fun j => (a j : Int) * (if n - j ≥ k then g (n - j - k) else 0)) (n + 1) := by
    intro k
    have h1 : sumInt (fun j => (if j ≥ k then (a (j - k) : Int) else 0) * g (n - j)) (n + 1) =
        sumInt (fun j => if j ≥ k then (a (j - k) : Int) * g (n - k - (j - k)) else 0) (n + 1) := by
      apply sumInt_congr
      intro j _
      split
      · next hj =>
        have hsub : n - j = n - k - (j - k) := by omega
        rw [hsub]
      · simp
    rw [h1, sumInt_shift (fun j => (a j : Int) * g (n - k - j)) k n]
    by_cases hnk : n ≥ k
    · simp only [hnk, ↓reduceIte]
      have hsplit : ∀ m, m ≤ n + 1 → m ≥ n - k + 1 →
          sumInt (fun j => (a j : Int) * (if n - j ≥ k then g (n - j - k) else 0)) m =
          sumInt (fun j => (a j : Int) * g (n - k - j)) (n - k + 1) := by
        intro m hm1 hm2
        induction m with
        | zero => omega
        | succ m ihm =>
          by_cases hmeq : m = n - k
          · subst hmeq
            apply sumInt_congr
            intro j hj
            have hj' : n - j ≥ k := by omega
            have hsub : n - j - k = n - k - j := by omega
            simp [hj', hsub]
          · rw [sumInt, ihm (by omega) (by omega)]
            have hnot : ¬ (n - m ≥ k) := by omega
            simp [hnot]
      exact (hsplit (n + 1) (Nat.le_refl _) (by omega)).symm
    · simp only [hnk, ↓reduceIte]
      have hzero : sumInt (fun j => (a j : Int) * (if n - j ≥ k then g (n - j - k) else 0)) (n + 1) =
          sumInt (fun _ => 0) (n + 1) := by
        apply sumInt_congr
        intro j _
        have hnot : ¬ (n - j ≥ k) := by omega
        simp [hnot]
      rw [hzero]
      clear hzero
      induction (n + 1) with
      | zero => rfl
      | succ m ihm => simp only [sumInt, ← ihm]; omega
  have hid : conv s g n = conv t g n + sumInt err (n + 1) := by
    have h1 : conv t g n =
        conv s g n + sumInt (fun j => (a j : Int) * g (n - j)) (n + 1)
        - sumInt (fun j => (if j ≥ d then (a (j - d) : Int) else 0) * g (n - j)) (n + 1)
        - sumInt (fun j => (if j ≥ L then (a (j - L) : Int) else 0) * g (n - j)) (n + 1) := by
      simp only [conv]
      have hcongr : sumInt (fun j => t j * g (n - j)) (n + 1) =
          sumInt (fun j =>
            ((s j * g (n - j) + (a j : Int) * g (n - j))
              + -((if j ≥ d then (a (j - d) : Int) else 0) * g (n - j)))
              + -((if j ≥ L then (a (j - L) : Int) else 0) * g (n - j))) (n + 1) := by
        apply sumInt_congr
        intro j _
        rw [ht_def j]
        rw [Int.sub_mul, Int.sub_mul, Int.add_mul]
        omega
      rw [hcongr, sumInt_add, sumInt_add, sumInt_add]
      have hneg : ∀ (f : Nat → Int) (m : Nat), sumInt (fun j => -(f j)) m = -(sumInt f m) := by
        intro f m
        induction m with
        | zero => simp [sumInt]
        | succ m ihm => simp only [sumInt, ihm]; omega
      rw [hneg, hneg]
      omega
    have h2 : sumInt err (n + 1) =
        sumInt (fun j => (a j : Int) * (if n - j ≥ d then g (n - j - d) else 0)) (n + 1) +
        sumInt (fun j => (a j : Int) * (if n - j ≥ L then g (n - j - L) else 0)) (n + 1) -
        sumInt (fun j => (a j : Int) * g (n - j)) (n + 1) := by
      have hcongr : sumInt err (n + 1) =
          sumInt (fun j =>
            ((a j : Int) * (if n - j ≥ d then g (n - j - d) else 0) +
             (a j : Int) * (if n - j ≥ L then g (n - j - L) else 0)) +
            -((a j : Int) * g (n - j))) (n + 1) := by
        apply sumInt_congr
        intro j _
        simp only [err]
        rw [Int.mul_sub, Int.mul_add]
        omega
      rw [hcongr, sumInt_add, sumInt_add]
      have hneg : ∀ (f : Nat → Int) (m : Nat), sumInt (fun j => -(f j)) m = -(sumInt f m) := by
        intro f m
        induction m with
        | zero => simp [sumInt]
        | succ m ihm => simp only [sumInt, ihm]; omega
      rw [hneg]
      omega
    rw [hshift_mul d, hshift_mul L] at h1
    omega
  have herr_nonneg : sumInt err (n + 1) ≥ 0 := by
    apply sumInt_nonneg
    intro j _
    by_cases hju : j > U
    · simp only [err, ha_supp j hju]; simp
    · have hnj : n - j ≥ 1 := by omega
      have hstep := hg_step (n - j) hnj
      exact Int.mul_nonneg (Int.natCast_nonneg (a j)) hstep
  have hconv_t_pos : conv t g n > 0 := by
    simp only [conv, sumInt, Nat.sub_self, hg0, Int.mul_one]
    have hpre : sumInt (fun j => t j * g (n - j)) n ≥ 0 :=
      sumInt_nonneg (fun j _ => Int.mul_nonneg (ht_nonneg j) (hg_nonneg (n - j)))
    have hlast : t n > 0 := ht_pos n hn
    omega
  omega

/-! ## Section 4: Fast Multiplication-Free DP and Exact Equivalence with `Spec.lean` -/

/-- Single-pass `O(N)` shift-and-add: `(addShiftAux d xs ys)[i] = xs[i] + (if i ≥ d then ys[i-d] else 0)`. -/
def addShiftAux : Nat → List Nat → List Nat → List Nat
  | _, [], _ => []
  | 0, x :: xs, y :: ys => (x + y) :: addShiftAux 0 xs ys
  | 0, xs, [] => xs
  | k + 1, x :: xs, ys => x :: addShiftAux k xs ys

theorem length_addShiftAux : ∀ (d : Nat) (xs ys : List Nat),
    (addShiftAux d xs ys).length = xs.length
  | _, [], _ => rfl
  | 0, _ :: xs, _ :: ys => by simp [addShiftAux, length_addShiftAux 0 xs ys]
  | 0, _ :: _, [] => rfl
  | k + 1, _ :: xs, ys => by simp [addShiftAux, length_addShiftAux k xs ys]

theorem getD_addShiftAux : ∀ (d : Nat) (xs ys : List Nat) (i : Nat),
    xs.length ≤ ys.length → i < xs.length →
    (addShiftAux d xs ys).getD i 0 = xs.getD i 0 + (if i ≥ d then ys.getD (i - d) 0 else 0)
  | _, [], _, _, _, hi => by simp at hi
  | 0, x :: xs, y :: ys, 0, _, _ => by simp [addShiftAux]
  | 0, x :: xs, y :: ys, i + 1, hlen, hi => by
    simp only [List.length_cons] at hlen hi
    simp only [addShiftAux, List.getD_cons_succ, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have := getD_addShiftAux 0 xs ys i (by omega) (by omega)
    simpa using this
  | 0, _ :: _, [], _, hlen, _ => by simp at hlen
  | k + 1, x :: xs, ys, 0, _, _ => by simp [addShiftAux]
  | k + 1, x :: xs, ys, i + 1, hlen, hi => by
    simp only [List.length_cons] at hlen hi
    simp only [addShiftAux, List.getD_cons_succ]
    have ih := getD_addShiftAux k xs ys i (by omega) (by omega)
    rw [ih]
    by_cases h : i ≥ k
    · have h1 : i + 1 ≥ k + 1 := by omega
      have h2 : i + 1 - (k + 1) = i - k := by omega
      simp [h, h1, h2]
    · have h1 : ¬ (i + 1 ≥ k + 1) := by omega
      simp [h, h1]

/-- Exact truncated division by `(1 - q^d)` using repeated doubling. -/
def mulInvLoop (len : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, p => p
  | fuel + 1, k, p =>
    if k ≥ len then p
    else mulInvLoop len fuel (2 * k) (addShiftAux k p p)

theorem length_mulInvLoop (len : Nat) :
    ∀ (fuel k : Nat) (p : List Nat), (mulInvLoop len fuel k p).length = p.length
  | 0, _, _ => rfl
  | fuel + 1, k, p => by
    simp only [mulInvLoop]
    split
    · rfl
    · rw [length_mulInvLoop len fuel (2 * k), length_addShiftAux]

/-- Sum `f 0 + f 1 + ... + f (m - 1)` in `Nat`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumNat f m + f m

theorem sumNat_add_split (f : Nat → Nat) (a b : Nat) :
    sumNat f (a + b) = sumNat f a + sumNat (fun j => f (a + j)) b := by
  induction b with
  | zero => simp [sumNat]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h, sumNat, ih, sumNat]
    omega

theorem sumNat_congr {f g : Nat → Nat} {m : Nat} (h : ∀ j, j < m → f j = g j) :
    sumNat f m = sumNat g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

theorem sumNat_zero_of_all_zero {f : Nat → Nat} {m : Nat} (h : ∀ j, j < m → f j = 0) :
    sumNat f m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

theorem getD_mulInvLoop (len : Nat) :
    ∀ (fuel k : Nat) (p : List Nat) (i : Nat),
      p.length = len → i < len →
      (mulInvLoop len fuel k p).getD i 0 =
        sumNat (fun j => if i ≥ j * k then p.getD (i - j * k) 0 else 0) (2 ^ fuel)
  | 0, k, p, i, _, _ => by
    simp [mulInvLoop, sumNat]
  | fuel + 1, k, p, i, hlen, hi => by
    simp only [mulInvLoop]
    split
    · next hk =>
      -- Since k ≥ len > i, only j = 0 contributes!
      have hpow : 2 ^ (fuel + 1) = 1 + (2 ^ (fuel + 1) - 1) := by
        have : 2 ^ (fuel + 1) ≥ 1 := Nat.one_le_two_pow
        omega
      rw [hpow, sumNat_add_split]
      have htail : sumNat (fun j => if i ≥ (1 + j) * k then p.getD (i - (1 + j) * k) 0 else 0)
          (2 ^ (fuel + 1) - 1) = 0 := by
        apply sumNat_zero_of_all_zero
        intro j _
        have : (1 + j) * k ≥ 1 * k := Nat.mul_le_mul_right k (by omega)
        have hnot : ¬ (i ≥ (1 + j) * k) := by omega
        simp [hnot]
      rw [htail]
      simp [sumNat]
    · next hlt =>
      have hlen' : (addShiftAux k p p).length = len := by rw [length_addShiftAux, hlen]
      rw [getD_mulInvLoop len fuel (2 * k) (addShiftAux k p p) i hlen' hi]
      have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by
        rw [Nat.pow_succ]; omega
      -- Pair j -> 2*j and 2*j+1!
      have hpair : ∀ m (g : Nat → Nat),
          sumNat (fun j => g (2 * j) + g (2 * j + 1)) m = sumNat g (2 * m) := by
        intro m g
        induction m with
        | zero => rfl
        | succ m ihm =>
          have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
          rw [sumNat, ihm, h2, sumNat, sumNat]
          omega
      have h2f : 2 ^ (fuel + 1) = 2 * (2 ^ fuel) := by rw [Nat.pow_succ]; omega
      rw [h2f, ← hpair]
      apply sumNat_congr
      intro j _
      by_cases h1 : i ≥ j * (2 * k)
      · have h1' : i ≥ (2 * j) * k := by
          have : j * (2 * k) = (2 * j) * k := by rw [← Nat.mul_assoc, Nat.mul_comm j 2]
          omega
        have hsub1 : i - j * (2 * k) = i - (2 * j) * k := by
          have : j * (2 * k) = (2 * j) * k := by rw [← Nat.mul_assoc, Nat.mul_comm j 2]
          omega
        simp only [h1, h1', ↓reduceIte, hsub1]
        rw [getD_addShiftAux k p p (i - (2 * j) * k) (Nat.le_refl _) (by omega)]
        congr 1
        by_cases h2 : i - (2 * j) * k ≥ k
        · have h2' : i ≥ (2 * j + 1) * k := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hsub2 : i - (2 * j) * k - k = i - (2 * j + 1) * k := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          simp [h2, h2', hsub2]
        · have h2' : ¬ (i ≥ (2 * j + 1) * k) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          simp [h2, h2']
      · have h1' : ¬ (i ≥ (2 * j) * k) := by
          have : j * (2 * k) = (2 * j) * k := by rw [← Nat.mul_assoc, Nat.mul_comm j 2]
          omega
        have h2' : ¬ (i ≥ (2 * j + 1) * k) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        simp [h1, h1', h2']

theorem getD_mulInvLoop_rec (len d : Nat) (hd : d ≥ 1) (hlen : len ≤ 256)
    (p : List Nat) (hp : p.length = len) (i : Nat) (hi : i < len) :
    (mulInvLoop len 8 d p).getD i 0 =
    (if i ≥ d then (mulInvLoop len 8 d p).getD (i - d) 0 else 0) + p.getD i 0 := by
  rw [getD_mulInvLoop len 8 d p i hp hi]
  by_cases hid : i ≥ d
  · simp only [hid, ↓reduceIte]
    rw [getD_mulInvLoop len 8 d p (i - d) hp (by omega)]
    have hsplit : (2 ^ 8 : Nat) = 1 + (2 ^ 8 - 1) := by decide
    have hsplit2 : (2 ^ 8 : Nat) = (2 ^ 8 - 1) + 1 := by decide
    conv => lhs; rw [hsplit, sumNat_add_split]
    conv => rhs; rw [hsplit2, sumNat_add_split]
    have hzero : sumNat (fun j => if i - d ≥ (2 ^ 8 - 1 + j) * d then p.getD (i - d - (2 ^ 8 - 1 + j) * d) 0 else 0) 1 = 0 := by
      simp only [sumNat, Nat.zero_add, Nat.add_zero]
      have hbig : (2 ^ 8 - 1) * d ≥ 255 := by
        have : (2 ^ 8 - 1) * d ≥ (2 ^ 8 - 1) * 1 := Nat.mul_le_mul_left _ hd
        omega
      have hnot : ¬ (i - d ≥ (2 ^ 8 - 1) * d) := by omega
      simp [hnot]
    rw [hzero, Nat.add_zero]
    have h1 : sumNat (fun j => if i ≥ j * d then p.getD (i - j * d) 0 else 0) 1 = p.getD i 0 := by
      simp [sumNat]
    rw [h1]
    have htail : sumNat (fun j => if i ≥ (1 + j) * d then p.getD (i - (1 + j) * d) 0 else 0) (2 ^ 8 - 1) =
        sumNat (fun j => if i - d ≥ j * d then p.getD (i - d - j * d) 0 else 0) (2 ^ 8 - 1) := by
      apply sumNat_congr
      intro j _
      have heq : (1 + j) * d = d + j * d := by rw [Nat.add_mul, Nat.one_mul]
      rw [heq]
      by_cases h : i - d ≥ j * d
      · have h' : i ≥ d + j * d := by omega
        have hsub : i - (d + j * d) = i - d - j * d := by omega
        simp [h, h', hsub]
      · have h' : ¬ (i ≥ d + j * d) := by omega
        simp [h, h']
    rw [htail]; omega
  · simp only [hid, ↓reduceIte, Nat.zero_add]
    have hsplit : (2 ^ 8 : Nat) = 1 + (2 ^ 8 - 1) := by decide
    rw [hsplit, sumNat_add_split]
    have htail : sumNat (fun j => if i ≥ (1 + j) * d then p.getD (i - (1 + j) * d) 0 else 0) (2 ^ 8 - 1) = 0 := by
      apply sumNat_zero_of_all_zero
      intro j _
      have : (1 + j) * d ≥ 1 * d := Nat.mul_le_mul_right d (by omega)
      have hnot : ¬ (i ≥ (1 + j) * d) := by omega
      simp [hnot]
    rw [htail, Nat.add_zero]
    simp [sumNat]

def stepPart (len : Nat) (dist : Bool) (d : Nat) (p : List Nat) : List Nat :=
  if d = 0 || d ≥ len then p
  else if dist then addShiftAux d p p
  else mulInvLoop len 8 d p

theorem length_stepPart (len : Nat) (dist : Bool) (d : Nat) (p : List Nat) :
    (stepPart len dist d p).length = p.length := by
  simp only [stepPart]
  split
  · rfl
  · split
    · exact length_addShiftAux d p p
    · exact length_mulInvLoop len 8 d p

def dpSepLoop (len : Nat) (subEven subDist supDist : Bool) :
    Nat → Nat → List Nat → List Nat → List Nat
  | 0, _, _, totDP => totDP
  | fuel + 1, d, subDP, totDP =>
    if (d % 2 == 0) == subEven then
      if subDist then
        let subDP' := addShiftAux d subDP subDP
        let totDP' := addShiftAux d totDP subDP
        dpSepLoop len subEven subDist supDist fuel (d + 1) subDP' totDP'
      else
        let subDP' := mulInvLoop len 8 d subDP
        let totDP' := addShiftAux d totDP subDP'
        dpSepLoop len subEven subDist supDist fuel (d + 1) subDP' totDP'
    else
      let totDP' := stepPart len supDist d totDP
      dpSepLoop len subEven subDist supDist fuel (d + 1) subDP totDP'

def dpSep (N : Nat) (subEven subDist supDist : Bool) (minPart : Nat) (reqSub : Bool) : List Nat :=
  let subInit := 1 :: List.replicate N 0
  let totInit := if reqSub then List.replicate (N + 1) 0 else subInit
  if minPart ≤ N then
    dpSepLoop (N + 1) subEven subDist supDist (N + 1 - minPart) minPart subInit totInit
  else totInit

/-- Exact partition-list counterparts for parts `≤ hi`. -/
def isSubOnly (subEven subDist : Bool) (minPart : Nat) (l : List Nat) : Bool :=
  l.all (fun x => decide (x ≥ minPart) && ((x % 2 == 0) == subEven)) &&
  (!subDist || isStrictlyDecreasing l)

def subCountMax (subEven subDist : Bool) (minPart hi n : Nat) : Nat :=
  ((partitionsWithMax n hi).filter (isSubOnly subEven subDist minPart)).length

def sepCountMax (subEven subDist supDist : Bool) (minPart hi : Nat) (reqSub : Bool) (n : Nat) : Nat :=
  ((partitionsWithMax n hi).filter (inSeparatedClass subEven subDist (!subEven) supDist minPart reqSub)).length

theorem isStrictlyDecreasing_iff_strict :
    ∀ l : List Nat, NonInc l → (isStrictlyDecreasing l = true ↔ l.Nodup)
  | [], _ => by simp [isStrictlyDecreasing]
  | [_], _ => by simp [isStrictlyDecreasing]
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    simp only [isStrictlyDecreasing, Bool.and_eq_true, decide_eq_true_eq]
    rw [List.nodup_cons]
    rw [isStrictlyDecreasing_iff_strict (b :: rest) hrest]
    constructor
    · rintro ⟨hgt, hnd⟩
      refine ⟨?_, hnd⟩
      intro hmem
      have hpw := (nonInc_iff_pairwise (b :: rest)).mp hrest
      cases hmem with
      | head => omega
      | tail _ hm =>
        have hle := (List.pairwise_cons.mp hpw).1 a hm
        omega
    · rintro ⟨hnot, hnd⟩
      have hne : a ≠ b := fun h => hnot (h ▸ List.Mem.head _)
      exact ⟨by omega, hnd⟩

theorem isStrictlyDecreasing_erase (v : Nat) {l : List Nat} (hni : NonInc l)
    (hsd : isStrictlyDecreasing l = true) : isStrictlyDecreasing (l.erase v) = true := by
  rw [isStrictlyDecreasing_iff_strict _ (nonInc_erase v hni)]
  rw [isStrictlyDecreasing_iff_strict _ hni] at hsd
  exact hsd.sublist List.erase_sublist

theorem isStrictlyDecreasing_cons {v : Nat} {l : List Nat} (hni : NonInc l)
    (hgt : ∀ x ∈ l, x < v) (hsd : isStrictlyDecreasing l = true) :
    isStrictlyDecreasing (v :: l) = true := by
  have hni' : NonInc (v :: l) := by
    cases l with
    | nil => trivial
    | cons a as => exact ⟨Nat.le_of_lt (hgt a (List.Mem.head _)), hni⟩
  rw [isStrictlyDecreasing_iff_strict _ hni']
  rw [isStrictlyDecreasing_iff_strict _ hni] at hsd
  rw [List.nodup_cons]
  exact ⟨fun hm => Nat.lt_irrefl v (hgt v hm), hsd⟩

theorem isStrictlyDecreasing_insertDesc_of_not_mem {v : Nat} {l : List Nat}
    (hni : NonInc l) (hnot : v ∉ l) (hsd : isStrictlyDecreasing l = true) :
    isStrictlyDecreasing (insertDesc v l) = true := by
  rw [isStrictlyDecreasing_iff_strict _ (nonInc_insertDesc v hni)]
  rw [isStrictlyDecreasing_iff_strict _ hni] at hsd
  -- Prove nodup of insertDesc v l when v ∉ l and l.Nodup
  clear hni
  induction l with
  | nil => simp [insertDesc]
  | cons a as ih =>
    rw [List.nodup_cons] at hsd
    have hnot_a : v ≠ a := fun h => hnot (h ▸ List.Mem.head _)
    have hnot_as : v ∉ as := fun h => hnot (List.Mem.tail _ h)
    simp only [insertDesc]
    split
    · rw [List.nodup_cons, List.nodup_cons]
      exact ⟨hnot, hsd.1, hsd.2⟩
    · rw [List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnot_as hsd.2⟩
      rw [mem_insertDesc] at hm
      cases hm with
      | inl h => exact hnot_a h.symm
      | inr h => exact hsd.1 h

/-- For `hi ≥ n`, `partitionsWithMax n hi` has the exact same filtered length as `allPartitions n`. -/
theorem filter_partitionsWithMax_eq_all (P : List Nat → Bool) (n hi : Nat) (hge : hi ≥ n) :
    ((partitionsWithMax n hi).filter P).length = ((allPartitions n).filter P).length := by
  apply length_eq_of_bij
    ((mem_partitionsWithMax_and_nodup hi n).2.filter P)
    ((nodup_allPartitions n).filter P)
    id id
  · intro l hl
    simp only [List.mem_filter, (mem_partitionsWithMax_and_nodup hi n).1, mem_allPartitions,
               ValidPart, IsPartition] at hl ⊢
    exact ⟨⟨⟨hl.1.1, fun x hx => (hl.1.2.1 x hx).1, hl.1.2.2⟩, hl.2⟩, rfl⟩
  · intro l hl
    simp only [List.mem_filter, (mem_partitionsWithMax_and_nodup hi n).1, mem_allPartitions,
               ValidPart, IsPartition] at hl ⊢
    refine ⟨⟨⟨hl.1.1, fun x hx => ⟨hl.1.2.1 x hx, ?_⟩, hl.1.2.2⟩, hl.2⟩, rfl⟩
    have h1 : x ≤ l.sum := le_sum_of_mem hx
    have h2 : l.sum = n := hl.1.2.2
    omega

/-- Generic step lemma for adding part `d ≥ 1` to `partitionsWithMax`:
    for any predicate `P` that is preserved by erasing/inserting `d` (with `hi' = d - 1` if distinct, `hi' = d` if unrestricted). -/
theorem count_filter_split_max (d : Nat) (hd : d ≥ 1) (n : Nat) (P : List Nat → Bool) :
    ((partitionsWithMax n d).filter P).length =
    ((partitionsWithMax n (d - 1)).filter P).length +
    (((partitionsWithMax n d).filter P).filter (fun l => decide (d ∈ l))).length := by
  rw [length_filter_split ((partitionsWithMax n d).filter P) (fun l => decide (d ∈ l))]
  rw [Nat.add_comm]
  congr 1
  apply length_eq_of_bij
    (((mem_partitionsWithMax_and_nodup d n).2.filter P).filter _)
    ((mem_partitionsWithMax_and_nodup (d - 1) n).2.filter P)
    id id
  · intro l hl
    simp only [List.mem_filter, (mem_partitionsWithMax_and_nodup _ _).1, ValidPart,
               Bool.not_eq_true', decide_eq_false_iff_not] at hl ⊢
    refine ⟨⟨⟨hl.1.1.1, fun x hx => ⟨(hl.1.1.2.1 x hx).1, ?_⟩, hl.1.1.2.2⟩, hl.1.2⟩, rfl⟩
    have hle := (hl.1.1.2.1 x hx).2
    have hne : x ≠ d := fun h => hl.2 (h ▸ hx)
    omega
  · intro l hl
    simp only [List.mem_filter, (mem_partitionsWithMax_and_nodup _ _).1, ValidPart,
               Bool.not_eq_true', decide_eq_false_iff_not] at hl ⊢
    refine ⟨⟨⟨⟨hl.1.1, fun x hx => ⟨(hl.1.2.1 x hx).1, by have := (hl.1.2.1 x hx).2; omega⟩, hl.1.2.2⟩,
              hl.2⟩, fun hm => by have := (hl.1.2.1 d hm).2; omega⟩, rfl⟩

theorem count_le_one_of_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α} (x : α), l.Nodup → l.count x ≤ 1
  | [], _, _ => Nat.zero_le 1
  | a :: as, x, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.count_cons]
    by_cases hax : a = x
    · subst hax
      have h0 : as.count a = 0 := List.count_eq_zero.mpr hnd.1
      simp [h0]
    · have hne : (a == x) = false := beq_false_of_ne hax
      have ih := count_le_one_of_nodup x hnd.2
      simp [hne]; omega

/-- When `d ≥ minPart` and `d` has parity `subEven`, count of `subCountMax` with `d ∈ l`. -/
theorem subCountMax_step (subEven subDist : Bool) (minPart d : Nat)
    (hd : d ≥ minPart) (hd1 : d ≥ 1) (hpar : ((d % 2 == 0) == subEven) = true) (n : Nat) :
    subCountMax subEven subDist minPart d n =
    subCountMax subEven subDist minPart (d - 1) n +
    (if n ≥ d then subCountMax subEven subDist minPart (if subDist then d - 1 else d) (n - d) else 0) := by
  simp only [subCountMax]
  rw [count_filter_split_max d hd1 n]
  congr 1
  split
  · next hge =>
    apply length_eq_of_bij
      (((mem_partitionsWithMax_and_nodup d n).2.filter _).filter _)
      ((mem_partitionsWithMax_and_nodup (if subDist then d - 1 else d) (n - d)).2.filter _)
      (fun l => l.erase d)
      (fun l => insertDesc d l)
    · intro l hl
      simp only [List.mem_filter, (mem_partitionsWithMax_and_nodup _ _).1, ValidPart,
                 isSubOnly, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                 List.all_eq_true, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨⟨⟨hni, hbd, hsum⟩, hall, hsd⟩, hmem⟩
      refine ⟨⟨⟨nonInc_erase d hni,
                fun x hx => ⟨(hbd x (List.mem_of_mem_erase hx)).1, ?_⟩,
                by have := sum_erase_of_mem hmem; omega⟩,
               fun x hx => hall x (List.mem_of_mem_erase hx), ?_⟩,
              insertDesc_erase_of_mem hni hmem⟩
      · cases subDist with
        | false => exact (hbd x (List.mem_of_mem_erase hx)).2
        | true =>
          simp only [↓reduceIte]
          have hsd' : isStrictlyDecreasing l = true := by rcases hsd with h | h; contradiction; exact h
          have hnd : l.Nodup := (isStrictlyDecreasing_iff_strict l hni).mp hsd'
          have hc1 : l.count d = 1 := by
            have hle := count_le_one_of_nodup d hnd
            have hpos := List.count_pos_iff.mpr hmem
            omega
          have hc0 : (l.erase d).count d = 0 := by rw [List.count_erase_self]; omega
          have hne : x ≠ d := fun h => by
            subst h
            have := List.count_pos_iff.mpr hx
            omega
          have hle := (hbd x (List.mem_of_mem_erase hx)).2
          omega
      · cases hsd with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (isStrictlyDecreasing_erase d hni h)
    · intro l hl
      simp only [List.mem_filter, (mem_partitionsWithMax_and_nodup _ _).1, ValidPart,
                 isSubOnly, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                 List.all_eq_true, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨⟨hni, hbd, hsum⟩, hall, hsd⟩
      refine ⟨⟨⟨⟨nonInc_insertDesc d hni,
                 fun x hx => by
                   rw [mem_insertDesc] at hx
                   rcases hx with rfl | hx'
                   · exact ⟨hd1, Nat.le_refl _⟩
                   · have h := hbd x hx'
                     cases subDist with
                     | false => exact ⟨h.1, h.2⟩
                     | true => simp only [↓reduceIte] at h; exact ⟨h.1, by omega⟩,
                 by rw [sum_insertDesc, hsum]; omega⟩,
                fun x hx => by
                  rw [mem_insertDesc] at hx
                  rcases hx with rfl | hx'
                  · exact ⟨hd, hpar⟩
                  · exact hall x hx',
                ?_⟩,
               (mem_insertDesc d l d).mpr (Or.inl rfl)⟩,
              erase_insertDesc d l hni⟩
      cases subDist with
      | false => exact Or.inl rfl
      | true =>
        right
        have hsd' : isStrictlyDecreasing l = true := by rcases hsd with h | h; contradiction; exact h
        have hnot : d ∉ l := fun hm => by
          have := (hbd d hm).2
          simp only [↓reduceIte] at this
          omega
        exact isStrictlyDecreasing_insertDesc_of_not_mem hni hnot hsd'
  · next hlt =>
    have hempty : (((partitionsWithMax n d).filter (isSubOnly subEven subDist minPart)).filter
        (fun l => decide (d ∈ l))) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl
      simp only [List.mem_filter, (mem_partitionsWithMax_and_nodup d n).1, ValidPart, decide_eq_true_eq] at hl
      have := le_sum_of_mem hl.2
      omega
    rw [hempty]; rfl

/-- When `d` has parity `subEven`, `sepCountMax` gains the exact same `d ∈ l` partitions as `subCountMax`! -/
theorem sepCountMax_step_sub (subEven subDist supDist : Bool) (minPart d : Nat) (reqSub : Bool)
    (hd : d ≥ minPart) (hd1 : d ≥ 1) (hpar : ((d % 2 == 0) == subEven) = true) (n : Nat) :
    sepCountMax subEven subDist supDist minPart d reqSub n =
    sepCountMax subEven subDist supDist minPart (d - 1) reqSub n +
    (if n ≥ d then subCountMax subEven subDist minPart (if subDist then d - 1 else d) (n - d) else 0) := by
  simp only [sepCountMax]
  rw [count_filter_split_max d hd1 n]
  congr 1
  -- Show the `d ∈ l` subset of `sepCountMax` is identical to the `d ∈ l` subset of `subCountMax`!
  have hsame :
      (((partitionsWithMax n d).filter (inSeparatedClass subEven subDist (!subEven) supDist minPart reqSub)).filter
        (fun l => decide (d ∈ l))).length =
      (((partitionsWithMax n d).filter (isSubOnly subEven subDist minPart)).filter
        (fun l => decide (d ∈ l))).length := by
    congr 1
    rw [List.filter_filter, List.filter_filter]
    apply List.filter_congr
    intro l hl
    have hvalid := ((mem_partitionsWithMax_and_nodup d n).1 l).mp hl
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hdmem, hsep⟩
      refine ⟨hdmem, ?_⟩
      simp only [inSeparatedClass, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                 List.all_eq_true, decide_eq_true_eq] at hsep
      rcases hsep with ⟨⟨⟨⟨hallmin, hgt⟩, hsubd⟩, _⟩, _⟩
      -- Every element of l has parity subEven! (Otherwise it's in supParts, so > d, contradicting ≤ d!)
      have halleven : ∀ x ∈ l, ((x % 2 == 0) == subEven) = true := by
        intro x hx
        cases hxb : ((x % 2 == 0) == subEven) with
        | true => rfl
        | false =>
          have hsupx : x ∈ l.filter (fun y => (y % 2 == 0) == !subEven) := by
            rw [List.mem_filter]; refine ⟨hx, ?_⟩
            cases h1 : (x % 2 == 0) <;> cases subEven <;> simp_all
          have hsubd_mem : d ∈ l.filter (fun y => (y % 2 == 0) == subEven) :=
            List.mem_filter.mpr ⟨hdmem, hpar⟩
          have hxgt : x > d := hgt x hsupx d hsubd_mem
          have hxle := (hvalid.2.1 x hx).2
          omega
      have hfilt : l.filter (fun x => (x % 2 == 0) == subEven) = l :=
        List.filter_eq_self.mpr halleven
      simp only [isSubOnly, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                 List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun x hx => ⟨hallmin x hx, halleven x hx⟩, ?_⟩
      rw [hfilt] at hsubd; exact hsubd
    · rintro ⟨hdmem, hsub⟩
      refine ⟨hdmem, ?_⟩
      simp only [isSubOnly, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                 List.all_eq_true, decide_eq_true_eq] at hsub
      rcases hsub with ⟨hall, hsd⟩
      have hfilt_sub : l.filter (fun x => (x % 2 == 0) == subEven) = l :=
        List.filter_eq_self.mpr (fun x hx => (hall x hx).2)
      have hfilt_sup : l.filter (fun x => (x % 2 == 0) == !subEven) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        rw [List.mem_filter] at hx
        have h1 := (hall x hx.1).2
        have h2 := hx.2
        cases (x % 2 == 0) <;> cases subEven <;> simp_all
      simp only [inSeparatedClass, hfilt_sub, hfilt_sup, Bool.and_eq_true, Bool.or_eq_true,
                 Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨fun x hx => (hall x hx).1, fun _ h => nomatch h⟩, hsd⟩, Or.inr rfl⟩, ?_⟩
      right
      cases l with
      | nil => exact nomatch hdmem
      | cons _ _ => rfl
  rw [hsame]
  have hstep := subCountMax_step subEven subDist minPart d hd hd1 hpar n
  simp only [subCountMax] at hstep ⊢
  rw [count_filter_split_max d hd1 n] at hstep
  omega

/-- When `d` has superscript parity `(!subEven)`, `subCountMax` is unchanged and `sepCountMax` steps by `d`! -/
theorem subCountMax_step_sup (subEven subDist : Bool) (minPart d : Nat)
    (hd1 : d ≥ 1) (hpar : ((d % 2 == 0) == subEven) = false) (n : Nat) :
    subCountMax subEven subDist minPart d n = subCountMax subEven subDist minPart (d - 1) n := by
  simp only [subCountMax]
  rw [count_filter_split_max d hd1 n]
  have hempty : (((partitionsWithMax n d).filter (isSubOnly subEven subDist minPart)).filter
      (fun l => decide (d ∈ l))) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    simp only [List.mem_filter, isSubOnly, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hl
    have := (hl.1.2.1 d hl.2).2
    rw [hpar] at this
    contradiction
  rw [hempty]; simp

theorem filter_erase_ne {α : Type} [DecidableEq α] (P : α → Bool) (v : α) (hv : P v = false) :
    ∀ l : List α, (l.erase v).filter P = l.filter P
  | [] => rfl
  | a :: as => by
    by_cases hav : a = v
    · subst hav; simp [hv]
    · have hne : (a == v) = false := beq_false_of_ne hav
      have her : (a :: as).erase v = a :: as.erase v := by simp [hne]
      rw [her]
      cases hpa : P a <;> simp [hpa, filter_erase_ne P v hv as]

theorem filter_insertDesc_ne (P : Nat → Bool) (v : Nat) (hv : P v = false) :
    ∀ l : List Nat, (insertDesc v l).filter P = l.filter P
  | [] => by simp [insertDesc, hv]
  | a :: as => by
    simp only [insertDesc]
    split
    · simp [hv]
    · cases hpa : P a <;> simp [hpa, filter_insertDesc_ne P v hv as]

theorem filter_erase_eq (P : Nat → Bool) (v : Nat) (hv : P v = true) :
    ∀ l : List Nat, (l.erase v).filter P = (l.filter P).erase v
  | [] => rfl
  | a :: as => by
    by_cases hav : a = v
    · subst hav; simp [hv]
    · have hne : (a == v) = false := beq_false_of_ne hav
      have her : (a :: as).erase v = a :: as.erase v := by simp [hne]
      rw [her]
      cases hpa : P a
      · simp [hpa, filter_erase_eq P v hv as]
      · simp [hpa, hne, filter_erase_eq P v hv as]

theorem filter_insertDesc_eq (P : Nat → Bool) (v : Nat) (hv : P v = true) :
    ∀ l : List Nat, NonInc l → (insertDesc v l).filter P = insertDesc v (l.filter P)
  | [], _ => by simp [insertDesc, hv]
  | a :: as, hni => by
    have hni' : NonInc as := by cases as with | nil => trivial | cons _ _ => exact hni.2
    simp only [insertDesc]
    split
    · next hge =>
      cases hpa : P a
      · simp only [List.filter_cons, hv, hpa]
        -- Need `v :: as.filter P = insertDesc v (as.filter P)` since every x ∈ as.filter P has x ≤ a ≤ v!
        have hle : ∀ x ∈ as.filter P, x ≤ v := by
          intro x hx
          rw [List.mem_filter] at hx
          have hpw := (nonInc_iff_pairwise (a :: as)).mp hni
          have hxa := (List.pairwise_cons.mp hpw).1 x hx.1
          omega
        cases hf : as.filter P with
        | nil => simp [insertDesc]
        | cons b bs =>
          have hbv : b ≤ v := hle b (by rw [hf]; exact List.Mem.head _)
          simp [insertDesc, hbv]
      · simp [hv, hpa, insertDesc, hge]
    · next hlt =>
      cases hpa : P a
      · simp [hpa, filter_insertDesc_eq P v hv as hni']
      · simp [hpa, insertDesc, hlt, filter_insertDesc_eq P v hv as hni']

theorem nonInc_filter (P : Nat → Bool) {l : List Nat} (hni : NonInc l) : NonInc (l.filter P) := by
  rw [nonInc_iff_pairwise] at hni ⊢
  exact hni.sublist (List.filter_sublist)

theorem sepCountMax_step_sup (subEven subDist supDist : Bool) (minPart d : Nat) (reqSub : Bool)
    (hd : d ≥ minPart) (hd1 : d ≥ 1) (hpar : ((d % 2 == 0) == subEven) = false) (n : Nat) :
    sepCountMax subEven subDist supDist minPart d reqSub n =
    sepCountMax subEven subDist supDist minPart (d - 1) reqSub n +
    (if n ≥ d then sepCountMax subEven subDist supDist minPart (if supDist then d - 1 else d) reqSub (n - d) else 0) := by
  have hsup : ((d % 2 == 0) == !subEven) = true := by
    cases h1 : (d % 2 == 0) <;> cases subEven <;> simp_all
  simp only [sepCountMax]
  rw [count_filter_split_max d hd1 n]
  congr 1
  split
  · next hge =>
    apply length_eq_of_bij
      (((mem_partitionsWithMax_and_nodup d n).2.filter _).filter _)
      ((mem_partitionsWithMax_and_nodup (if supDist then d - 1 else d) (n - d)).2.filter _)
      (fun l => l.erase d)
      (fun l => insertDesc d l)
    · intro l hl
      simp only [List.mem_filter, (mem_partitionsWithMax_and_nodup _ _).1, ValidPart,
                 inSeparatedClass, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                 List.all_eq_true, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨⟨⟨hni, hbd, hsum⟩, ⟨⟨⟨hallmin, hgt⟩, hsubd⟩, hsupd⟩, hreq⟩, hmem⟩
      have hsub_eq := filter_erase_ne (fun x => (x % 2 == 0) == subEven) d hpar l
      have hsup_eq := filter_erase_eq (fun x => (x % 2 == 0) == !subEven) d hsup l
      rw [hsub_eq, hsup_eq]
      refine ⟨⟨⟨nonInc_erase d hni,
                fun x hx => ⟨(hbd x (List.mem_of_mem_erase hx)).1, ?_⟩,
                by have := sum_erase_of_mem hmem; omega⟩,
               ⟨⟨⟨fun x hx => hallmin x (List.mem_of_mem_erase hx),
                  fun x hx y hy => hgt x ⟨List.mem_of_mem_erase hx.1, hx.2⟩ y ⟨List.mem_of_mem_erase hy.1, hy.2⟩⟩,
                 hsubd⟩, ?_⟩, hreq⟩,
              insertDesc_erase_of_mem hni hmem⟩
      · cases supDist with
        | false => exact (hbd x (List.mem_of_mem_erase hx)).2
        | true =>
          simp only [↓reduceIte]
          have hsd' : isStrictlyDecreasing (l.filter (fun x => (x % 2 == 0) == !subEven)) = true := by
            rcases hsupd with h | h; contradiction; exact h
          have hnd : (l.filter (fun x => (x % 2 == 0) == !subEven)).Nodup :=
            (isStrictlyDecreasing_iff_strict _ (nonInc_filter _ hni)).mp hsd'
          have hmem_sup : d ∈ l.filter (fun x => (x % 2 == 0) == !subEven) :=
            List.mem_filter.mpr ⟨hmem, hsup⟩
          have hc1 : (l.filter (fun x => (x % 2 == 0) == !subEven)).count d = 1 := by
            have := count_le_one_of_nodup d hnd
            have := List.count_pos_iff.mpr hmem_sup
            omega
          have hc0 : ((l.erase d).filter (fun x => (x % 2 == 0) == !subEven)).count d = 0 := by
            rw [hsup_eq, List.count_erase_self]; omega
          have hne : x ≠ d := fun h => by
            have hxm : d ∈ (l.erase d).filter (fun x => (x % 2 == 0) == !subEven) :=
              List.mem_filter.mpr ⟨h ▸ hx, hsup⟩
            have := List.count_pos_iff.mpr hxm
            omega
          have hle := (hbd x (List.mem_of_mem_erase hx)).2
          omega
      · cases hsupd with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (isStrictlyDecreasing_erase d (nonInc_filter _ hni) h)
    · intro l hl
      simp only [List.mem_filter, (mem_partitionsWithMax_and_nodup _ _).1, ValidPart,
                 inSeparatedClass, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                 List.all_eq_true, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨⟨hni, hbd, hsum⟩, ⟨⟨⟨hallmin, hgt⟩, hsubd⟩, hsupd⟩, hreq⟩
      have hsub_eq := filter_insertDesc_ne (fun x => (x % 2 == 0) == subEven) d hpar l
      have hsup_eq := filter_insertDesc_eq (fun x => (x % 2 == 0) == !subEven) d hsup l hni
      rw [hsub_eq, hsup_eq]
      refine ⟨⟨⟨⟨nonInc_insertDesc d hni,
                 fun x hx => by
                   rw [mem_insertDesc] at hx
                   rcases hx with rfl | hx'
                   · exact ⟨hd1, Nat.le_refl _⟩
                   · have h := hbd x hx'
                     cases supDist with
                     | false => exact ⟨h.1, h.2⟩
                     | true => simp only [↓reduceIte] at h; exact ⟨h.1, by omega⟩,
                 by rw [sum_insertDesc, hsum]; omega⟩,
                ⟨⟨⟨fun x hx => by
                    rw [mem_insertDesc] at hx
                    rcases hx with rfl | hx'
                    · exact hd
                    · exact hallmin x hx',
                   fun x hx y hy => by
                    have hy' : y ∈ l := by
                      have hy1 := (mem_insertDesc d l y).mp hy.1
                      rcases hy1 with rfl | hy2
                      · rw [hpar] at hy; exact absurd hy.2 Bool.false_ne_true
                      · exact hy2
                    have hx1 := (mem_insertDesc d l x).mp hx.1
                    rcases hx1 with hxd | hx'
                    · have hyle := (hbd y hy').2
                      have hyne : y ≠ d := fun h => by subst h; rw [hpar] at hy; exact Bool.false_ne_true hy.2
                      cases supDist with
                      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hyle; omega
                      | true => simp only [↓reduceIte] at hyle; omega
                    · exact hgt x ⟨hx', hx.2⟩ y ⟨hy', hy.2⟩⟩,
                  hsubd⟩, ?_⟩, hreq⟩,
               (mem_insertDesc d l d).mpr (Or.inl rfl)⟩,
              erase_insertDesc d l hni⟩
      cases supDist with
      | false => exact Or.inl rfl
      | true =>
        right
        have hsd' : isStrictlyDecreasing (l.filter (fun x => (x % 2 == 0) == !subEven)) = true := by
          rcases hsupd with h | h; contradiction; exact h
        have hnot : d ∉ l.filter (fun x => (x % 2 == 0) == !subEven) := fun hm => by
          rw [List.mem_filter] at hm
          have := (hbd d hm.1).2
          simp only [↓reduceIte] at this
          omega
        exact isStrictlyDecreasing_insertDesc_of_not_mem (nonInc_filter _ hni) hnot hsd'
  · next hlt =>
    have hempty : (((partitionsWithMax n d).filter
        (inSeparatedClass subEven subDist (!subEven) supDist minPart reqSub)).filter
        (fun l => decide (d ∈ l))) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl
      simp only [List.mem_filter, (mem_partitionsWithMax_and_nodup d n).1, ValidPart, decide_eq_true_eq] at hl
      have := le_sum_of_mem hl.2
      omega
    rw [hempty]; rfl

/-- Helper: unique solution of `f i = (if i ≥ d then f (i - d) else 0) + g i` for `d ≥ 1`. -/
theorem eq_of_step_rec (d : Nat) (hd : d ≥ 1) (N : Nat) (f1 f2 g : Nat → Nat)
    (h1 : ∀ i, i ≤ N → f1 i = (if i ≥ d then f1 (i - d) else 0) + g i)
    (h2 : ∀ i, i ≤ N → f2 i = (if i ≥ d then f2 (i - d) else 0) + g i) :
    ∀ i, i ≤ N → f1 i = f2 i := by
  intro i
  have hstrong : ∀ m, m ≤ i → m ≤ N → f1 m = f2 m := by
    induction i with
    | zero =>
      intro m hm hN
      have hm0 : m = 0 := by omega
      subst hm0
      have := h1 0 hN
      have := h2 0 hN
      have h0 : ¬ (0 ≥ d) := by omega
      simp [h0] at *
      omega
    | succ i ih =>
      intro m hm hN
      by_cases hle : m ≤ i
      · exact ih m hle hN
      · have hmeq : m = i + 1 := by omega
        subst hmeq
        rw [h1 (i + 1) hN, h2 (i + 1) hN]
        split
        · next hge => rw [ih (i + 1 - d) (by omega) (by omega)]
        · rfl
  exact hstrong i (Nat.le_refl i)

/-- Main DP correctness invariant for `dpSepLoop`. -/
theorem dpSepLoop_correct (N : Nat) (hN : N < 256)
    (subEven subDist supDist : Bool) (minPart : Nat) (hmin : minPart ≥ 1) (reqSub : Bool) :
    ∀ (fuel d : Nat) (subDP totDP : List Nat),
      d ≥ minPart →
      subDP.length = N + 1 →
      totDP.length = N + 1 →
      (∀ i, i ≤ N → subDP.getD i 0 = subCountMax subEven subDist minPart (d - 1) i) →
      (∀ i, i ≤ N → totDP.getD i 0 = sepCountMax subEven subDist supDist minPart (d - 1) reqSub i) →
      ∀ i, i ≤ N →
        (dpSepLoop (N + 1) subEven subDist supDist fuel d subDP totDP).getD i 0 =
        sepCountMax subEven subDist supDist minPart (d + fuel - 1) reqSub i := by
  intro fuel
  induction fuel with
  | zero =>
    intro d subDP totDP _ _ _ _ htot i hi
    simpa [dpSepLoop] using htot i hi
  | succ fuel ih =>
    intro d subDP totDP hd hls hlt hsub htot i hi
    have hd1 : d ≥ 1 := by omega
    simp only [dpSepLoop]
    split
    · next hpar =>
      split
      · next hsd =>
        subst hsd
        have hls' : (addShiftAux d subDP subDP).length = N + 1 := by rw [length_addShiftAux, hls]
        have hlt' : (addShiftAux d totDP subDP).length = N + 1 := by rw [length_addShiftAux, hlt]
        have hsub' : ∀ j, j ≤ N → (addShiftAux d subDP subDP).getD j 0 =
            subCountMax subEven true minPart d j := by
          intro j hj
          rw [getD_addShiftAux d subDP subDP j (Nat.le_refl _) (by omega)]
          rw [subCountMax_step subEven true minPart d hd hd1 hpar j]
          simp only [↓reduceIte, hsub j hj]
          split
          · next hge => rw [hsub (j - d) (by omega)]
          · rfl
        have htot' : ∀ j, j ≤ N → (addShiftAux d totDP subDP).getD j 0 =
            sepCountMax subEven true supDist minPart d reqSub j := by
          intro j hj
          rw [getD_addShiftAux d totDP subDP j (by omega) (by omega)]
          rw [sepCountMax_step_sub subEven true supDist minPart d reqSub hd hd1 hpar j]
          simp only [↓reduceIte, htot j hj]
          split
          · next hge => rw [hsub (j - d) (by omega)]
          · rfl
        have hres := ih (d + 1) _ _ (by omega) hls' hlt'
          (by simpa using hsub') (by simpa using htot') i hi
        have heq : d + 1 + fuel - 1 = d + (fuel + 1) - 1 := by omega
        rw [heq] at hres; exact hres
      · next hsd =>
        have hsd_f : subDist = false := Bool.eq_false_iff.mpr hsd
        subst hsd_f
        have hls' : (mulInvLoop (N + 1) 8 d subDP).length = N + 1 := by rw [length_mulInvLoop, hls]
        have hlt' : (addShiftAux d totDP (mulInvLoop (N + 1) 8 d subDP)).length = N + 1 := by
          rw [length_addShiftAux, hlt]
        have hsub' : ∀ j, j ≤ N → (mulInvLoop (N + 1) 8 d subDP).getD j 0 =
            subCountMax subEven false minPart d j := by
          apply eq_of_step_rec d hd1 N
            (fun j => (mulInvLoop (N + 1) 8 d subDP).getD j 0)
            (fun j => subCountMax subEven false minPart d j)
            (fun j => subCountMax subEven false minPart (d - 1) j)
          · intro j hj
            rw [getD_mulInvLoop_rec (N + 1) d hd1 (by omega) subDP hls j (by omega), hsub j hj]
          · intro j _
            rw [subCountMax_step subEven false minPart d hd hd1 hpar j]
            simp only [Bool.false_eq_true, ↓reduceIte]; omega
        have htot' : ∀ j, j ≤ N → (addShiftAux d totDP (mulInvLoop (N + 1) 8 d subDP)).getD j 0 =
            sepCountMax subEven false supDist minPart d reqSub j := by
          intro j hj
          rw [getD_addShiftAux d totDP _ j (by omega) (by omega)]
          rw [sepCountMax_step_sub subEven false supDist minPart d reqSub hd hd1 hpar j]
          simp only [Bool.false_eq_true, ↓reduceIte, htot j hj]
          split
          · next hge => rw [hsub' (j - d) (by omega)]
          · rfl
        have hres := ih (d + 1) _ _ (by omega) hls' hlt'
          (by simpa using hsub') (by simpa using htot') i hi
        have heq : d + 1 + fuel - 1 = d + (fuel + 1) - 1 := by omega
        rw [heq] at hres; exact hres
    · next hpar =>
      have hpar_f : ((d % 2 == 0) == subEven) = false := Bool.eq_false_iff.mpr hpar
      have hlt' : (stepPart (N + 1) supDist d totDP).length = N + 1 := by rw [length_stepPart, hlt]
      have hsub' : ∀ j, j ≤ N → subDP.getD j 0 = subCountMax subEven subDist minPart d j := by
        intro j hj
        rw [subCountMax_step_sup subEven subDist minPart d hd1 hpar_f j]
        exact hsub j hj
      have htot' : ∀ j, j ≤ N → (stepPart (N + 1) supDist d totDP).getD j 0 =
          sepCountMax subEven subDist supDist minPart d reqSub j := by
        by_cases hdN : d ≥ N + 1
        · intro j hj
          have hsp : stepPart (N + 1) supDist d totDP = totDP := by
            simp [stepPart, hdN]
          rw [hsp, sepCountMax_step_sup subEven subDist supDist minPart d reqSub hd hd1 hpar_f j]
          have hltj : ¬ (j ≥ d) := by omega
          simp only [hltj, ↓reduceIte, Nat.add_zero]; exact htot j hj
        · have hcond : (d == 0 || decide (d ≥ N + 1)) = false := by
            have h1 : (d == 0) = false := beq_false_of_ne (by omega)
            have h2 : decide (d ≥ N + 1) = false := decide_eq_false hdN
            simp [h1, h2]
          cases supDist with
          | true =>
            intro j hj
            have hsp : stepPart (N + 1) true d totDP = addShiftAux d totDP totDP := by
              unfold stepPart
              have h1 : ¬ (d = 0 ∨ d ≥ N + 1) := by omega
              simp [h1]
            rw [hsp, getD_addShiftAux d totDP totDP j (Nat.le_refl _) (by omega)]
            rw [sepCountMax_step_sup subEven subDist true minPart d reqSub hd hd1 hpar_f j]
            simp only [↓reduceIte, htot j hj]
            split
            · next hge => rw [htot (j - d) (by omega)]
            · rfl
          | false =>
            have hsp : stepPart (N + 1) false d totDP = mulInvLoop (N + 1) 8 d totDP := by
              unfold stepPart
              have h1 : ¬ (d = 0 ∨ d ≥ N + 1) := by omega
              simp [h1]
            rw [hsp]
            apply eq_of_step_rec d hd1 N
              (fun j => (mulInvLoop (N + 1) 8 d totDP).getD j 0)
              (fun j => sepCountMax subEven subDist false minPart d reqSub j)
              (fun j => sepCountMax subEven subDist false minPart (d - 1) reqSub j)
            · intro j hj
              rw [getD_mulInvLoop_rec (N + 1) d hd1 (by omega) totDP hlt j (by omega), htot j hj]
            · intro j _
              rw [sepCountMax_step_sup subEven subDist false minPart d reqSub hd hd1 hpar_f j]
              simp only [Bool.false_eq_true, ↓reduceIte]; omega
      have hres := ih (d + 1) _ _ (by omega) hls hlt'
        (by simpa using hsub') (by simpa using htot') i hi
      have heq : d + 1 + fuel - 1 = d + (fuel + 1) - 1 := by omega
      rw [heq] at hres; exact hres

theorem subCountMax_lt_minPart (subEven subDist : Bool) (minPart i : Nat) (hmin : minPart ≥ 1) :
    subCountMax subEven subDist minPart (minPart - 1) i = if i = 0 then 1 else 0 := by
  simp only [subCountMax]
  cases i with
  | zero =>
    simp [partitionsWithMax, isSubOnly, isStrictlyDecreasing]
  | succ i =>
    have hempty : (partitionsWithMax (i + 1) (minPart - 1)).filter (isSubOnly subEven subDist minPart) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl
      simp only [List.mem_filter, (mem_partitionsWithMax_and_nodup _ _).1, ValidPart,
                 isSubOnly, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hl
      cases l with
      | nil => simp at hl
      | cons x xs =>
        have h1 := (hl.1.2.1 x (List.Mem.head _)).2
        have h2 := (hl.2.1 x (List.Mem.head _)).1
        omega
    simp [hempty]

theorem sepCountMax_lt_minPart (subEven subDist supDist : Bool) (minPart : Nat) (reqSub : Bool) (i : Nat)
    (hmin : minPart ≥ 1) :
    sepCountMax subEven subDist supDist minPart (minPart - 1) reqSub i =
    if i = 0 ∧ reqSub = false then 1 else 0 := by
  simp only [sepCountMax]
  cases i with
  | zero =>
    cases reqSub <;> simp [partitionsWithMax, inSeparatedClass, isStrictlyDecreasing]
  | succ i =>
    have hempty : (partitionsWithMax (i + 1) (minPart - 1)).filter
        (inSeparatedClass subEven subDist (!subEven) supDist minPart reqSub) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl
      simp only [List.mem_filter, (mem_partitionsWithMax_and_nodup _ _).1, ValidPart,
                 inSeparatedClass, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hl
      cases l with
      | nil => simp at hl
      | cons x xs =>
        have h1 := (hl.1.2.1 x (List.Mem.head _)).2
        have h2 := hl.2.1.1.1.1 x (List.Mem.head _)
        omega
    simp [hempty]

theorem dpSep_correct (N : Nat) (hN : N < 256)
    (subEven subDist supDist : Bool) (minPart : Nat) (hmin : minPart ≥ 1) (hminN : minPart ≤ N)
    (reqSub : Bool) (i : Nat) (hi : i ≤ N) :
    (dpSep N subEven subDist supDist minPart reqSub).getD i 0 =
    ((allPartitions i).filter (inSeparatedClass subEven subDist (!subEven) supDist minPart reqSub)).length := by
  simp only [dpSep, hminN, ↓reduceIte]
  have hlen1 : (1 :: List.replicate N 0).length = N + 1 := by simp
  have hlen2 : (if reqSub then List.replicate (N + 1) 0 else 1 :: List.replicate N 0).length = N + 1 := by
    cases reqSub <;> simp
  have hsub0 : ∀ j, j ≤ N → (1 :: List.replicate N 0).getD j 0 =
      subCountMax subEven subDist minPart (minPart - 1) j := by
    intro j hj
    rw [subCountMax_lt_minPart subEven subDist minPart j hmin]
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.getD_cons_succ, Nat.add_one_ne_zero, ↓reduceIte]
      simp [List.getD_eq_getElem?_getD, show j < N by omega]
  have htot0 : ∀ j, j ≤ N →
      (if reqSub then List.replicate (N + 1) 0 else 1 :: List.replicate N 0).getD j 0 =
      sepCountMax subEven subDist supDist minPart (minPart - 1) reqSub j := by
    intro j hj
    rw [sepCountMax_lt_minPart subEven subDist supDist minPart reqSub j hmin]
    cases reqSub with
    | true =>
      simp [List.getD_eq_getElem?_getD, show j < N + 1 by omega]
    | false =>
      cases j with
      | zero => simp
      | succ j =>
        simp only [Nat.add_one_ne_zero, false_and, ↓reduceIte]
        simp [List.getD_eq_getElem?_getD, show j < N by omega]
  have hres := dpSepLoop_correct N hN subEven subDist supDist minPart hmin reqSub
    (N + 1 - minPart) minPart _ _ (Nat.le_refl _) hlen1 hlen2 hsub0 htot0 i hi
  rw [hres]
  have heq : minPart + (N + 1 - minPart) - 1 = N := by omega
  rw [heq]
  exact filter_partitionsWithMax_eq_all _ i N hi

/-! ## Section 5: Proof of Inequality 1 (Convention A: `q_eu_od_A (2*m) > 5 * q_od_eu_A (2*m)`) -/

def pred_q_eu_od_A : List Nat → Bool :=
  inSeparatedClass true false false true 2 false

def pred_q_od_eu_A : List Nat → Bool :=
  inSeparatedClass false true true false 2 true

/-- Generic deletion of two copies of `d` for `count d ≤ 1` vs `count d ≥ 2`. -/
theorem count_mult_le1_step (d : Nat) (hd : d ≥ 1) (P : List Nat → Bool)
    (hP_er : ∀ l, P l = true → P (l.erase d) = true)
    (hP_ins : ∀ l, P l = true → P (insertDesc d l) = true) (r : Nat) :
    ((allPartitions r).filter (fun l => P l && decide (l.count d ≤ 1))).length +
    (if r ≥ 2 * d then ((allPartitions (r - 2 * d)).filter P).length else 0) =
    ((allPartitions r).filter P).length := by
  rw [length_filter_split ((allPartitions r).filter P) (fun l => decide (l.count d ≤ 1))]
  have h1 : (((allPartitions r).filter P).filter (fun l => decide (l.count d ≤ 1))).length =
      ((allPartitions r).filter (fun l => P l && decide (l.count d ≤ 1))).length := by
    congr 1
    rw [List.filter_filter]
    apply List.filter_congr
    intro l _
    cases P l <;> cases decide (l.count d ≤ 1) <;> rfl
  rw [h1]
  congr 1
  split
  · next hge =>
    symm
    apply length_eq_of_bij
      (((nodup_allPartitions r).filter P).filter _)
      ((nodup_allPartitions (r - 2 * d)).filter P)
      (fun l => (l.erase d).erase d)
      (fun l => insertDesc d (insertDesc d l))
    · intro l hl
      simp only [List.mem_filter, mem_allPartitions, Bool.not_eq_true',
                 decide_eq_false_iff_not] at hl ⊢
      rcases hl with ⟨⟨⟨hni, hpos, hsum⟩, hPl⟩, hgt1⟩
      have hm1 : d ∈ l := List.count_pos_iff.mp (by omega)
      have hc1 : (l.erase d).count d = l.count d - 1 := List.count_erase_self
      have hm2 : d ∈ l.erase d := List.count_pos_iff.mp (by omega)
      refine ⟨⟨⟨nonInc_erase d (nonInc_erase d hni),
                fun x hx => hpos x (List.mem_of_mem_erase (List.mem_of_mem_erase hx)),
                by have s1 := sum_erase_of_mem hm1
                   have s2 := sum_erase_of_mem hm2; omega⟩,
               hP_er _ (hP_er _ hPl)⟩, ?_⟩
      rw [insertDesc_erase_of_mem (nonInc_erase d hni) hm2, insertDesc_erase_of_mem hni hm1]
    · intro l hl
      simp only [List.mem_filter, mem_allPartitions, Bool.not_eq_true',
                 decide_eq_false_iff_not] at hl ⊢
      rcases hl with ⟨⟨hni, hpos, hsum⟩, hPl⟩
      have hc : (insertDesc d (insertDesc d l)).count d = l.count d + 2 := by
        rw [count_insertDesc, count_insertDesc]; simp
      refine ⟨⟨⟨⟨nonInc_insertDesc d (nonInc_insertDesc d hni),
                 fun x hx => by
                   rw [mem_insertDesc, mem_insertDesc] at hx
                   rcases hx with rfl | rfl | hx'
                   · exact hd
                   · exact hd
                   · exact hpos x hx',
                 by rw [sum_insertDesc, sum_insertDesc, hsum]; omega⟩,
                hP_ins _ (hP_ins _ hPl)⟩, by omega⟩, ?_⟩
      rw [erase_insertDesc d _ (nonInc_insertDesc d hni), erase_insertDesc d l hni]
  · next hlt =>
    symm
    have hempty : (((allPartitions r).filter P).filter (fun l => !decide (l.count d ≤ 1))) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl
      simp only [List.mem_filter, mem_allPartitions, Bool.not_eq_true',
                 decide_eq_false_iff_not] at hl
      have hsum := hl.1.1.2.2
      have hm1 : d ∈ l := List.count_pos_iff.mp (by omega)
      have hc1 : (l.erase d).count d = l.count d - 1 := List.count_erase_self
      have hm2 : d ∈ l.erase d := List.count_pos_iff.mp (by omega)
      have s1 := sum_erase_of_mem hm1
      have s2 := sum_erase_of_mem hm2
      omega
    rw [hempty]; rfl

theorem count_erase_ne_self {d x : Nat} (hne : d ≠ x) (l : List Nat) :
    (l.erase d).count x = l.count x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    by_cases had : a = d
    · subst had
      have hax : (a == x) = false := beq_false_of_ne hne
      simp [List.erase_cons_head, List.count_cons, hax]
    · have hne' : (a == d) = false := beq_false_of_ne had
      have her : (a :: as).erase d = a :: as.erase d := by simp [hne']
      rw [her, List.count_cons, List.count_cons, ih]

def pM (S : List Nat) (r : Nat) : Nat :=
  ((allPartitions r).filter (fun l => S.all (fun x => decide (l.count x ≤ 1)))).length

theorem pM_nil (r : Nat) : pM [] r = p r := by
  simp [pM, p]

theorem pM_cons (d : Nat) (hd : d ≥ 1) (S : List Nat) (hnot : d ∉ S) (r : Nat) :
    (pM (d :: S) r : Int) = (pM S r : Int) - (if r ≥ 2 * d then (pM S (r - 2 * d) : Int) else 0) := by
  have hstep := count_mult_le1_step d hd (fun l => S.all (fun x => decide (l.count x ≤ 1)))
    (fun l hl => by
      simp only [List.all_eq_true, decide_eq_true_eq] at hl ⊢
      intro x hx
      have hne : d ≠ x := fun h => hnot (h ▸ hx)
      rw [count_erase_ne_self hne]; exact hl x hx)
    (fun l hl => by
      simp only [List.all_eq_true, decide_eq_true_eq] at hl ⊢
      intro x hx
      have hne : d ≠ x := fun h => hnot (h ▸ hx)
      rw [count_insertDesc]; simp [hne]; exact hl x hx) r
  have heq : pM (d :: S) r =
      ((allPartitions r).filter (fun l => (S.all (fun x => decide (l.count x ≤ 1))) && decide (l.count d ≤ 1))).length := by
    simp only [pM]
    congr 1
    apply List.filter_congr
    intro l _
    simp only [List.all_cons, Bool.and_comm]
  rw [heq]
  simp only [pM] at hstep ⊢
  split at hstep <;> split <;> omega

def doubleList (l : List Nat) : List Nat := l.map (2 * ·)

def mapJ1 (l : List Nat) : List Nat :=
  match l ++ [1, 1] with
  | a :: b :: rest => (2 * a + 3) :: (2 * b + 1) :: rest.map (2 * ·)
  | _ => []

theorem nonInc_map_mul2 : ∀ {l : List Nat}, NonInc l → NonInc (l.map (2 * ·))
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    simp only [List.map_cons, NonInc]
    exact ⟨by omega, nonInc_map_mul2 hrest⟩

theorem sum_map_mul2 : ∀ (l : List Nat), (l.map (2 * ·)).sum = 2 * l.sum
  | [] => rfl
  | a :: as => by simp only [List.map_cons, List.sum_cons, sum_map_mul2 as]; omega

theorem doubleList_inj : ∀ {l1 l2 : List Nat}, doubleList l1 = doubleList l2 → l1 = l2
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [doubleList, List.map_cons, List.cons.injEq] at h
    have hab : a = b := by omega
    rw [hab, doubleList_inj h.2]

theorem q_eu_od_A_lb (m : Nat) (hm : m ≥ 4) :
    q_eu_od_A (2 * m) ≥ p m + p (m - 4) := by
  change ((allPartitions (2 * m)).filter pred_q_eu_od_A).length ≥ p m + p (m - 4)
  rw [length_filter_split ((allPartitions (2 * m)).filter pred_q_eu_od_A)
        (fun l => l.all (fun x => decide (x % 2 = 0)))]
  have h0 : p m ≤ (((allPartitions (2 * m)).filter pred_q_eu_od_A).filter
      (fun l => l.all (fun x => decide (x % 2 = 0)))).length := by
    apply length_le_of_inj (nodup_allPartitions m) doubleList
    · intro l hl
      have ⟨hni, hpos, hsum⟩ := (mem_allPartitions m l).mp hl
      simp only [List.mem_filter, mem_allPartitions, IsPartition, pred_q_eu_od_A, inSeparatedClass,
                 Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
                 decide_eq_true_eq, doubleList]
      have hall_ev : ∀ x ∈ l.map (2 * ·), x % 2 = 0 := by
        intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; omega
      have hodd_nil : (l.map (2 * ·)).filter (fun x => (x % 2 == 0) == false) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx; rw [List.mem_filter] at hx
        have := hall_ev x hx.1; simp [this] at hx
      refine ⟨⟨⟨nonInc_map_mul2 hni,
                fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := hpos y hy; omega,
                by rw [sum_map_mul2, hsum]⟩,
               ⟨⟨⟨⟨fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; have := hpos y hy; omega,
                   fun x hx _ _ => by have := hall_ev x hx.1; simp [this] at hx⟩,
                  Or.inl trivial⟩,
                 Or.inr (by rw [hodd_nil]; rfl)⟩,
                Or.inl trivial⟩⟩,
              hall_ev⟩
    · intro l1 _ l2 _ h; exact doubleList_inj h
  have h1 : p (m - 4) ≤ (((allPartitions (2 * m)).filter pred_q_eu_od_A).filter
      (fun l => !l.all (fun x => decide (x % 2 = 0)))).length := by
    apply length_le_of_inj (nodup_allPartitions (m - 4)) mapJ1
    · intro l hl
      have ⟨hni, hpos, hsum⟩ := (mem_allPartitions (m - 4) l).mp hl
      have hni' : NonInc (l ++ [1, 1]) := by
        have h1 : NonInc (l ++ [1]) := nonInc_append_singleton hni (fun x hx => hpos x hx)
        have h2 : l ++ [1, 1] = (l ++ [1]) ++ [1] := by simp
        rw [h2]
        exact nonInc_append_singleton h1 (fun x hx => by
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx' | rfl; exact hpos x hx'; exact Nat.le_refl 1)
      have hsum' : (l ++ [1, 1]).sum = m - 2 := by rw [List.sum_append, hsum]; simp; omega
      have hpos' : ∀ x ∈ l ++ [1, 1], 1 ≤ x := by
        intro x hx; rw [List.mem_append] at hx
        cases hx with | inl hx' => exact hpos x hx' | inr hx' => simp at hx'; omega
      cases heq : l ++ [1, 1] with
      | nil => simp at heq
      | cons a tl =>
        cases tl with
        | nil =>
          have : (l ++ [1, 1]).length ≥ 2 := by simp
          rw [heq] at this; simp at this
        | cons b rest =>
          rw [heq] at hni' hsum' hpos'
          have hab : a ≥ b := hni'.1
          have hni_rest : NonInc rest := by cases rest with | nil => trivial | cons _ _ => exact hni'.2.2
          have ha1 : 1 ≤ a := hpos' a (List.Mem.head _)
          have hb1 : 1 ≤ b := hpos' b (List.Mem.tail _ (List.Mem.head _))
          have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos' x (List.Mem.tail _ (List.Mem.tail _ hx))
          have hrest_le_b : ∀ x ∈ rest, x ≤ b := by
            intro x hx
            have hpw := (nonInc_iff_pairwise (b :: rest)).mp hni'.2
            exact (List.pairwise_cons.mp hpw).1 x hx
          have hmap : mapJ1 l = (2 * a + 3) :: (2 * b + 1) :: rest.map (2 * ·) := by
            simp [mapJ1, heq]
          rw [hmap]
          have hrest_ev : ∀ x ∈ rest.map (2 * ·), x % 2 = 0 := by
            intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨y, _, rfl⟩; omega
          have hfilt_odd : ((2 * a + 3) :: (2 * b + 1) :: rest.map (2 * ·)).filter
              (fun x => (x % 2 == 0) == false) = [2 * a + 3, 2 * b + 1] := by
            have hrest_nil : (rest.map (2 * ·)).filter (fun x => (x % 2 == 0) == false) = [] := by
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro x hx; rw [List.mem_filter] at hx; have := hrest_ev x hx.1; simp [this] at hx
            have h1o : (((2 * a + 3) % 2 == 0) == false) = true := by
              have : (2 * a + 3) % 2 = 1 := by omega
              simp [this]
            have h2o : (((2 * b + 1) % 2 == 0) == false) = true := by
              have : (2 * b + 1) % 2 = 1 := by omega
              simp [this]
            simp only [List.filter_cons, h1o, h2o, ↓reduceIte, hrest_nil]
          have hfilt_ev : ((2 * a + 3) :: (2 * b + 1) :: rest.map (2 * ·)).filter
              (fun x => (x % 2 == 0) == true) = rest.map (2 * ·) := by
            have hrest_all : (rest.map (2 * ·)).filter (fun x => (x % 2 == 0) == true) = rest.map (2 * ·) :=
              List.filter_eq_self.mpr (fun x hx => by have := hrest_ev x hx; simp [this])
            have h1e : (((2 * a + 3) % 2 == 0) == true) = false := by
              have : (2 * a + 3) % 2 = 1 := by omega
              simp [this]
            have h2e : (((2 * b + 1) % 2 == 0) == true) = false := by
              have : (2 * b + 1) % 2 = 1 := by omega
              simp [this]
            simp only [List.filter_cons, h1e, h2e, Bool.false_eq_true, ↓reduceIte, hrest_all]
          simp only [List.mem_filter, mem_allPartitions, IsPartition, pred_q_eu_od_A, inSeparatedClass,
                     hfilt_odd, hfilt_ev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                     List.all_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨⟨⟨⟨?_, ?_⟩, Or.inl trivial⟩, Or.inr ?_⟩, Or.inl trivial⟩⟩, ?_⟩
          · refine ⟨by omega, ?_⟩
            cases hrm : rest.map (2 * ·) with
            | nil => trivial
            | cons r rs =>
              have hr : r ∈ rest.map (2 * ·) := by rw [hrm]; exact List.Mem.head _
              rw [List.mem_map] at hr
              rcases hr with ⟨y, hy, rfl⟩
              have := hrest_le_b y hy
              exact ⟨by omega, by rw [← hrm]; exact nonInc_map_mul2 hni_rest⟩
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | hx'
            · omega
            · omega
            · rw [List.mem_map] at hx'; rcases hx' with ⟨y, hy, rfl⟩; have := hrest_pos y hy; omega
          · simp only [List.sum_cons, sum_map_mul2]
            simp only [List.sum_cons] at hsum'
            omega
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | hx'
            · omega
            · omega
            · rw [List.mem_map] at hx'; rcases hx' with ⟨y, hy, rfl⟩; have := hrest_pos y hy; omega
          · intro x hx y hy
            rw [List.mem_map] at hy
            rcases hy with ⟨z, hz, rfl⟩
            have := hrest_le_b z hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> omega
          · simp only [isStrictlyDecreasing, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by omega, trivial⟩
          · simp only [List.all_eq_false]
            exact ⟨2 * a + 3, List.Mem.head _, by intro h; have := of_decide_eq_true h; omega⟩
    · intro l1 _ l2 _ h
      cases h1 : l1 ++ [1, 1] with
      | nil => simp at h1
      | cons a1 t1 =>
        cases t1 with
        | nil => have : (l1 ++ [1, 1]).length ≥ 2 := by simp
                 rw [h1] at this; simp at this
        | cons b1 r1 =>
          cases h2 : l2 ++ [1, 1] with
          | nil => simp at h2
          | cons a2 t2 =>
            cases t2 with
            | nil => have : (l2 ++ [1, 1]).length ≥ 2 := by simp
                     rw [h2] at this; simp at this
            | cons b2 r2 =>
              simp only [mapJ1, h1, h2, List.cons.injEq] at h
              have hr : r1 = r2 := doubleList_inj h.2.2
              have ha : a1 = a2 := by omega
              have hb : b1 = b2 := by omega
              have happ : l1 ++ [1, 1] = l2 ++ [1, 1] := by rw [h1, h2, ha, hb, hr]
              exact List.append_cancel_right happ
  omega

def mapOdEu (l : List Nat) : List Nat :=
  (l.filter (fun x => x % 2 == 0)).map (· / 2) ++
  (l.filter (fun x => x % 2 == 1)).map (fun x => (x - 1) / 2)

theorem sum_even_odd_split (l : List Nat) :
    (l.filter (fun x => x % 2 == 0)).sum + (l.filter (fun x => x % 2 == 1)).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    by_cases h : a % 2 = 0
    · have h1 : (a % 2 == 0) = true := beq_iff_eq.mpr h
      have h2 : (a % 2 == 1) = false := beq_false_of_ne (by omega)
      simp only [List.filter_cons, h1, h2, ↓reduceIte, Bool.false_eq_true, List.sum_cons]; omega
    · have h1 : (a % 2 == 0) = false := beq_false_of_ne h
      have h2 : (a % 2 == 1) = true := beq_iff_eq.mpr (by omega)
      simp only [List.filter_cons, h1, h2, ↓reduceIte, Bool.false_eq_true, List.sum_cons]; omega

theorem sum_map_div2_even : ∀ (l : List Nat), (∀ x ∈ l, x % 2 = 0) → 2 * (l.map (· / 2)).sum = l.sum
  | [], _ => rfl
  | a :: as, h => by
    have ha := h a (List.Mem.head _)
    have ih := sum_map_div2_even as (fun x hx => h x (List.Mem.tail _ hx))
    simp only [List.map_cons, List.sum_cons]; omega

theorem sum_map_div2_odd : ∀ (l : List Nat), (∀ x ∈ l, x % 2 = 1) →
    2 * (l.map (fun x => (x - 1) / 2)).sum + l.length = l.sum
  | [], _ => rfl
  | a :: as, h => by
    have ha := h a (List.Mem.head _)
    have ih := sum_map_div2_odd as (fun x hx => h x (List.Mem.tail _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem nonInc_map_div2 : ∀ {l : List Nat}, NonInc l → NonInc (l.map (· / 2))
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    simp only [List.map_cons, NonInc]; exact ⟨by omega, nonInc_map_div2 hrest⟩

theorem nonInc_map_sub1_div2 : ∀ {l : List Nat}, NonInc l → NonInc (l.map (fun x => (x - 1) / 2))
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    simp only [List.map_cons, NonInc]; exact ⟨by omega, nonInc_map_sub1_div2 hrest⟩

theorem nonInc_append_of_gt {l1 l2 : List Nat} (h1 : NonInc l1) (h2 : NonInc l2)
    (hgt : ∀ x ∈ l1, ∀ y ∈ l2, x ≥ y) : NonInc (l1 ++ l2) := by
  rw [nonInc_iff_pairwise] at h1 h2 ⊢
  rw [List.pairwise_append]
  exact ⟨h1, h2, hgt⟩

theorem eq_even_append_odd_of_sep {l : List Nat} (hni : NonInc l)
    (hgt : ∀ x ∈ l, x % 2 = 0 → ∀ y ∈ l, y % 2 = 1 → x > y) :
    l = l.filter (fun x => x % 2 == 0) ++ l.filter (fun x => x % 2 == 1) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have hni_as : NonInc as := by cases as with | nil => trivial | cons _ _ => exact hni.2
    have hpw := (nonInc_iff_pairwise (a :: as)).mp hni
    have ha_ge : ∀ y ∈ as, a ≥ y := (List.pairwise_cons.mp hpw).1
    by_cases ha : a % 2 = 0
    · have h1 : (a % 2 == 0) = true := beq_iff_eq.mpr ha
      have h2 : (a % 2 == 1) = false := beq_false_of_ne (by omega)
      simp only [List.filter_cons, h1, h2, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      congr 1
      exact ih hni_as (fun x hx hxe y hy hyo => hgt x (List.Mem.tail _ hx) hxe y (List.Mem.tail _ hy) hyo)
    · have h1 : (a % 2 == 0) = false := beq_false_of_ne ha
      have h2 : (a % 2 == 1) = true := beq_iff_eq.mpr (by omega)
      have hno_ev : as.filter (fun x => x % 2 == 0) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        have hxm : x ∈ as := (List.mem_filter.mp hx).1
        have hxe : x % 2 = 0 := eq_of_beq (List.mem_filter.mp hx).2
        have hxge : a ≥ x := ha_ge x hxm
        have hxgt : x > a := hgt x (List.Mem.tail _ hxm) hxe a (List.Mem.head _) (by omega)
        omega
      have hall_odd : as.filter (fun x => x % 2 == 1) = as := by
        apply List.filter_eq_self.mpr
        intro x hx
        by_cases hxe : x % 2 = 0
        · have : x ∈ as.filter (fun y => y % 2 == 0) := List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr hxe⟩
          rw [hno_ev] at this; exact nomatch this
        · exact beq_iff_eq.mpr (by omega)
      simp [h1, h2, hno_ev, hall_odd]

theorem strictly_dec_odd_head_ge :
    ∀ (l : List Nat), isStrictlyDecreasing l = true → (∀ x ∈ l, x % 2 = 1 ∧ x ≥ 3) →
      ∀ a as, l = a :: as → a ≥ 2 * l.length + 1
  | [], _, _, _, _, h => nomatch h
  | [x], _, hall, a, as, h => by
    simp only [List.cons.injEq] at h
    rcases h with ⟨hxa, rfl⟩
    have := (hall x (List.Mem.head _)).2
    simp; omega
  | x :: y :: rest, hsd, hall, a, as, h => by
    simp only [List.cons.injEq] at h
    rcases h with ⟨hxa, rfl⟩
    simp only [isStrictlyDecreasing, Bool.and_eq_true, decide_eq_true_eq] at hsd
    have ih := strictly_dec_odd_head_ge (y :: rest) hsd.2
      (fun z hz => hall z (List.Mem.tail _ hz)) y rest rfl
    have hx_odd := (hall x (List.Mem.head _)).1
    have hy_odd := (hall y (List.Mem.tail _ (List.Mem.head _))).1
    simp only [List.length_cons] at ih ⊢
    omega

theorem filter_odd_eq_bool (l : List Nat) :
    l.filter (fun x => (x % 2 == 0) == false) = l.filter (fun x => x % 2 == 1) := by
  apply List.filter_congr
  intro x _
  by_cases h : x % 2 = 0
  · simp [h]
  · have h1 : x % 2 = 1 := by omega
    simp [h1]

theorem q_od_eu_A_fixed_k_le (m k : Nat) (hk : k ≥ 1) (S : List Nat)
    (hS : ∀ x ∈ S, x ≤ 2 * k) :
    (((allPartitions (2 * m)).filter pred_q_od_eu_A).filter
      (fun l => decide ((l.filter (fun x => x % 2 == 1)).length = 2 * k))).length ≤
    if m ≥ k then pM S (m - k) else 0 := by
  by_cases hmk : m ≥ k
  · simp only [hmk, ↓reduceIte, pM]
    apply length_le_of_inj (((nodup_allPartitions (2 * m)).filter _).filter _) mapOdEu
    · intro l hl
      simp only [List.mem_filter, mem_allPartitions, IsPartition, pred_q_od_eu_A, inSeparatedClass,
                 Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
                 decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨⟨⟨hni, _, hsum⟩, ⟨⟨⟨⟨hall2, hgt_raw⟩, hsubd⟩, _⟩, _⟩⟩, hlen_odd⟩
      have hsd_odd : isStrictlyDecreasing (l.filter (fun x => x % 2 == 1)) = true := by
        rw [← filter_odd_eq_bool]
        rcases hsubd with h | h; contradiction; exact h
      have hgt : ∀ x ∈ l, x % 2 = 0 → ∀ y ∈ l, y % 2 = 1 → x > y := by
        intro x hx hxe y hy hyo
        exact hgt_raw x ⟨hx, by simp [hxe]⟩ y ⟨hy, by simp [hyo]⟩
      let E := l.filter (fun x => x % 2 == 0)
      let O := l.filter (fun x => x % 2 == 1)
      have hO_len : O.length = 2 * k := hlen_odd
      have hE_ev : ∀ x ∈ E, x % 2 = 0 := fun x hx => eq_of_beq (List.mem_filter.mp hx).2
      have hO_od : ∀ x ∈ O, x % 2 = 1 := fun x hx => eq_of_beq (List.mem_filter.mp hx).2
      have hO_ge3 : ∀ x ∈ O, x % 2 = 1 ∧ x ≥ 3 := fun x hx =>
        ⟨hO_od x hx, by have := hall2 x (List.mem_filter.mp hx).1; have := hO_od x hx; omega⟩
      have hE_gt_2k : ∀ x ∈ E, x / 2 > 2 * k := by
        intro x hx
        cases hO : O with
        | nil => rw [hO] at hO_len; simp at hO_len; omega
        | cons o os =>
          have ho_ge := strictly_dec_odd_head_ge O hsd_odd hO_ge3 o os hO
          have hom : o ∈ O := by rw [hO]; exact List.Mem.head _
          have hxo : x > o := hgt x (List.mem_filter.mp hx).1 (hE_ev x hx)
            o (List.mem_filter.mp hom).1 (hO_od o hom)
          have hxe := hE_ev x hx
          omega
      have hO_nd : (O.map (fun x => (x - 1) / 2)).Nodup := by
        have hndO : O.Nodup := (isStrictlyDecreasing_iff_strict O (nonInc_filter _ hni)).mp hsd_odd
        have aux : ∀ (xs : List Nat), (∀ x ∈ xs, x % 2 = 1) → xs.Nodup →
            (xs.map (fun x => (x - 1) / 2)).Nodup := by
          intro xs
          induction xs with
          | nil => intros; simp
          | cons a as ih =>
            intro hod hnd
            rw [List.nodup_cons] at hnd
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ih (fun x hx => hod x (List.Mem.tail _ hx)) hnd.2⟩
            intro hm
            rw [List.mem_map] at hm
            rcases hm with ⟨b, hb, hba⟩
            have ha1 := hod a (List.Mem.head _)
            have hb1 := hod b (List.Mem.tail _ hb)
            have hab : a = b := by omega
            exact hnd.1 (hab ▸ hb)
        exact aux O hO_od hndO
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · apply nonInc_append_of_gt (nonInc_map_div2 (nonInc_filter _ hni))
          (nonInc_map_sub1_div2 (nonInc_filter _ hni))
        intro x hx y hy
        rw [List.mem_map] at hx hy
        rcases hx with ⟨a, ha, rfl⟩
        rcases hy with ⟨b, hb, rfl⟩
        have := hgt a (List.mem_filter.mp ha).1 (hE_ev a ha) b (List.mem_filter.mp hb).1 (hO_od b hb)
        omega
      · intro x hx
        simp only [mapOdEu, List.mem_append, List.mem_map] at hx
        rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
        · have := hE_gt_2k a ha; omega
        · have := (hO_ge3 b hb).2; omega
      · simp only [mapOdEu, List.sum_append]
        have sE := sum_map_div2_even E hE_ev
        have sO := sum_map_div2_odd O hO_od
        have sEO := sum_even_odd_split l
        change (E.map (· / 2)).sum + (O.map (fun x => (x - 1) / 2)).sum = m - k
        change E.sum + O.sum = l.sum at sEO
        omega
      · intro s hs
        have hsle := hS s hs
        simp only [mapOdEu, List.count_append]
        have hcE : (E.map (· / 2)).count s = 0 := by
          apply List.count_eq_zero.mpr
          intro hm; rw [List.mem_map] at hm
          rcases hm with ⟨a, ha, rfl⟩
          have := hE_gt_2k a ha; omega
        have hcO : (O.map (fun x => (x - 1) / 2)).count s ≤ 1 := count_le_one_of_nodup s hO_nd
        change (E.map (· / 2)).count s + (O.map (fun x => (x - 1) / 2)).count s ≤ 1
        omega
    · intro l1 hl1 l2 hl2 heq
      simp only [List.mem_filter, mem_allPartitions, IsPartition, pred_q_od_eu_A, inSeparatedClass,
                 Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
                 decide_eq_true_eq] at hl1 hl2
      have hgt1 : ∀ x ∈ l1, x % 2 = 0 → ∀ y ∈ l1, y % 2 = 1 → x > y :=
        fun x hx hxe y hy hyo => hl1.1.2.1.1.1.2 x ⟨hx, by simp [hxe]⟩ y ⟨hy, by simp [hyo]⟩
      have hgt2 : ∀ x ∈ l2, x % 2 = 0 → ∀ y ∈ l2, y % 2 = 1 → x > y :=
        fun x hx hxe y hy hyo => hl2.1.2.1.1.1.2 x ⟨hx, by simp [hxe]⟩ y ⟨hy, by simp [hyo]⟩
      have hlen1 : (l1.filter (fun x => x % 2 == 1)).length = 2 * k := hl1.2
      have hlen2 : (l2.filter (fun x => x % 2 == 1)).length = 2 * k := hl2.2
      simp only [mapOdEu] at heq
      have hlen_suf : ((l1.filter (fun x => x % 2 == 1)).map (fun x => (x - 1) / 2)).length =
          ((l2.filter (fun x => x % 2 == 1)).map (fun x => (x - 1) / 2)).length := by
        simp [hlen1, hlen2]
      have hlen_pre : ((l1.filter (fun x => x % 2 == 0)).map (· / 2)).length =
          ((l2.filter (fun x => x % 2 == 0)).map (· / 2)).length := by
        have ht := congrArg List.length heq
        simp only [List.length_append] at ht
        omega
      have hpre : (l1.filter (fun x => x % 2 == 0)).map (· / 2) =
          (l2.filter (fun x => x % 2 == 0)).map (· / 2) := by
        have := congrArg (List.take ((l1.filter (fun x => x % 2 == 0)).map (· / 2)).length) heq
        rw [List.take_left, hlen_pre, List.take_left] at this
        exact this
      have hsuf : (l1.filter (fun x => x % 2 == 1)).map (fun x => (x - 1) / 2) =
          (l2.filter (fun x => x % 2 == 1)).map (fun x => (x - 1) / 2) := by
        have := congrArg (List.drop ((l1.filter (fun x => x % 2 == 0)).map (· / 2)).length) heq
        rw [List.drop_left, hlen_pre, List.drop_left] at this
        exact this
      have hE_eq : l1.filter (fun x => x % 2 == 0) = l2.filter (fun x => x % 2 == 0) := by
        have aux : ∀ (a b : List Nat), (∀ x ∈ a, x % 2 = 0) → (∀ x ∈ b, x % 2 = 0) →
            a.map (· / 2) = b.map (· / 2) → a = b := by
          intro a
          induction a with
          | nil => intro b _ _ h; cases b with | nil => rfl | cons _ _ => simp at h
          | cons x xs ih =>
            intro b ha hb h
            cases b with
            | nil => simp at h
            | cons y ys =>
              simp only [List.map_cons, List.cons.injEq] at h
              have hx := ha x (List.Mem.head _)
              have hy := hb y (List.Mem.head _)
              have hxy : x = y := by omega
              rw [hxy, ih ys (fun z hz => ha z (List.Mem.tail _ hz))
                             (fun z hz => hb z (List.Mem.tail _ hz)) h.2]
        exact aux _ _ (fun x hx => eq_of_beq (List.mem_filter.mp hx).2)
          (fun x hx => eq_of_beq (List.mem_filter.mp hx).2) hpre
      have hO_eq : l1.filter (fun x => x % 2 == 1) = l2.filter (fun x => x % 2 == 1) := by
        have aux : ∀ (a b : List Nat), (∀ x ∈ a, x % 2 = 1) → (∀ x ∈ b, x % 2 = 1) →
            a.map (fun x => (x - 1) / 2) = b.map (fun x => (x - 1) / 2) → a = b := by
          intro a
          induction a with
          | nil => intro b _ _ h; cases b with | nil => rfl | cons _ _ => simp at h
          | cons x xs ih =>
            intro b ha hb h
            cases b with
            | nil => simp at h
            | cons y ys =>
              simp only [List.map_cons, List.cons.injEq] at h
              have hx := ha x (List.Mem.head _)
              have hy := hb y (List.Mem.head _)
              have hxy : x = y := by omega
              rw [hxy, ih ys (fun z hz => ha z (List.Mem.tail _ hz))
                             (fun z hz => hb z (List.Mem.tail _ hz)) h.2]
        exact aux _ _ (fun x hx => eq_of_beq (List.mem_filter.mp hx).2)
          (fun x hx => eq_of_beq (List.mem_filter.mp hx).2) hsuf
      rw [eq_even_append_odd_of_sep hl1.1.1.1 hgt1, eq_even_append_odd_of_sep hl2.1.1.1 hgt2, hE_eq, hO_eq]
  · simp only [hmk, ↓reduceIte]
    have hempty : (((allPartitions (2 * m)).filter pred_q_od_eu_A).filter
        (fun l => decide ((l.filter (fun x => x % 2 == 1)).length = 2 * k))) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro l hl
      simp only [List.mem_filter, mem_allPartitions, IsPartition, decide_eq_true_eq] at hl
      have sO := sum_map_div2_odd (l.filter (fun x => x % 2 == 1)) (fun x hx => eq_of_beq (List.mem_filter.mp hx).2)
      have sEO := sum_even_odd_split l
      have hsum := hl.1.1.2.2
      omega
    rw [hempty]; exact Nat.le_refl 0

theorem length_le_sumNat_by_key {α : Type} (L : List α) (key : α → Nat) (B : Nat)
    (hB : ∀ x ∈ L, key x < B) :
    L.length ≤ sumNat (fun k => (L.filter (fun x => decide (key x = k))).length) B := by
  induction L with
  | nil =>
    simp only [List.length_nil]
    exact Nat.zero_le _
  | cons a as ih =>
    have ha : key a < B := hB a (List.Mem.head _)
    have ih' := ih (fun x hx => hB x (List.Mem.tail _ hx))
    have hinc : ∀ m, key a < m →
        sumNat (fun k => ((a :: as).filter (fun x => decide (key x = k))).length) m =
        sumNat (fun k => (as.filter (fun x => decide (key x = k))).length) m + 1 := by
      intro m
      induction m with
      | zero => intro h; omega
      | succ m ihm =>
        intro hm
        by_cases heq : key a = m
        · rw [sumNat, sumNat]
          have hpre : sumNat (fun k => ((a :: as).filter (fun x => decide (key x = k))).length) m =
              sumNat (fun k => (as.filter (fun x => decide (key x = k))).length) m := by
            apply sumNat_congr
            intro k hk
            have hne : decide (key a = k) = false := decide_eq_false (by omega)
            simp [hne]
          have hlast : ((a :: as).filter (fun x => decide (key x = m))).length =
              (as.filter (fun x => decide (key x = m))).length + 1 := by
            simp [heq]
          rw [hpre, hlast]; omega
        · rw [sumNat, sumNat, ihm (by omega)]
          have hne : decide (key a = m) = false := decide_eq_false heq
          have hlast : ((a :: as).filter (fun x => decide (key x = m))).length =
              (as.filter (fun x => decide (key x = m))).length := by
            simp [hne]
          rw [hlast]; omega
    rw [hinc B ha]
    simp only [List.length_cons]; omega

theorem q_od_eu_A_ub (m : Nat) (hm : m ≥ 4) :
    (q_od_eu_A (2 * m) : Int) ≤
    (pM [1, 2] (m - 1) : Int) + (pM [2, 3, 4] (m - 2) : Int) + (pM [2, 3, 4] (m - 3) : Int) := by
  let L := (allPartitions (2 * m)).filter pred_q_od_eu_A
  have hkey_bd : ∀ l ∈ L, (l.filter (fun x => x % 2 == 1)).length / 2 < m + 1 := by
    intro l hl
    simp only [L, List.mem_filter, mem_allPartitions, IsPartition] at hl
    have sO := sum_map_div2_odd (l.filter (fun x => x % 2 == 1)) (fun x hx => eq_of_beq (List.mem_filter.mp hx).2)
    have sEO := sum_even_odd_split l
    have hsum := hl.1.2.2
    omega
  have hkey_even : ∀ l ∈ L, (l.filter (fun x => x % 2 == 1)).length % 2 = 0 ∧
      (l.filter (fun x => x % 2 == 1)).length ≥ 2 := by
    intro l hl
    simp only [L, List.mem_filter, mem_allPartitions, IsPartition, pred_q_od_eu_A, inSeparatedClass,
               Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hl
    have sE := sum_map_div2_even (l.filter (fun x => x % 2 == 0)) (fun x hx => eq_of_beq (List.mem_filter.mp hx).2)
    have sO := sum_map_div2_odd (l.filter (fun x => x % 2 == 1)) (fun x hx => eq_of_beq (List.mem_filter.mp hx).2)
    have sEO := sum_even_odd_split l
    have hsum := hl.1.2.2
    have hne : (l.filter (fun x => x % 2 == 1)).isEmpty = false := by
      have h1 := hl.2.2
      rcases h1 with h | h
      · contradiction
      · rw [← filter_odd_eq_bool]; exact h
    have hpos : (l.filter (fun x => x % 2 == 1)).length ≥ 1 := by
      cases hf : l.filter (fun x => x % 2 == 1) with
      | nil => rw [hf] at hne; simp at hne
      | cons _ _ => simp
    omega
  have hsum_le := length_le_sumNat_by_key L (fun l => (l.filter (fun x => x % 2 == 1)).length / 2) (m + 1) hkey_bd
  have hsplit : m + 1 = 2 + (m - 1) := by omega
  rw [hsplit, sumNat_add_split] at hsum_le
  have hk0 : (L.filter (fun l => decide ((l.filter (fun x => x % 2 == 1)).length / 2 = 0))).length = 0 := by
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    rw [List.mem_filter] at hl
    have := (hkey_even l hl.1).2
    have : (l.filter (fun x => x % 2 == 1)).length / 2 = 0 := of_decide_eq_true hl.2
    omega
  have hk1 : (L.filter (fun l => decide ((l.filter (fun x => x % 2 == 1)).length / 2 = 1))).length ≤
      pM [1, 2] (m - 1) := by
    have heq : L.filter (fun l => decide ((l.filter (fun x => x % 2 == 1)).length / 2 = 1)) =
        L.filter (fun l => decide ((l.filter (fun x => x % 2 == 1)).length = 2 * 1)) := by
      apply List.filter_congr
      intro l hl
      have := (hkey_even l hl).1
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    rw [heq]
    have h := q_od_eu_A_fixed_k_le m 1 (Nat.le_refl 1) [1, 2] (by intro x hx; simp at hx; omega)
    simpa [L, show m ≥ 1 by omega] using h
  have hktail : sumNat (fun j => (L.filter (fun l => decide ((l.filter (fun x => x % 2 == 1)).length / 2 = 2 + j))).length) (m - 1) ≤
      sumNat (fun j => pM [1, 2, 3, 4] (m - (2 + j))) (m - 1) := by
    have hmono : ∀ (f g : Nat → Nat) (B : Nat), (∀ j, j < B → f j ≤ g j) → sumNat f B ≤ sumNat g B := by
      intro f g B hfg
      induction B with
      | zero => exact Nat.le_refl 0
      | succ B ihB =>
        simp only [sumNat]
        have h1 := ihB (fun j hj => hfg j (Nat.lt_succ_of_lt hj))
        have h2 := hfg B (Nat.lt_succ_self B)
        omega
    apply hmono
    intro j hj
    have heq : L.filter (fun l => decide ((l.filter (fun x => x % 2 == 1)).length / 2 = 2 + j)) =
        L.filter (fun l => decide ((l.filter (fun x => x % 2 == 1)).length = 2 * (2 + j))) := by
      apply List.filter_congr
      intro l hl
      have := (hkey_even l hl).1
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    rw [heq]
    have h := q_od_eu_A_fixed_k_le m (2 + j) (by omega) [1, 2, 3, 4] (by intro x hx; simp at hx; omega)
    have hge : m ≥ 2 + j := by omega
    simpa [L, hge] using h
  have htele : ∀ B, (sumNat (fun r => pM [1, 2, 3, 4] r) (B + 2) : Int) =
      (pM [2, 3, 4] (B + 1) : Int) + (pM [2, 3, 4] B : Int) := by
    intro B
    induction B with
    | zero =>
      have h0 := pM_cons 1 (Nat.le_refl 1) [2, 3, 4] (by decide) 0
      have h1 := pM_cons 1 (Nat.le_refl 1) [2, 3, 4] (by decide) 1
      simp only [sumNat, Nat.zero_add] at *
      simp only [show ¬ (0 ≥ 2 * 1) by omega, show ¬ (1 ≥ 2 * 1) by omega, ↓reduceIte, Int.sub_zero] at h0 h1
      omega
    | succ B ihB =>
      have hstep := pM_cons 1 (Nat.le_refl 1) [2, 3, 4] (by decide) (B + 2)
      simp only [show B + 2 ≥ 2 * 1 by omega, ↓reduceIte, show B + 2 - 2 * 1 = B by omega] at hstep
      have hs : sumNat (fun r => pM [1, 2, 3, 4] r) (B + 1 + 2) =
          sumNat (fun r => pM [1, 2, 3, 4] r) (B + 2) + pM [1, 2, 3, 4] (B + 2) := rfl
      have hb1 : B + 1 + 1 = B + 2 := by omega
      rw [hs, Int.natCast_add, ihB, hstep, hb1]
      omega
  have hrev : ∀ (f : Nat → Nat) (B : Nat),
      sumNat (fun j => f (B - 1 - j)) B = sumNat f B := by
    intro f B
    induction B with
    | zero => rfl
    | succ B ihB =>
      have hsplit1 : B + 1 = 1 + B := by omega
      conv => lhs; arg 2; rw [hsplit1]
      rw [sumNat_add_split]
      have h1 : sumNat (fun j => f (B + 1 - 1 - j)) 1 = f B := by simp [sumNat]
      rw [h1]
      have htail : sumNat (fun j => f (B + 1 - 1 - (1 + j))) B = sumNat (fun j => f (B - 1 - j)) B := by
        apply sumNat_congr; intro j _; congr 1; omega
      rw [htail, ihB, sumNat]; omega
  have hsum_tail_eq : sumNat (fun j => pM [1, 2, 3, 4] (m - (2 + j))) (m - 1) =
      sumNat (fun r => pM [1, 2, 3, 4] r) (m - 1) := by
    have h1 : sumNat (fun j => pM [1, 2, 3, 4] (m - (2 + j))) (m - 1) =
        sumNat (fun j => pM [1, 2, 3, 4] ((m - 1) - 1 - j)) (m - 1) := by
      apply sumNat_congr; intro j _; congr 1; omega
    rw [h1, hrev]
  have hm_eq : m - 1 = (m - 3) + 2 := by omega
  have htele_m := htele (m - 3)
  rw [← hm_eq] at htele_m
  have hsub3 : (m - 3) + 1 = m - 2 := by omega
  rw [hsub3] at htele_m
  simp only [sumNat, hk0, Nat.zero_add] at hsum_le
  have hq : q_od_eu_A (2 * m) = L.length := rfl
  omega

def Q1List : List Int :=
  [1, -5, -5, 0, 1, 5, 5, 0, 5, 5, 5, 5, -5, -5, -5, -5, -5, -5, 0, 0, 5, 5]

def Q1Fn (j : Nat) : Int := Q1List.getD j 0

theorem Q1_conv_le_diff (m : Nat) (hm : m ≥ 21) :
    conv Q1Fn (fun r => (p r : Int)) m ≤ (q_eu_od_A (2 * m) : Int) - 5 * (q_od_eu_A (2 * m) : Int) := by
  have hlb := q_eu_od_A_lb m (by omega)
  have hub := q_od_eu_A_ub m (by omega)
  have expand12 : ∀ r, r ≥ 6 →
      (pM [1, 2] r : Int) = (p r : Int) - (p (r - 2) : Int) - (p (r - 4) : Int) + (p (r - 6) : Int) := by
    intro r hr
    have h1 := pM_cons 1 (Nat.le_refl 1) [2] (by decide) r
    have h2 := pM_cons 2 (by omega) [] (by decide) r
    have h3 := pM_cons 2 (by omega) [] (by decide) (r - 2)
    simp only [pM_nil, Nat.reduceMul, show r ≥ 2 by omega, show r ≥ 4 by omega,
               show r - 2 ≥ 4 by omega, ↓reduceIte, Nat.sub_sub, Nat.reduceAdd] at h1 h2 h3
    omega
  have expand234 : ∀ r, r ≥ 18 →
      (pM [2, 3, 4] r : Int) =
      (p r : Int) - (p (r - 4) : Int) - (p (r - 6) : Int) - (p (r - 8) : Int)
      + (p (r - 10) : Int) + (p (r - 12) : Int) + (p (r - 14) : Int) - (p (r - 18) : Int) := by
    intro r hr
    have h4 : ∀ k, k ≥ 8 → (pM [4] k : Int) = (p k : Int) - (p (k - 8) : Int) := by
      intro k hk
      have h := pM_cons 4 (by omega) [] (by decide) k
      simp only [pM_nil, Nat.reduceMul, show k ≥ 8 by omega, ↓reduceIte] at h; exact h
    have h34 : ∀ k, k ≥ 14 →
        (pM [3, 4] k : Int) = (p k : Int) - (p (k - 6) : Int) - (p (k - 8) : Int) + (p (k - 14) : Int) := by
      intro k hk
      have h := pM_cons 3 (by omega) [4] (by decide) k
      simp only [Nat.reduceMul, show k ≥ 6 by omega, ↓reduceIte] at h
      rw [h4 k (by omega), h4 (k - 6) (by omega)] at h
      simp only [Nat.sub_sub, Nat.reduceAdd] at h; omega
    have h := pM_cons 2 (by omega) [3, 4] (by decide) r
    simp only [Nat.reduceMul, show r ≥ 4 by omega, ↓reduceIte] at h
    rw [h34 r (by omega), h34 (r - 4) (by omega)] at h
    simp only [Nat.sub_sub, Nat.reduceAdd] at h; omega
  have hconv_eq : conv Q1Fn (fun r => (p r : Int)) m =
      sumInt (fun j => Q1Fn j * (p (m - j) : Int)) 22 := by
    simp only [conv]
    have htail : ∀ k, k ≥ 22 → sumInt (fun j => Q1Fn j * (p (m - j) : Int)) k =
        sumInt (fun j => Q1Fn j * (p (m - j) : Int)) 22 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ihk =>
        by_cases h22 : k = 21
        · subst h22; rfl
        · rw [sumInt, ihk (by omega)]
          have hz : Q1Fn k = 0 := by
            simp only [Q1Fn, Q1List, List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_none (by simp; omega)]; rfl
          simp [hz]
    exact htail (m + 1) (by omega)
  rw [hconv_eq]
  have e1 := expand12 (m - 1) (by omega)
  have e2 := expand234 (m - 2) (by omega)
  have e3 := expand234 (m - 3) (by omega)
  simp only [Nat.sub_sub, Nat.reduceAdd] at e1 e2 e3
  simp only [sumInt, Q1Fn, Q1List, List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero]
  omega

/-! ### Fast `List Int` Sweep Certificate Framework & Complete Proof of Inequality 1 -/

def divSteps : List Nat → (Nat → Int) → (Nat → Int)
  | [], s => s
  | d :: ds, s => divSteps ds (divStep d s)

def addShiftInt : Nat → List Int → List Int → List Int
  | _, [], _ => []
  | 0, x :: xs, y :: ys => (x + y) :: addShiftInt 0 xs ys
  | 0, xs, [] => xs
  | k + 1, x :: xs, ys => x :: addShiftInt k xs ys

def subShiftInt : Nat → List Int → List Int → List Int
  | _, [], _ => []
  | 0, x :: xs, y :: ys => (x - y) :: subShiftInt 0 xs ys
  | 0, xs, [] => xs
  | k + 1, x :: xs, ys => x :: subShiftInt k xs ys

theorem length_addShiftInt : ∀ (d : Nat) (xs ys : List Int), (addShiftInt d xs ys).length = xs.length
  | _, [], _ => rfl
  | 0, _ :: xs, _ :: ys => by simp [addShiftInt, length_addShiftInt 0 xs ys]
  | 0, _ :: _, [] => rfl
  | k + 1, _ :: xs, ys => by simp [addShiftInt, length_addShiftInt k xs ys]

theorem length_subShiftInt : ∀ (d : Nat) (xs ys : List Int), (subShiftInt d xs ys).length = xs.length
  | _, [], _ => rfl
  | 0, _ :: xs, _ :: ys => by simp [subShiftInt, length_subShiftInt 0 xs ys]
  | 0, _ :: _, [] => rfl
  | k + 1, _ :: xs, ys => by simp [subShiftInt, length_subShiftInt k xs ys]

theorem getD_addShiftInt : ∀ (d : Nat) (xs ys : List Int) (i : Nat),
    xs.length ≤ ys.length → i < xs.length →
    (addShiftInt d xs ys).getD i 0 = xs.getD i 0 + (if i ≥ d then ys.getD (i - d) 0 else 0)
  | _, [], _, _, _, hi => by simp at hi
  | 0, x :: xs, y :: ys, 0, _, _ => by simp [addShiftInt]
  | 0, x :: xs, y :: ys, i + 1, hlen, hi => by
    simp only [List.length_cons] at hlen hi
    simp only [addShiftInt, List.getD_cons_succ, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have := getD_addShiftInt 0 xs ys i (by omega) (by omega)
    simpa using this
  | 0, _ :: _, [], _, hlen, _ => by simp at hlen
  | k + 1, x :: xs, ys, 0, _, _ => by simp [addShiftInt]
  | k + 1, x :: xs, ys, i + 1, hlen, hi => by
    simp only [List.length_cons] at hlen hi
    simp only [addShiftInt, List.getD_cons_succ]
    have ih := getD_addShiftInt k xs ys i (by omega) (by omega)
    rw [ih]
    by_cases h : i ≥ k
    · have h1 : i + 1 ≥ k + 1 := by omega
      have h2 : i + 1 - (k + 1) = i - k := by omega
      simp [h, h1, h2]
    · have h1 : ¬ (i + 1 ≥ k + 1) := by omega
      simp [h, h1]

theorem getD_subShiftInt : ∀ (d : Nat) (xs ys : List Int) (i : Nat),
    xs.length ≤ ys.length → i < xs.length →
    (subShiftInt d xs ys).getD i 0 = xs.getD i 0 - (if i ≥ d then ys.getD (i - d) 0 else 0)
  | _, [], _, _, _, hi => by simp at hi
  | 0, x :: xs, y :: ys, 0, _, _ => by simp [subShiftInt]
  | 0, x :: xs, y :: ys, i + 1, hlen, hi => by
    simp only [List.length_cons] at hlen hi
    simp only [subShiftInt, List.getD_cons_succ, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have := getD_subShiftInt 0 xs ys i (by omega) (by omega)
    simpa using this
  | 0, _ :: _, [], _, hlen, _ => by simp at hlen
  | k + 1, x :: xs, ys, 0, _, _ => by simp [subShiftInt]
  | k + 1, x :: xs, ys, i + 1, hlen, hi => by
    simp only [List.length_cons] at hlen hi
    simp only [subShiftInt, List.getD_cons_succ]
    have ih := getD_subShiftInt k xs ys i (by omega) (by omega)
    rw [ih]
    by_cases h : i ≥ k
    · have h1 : i + 1 ≥ k + 1 := by omega
      have h2 : i + 1 - (k + 1) = i - k := by omega
      simp [h, h1, h2]
    · have h1 : ¬ (i + 1 ≥ k + 1) := by omega
      simp [h, h1]

def mulInvIntLoop (len : Nat) : Nat → Nat → List Int → List Int
  | 0, _, p => p
  | fuel + 1, k, p =>
    if k ≥ len then p
    else mulInvIntLoop len fuel (2 * k) (addShiftInt k p p)

theorem length_mulInvIntLoop (len : Nat) :
    ∀ (fuel k : Nat) (p : List Int), (mulInvIntLoop len fuel k p).length = p.length
  | 0, _, _ => rfl
  | fuel + 1, k, p => by
    simp only [mulInvIntLoop]
    split
    · rfl
    · rw [length_mulInvIntLoop len fuel (2 * k), length_addShiftInt]

theorem sumInt_add_split (f : Nat → Int) (a b : Nat) :
    sumInt f (a + b) = sumInt f a + sumInt (fun j => f (a + j)) b := by
  induction b with
  | zero => simp [sumInt]
  | succ b ih =>
    have h : a + (b + 1) = (a + b) + 1 := by omega
    rw [h, sumInt, ih, sumInt]; omega

theorem sumInt_zero_of_all_zero {f : Nat → Int} {m : Nat} (h : ∀ j, j < m → f j = 0) :
    sumInt f m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]
    rfl

theorem getD_mulInvIntLoop (len : Nat) :
    ∀ (fuel k : Nat) (p : List Int) (i : Nat),
      p.length = len → i < len →
      (mulInvIntLoop len fuel k p).getD i 0 =
        sumInt (fun j => if i ≥ j * k then p.getD (i - j * k) 0 else 0) (2 ^ fuel)
  | 0, k, p, i, _, _ => by simp [mulInvIntLoop, sumInt]
  | fuel + 1, k, p, i, hlen, hi => by
    simp only [mulInvIntLoop]
    split
    · next hk =>
      have hpow : 2 ^ (fuel + 1) = 1 + (2 ^ (fuel + 1) - 1) := by
        have : 2 ^ (fuel + 1) ≥ 1 := Nat.one_le_two_pow
        omega
      rw [hpow, sumInt_add_split]
      have htail : sumInt (fun j => if i ≥ (1 + j) * k then p.getD (i - (1 + j) * k) 0 else 0)
          (2 ^ (fuel + 1) - 1) = 0 := by
        apply sumInt_zero_of_all_zero
        intro j _
        have : (1 + j) * k ≥ 1 * k := Nat.mul_le_mul_right k (by omega)
        have hnot : ¬ (i ≥ (1 + j) * k) := by omega
        simp [hnot]
      rw [htail]; simp [sumInt]
    · next hlt =>
      have hlen' : (addShiftInt k p p).length = len := by rw [length_addShiftInt, hlen]
      rw [getD_mulInvIntLoop len fuel (2 * k) (addShiftInt k p p) i hlen' hi]
      have hpair : ∀ m (g : Nat → Int),
          sumInt (fun j => g (2 * j) + g (2 * j + 1)) m = sumInt g (2 * m) := by
        intro m g
        induction m with
        | zero => rfl
        | succ m ihm =>
          have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
          rw [sumInt, ihm, h2, sumInt, sumInt]; omega
      have h2f : 2 ^ (fuel + 1) = 2 * (2 ^ fuel) := by rw [Nat.pow_succ]; omega
      rw [h2f, ← hpair]
      apply sumInt_congr
      intro j _
      by_cases h1 : i ≥ j * (2 * k)
      · have h1' : i ≥ (2 * j) * k := by
          have : j * (2 * k) = (2 * j) * k := by rw [← Nat.mul_assoc, Nat.mul_comm j 2]
          omega
        have hsub1 : i - j * (2 * k) = i - (2 * j) * k := by
          have : j * (2 * k) = (2 * j) * k := by rw [← Nat.mul_assoc, Nat.mul_comm j 2]
          omega
        simp only [h1, h1', ↓reduceIte, hsub1]
        rw [getD_addShiftInt k p p (i - (2 * j) * k) (Nat.le_refl _) (by omega)]
        congr 1
        by_cases h2 : i - (2 * j) * k ≥ k
        · have h2' : i ≥ (2 * j + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
          have hsub2 : i - (2 * j) * k - k = i - (2 * j + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
          simp [h2, h2', hsub2]
        · have h2' : ¬ (i ≥ (2 * j + 1) * k) := by rw [Nat.add_mul, Nat.one_mul]; omega
          simp [h2, h2']
      · have h1' : ¬ (i ≥ (2 * j) * k) := by
          have : j * (2 * k) = (2 * j) * k := by rw [← Nat.mul_assoc, Nat.mul_comm j 2]
          omega
        have h2' : ¬ (i ≥ (2 * j + 1) * k) := by rw [Nat.add_mul, Nat.one_mul]; omega
        simp [h1, h1', h2']

theorem getD_mulInvIntLoop_eq_divStep (len d : Nat) (hd : d ≥ 1) (hlen : len ≤ 256)
    (p : List Int) (sf : Nat → Int) (hp : p.length = len)
    (hs : ∀ i, i < len → p.getD i 0 = sf i) :
    ∀ i, i < len → (mulInvIntLoop len 8 d p).getD i 0 = divStep d sf i := by
  have hrec : ∀ i, i < len →
      (mulInvIntLoop len 8 d p).getD i 0 =
      (if i ≥ d then (mulInvIntLoop len 8 d p).getD (i - d) 0 else 0) + sf i := by
    intro i hi
    rw [getD_mulInvIntLoop len 8 d p i hp hi]
    by_cases hid : i ≥ d
    · simp only [hid, ↓reduceIte]
      rw [getD_mulInvIntLoop len 8 d p (i - d) hp (by omega)]
      have hsplit : (2 ^ 8 : Nat) = 1 + (2 ^ 8 - 1) := by decide
      have hsplit2 : (2 ^ 8 : Nat) = (2 ^ 8 - 1) + 1 := by decide
      conv => lhs; rw [hsplit, sumInt_add_split]
      conv => rhs; rw [hsplit2, sumInt_add_split]
      have hzero : sumInt (fun j => if i - d ≥ (2 ^ 8 - 1 + j) * d then p.getD (i - d - (2 ^ 8 - 1 + j) * d) 0 else 0) 1 = 0 := by
        simp only [sumInt, Int.zero_add, Nat.add_zero]
        have hbig : (2 ^ 8 - 1) * d ≥ 255 := by
          have : (2 ^ 8 - 1) * d ≥ (2 ^ 8 - 1) * 1 := Nat.mul_le_mul_left _ hd
          omega
        have hnot : ¬ (i - d ≥ (2 ^ 8 - 1) * d) := by omega
        simp [hnot]
      rw [hzero, Int.add_zero]
      have h1 : sumInt (fun j => if i ≥ j * d then p.getD (i - j * d) 0 else 0) 1 = sf i := by
        simp only [sumInt, Int.zero_add, Nat.zero_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero]; exact hs i hi
      rw [h1]
      have htail : sumInt (fun j => if i ≥ (1 + j) * d then p.getD (i - (1 + j) * d) 0 else 0) (2 ^ 8 - 1) =
          sumInt (fun j => if i - d ≥ j * d then p.getD (i - d - j * d) 0 else 0) (2 ^ 8 - 1) := by
        apply sumInt_congr
        intro j _
        have heq : (1 + j) * d = d + j * d := by rw [Nat.add_mul, Nat.one_mul]
        rw [heq]
        by_cases h : i - d ≥ j * d
        · have h' : i ≥ d + j * d := by omega
          have hsub : i - (d + j * d) = i - d - j * d := by omega
          simp [h, h', hsub]
        · have h' : ¬ (i ≥ d + j * d) := by omega
          simp [h, h']
      rw [htail]; omega
    · simp only [hid, ↓reduceIte, Int.zero_add]
      have hsplit : (2 ^ 8 : Nat) = 1 + (2 ^ 8 - 1) := by decide
      rw [hsplit, sumInt_add_split]
      have htail : sumInt (fun j => if i ≥ (1 + j) * d then p.getD (i - (1 + j) * d) 0 else 0) (2 ^ 8 - 1) = 0 := by
        apply sumInt_zero_of_all_zero
        intro j _
        have : (1 + j) * d ≥ 1 * d := Nat.mul_le_mul_right d (by omega)
        have hnot : ¬ (i ≥ (1 + j) * d) := by omega
        simp [hnot]
      rw [htail, Int.add_zero]
      simp only [sumInt, Int.zero_add, Nat.zero_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero]; exact hs i hi
  intro i
  have hstrong : ∀ m, m ≤ i → m < len → (mulInvIntLoop len 8 d p).getD m 0 = divStep d sf m := by
    induction i with
    | zero =>
      intro m hm hlen'
      have hm0 : m = 0 := by omega
      subst hm0
      rw [hrec 0 hlen', divStep_rec d hd sf 0]
      have h0 : ¬ (0 ≥ d) := by omega
      simp [h0]
    | succ i ih =>
      intro m hm hlen'
      by_cases hle : m ≤ i
      · exact ih m hle hlen'
      · have hmeq : m = i + 1 := by omega
        subst hmeq
        rw [hrec (i + 1) hlen', divStep_rec d hd sf (i + 1)]
        split
        · next hge => rw [ih (i + 1 - d) (by omega) (by omega)]
        · rfl
  exact hstrong i (Nat.le_refl i)

def checkWindowPos (M d : Nat) (p : List Int) : Bool :=
  ((p.drop M).take d).all (fun x => decide (x > 0))

theorem checkWindowPos_sound (M d : Nat) (p : List Int) (hbd : M + d ≤ p.length)
    (hok : checkWindowPos M d p = true) :
    ∀ k, k < d → p.getD (M + k) 0 > 0 := by
  intro k hk
  simp only [checkWindowPos, List.all_eq_true, decide_eq_true_eq] at hok
  have hmem : p.getD (M + k) 0 ∈ (p.drop M).take d := by
    have hlt : M + k < p.length := by omega
    have hget : p.getD (M + k) 0 = p[M + k] := by simp [List.getD_eq_getElem?_getD, hlt]
    rw [hget]
    have hlt2 : k < ((p.drop M).take d).length := by simp; omega
    have heq : ((p.drop M).take d)[k] = p[M + k] := by simp
    rw [← heq]
    exact List.getElem_mem hlt2
  exact hok _ hmem

def checkStepwisePosList (len : Nat) (init : List Int) : List (Nat × Nat) → Bool
  | [] => true
  | (d, M) :: rest =>
    let next := mulInvIntLoop len 8 d init
    checkWindowPos M d next && checkStepwisePosList len next rest

def applySweepList (d L : Nat) (s a : List Int) : List Int :=
  let t1 := addShiftInt 0 s a
  let t2 := subShiftInt d t1 a
  subShiftInt L t2 a

def checkSweepList (U : Nat) (t : List Int) : Bool :=
  (t.take (U + 1)).all (fun x => decide (x ≥ 0)) &&
  (t.drop (U + 1)).all (fun x => decide (x > 0))

theorem stepwise_pos_list_sound (N : Nat) (hN : N ≤ 256) :
    ∀ (steps : List (Nat × Nat)) (p : List Int) (sf : Nat → Int) (M0 : Nat),
      p.length = N →
      (∀ j, j < N → p.getD j 0 = sf j) →
      (∀ j, j ≥ M0 → sf j ≥ 0) →
      (∀ q ∈ steps, q.1 ≥ 1 ∧ q.2 ≥ M0 ∧ q.2 + q.1 ≤ N) →
      steps.Pairwise (fun a b => a.2 ≤ b.2) →
      checkStepwisePosList N p steps = true →
      steps ≠ [] →
      ∀ j, j ≥ (steps.getLastD (0, M0)).2 →
        divSteps (steps.map Prod.fst) sf j > 0 := by
  intro steps
  induction steps with
  | nil => intro _ _ _ _ _ _ _ _ _ hne; exact absurd rfl hne
  | cons q rest ih =>
    rcases q with ⟨d, M⟩
    intro p sf M0 hlen hp hsf hbd hpw hchk _ j hj
    simp only [checkStepwisePosList, Bool.and_eq_true] at hchk
    have hd1 : d ≥ 1 := (hbd (d, M) (List.Mem.head _)).1
    have hMge : M ≥ M0 := (hbd (d, M) (List.Mem.head _)).2.1
    have hMN : M + d ≤ N := (hbd (d, M) (List.Mem.head _)).2.2
    have hnext_len : (mulInvIntLoop N 8 d p).length = N := by rw [length_mulInvIntLoop, hlen]
    have hnext_eq : ∀ k, k < N → (mulInvIntLoop N 8 d p).getD k 0 = divStep d sf k :=
      getD_mulInvIntLoop_eq_divStep N d hd1 hN p sf hlen hp
    have hwin := checkWindowPos_sound M d (mulInvIntLoop N 8 d p) (by omega) hchk.1
    have hpos_next : ∀ k, k ≥ M → divStep d sf k > 0 := by
      apply divStep_pos_from d hd1 sf M (fun k hk => hsf k (by omega))
      intro k hk1 hk2
      have h1 := hwin (k - M) (by omega)
      have heq : M + (k - M) = k := by omega
      rw [heq, hnext_eq k (by omega)] at h1
      exact h1
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, divSteps, List.getLastD] at hj ⊢
      exact hpos_next j hj
    | cons q2 rest2 =>
      rw [List.pairwise_cons] at hpw
      have hbd' : ∀ r ∈ q2 :: rest2, r.1 ≥ 1 ∧ r.2 ≥ M ∧ r.2 + r.1 ≤ N := by
        intro r hr
        have hr0 := hbd r (List.Mem.tail _ hr)
        exact ⟨hr0.1, hpw.1 r hr, hr0.2.2⟩
      have hlast_eq : (q2 :: rest2).getLastD (0, M) = ((d, M) :: q2 :: rest2).getLastD (0, M0) := by
        simp [List.getLastD]
      exact ih (mulInvIntLoop N 8 d p) (divStep d sf) M hnext_len hnext_eq
        (fun k hk => Int.le_of_lt (hpos_next k hk)) hbd' hpw.2 hchk.2 (by simp) j (hlast_eq ▸ hj)

theorem foldl_mulInvIntLoop_eq_divSteps (N : Nat) (hN : N ≤ 256) :
    ∀ (ds : List Nat) (p : List Int) (sf : Nat → Int),
      p.length = N →
      (∀ d ∈ ds, d ≥ 1) →
      (∀ j, j < N → p.getD j 0 = sf j) →
      (ds.foldl (fun acc d => mulInvIntLoop N 8 d acc) p).length = N ∧
      ∀ j, j < N → (ds.foldl (fun acc d => mulInvIntLoop N 8 d acc) p).getD j 0 = divSteps ds sf j := by
  intro ds
  induction ds with
  | nil =>
    intro p sf hlen _ hp
    exact ⟨hlen, hp⟩
  | cons d ds ih =>
    intro p sf hlen hds hp
    have hd1 : d ≥ 1 := hds d (List.Mem.head _)
    exact ih (mulInvIntLoop N 8 d p) (divStep d sf)
      (by rw [length_mulInvIntLoop, hlen])
      (fun x hx => hds x (List.Mem.tail _ hx))
      (getD_mulInvIntLoop_eq_divStep N d hd1 hN p sf hlen hp)

theorem conv_divSteps :
    ∀ (ds : List Nat) (gs : List (Nat → Int)) (s : Nat → Int),
      gs.length = ds.length + 1 →
      (∀ i, (hi : i < ds.length) →
        ds[i] ≥ 1 ∧ ∀ n, gs[i]! n = (if n ≥ ds[i] then gs[i]! (n - ds[i]) else 0) + gs[i + 1]! n) →
      ∀ n, conv s (gs.headD (fun _ => 0)) n = conv (divSteps ds s) (gs.getLastD (fun _ => 0)) n := by
  intro ds
  induction ds with
  | nil =>
    intro gs s hlen _ n
    cases gs with
    | nil => simp at hlen
    | cons g gs' =>
      cases gs' with
      | nil => simp [divSteps]
      | cons _ _ => simp at hlen
  | cons d ds ih =>
    intro gs s hlen hrec n
    cases gs with
    | nil => simp at hlen
    | cons g0 gs' =>
      cases gs' with
      | nil => simp at hlen
      | cons g1 gs'' =>
        have h0 := hrec 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero, List.getElem!_cons_zero, List.getElem!_cons_succ] at h0
        have hstep := conv_divStep d h0.1 s g0 g1 h0.2 n
        have htail := ih (g1 :: gs'') (divStep d s) (by simp at hlen ⊢; omega) (by
          intro i hi
          have h := hrec (i + 1) (Nat.succ_lt_succ hi)
          simpa using h) n
        simpa [divSteps] using hstep.trans htail

theorem checkSweepList_sound (d L U N : Nat) (hdL : d ≤ L) (sList aList : List Int) (sf : Nat → Int) (af : Nat → Nat)
    (hsLen : sList.length = N) (haLen : aList.length = N) (hUN : U + L + 1 = N)
    (hsEq : ∀ j, j < N → sList.getD j 0 = sf j)
    (haEq : ∀ j, j < N → aList.getD j 0 = (af j : Int))
    (haSupp : ∀ j, j > U → af j = 0)
    (hsTailPos : ∀ j, j ≥ N → sf j > 0)
    (hok : checkSweepList U (applySweepList d L sList aList) = true) :
    let tf : Nat → Int := fun j => sf j + (af j : Int)
      - (if j ≥ d then (af (j - d) : Int) else 0)
      - (if j ≥ L then (af (j - L) : Int) else 0)
    (∀ j, tf j ≥ 0) ∧ (∀ j, j > U → tf j > 0) := by
  intro tf
  have htLen : (applySweepList d L sList aList).length = N := by
    simp [applySweepList, length_subShiftInt, length_addShiftInt, hsLen]
  have htEq : ∀ j, j < N → (applySweepList d L sList aList).getD j 0 = tf j := by
    intro j hj
    simp only [applySweepList, tf]
    rw [getD_subShiftInt L _ aList j (by rw [length_subShiftInt, length_addShiftInt, hsLen, haLen]; exact Nat.le_refl _) (by rw [length_subShiftInt, length_addShiftInt, hsLen]; exact hj)]
    rw [getD_subShiftInt d _ aList j (by rw [length_addShiftInt, hsLen, haLen]; exact Nat.le_refl _) (by rw [length_addShiftInt, hsLen]; exact hj)]
    rw [getD_addShiftInt 0 sList aList j (by rw [hsLen, haLen]; exact Nat.le_refl _) (by rw [hsLen]; exact hj)]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, hsEq j hj, haEq j hj]
    have h1 : (if j ≥ d then aList.getD (j - d) 0 else 0) = (if j ≥ d then (af (j - d) : Int) else 0) := by
      split
      · exact haEq (j - d) (by omega)
      · rfl
    have h2 : (if j ≥ L then aList.getD (j - L) 0 else 0) = (if j ≥ L then (af (j - L) : Int) else 0) := by
      split
      · exact haEq (j - L) (by omega)
      · rfl
    rw [h1, h2]
  simp only [checkSweepList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  have hleU : ∀ j, j ≤ U → tf j ≥ 0 := by
    intro j hj
    have hlt : j < N := by omega
    rw [← htEq j hlt]
    have hget : (applySweepList d L sList aList).getD j 0 = (applySweepList d L sList aList)[j]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, htLen, hlt]
    rw [hget]
    have hmem : (applySweepList d L sList aList)[j]'(by omega) ∈ (applySweepList d L sList aList).take (U + 1) := by
      have hlt2 : j < ((applySweepList d L sList aList).take (U + 1)).length := by simp [htLen]; omega
      have heq : ((applySweepList d L sList aList).take (U + 1))[j] = (applySweepList d L sList aList)[j]'(by omega) := by simp
      rw [← heq]; exact List.getElem_mem hlt2
    exact hok.1 _ hmem
  have hgtU : ∀ j, j > U → tf j > 0 := by
    intro j hj
    by_cases hjN : j < N
    · rw [← htEq j hjN]
      have hget : (applySweepList d L sList aList).getD j 0 = (applySweepList d L sList aList)[j]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, htLen, hjN]
      rw [hget]
      have hmem : (applySweepList d L sList aList)[j]'(by omega) ∈ (applySweepList d L sList aList).drop (U + 1) := by
        have hlt2 : j - (U + 1) < ((applySweepList d L sList aList).drop (U + 1)).length := by simp [htLen]; omega
        have heq : ((applySweepList d L sList aList).drop (U + 1))[j - (U + 1)] =
            (applySweepList d L sList aList)[j]'(by omega) := by
          simp only [List.getElem_drop]; congr 1; omega
        rw [← heq]; exact List.getElem_mem hlt2
      exact hok.2 _ hmem
    · simp only [tf]
      have ha0 : af j = 0 := haSupp j hj
      have had : (if j ≥ d then (af (j - d) : Int) else 0) = 0 := by
        split
        · simp [haSupp (j - d) (by omega)]
        · rfl
      have haL : (if j ≥ L then (af (j - L) : Int) else 0) = 0 := by
        split
        · simp [haSupp (j - L) (by omega)]
        · rfl
      rw [ha0, had, haL]
      have hpos := hsTailPos j (by omega)
      omega
  exact ⟨fun j => by by_cases h : j ≤ U; exact hleU j h; exact Int.le_of_lt (hgtU j (by omega)), hgtU⟩

/-! ### Inequality 1 Concrete Certificate (`K = 14, L = 15, U = 123, N = 139`) -/

def Q1Init : List Int :=
  Q1List ++ List.replicate 117 0

def ineq1Steps : List (Nat × Nat) :=
  [(1, 22), (2, 22), (3, 22), (4, 22), (5, 23), (6, 27), (7, 32),
   (8, 36), (9, 39), (10, 42), (11, 45), (12, 48), (13, 51), (14, 53)]

def S14List : List Int :=
  (ineq1Steps.map Prod.fst).foldl (fun p d => mulInvIntLoop 139 8 d p) Q1Init

def a1Nat : List Nat := [0, 4, 12, 24, 43, 70, 107, 164, 237, 335, 462, 626, 837, 1111, 1454, 1888, 2431, 3109, 3940, 4970, 6218, 7740, 9584, 11810, 14474, 17675, 21478, 26004, 31357, 37680, 45102, 53827, 64012, 75904, 89732, 105791, 124363, 145855, 170603, 199095, 231794, 269282, 312124, 361074, 416804, 480219, 552195, 633809, 726112, 830461, 948107, 1080659, 1229699, 1397122, 1584813, 1795102, 2030211, 2292891, 2585860, 2912324, 3275479, 3679180, 4127154, 4623871, 5173788, 5782063, 6453853, 7195233, 8012123, 8911482, 9900241, 10986315, 12177604, 13483228, 14912095, 16474456, 18180463, 20041525, 22068895, 24275325, 26673112, 29276126, 32097833, 35153044, 38456001, 42022460, 45867080, 50005952, 54453892, 59226670, 64338268, 69803460, 75634223, 81842729, 88437580, 95426361, 102811719, 110594235, 118767320, 127320480, 136233809, 145480560, 155021222, 164806196, 174768234, 184825224, 194871716, 204780482, 214392972, 223520427, 231931687, 239353588, 245456780, 249853626, 252081516, 251598837, 247763610, 239826829, 226906603, 207976290, 181832962, 147080140, 102087227, 44964985]
def a1Int : List Int := a1Nat.map Int.ofNat ++ List.replicate 15 0
def a1Fn (j : Nat) : Nat := a1Nat.getD j 0

theorem ineq1_stepwise_ok : checkStepwisePosList 139 Q1Init ineq1Steps = true := by decide +kernel
theorem ineq1_sweep_ok : checkSweepList 123 (applySweepList 1 15 S14List a1Int) = true := by decide +kernel

/-- Proves `conv Q1Fn p m > 0` for all `m > 123` (i.e. `m ≥ 124`). -/
theorem ineq1_large (m : Nat) (hm : m > 123) : conv Q1Fn (fun r => (p r : Int)) m > 0 := by
  let ds := ineq1Steps.map Prod.fst
  let gs : List (Nat → Int) := (List.range 15).map (fun i r => (pGe (i + 1) r : Int))
  have hconv : conv Q1Fn (fun r => (p r : Int)) m =
      conv (divSteps ds Q1Fn) (fun r => (pGe 15 r : Int)) m := by
    have h0 := conv_divSteps ds gs Q1Fn (by decide) (by
      intro i hi
      have hds_i : ds[i]'hi = i + 1 := by
        revert hi; revert i; decide
      have hi14 : i < 14 := by simpa [ds, ineq1Steps] using hi
      refine ⟨by omega, fun n => ?_⟩
      have hgi : ∀ r, gs[i]! r = (pGe (i + 1) r : Int) := fun r => by
        simp [gs, show i < 15 by omega]
      have hgi1 : ∀ r, gs[i + 1]! r = (pGe (i + 2) r : Int) := fun r => by
        simp [gs, show i + 1 < 15 by omega]
      rw [hgi n, hgi1 n, hds_i]
      have hr := pGe_rec (i + 1) (by omega) n
      split
      · rw [hgi (n - (i + 1))]; simp_all
      · simp_all) m
    have hhead : gs.headD (fun _ => 0) = fun r => (p r : Int) := by
      funext r
      have h1 : gs.headD (fun _ => 0) = (fun r => (pGe 1 r : Int)) := by rfl
      rw [h1, p_eq_pGe1]
    have hlast : gs.getLastD (fun _ => 0) = fun r => (pGe 15 r : Int) := by
      funext r
      have h1 : gs.getLastD (fun _ => 0) = (fun r => (pGe 15 r : Int)) := by rfl
      rw [h1]
    rw [hhead, hlast] at h0
    exact h0
  rw [hconv]
  have hQ1_len : Q1List.length = 22 := rfl
  have hQ1Init_len : Q1Init.length = 139 := by decide +kernel
  have hQ1_eq : ∀ j, j < 139 → Q1Init.getD j 0 = Q1Fn j := by
    intro j hj
    simp only [Q1Init, Q1Fn, List.getD_eq_getElem?_getD]
    by_cases h22 : j < Q1List.length
    · rw [List.getElem?_append_left h22]
    · rw [List.getElem?_append_right (by omega)]
      rw [show Q1List[j]? = none from List.getElem?_eq_none (by omega)]
      simp only [List.getElem?_replicate, Option.getD_none]
      split <;> rfl
  have hQ1_ge22 : ∀ j, j ≥ 22 → Q1Fn j ≥ 0 := by
    intro j hj
    simp only [Q1Fn, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]; decide
  have hS14_pos : ∀ j, j ≥ 53 → divSteps ds Q1Fn j > 0 :=
    stepwise_pos_list_sound 139 (by omega) ineq1Steps Q1Init Q1Fn 22
      hQ1Init_len hQ1_eq hQ1_ge22 (by decide) (by decide) ineq1_stepwise_ok (by decide)
  have hS14_list := foldl_mulInvIntLoop_eq_divSteps 139 (by omega) ds Q1Init Q1Fn
    hQ1Init_len (by decide) hQ1_eq
  have ha1_len : a1Nat.length = 124 := by decide +kernel
  have ha1Int_len : a1Int.length = 139 := by decide +kernel
  have ha1_eq : ∀ j, j < 139 → a1Int.getD j 0 = (a1Fn j : Int) := by
    intro j hj
    simp only [a1Int, a1Fn, List.getD_eq_getElem?_getD]
    by_cases h124 : j < a1Nat.length
    · rw [List.getElem?_append_left (by simp; exact h124), List.getElem?_map]
      have : a1Nat[j]? = some (a1Nat[j]'h124) := List.getElem?_eq_getElem h124
      rw [this]; rfl
    · rw [List.getElem?_append_right (by simp; omega)]
      rw [show a1Nat[j]? = none from List.getElem?_eq_none (by omega)]
      simp only [List.getElem?_replicate, Option.getD_none]
      split <;> rfl
  have ha1_supp : ∀ j, j > 123 → a1Fn j = 0 := by
    intro j hj
    simp only [a1Fn, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]; rfl
  have hsw := checkSweepList_sound 1 15 123 139 (by omega) S14List a1Int (divSteps ds Q1Fn) a1Fn
    hS14_list.1 ha1Int_len (by omega) hS14_list.2 ha1_eq ha1_supp
    (fun j hj => hS14_pos j (by omega)) ineq1_sweep_ok
  apply conv_pos_of_sweep 1 15 123 (divSteps ds Q1Fn) (fun r => (pGe 15 r : Int)) a1Fn
    (by decide) (fun r => Int.natCast_nonneg _)
    (fun r hr => by
      have hst := pGe_le_step 15 (by omega) r hr
      simp only [hr, ↓reduceIte]
      split at hst <;> split <;> omega)
    ha1_supp _ (fun _ => rfl) hsw.1 hsw.2 m hm

/-- 1D DP for `p(0..N)` and proof of equivalence with `p`. -/
def dpP (N : Nat) : List Nat :=
  (List.range N).foldl (fun acc i => mulInvLoop (N + 1) 8 (i + 1) acc) (1 :: List.replicate N 0)

theorem dpP_correct (N : Nat) (hN : N < 256) (i : Nat) (hi : i ≤ N) :
    (dpP N).getD i 0 = p i := by
  -- Note: `dpP N` is literally `subDP` of `dpSep` with all parts? Even simpler:
  -- prove by induction on `k` that folding `1..k` gives `partitionsWithMax i k`!
  have hloop : ∀ k, k ≤ N →
      ((List.range k).foldl (fun acc d => mulInvLoop (N + 1) 8 (d + 1) acc) (1 :: List.replicate N 0)).length = N + 1 ∧
      ∀ j, j ≤ N →
        ((List.range k).foldl (fun acc d => mulInvLoop (N + 1) 8 (d + 1) acc) (1 :: List.replicate N 0)).getD j 0 =
        (partitionsWithMax j k).length := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp, fun j hj => ?_⟩
      cases j with
      | zero => simp [partitionsWithMax]
      | succ j =>
        simp only [List.range_zero, List.foldl_nil, List.getD_cons_succ, partitionsWithMax, List.length_nil]
        simp [List.getD_eq_getElem?_getD, show j < N by omega]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by rw [length_mulInvLoop, ih'.1], ?_⟩
      apply eq_of_step_rec (k + 1) (Nat.succ_pos k) N
        (fun j => (mulInvLoop (N + 1) 8 (k + 1) _).getD j 0)
        (fun j => (partitionsWithMax j (k + 1)).length)
        (fun j => (partitionsWithMax j k).length)
      · intro j hj
        rw [getD_mulInvLoop_rec (N + 1) (k + 1) (Nat.succ_pos k) (by omega) _ ih'.1 j (by omega), ih'.2 j hj]
      · intro j _
        have hsp := count_filter_split_max (k + 1) (Nat.succ_pos k) j (fun _ => true)
        rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.filter_eq_self.mpr (fun _ _ => rfl)] at hsp
        rw [hsp, Nat.add_comm]
        simp only [Nat.add_sub_cancel]
        congr 1
        split
        · next hge =>
          apply length_eq_of_bij
            ((mem_partitionsWithMax_and_nodup (k + 1) j).2.filter _)
            (mem_partitionsWithMax_and_nodup (k + 1) (j - (k + 1))).2
            (fun l => l.erase (k + 1)) (fun l => insertDesc (k + 1) l)
          · intro l hl
            simp only [List.mem_filter, (mem_partitionsWithMax_and_nodup _ _).1, ValidPart, decide_eq_true_eq] at hl ⊢
            rcases hl with ⟨⟨hni, hbd, hsum⟩, hmem⟩
            exact ⟨⟨nonInc_erase _ hni, fun x hx => hbd x (List.mem_of_mem_erase hx),
                    by have := sum_erase_of_mem hmem; omega⟩, insertDesc_erase_of_mem hni hmem⟩
          · intro l hl
            simp only [List.mem_filter, (mem_partitionsWithMax_and_nodup _ _).1, ValidPart, decide_eq_true_eq] at hl ⊢
            rcases hl with ⟨hni, hbd, hsum⟩
            exact ⟨⟨⟨nonInc_insertDesc _ hni,
                     fun x hx => by rw [mem_insertDesc] at hx; rcases hx with rfl | hx'; exact ⟨Nat.succ_pos k, Nat.le_refl _⟩; exact hbd x hx',
                     by rw [sum_insertDesc, hsum]; omega⟩, (mem_insertDesc _ l _).mpr (Or.inl rfl)⟩,
                   erase_insertDesc _ l hni⟩
        · next hlt =>
          have hempty : (partitionsWithMax j (k + 1)).filter (fun l => decide (k + 1 ∈ l)) = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro l hl
            simp only [List.mem_filter, (mem_partitionsWithMax_and_nodup _ _).1, ValidPart, decide_eq_true_eq] at hl
            have := le_sum_of_mem hl.2; omega
          rw [hempty]; rfl
  simp only [dpP]
  rw [(hloop N (Nat.le_refl N)).2 i hi]
  have h1 := filter_partitionsWithMax_eq_all (fun _ => true) i N hi
  rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.filter_eq_self.mpr (fun _ _ => rfl)] at h1
  exact h1

def checkIneq1_small : Bool :=
  let a := dpSep 144 true false true 2 false
  let b := dpSep 144 false true false 2 true
  (List.range 72).all (fun i =>
    let m := i + 1
    decide (a.getD (2 * m) 0 > 5 * b.getD (2 * m) 0))

def checkIneq1_mid : Bool :=
  let pt := dpP 123
  (List.range 51).all (fun i =>
    let m := i + 73
    let val : Int := (List.range 22).foldl (fun acc j => acc + Q1Fn j * (pt.getD (m - j) 0 : Int)) 0
    decide (val > 0))

theorem ineq1_small_ok : checkIneq1_small = true := by decide +kernel
theorem ineq1_mid_ok : checkIneq1_mid = true := by decide +kernel

theorem foldl_range_eq_sumInt (f : Nat → Int) (k : Nat) :
    (List.range k).foldl (fun acc j => acc + f j) 0 = sumInt f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, sumInt]

/-- COMPLETE PROOF OF PART 1 OF CONJECTURE 10.3! -/
theorem ineq1_proved : ∀ n : Nat, n ≥ 2 → n % 2 = 0 → q_eu_od_A n > 5 * q_od_eu_A n := by
  intro n hn hev
  have hne : n = 2 * (n / 2) := by omega
  let m := n / 2
  have hm1 : m ≥ 1 := by omega
  rw [hne]
  change q_eu_od_A (2 * m) > 5 * q_od_eu_A (2 * m)
  by_cases h72 : m ≤ 72
  · have hok := ineq1_small_ok
    simp only [checkIneq1_small, List.all_eq_true, decide_eq_true_eq] at hok
    have hm_res := hok (m - 1) (List.mem_range.mpr (by omega))
    have hmeq : m - 1 + 1 = m := by omega
    rw [hmeq] at hm_res
    rw [dpSep_correct 144 (by omega) true false true 2 (by omega) (by omega) false (2 * m) (by omega)] at hm_res
    rw [dpSep_correct 144 (by omega) false true false 2 (by omega) (by omega) true (2 * m) (by omega)] at hm_res
    exact hm_res
  · by_cases h123 : m ≤ 123
    · have hok := ineq1_mid_ok
      simp only [checkIneq1_mid, List.all_eq_true, decide_eq_true_eq] at hok
      have hm_res := hok (m - 73) (List.mem_range.mpr (by omega))
      have hmeq : m - 73 + 73 = m := by omega
      rw [hmeq, foldl_range_eq_sumInt] at hm_res
      have hconv_eq : sumInt (fun j => Q1Fn j * ((dpP 123).getD (m - j) 0 : Int)) 22 =
          conv Q1Fn (fun r => (p r : Int)) m := by
        have h1 : sumInt (fun j => Q1Fn j * ((dpP 123).getD (m - j) 0 : Int)) 22 =
            sumInt (fun j => Q1Fn j * (p (m - j) : Int)) 22 := by
          apply sumInt_congr; intro j hj
          rw [dpP_correct 123 (by omega) (m - j) (by omega)]
        rw [h1]
        symm
        simp only [conv]
        have htail : ∀ k, k ≥ 22 → sumInt (fun j => Q1Fn j * (p (m - j) : Int)) k =
            sumInt (fun j => Q1Fn j * (p (m - j) : Int)) 22 := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ihk =>
            by_cases h22 : k = 21
            · subst h22; rfl
            · rw [sumInt, ihk (by omega)]
              have hz : Q1Fn k = 0 := by
                simp only [Q1Fn, Q1List, List.getD_eq_getElem?_getD]
                rw [List.getElem?_eq_none (by simp; omega)]; rfl
              simp [hz]
        exact htail (m + 1) (by omega)
      rw [hconv_eq] at hm_res
      have hdiff := Q1_conv_le_diff m (by omega)
      omega
    · have hpos := ineq1_large m (by omega)
      have hdiff := Q1_conv_le_diff m (by omega)
      omega

/-! ## Section 6: Proof of Inequality 2 (Convention BW: `p_ou_ed_BW n > 2 * p_ed_ou_BW n`) -/

def pred_p_ou_ed_BW : List Nat → Bool :=
  inSeparatedClass false false true true 1 false

def pred_p_ed_ou_BW : List Nat → Bool :=
  inSeparatedClass true true false false 1 false

/-- Lower bound injections `ϕ_0, ϕ_1, ϕ_2, ϕ_3, ϕ_4` into `P_ou^ed,(BW)(n)`. -/
def addStair : Nat → List Nat → List Nat
  | 0, l => l
  | k + 1, a :: rest => (a + (2 * k + 1)) :: addStair k rest
  | _ + 1, [] => []

def subStair : Nat → List Nat → List Nat
  | 0, l => l
  | k + 1, a :: rest => (a - (2 * k + 1)) :: subStair k rest
  | _ + 1, [] => []

theorem subStair_addStair : ∀ (k : Nat) (l : List Nat), subStair k (addStair k l) = l
  | 0, _ => rfl
  | k + 1, [] => rfl
  | k + 1, a :: rest => by
    simp only [addStair, subStair, Nat.add_sub_cancel, subStair_addStair k rest]

theorem sum_addStair : ∀ (k : Nat) (l : List Nat), l.length ≥ k → (addStair k l).sum = l.sum + k * k
  | 0, l, _ => by simp [addStair]
  | k + 1, [], h => by simp at h
  | k + 1, a :: rest, h => by
    simp only [List.length_cons] at h
    simp only [addStair, List.sum_cons, sum_addStair k rest (by omega)]
    have hsq : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega

theorem nonInc_addStair : ∀ (k : Nat) (l : List Nat), NonInc l → NonInc (addStair k l)
  | 0, _, h => h
  | _ + 1, [], _ => trivial
  | k + 1, [_], _ => by cases k <;> simp [addStair, NonInc]
  | 1, a :: b :: rest, ⟨hab, hrest⟩ => by
    simp only [addStair, NonInc]; exact ⟨by omega, hrest⟩
  | k + 2, a :: b :: rest, ⟨hab, hrest⟩ => by
    simp only [addStair, NonInc]
    exact ⟨by omega, nonInc_addStair (k + 1) (b :: rest) hrest⟩

theorem filter_addStair_even_odd :
    ∀ (k : Nat) (l : List Nat), NonInc l → l.length ≥ k → (∀ x ∈ l, x % 2 = 1) →
      (addStair k l).filter (fun x => x % 2 == 0) = (addStair k l).take k ∧
      (addStair k l).filter (fun x => x % 2 == 1) = l.drop k ∧
      ((addStair k l).take k).length = k ∧
      isStrictlyDecreasing ((addStair k l).take k) = true ∧
      (∀ x ∈ (addStair k l).take k, ∀ y ∈ l.drop k, x > y)
  | 0, l, _, _, hall => by
    have hno_ev : l.filter (fun x => x % 2 == 0) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx; rw [List.mem_filter] at hx
      have := hall x hx.1; simp [this] at hx
    have hall_od : l.filter (fun x => x % 2 == 1) = l :=
      List.filter_eq_self.mpr (fun x hx => beq_iff_eq.mpr (hall x hx))
    exact ⟨hno_ev, hall_od, rfl, rfl, fun _ h => nomatch h⟩
  | k + 1, [], _, h, _ => by simp at h
  | k + 1, a :: rest, hni, h, hall => by
    simp only [List.length_cons] at h
    have ha := hall a (List.Mem.head _)
    have hrest := fun x hx => hall x (List.Mem.tail _ hx)
    have hni_rest : NonInc rest := by cases rest with | nil => trivial | cons _ _ => exact hni.2
    have ih := filter_addStair_even_odd k rest hni_rest (by omega) hrest
    have ha_ev : ((a + (2 * k + 1)) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
    have ha_od : ((a + (2 * k + 1)) % 2 == 1) = false := beq_false_of_ne (by omega)
    simp only [addStair, List.filter_cons, ha_ev, ha_od, ↓reduceIte, Bool.false_eq_true,
               List.take_succ_cons, List.drop_succ_cons, List.length_cons]
    refine ⟨congrArg _ ih.1, ih.2.1, congrArg Nat.succ ih.2.2.1, ?_, ?_⟩
    · cases k with
      | zero => simp [addStair, isStrictlyDecreasing]
      | succ k' =>
        cases rest with
        | nil => simp at h
        | cons b bs =>
          simp only [addStair, List.take_succ_cons, isStrictlyDecreasing, Bool.and_eq_true, decide_eq_true_eq]
          have hab : a ≥ b := hni.1
          exact ⟨by omega, ih.2.2.2.1⟩
    · intro x hx y hy
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · have hpw := (nonInc_iff_pairwise (a :: rest)).mp hni
        have hy_in : y ∈ rest := List.mem_of_mem_drop hy
        have hay : a ≥ y := (List.pairwise_cons.mp hpw).1 y hy_in
        omega
      · exact ih.2.2.2.2 x hx' y hy

theorem mem_addStair_ge1 : ∀ (k : Nat) (l : List Nat), (∀ x ∈ l, 1 ≤ x) → ∀ x ∈ addStair k l, 1 ≤ x
  | 0, _, h, _, hx => h _ hx
  | _ + 1, [], _, _, hx => nomatch hx
  | k + 1, a :: rest, h, x, hx => by
    simp only [addStair, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · omega
    · exact mem_addStair_ge1 k rest (fun y hy => h y (List.Mem.tail _ hy)) x hx'

theorem phi_k_inj (n k : Nat) (_hk : k ≥ 1) (hn : n ≥ k * k + k) :
    pOdd (n - (k * k + k)) ≤
    (((allPartitions n).filter pred_p_ou_ed_BW).filter
      (fun l => decide ((l.filter (fun x => x % 2 == 0)).length = k))).length := by
  let f : List Nat → List Nat := fun l => addStair k (l ++ List.replicate k 1)
  apply length_le_of_inj ((nodup_allPartitions (n - (k * k + k))).filter _) f
  · intro l hl
    simp only [List.mem_filter, mem_allPartitions, IsPartition, List.all_eq_true,
               decide_eq_true_eq] at hl
    rcases hl with ⟨⟨hni, hpos, hsum⟩, hall⟩
    have hni' : NonInc (l ++ List.replicate k 1) := by
      apply nonInc_append_of_gt hni (by
        have aux : ∀ m, NonInc (List.replicate m 1) := by
          intro m; induction m with | zero => trivial | succ m ihm =>
            cases m with | zero => trivial | succ _ => exact ⟨Nat.le_refl 1, ihm⟩
        exact aux k)
      intro x hx y hy
      have hy1 : y = 1 := List.eq_of_mem_replicate hy
      have hx1 := hpos x hx
      omega
    have hlen' : (l ++ List.replicate k 1).length ≥ k := by simp
    have hodd' : ∀ x ∈ l ++ List.replicate k 1, x % 2 = 1 := by
      intro x hx; rw [List.mem_append] at hx
      rcases hx with hx' | hx'
      · exact (hall x hx').1
      · have := List.eq_of_mem_replicate hx'; omega
    have hpos' : ∀ x ∈ l ++ List.replicate k 1, 1 ≤ x := by
      intro x hx; rw [List.mem_append] at hx
      rcases hx with hx' | hx'
      · exact hpos x hx'
      · have := List.eq_of_mem_replicate hx'; omega
    have hf := filter_addStair_even_odd k (l ++ List.replicate k 1) hni' hlen' hodd'
    have hfilt_ev_eq : (f l).filter (fun x => (x % 2 == 0) == true) = (f l).filter (fun x => x % 2 == 0) :=
      List.filter_congr (fun x _ => by cases (x % 2 == 0) <;> rfl)
    have hfilt_od_eq : (f l).filter (fun x => (x % 2 == 0) == false) = (f l).filter (fun x => x % 2 == 1) :=
      filter_odd_eq_bool (f l)
    simp only [List.mem_filter, mem_allPartitions, IsPartition, pred_p_ou_ed_BW, inSeparatedClass,
               hfilt_ev_eq, hfilt_od_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
               List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨nonInc_addStair k _ hni',
              mem_addStair_ge1 k _ hpos',
              by simp only [f, sum_addStair k _ hlen', List.sum_append, sum_replicate, hsum]; omega⟩,
             ⟨⟨⟨⟨mem_addStair_ge1 k _ hpos',
                 fun x hx y hy => by
                   have hxm : x ∈ (f l).filter (fun z => z % 2 == 0) := List.mem_filter.mpr hx
                   have hym : y ∈ (f l).filter (fun z => z % 2 == 1) := List.mem_filter.mpr hy
                   rw [hf.1] at hxm; rw [hf.2.1] at hym
                   exact hf.2.2.2.2 x hxm y hym⟩,
                Or.inl trivial⟩,
               Or.inr (by rw [hf.1]; exact hf.2.2.2.1)⟩,
              Or.inl trivial⟩⟩,
            by rw [hf.1]; exact hf.2.2.1⟩
  · intro l1 _ l2 _ heq
    have hsub := congrArg (subStair k) heq
    simp only [f, subStair_addStair] at hsub
    exact List.append_cancel_right hsub

theorem phi_1_inj (n : Nat) (hn : n ≥ 2) :
    pOdd (n - 1) ≤
    (((allPartitions n).filter pred_p_ou_ed_BW).filter
      (fun l => decide ((l.filter (fun x => x % 2 == 0)).length = 1))).length := by
  apply length_le_of_inj ((nodup_allPartitions (n - 1)).filter _) (addStair 1)
  · intro l hl
    simp only [List.mem_filter, mem_allPartitions, IsPartition, List.all_eq_true,
               decide_eq_true_eq] at hl
    rcases hl with ⟨⟨hni, hpos, hsum⟩, hall⟩
    have hlen : l.length ≥ 1 := by
      cases l with
      | nil => simp at hsum; omega
      | cons _ _ => simp
    have hf := filter_addStair_even_odd 1 l hni hlen (fun x hx => (hall x hx).1)
    have hfilt_ev_eq : (addStair 1 l).filter (fun x => (x % 2 == 0) == true) =
        (addStair 1 l).filter (fun x => x % 2 == 0) :=
      List.filter_congr (fun x _ => by cases (x % 2 == 0) <;> rfl)
    have hfilt_od_eq : (addStair 1 l).filter (fun x => (x % 2 == 0) == false) =
        (addStair 1 l).filter (fun x => x % 2 == 1) :=
      filter_odd_eq_bool (addStair 1 l)
    simp only [List.mem_filter, mem_allPartitions, IsPartition, pred_p_ou_ed_BW, inSeparatedClass,
               hfilt_ev_eq, hfilt_od_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
               List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨nonInc_addStair 1 l hni,
              mem_addStair_ge1 1 l hpos,
              by rw [sum_addStair 1 l hlen, hsum]; omega⟩,
             ⟨⟨⟨⟨mem_addStair_ge1 1 l hpos,
                 fun x hx y hy => by
                   have hxm : x ∈ (addStair 1 l).filter (fun z => z % 2 == 0) := List.mem_filter.mpr hx
                   have hym : y ∈ (addStair 1 l).filter (fun z => z % 2 == 1) := List.mem_filter.mpr hy
                   rw [hf.1] at hxm; rw [hf.2.1] at hym
                   exact hf.2.2.2.2 x hxm y hym⟩,
                Or.inl trivial⟩,
               Or.inr (by rw [hf.1]; exact hf.2.2.2.1)⟩,
              Or.inl trivial⟩⟩,
            by rw [hf.1]; exact hf.2.2.1⟩
  · intro l1 _ l2 _ heq
    have := congrArg (subStair 1) heq
    simpa [subStair_addStair] using this

theorem phi_0_inj (n : Nat) :
    pOdd n ≤
    (((allPartitions n).filter pred_p_ou_ed_BW).filter
      (fun l => decide ((l.filter (fun x => x % 2 == 0)).length = 0))).length := by
  apply length_le_of_inj ((nodup_allPartitions n).filter _) id
  · intro l hl
    simp only [List.mem_filter, mem_allPartitions, IsPartition, List.all_eq_true,
               decide_eq_true_eq] at hl
    rcases hl with ⟨⟨hni, hpos, hsum⟩, hall⟩
    have hno_ev : l.filter (fun x => x % 2 == 0) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx; rw [List.mem_filter] at hx
      have := (hall x hx.1).1; simp [this] at hx
    have hfilt_ev_eq : l.filter (fun x => (x % 2 == 0) == true) = l.filter (fun x => x % 2 == 0) :=
      List.filter_congr (fun x _ => by cases (x % 2 == 0) <;> rfl)
    simp only [List.mem_filter, mem_allPartitions, IsPartition, pred_p_ou_ed_BW, inSeparatedClass,
               hfilt_ev_eq, hno_ev, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
               List.all_eq_true, decide_eq_true_eq, id_eq]
    exact ⟨⟨⟨hni, hpos, hsum⟩, ⟨⟨⟨⟨hpos, fun _ hx _ _ => nomatch hx⟩, Or.inl trivial⟩, Or.inr rfl⟩, Or.inl trivial⟩⟩, rfl⟩
  · intro _ _ _ _ h; exact h

theorem p_ou_ed_BW_lb (n : Nat) (hn : n ≥ 20) :
    p_ou_ed_BW n ≥ pOdd n + pOdd (n - 1) + pOdd (n - 6) + pOdd (n - 12) + pOdd (n - 20) := by
  let L := (allPartitions n).filter pred_p_ou_ed_BW
  let key : List Nat → Nat := fun l => (l.filter (fun x => x % 2 == 0)).length
  have hdisj : ∀ (k : Nat),
      sumNat (fun j => (L.filter (fun l => decide (key l = j))).length) k ≤ L.length := by
    intro k
    have hfilt_le : ∀ m, sumNat (fun j => (L.filter (fun l => decide (key l = j))).length) m =
        (L.filter (fun l => decide (key l < m))).length := by
      intro m
      induction m with
      | zero =>
        simp only [sumNat]
        symm; apply List.length_eq_zero_iff.mpr
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro l hl; rw [List.mem_filter] at hl; have := of_decide_eq_true hl.2; omega
      | succ m ihm =>
        rw [sumNat, ihm]
        rw [length_filter_split (L.filter (fun l => decide (key l < m + 1))) (fun l => decide (key l < m))]
        congr 1
        · conv => rhs; rw [List.filter_filter]
          congr 1; apply List.filter_congr; intro l _
          apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        · conv => rhs; rw [List.filter_filter]
          congr 1; apply List.filter_congr; intro l _
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega
    rw [hfilt_le k]
    exact List.length_filter_le _ _
  have h5 := hdisj 5
  have h0 := phi_0_inj n
  have h1 := phi_1_inj n (by omega)
  have h2 := phi_k_inj n 2 (by omega) (by omega)
  have h3 := phi_k_inj n 3 (by omega) (by omega)
  have h4 := phi_k_inj n 4 (by omega) (by omega)
  simp only [Nat.reduceMul, Nat.reduceAdd] at h2 h3 h4
  simp only [sumNat] at h5
  change L.length ≥ _
  change pOdd n ≤ (L.filter (fun l => decide (key l = 0))).length at h0
  change pOdd (n - 1) ≤ (L.filter (fun l => decide (key l = 1))).length at h1
  change pOdd (n - 6) ≤ (L.filter (fun l => decide (key l = 2))).length at h2
  change pOdd (n - 12) ≤ (L.filter (fun l => decide (key l = 3))).length at h3
  change pOdd (n - 20) ≤ (L.filter (fun l => decide (key l = 4))).length at h4
  omega

/-! ### Glaisher-Marker Injection `psi` for Upper-Bounding `p_ed_ou_BW n` -/

def splitPow2Aux : Nat → Nat → Nat → Nat × Nat
  | 0, c, u => (c, u)
  | fuel + 1, c, u => if u % 2 = 0 then splitPow2Aux fuel (2 * c) (u / 2) else (c, u)

def splitPow2 (e : Nat) : Nat × Nat := splitPow2Aux e 1 e

theorem splitPow2Aux_spec :
    ∀ (fuel c u : Nat), u ≥ 1 → u ≤ fuel →
      let res := splitPow2Aux fuel c u
      res.1 * res.2 = c * u ∧ res.2 % 2 = 1 ∧ ∃ a, res.1 = c * 2 ^ a
  | 0, _, _, hu1, hule => by omega
  | fuel + 1, c, u, hu1, hule => by
    simp only [splitPow2Aux]
    split
    · next hev =>
      have ih := splitPow2Aux_spec fuel (2 * c) (u / 2) (by omega) (by omega)
      refine ⟨?_, ih.2.1, ?_⟩
      · have h1 : (2 * c) * (u / 2) = c * u := by
          have : u = 2 * (u / 2) := by omega
          conv => rhs; rw [this]
          rw [← Nat.mul_assoc, Nat.mul_comm c 2]
        rw [ih.1, h1]
      · rcases ih.2.2 with ⟨a, ha⟩
        refine ⟨a + 1, ?_⟩
        rw [ha, Nat.pow_succ]
        rw [Nat.mul_assoc 2 c (2 ^ a), Nat.mul_comm 2 (c * 2 ^ a), Nat.mul_assoc c (2 ^ a) 2]
    · next hodd =>
      exact ⟨rfl, by omega, ⟨0, by simp⟩⟩

theorem splitPow2_even_spec (e : Nat) (he2 : e ≥ 2) (hev : e % 2 = 0) :
    let res := splitPow2 e
    res.1 * res.2 = e ∧ res.2 % 2 = 1 ∧ res.2 ≤ e / 2 ∧
    ∃ a ≥ 1, res.1 = 2 ^ a := by
  have h1 := splitPow2Aux_spec e 1 e (by omega) (Nat.le_refl e)
  simp only [Nat.one_mul] at h1
  rcases h1.2.2 with ⟨a, ha⟩
  have ha1 : a ≥ 1 := by
    cases a with
    | zero =>
      simp only [Nat.pow_zero] at ha
      have hmul : (splitPow2Aux e 1 e).1 * (splitPow2Aux e 1 e).2 = e := h1.1
      rw [ha, Nat.one_mul] at hmul
      omega
    | succ _ => omega
  have h2a : 2 ^ a ≥ 2 := by
    cases a with
    | zero => omega
    | succ a' =>
      have : 2 ^ a' ≥ 1 := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
  have hu_le : (splitPow2Aux e 1 e).2 ≤ e / 2 := by
    have hmul := h1.1
    rw [ha] at hmul
    have : 2 * (splitPow2Aux e 1 e).2 ≤ 2 ^ a * (splitPow2Aux e 1 e).2 :=
      Nat.mul_le_mul_right _ h2a
    omega
  exact ⟨h1.1, h1.2.1, hu_le, ⟨a, ha1, ha⟩⟩

def glaisherExpand : List Nat → List Nat
  | [] => []
  | e :: es =>
    let res := splitPow2 e
    List.replicate res.1 res.2 ++ glaisherExpand es

def sortDesc : List Nat → List Nat := List.foldr insertDesc []

theorem nonInc_sortDesc : ∀ l : List Nat, NonInc (sortDesc l)
  | [] => trivial
  | a :: as => nonInc_insertDesc a (nonInc_sortDesc as)

theorem sum_sortDesc : ∀ l : List Nat, (sortDesc l).sum = l.sum
  | [] => rfl
  | a :: as => by simp only [sortDesc, List.foldr_cons, sum_insertDesc, List.sum_cons]; exact congrArg (a + ·) (sum_sortDesc as)

theorem count_sortDesc (x : Nat) : ∀ l : List Nat, (sortDesc l).count x = l.count x
  | [] => rfl
  | a :: as => by
    have ih := count_sortDesc x as
    simp only [sortDesc] at ih ⊢
    rw [List.foldr_cons, count_insertDesc, List.count_cons, ih]
    by_cases h : a = x
    · subst h; simp
    · have h' : (a == x) = false := beq_false_of_ne h
      simp [h, h']

theorem mem_sortDesc (x : Nat) (l : List Nat) : x ∈ sortDesc l ↔ x ∈ l := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_sortDesc]

theorem sum_glaisherExpand : ∀ E : List Nat, (∀ e ∈ E, e ≥ 2 ∧ e % 2 = 0) → (glaisherExpand E).sum = E.sum
  | [], _ => rfl
  | e :: es, h => by
    have he := h e (List.Mem.head _)
    have hsp := splitPow2_even_spec e he.1 he.2
    simp only [glaisherExpand, List.sum_append, sum_replicate, List.sum_cons,
               hsp.1, sum_glaisherExpand es (fun x hx => h x (List.Mem.tail _ hx))]

theorem mem_glaisherExpand : ∀ {E : List Nat} {x : Nat},
    (∀ e ∈ E, e ≥ 2 ∧ e % 2 = 0) → x ∈ glaisherExpand E →
    x % 2 = 1 ∧ ∃ e ∈ E, x ≤ e / 2
  | [], _, _, h => nomatch h
  | e :: es, x, hall, h => by
    have he := hall e (List.Mem.head _)
    have hsp := splitPow2_even_spec e he.1 he.2
    simp only [glaisherExpand, List.mem_append] at h
    cases h with
    | inl h1 =>
      have hxeq : x = (splitPow2 e).2 := List.eq_of_mem_replicate h1
      subst hxeq
      exact ⟨hsp.2.1, e, List.Mem.head _, hsp.2.2.1⟩
    | inr h2 =>
      rcases mem_glaisherExpand (fun y hy => hall y (List.Mem.tail _ hy)) h2 with ⟨hodd, e', he', hle⟩
      exact ⟨hodd, e', List.Mem.tail _ he', hle⟩

theorem count_glaisherExpand_even : ∀ (E : List Nat) (u : Nat),
    (∀ e ∈ E, e ≥ 2 ∧ e % 2 = 0) → (glaisherExpand E).count u % 2 = 0
  | [], _, _ => rfl
  | e :: es, u, hall => by
    have he := hall e (List.Mem.head _)
    have hsp := splitPow2_even_spec e he.1 he.2
    rcases hsp.2.2.2 with ⟨a, ha1, ha⟩
    have h2ev : (splitPow2 e).1 % 2 = 0 := by
      cases a with
      | zero => omega
      | succ a' => rw [ha, Nat.pow_succ]; omega
    have ih := count_glaisherExpand_even es u (fun y hy => hall y (List.Mem.tail _ hy))
    simp only [glaisherExpand, List.count_append]
    by_cases h : (splitPow2 e).2 = u
    · subst h; rw [List.count_replicate_self]; omega
    · have h0 : (List.replicate (splitPow2 e).1 (splitPow2 e).2).count u = 0 :=
        List.count_eq_zero.mpr (fun hm => h (List.eq_of_mem_replicate hm).symm)
      omega

theorem sum_pow2_div2 : ∀ (S : List Nat), S.Nodup →
    (S.map (2 ^ ·)).sum / 2 = ((S.filter (fun x => decide (x ≥ 1))).map (fun x => 2 ^ (x - 1))).sum := by
  intro S
  induction S with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    cases x with
    | zero =>
      have h0 : 0 ∉ xs := hnd.1
      have hev : (xs.map (2 ^ ·)).sum % 2 = 0 := by
        clear ih hnd
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          have hy : y ≠ 0 := fun h => h0 (h ▸ List.Mem.head _)
          have h2 : 2 ^ y % 2 = 0 := by
            cases y with | zero => exact absurd rfl hy | succ y' => rw [Nat.pow_succ]; omega
          have hys := ihy (fun hm => h0 (List.Mem.tail _ hm))
          simp only [List.map_cons, List.sum_cons]; omega
      simp only [List.map_cons, List.sum_cons, Nat.pow_zero, List.filter_cons,
                 show decide (0 ≥ 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
      have ih' := ih hnd.2
      omega
    | succ x' =>
      have h2 : 2 ^ (x' + 1) = 2 * 2 ^ x' := by rw [Nat.pow_succ]; omega
      simp only [List.map_cons, List.sum_cons, List.filter_cons,
                 show decide (x' + 1 ≥ 1) = true by simp, ↓reduceIte, Nat.add_sub_cancel, h2]
      have ih' := ih hnd.2
      omega

theorem nodup_filter_sub1 : ∀ (S : List Nat), S.Nodup →
    ((S.filter (fun x => decide (x ≥ 1))).map (· - 1)).Nodup := by
  intro S
  induction S with
  | nil => intro _; simp
  | cons x xs ih =>
    intro hnd
    rw [List.nodup_cons] at hnd
    cases x with
    | zero =>
      simp only [List.filter_cons, show decide (0 ≥ 1) = false by decide]
      exact ih hnd.2
    | succ x' =>
      simp only [List.filter_cons, show decide (x' + 1 ≥ 1) = true by simp, ↓reduceIte,
                 List.map_cons, Nat.add_sub_cancel, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hm
      rw [List.mem_map] at hm
      rcases hm with ⟨y, hy, hyx⟩
      rw [List.mem_filter] at hy
      have hy1 : y ≥ 1 := of_decide_eq_true hy.2
      have : y = x' + 1 := by omega
      exact hnd.1 (this ▸ hy.1)

theorem sum_pow2_bit : ∀ (a : Nat) (S : List Nat), S.Nodup →
    ((S.map (2 ^ ·)).sum / 2 ^ a) % 2 = if a ∈ S then 1 else 0 := by
  intro a
  induction a with
  | zero =>
    intro S hnd
    simp only [Nat.pow_zero, Nat.div_one]
    induction S with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      have ih' := ih hnd.2
      cases x with
      | zero =>
        have h0 : 0 ∉ xs := hnd.1
        simp only [h0, ↓reduceIte] at ih'
        simp only [Nat.pow_zero, true_or, ↓reduceIte]
        omega
      | succ x' =>
        have h2 : 2 ^ (x' + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
        have hne : ¬ (0 = x' + 1) := by omega
        simp only [hne, false_or]
        by_cases h0 : 0 ∈ xs <;> simp only [h0, ↓reduceIte] at ih' ⊢ <;> omega
  | succ a ih =>
    intro S hnd
    have hdiv : (S.map (2 ^ ·)).sum / 2 ^ (a + 1) = ((S.map (2 ^ ·)).sum / 2) / 2 ^ a := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    rw [hdiv, sum_pow2_div2 S hnd]
    have hmap : (S.filter (fun x => decide (x ≥ 1))).map (fun x => 2 ^ (x - 1)) =
        ((S.filter (fun x => decide (x ≥ 1))).map (· - 1)).map (2 ^ ·) := by
      rw [List.map_map]; rfl
    rw [hmap, ih _ (nodup_filter_sub1 S hnd)]
    have hmem : a ∈ (S.filter (fun x => decide (x ≥ 1))).map (· - 1) ↔ a + 1 ∈ S := by
      rw [List.mem_map]
      constructor
      · rintro ⟨y, hy, hya⟩
        rw [List.mem_filter] at hy
        have hy1 : y ≥ 1 := of_decide_eq_true hy.2
        have : y = a + 1 := by omega
        exact this ▸ hy.1
      · intro hm
        exact ⟨a + 1, List.mem_filter.mpr ⟨hm, by simp⟩, by omega⟩
    by_cases h : a + 1 ∈ S
    · simp [h, hmem.mpr h]
    · simp [h, show a ∉ (S.filter (fun x => decide (x ≥ 1))).map (· - 1) from fun hm => h (hmem.mp hm)]

theorem pow2_mul_odd_eq : ∀ (a b u v : Nat), u % 2 = 1 → v % 2 = 1 → 2 ^ a * u = 2 ^ b * v → a = b ∧ u = v
  | 0, 0, u, v, _, _, h => ⟨rfl, by simpa using h⟩
  | 0, b + 1, u, v, hu, _, h => by
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h
    have h2 : 2 ^ b * 2 * v = 2 * (2 ^ b * v) := by
      rw [Nat.mul_assoc, Nat.mul_comm 2 v, ← Nat.mul_assoc, Nat.mul_comm (2 ^ b * v) 2]
    omega
  | a + 1, 0, u, v, _, hv, h => by
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at h
    have h2 : 2 ^ a * 2 * u = 2 * (2 ^ a * u) := by
      rw [Nat.mul_assoc, Nat.mul_comm 2 u, ← Nat.mul_assoc, Nat.mul_comm (2 ^ a * u) 2]
    omega
  | a + 1, b + 1, u, v, hu, hv, h => by
    rw [Nat.pow_succ, Nat.pow_succ] at h
    have h1 : 2 ^ a * 2 * u = 2 * (2 ^ a * u) := by rw [Nat.mul_assoc, Nat.mul_comm 2 u, ← Nat.mul_assoc, Nat.mul_comm (2 ^ a * u) 2]
    have h2 : 2 ^ b * 2 * v = 2 * (2 ^ b * v) := by rw [Nat.mul_assoc, Nat.mul_comm 2 v, ← Nat.mul_assoc, Nat.mul_comm (2 ^ b * v) 2]
    rw [h1, h2] at h
    have h' : 2 ^ a * u = 2 ^ b * v := by omega
    have ⟨hab, huv⟩ := pow2_mul_odd_eq a b u v hu hv h'
    exact ⟨congrArg Nat.succ hab, huv⟩

theorem glaisher_count_eq_pow2_sum (u : Nat) (hu_odd : u % 2 = 1) :
    ∀ (E : List Nat), (∀ e ∈ E, e ≥ 2 ∧ e % 2 = 0) →
      ∃ S : List Nat,
        (E.Nodup → S.Nodup) ∧
        (∀ a, a ∈ S ↔ a ≥ 1 ∧ 2 ^ a * u ∈ E) ∧
        (glaisherExpand E).count u = (S.map (2 ^ ·)).sum := by
  intro E
  induction E with
  | nil =>
    intro _
    exact ⟨[], fun _ => List.nodup_nil, fun a => by simp, rfl⟩
  | cons e es ih =>
    intro hall
    have he := hall e (List.Mem.head _)
    have hsp := splitPow2_even_spec e he.1 he.2
    rcases hsp.2.2.2 with ⟨a0, ha0_ge1, ha0_eq⟩
    rcases ih (fun y hy => hall y (List.Mem.tail _ hy)) with ⟨S, hSnd, hSmem, hScnt⟩
    by_cases hu : (splitPow2 e).2 = u
    · refine ⟨a0 :: S, ?_, ?_, ?_⟩
      · intro hnd
        rw [List.nodup_cons] at hnd ⊢
        refine ⟨fun hm => ?_, hSnd hnd.2⟩
        have h1 := (hSmem a0).mp hm
        have heq : 2 ^ a0 * u = e := by rw [← ha0_eq, ← hu, hsp.1]
        exact hnd.1 (heq ▸ h1.2)
      · intro a
        simp only [List.mem_cons, hSmem a]
        constructor
        · rintro (rfl | ⟨ha1, hm⟩)
          · exact ⟨ha0_ge1, Or.inl (by rw [← ha0_eq, ← hu, hsp.1])⟩
          · exact ⟨ha1, Or.inr hm⟩
        · rintro ⟨ha1, (heq | hm)⟩
          · left
            have he2 : 2 ^ a * u = 2 ^ a0 * u := by rw [heq, ← ha0_eq, ← hu, hsp.1]
            exact (pow2_mul_odd_eq a a0 u u hu_odd hu_odd he2).1
          · exact Or.inr ⟨ha1, hm⟩
      · simp only [glaisherExpand, List.count_append, hu, List.count_replicate_self,
                   ha0_eq, List.map_cons, List.sum_cons, hScnt]
    · refine ⟨S, fun hnd => hSnd (List.nodup_cons.mp hnd).2, ?_, ?_⟩
      · intro a
        rw [hSmem a]
        constructor
        · rintro ⟨ha1, hm⟩; exact ⟨ha1, List.Mem.tail _ hm⟩
        · rintro ⟨ha1, hm⟩
          rw [List.mem_cons] at hm
          rcases hm with heq | hm'
          · have he2 : 2 ^ a * u = 2 ^ a0 * (splitPow2 e).2 := by rw [heq, ← ha0_eq, hsp.1]
            have ⟨_, huv⟩ := pow2_mul_odd_eq a a0 u (splitPow2 e).2 hu_odd hsp.2.1 he2
            exact absurd huv.symm hu
          · exact ⟨ha1, hm'⟩
      · simp only [glaisherExpand, List.count_append, hScnt]
        have h0 : (List.replicate (splitPow2 e).1 (splitPow2 e).2).count u = 0 :=
          List.count_eq_zero.mpr (fun hm => hu (List.eq_of_mem_replicate hm).symm)
        omega

theorem glaisherExpand_count_inj (E1 E2 : List Nat)
    (hni1 : NonInc E1) (hnd1 : E1.Nodup) (hall1 : ∀ e ∈ E1, e ≥ 2 ∧ e % 2 = 0)
    (hni2 : NonInc E2) (hnd2 : E2.Nodup) (hall2 : ∀ e ∈ E2, e ≥ 2 ∧ e % 2 = 0)
    (hcnt : ∀ u, (glaisherExpand E1).count u = (glaisherExpand E2).count u) :
    E1 = E2 := by
  have eq_of_same_mem : ∀ (l1 l2 : List Nat), NonInc l1 → l1.Nodup → NonInc l2 → l2.Nodup →
      (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2 := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 _ _ _ _ hmem
      cases l2 with
      | nil => rfl
      | cons b _ => exact absurd ((hmem b).mpr (List.Mem.head _)) (by simp)
    | cons a as ih =>
      intro l2 hni1 hnd1 hni2 hnd2 hmem
      cases l2 with
      | nil => exact absurd ((hmem a).mp (List.Mem.head _)) (by simp)
      | cons b bs =>
        have ha_in : a ∈ b :: bs := (hmem a).mp (List.Mem.head _)
        have hb_in : b ∈ a :: as := (hmem b).mpr (List.Mem.head _)
        have hab : a ≤ b := by
          cases ha_in with
          | head => exact Nat.le_refl _
          | tail _ hm => exact ((List.pairwise_cons.mp ((nonInc_iff_pairwise (b :: bs)).mp hni2)).1 a hm)
        have hba : b ≤ a := by
          cases hb_in with
          | head => exact Nat.le_refl _
          | tail _ hm => exact ((List.pairwise_cons.mp ((nonInc_iff_pairwise (a :: as)).mp hni1)).1 b hm)
        have heq : a = b := Nat.le_antisymm hab hba
        subst heq
        rw [List.nodup_cons] at hnd1 hnd2
        have hni1' : NonInc as := by cases as with | nil => trivial | cons _ _ => exact hni1.2
        have hni2' : NonInc bs := by cases bs with | nil => trivial | cons _ _ => exact hni2.2
        congr 1
        apply ih bs hni1' hnd1.2 hni2' hnd2.2
        intro x
        by_cases hxa : x = a
        · subst hxa; exact ⟨fun h => absurd h hnd1.1, fun h => absurd h hnd2.1⟩
        · have h := hmem x
          simp only [List.mem_cons, hxa, false_or] at h
          exact h
  apply eq_of_same_mem E1 E2 hni1 hnd1 hni2 hnd2
  intro e
  by_cases hev : e ≥ 2 ∧ e % 2 = 0
  · have hsp := splitPow2_even_spec e hev.1 hev.2
    rcases hsp.2.2.2 with ⟨a, ha1, haeq⟩
    let u := (splitPow2 e).2
    have hu_odd : u % 2 = 1 := hsp.2.1
    have he_eq : 2 ^ a * u = e := by rw [← haeq]; exact hsp.1
    rcases glaisher_count_eq_pow2_sum u hu_odd E1 hall1 with ⟨S1, hS1nd, hS1mem, hS1cnt⟩
    rcases glaisher_count_eq_pow2_sum u hu_odd E2 hall2 with ⟨S2, hS2nd, hS2mem, hS2cnt⟩
    have hbit1 := sum_pow2_bit a S1 (hS1nd hnd1)
    have hbit2 := sum_pow2_bit a S2 (hS2nd hnd2)
    have hsum_eq : (S1.map (2 ^ ·)).sum = (S2.map (2 ^ ·)).sum := by rw [← hS1cnt, ← hS2cnt, hcnt u]
    rw [hsum_eq] at hbit1
    have ha_iff : a ∈ S1 ↔ a ∈ S2 := by
      rw [hbit1] at hbit2
      by_cases h1 : a ∈ S1 <;> by_cases h2 : a ∈ S2 <;> simp [h1, h2] at hbit2 ⊢
    rw [hS1mem a, hS2mem a, he_eq] at ha_iff
    exact ⟨fun h => (ha_iff.mp ⟨ha1, h⟩).2, fun h => (ha_iff.mpr ⟨ha1, h⟩).2⟩
  · exact ⟨fun h => absurd (hall1 e h) hev, fun h => absurd (hall2 e h) hev⟩

def psiMap (l : List Nat) : List Nat :=
  let E := l.filter (fun x => x % 2 == 0)
  let O := l.filter (fun x => x % 2 == 1)
  match E with
  | [] => []
  | er :: restE => sortDesc (O ++ [er - 1] ++ glaisherExpand restE)

theorem eq_odd_append_even_of_sep {l : List Nat} (hni : NonInc l)
    (hgt : ∀ x ∈ l, x % 2 = 1 → ∀ y ∈ l, y % 2 = 0 → x > y) :
    l = l.filter (fun x => x % 2 == 1) ++ l.filter (fun x => x % 2 == 0) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have hni_as : NonInc as := by cases as with | nil => trivial | cons _ _ => exact hni.2
    have hpw := (nonInc_iff_pairwise (a :: as)).mp hni
    have ha_ge : ∀ y ∈ as, a ≥ y := (List.pairwise_cons.mp hpw).1
    by_cases ha : a % 2 = 1
    · have h1 : (a % 2 == 1) = true := beq_iff_eq.mpr ha
      have h2 : (a % 2 == 0) = false := beq_false_of_ne (by omega)
      simp only [List.filter_cons, h1, h2, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      congr 1
      exact ih hni_as (fun x hx hxo y hy hye => hgt x (List.Mem.tail _ hx) hxo y (List.Mem.tail _ hy) hye)
    · have h1 : (a % 2 == 1) = false := beq_false_of_ne ha
      have h2 : (a % 2 == 0) = true := beq_iff_eq.mpr (by omega)
      have hno_od : as.filter (fun x => x % 2 == 1) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        have hxm : x ∈ as := (List.mem_filter.mp hx).1
        have hxo : x % 2 = 1 := eq_of_beq (List.mem_filter.mp hx).2
        have hxge : a ≥ x := ha_ge x hxm
        have hxgt : x > a := hgt x (List.Mem.tail _ hxm) hxo a (List.Mem.head _) (by omega)
        omega
      have hall_ev : as.filter (fun x => x % 2 == 0) = as := by
        apply List.filter_eq_self.mpr
        intro x hx
        by_cases hxo : x % 2 = 1
        · have : x ∈ as.filter (fun y => y % 2 == 1) := List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr hxo⟩
          rw [hno_od] at this; exact nomatch this
        · exact beq_iff_eq.mpr (by omega)
      simp [h1, h2, hno_od, hall_ev]

theorem p_ed_ou_BW_ub (n : Nat) (hn : n ≥ 3) :
    p_ed_ou_BW n ≤ pOdd n + eEven (n - 1) + pOddGe 3 (n - 2) := by
  change ((allPartitions n).filter pred_p_ed_ou_BW).length ≤ _
  let L := (allPartitions n).filter pred_p_ed_ou_BW
  rw [length_filter_split L (fun l => (l.filter (fun x => x % 2 == 0)).isEmpty)]
  have h0 : (L.filter (fun l => (l.filter (fun x => x % 2 == 0)).isEmpty)).length ≤ pOdd n := by
    apply length_le_of_inj (((nodup_allPartitions n).filter _).filter _) id
    · intro l hl
      simp only [pOddGeList, List.mem_filter, mem_allPartitions, IsPartition, List.all_eq_true,
                 decide_eq_true_eq, id_eq] at hl ⊢
      refine ⟨hl.1.1, fun x hx => ⟨?_, hl.1.1.2.1 x hx⟩⟩
      by_cases hxe : x % 2 = 0
      · have hmem : x ∈ l.filter (fun y => y % 2 == 0) := List.mem_filter.mpr ⟨hx, beq_iff_eq.mpr hxe⟩
        cases hf : l.filter (fun y => y % 2 == 0) with
        | nil => rw [hf] at hmem; exact nomatch hmem
        | cons _ _ => rw [hf] at hl; simp at hl
      · omega
    · intro _ _ _ _ h; exact h
  let Lne := L.filter (fun l => !(l.filter (fun x => x % 2 == 0)).isEmpty)
  rw [length_filter_split Lne (fun l => decide ((l.filter (fun x => x % 2 == 0)).headD 0 = 2))]
  have h2 : (Lne.filter (fun l => decide ((l.filter (fun x => x % 2 == 0)).headD 0 = 2))).length ≤ pOddGe 3 (n - 2) := by
    apply length_le_of_inj ((((nodup_allPartitions n).filter _).filter _).filter _) (fun l => l.filter (fun x => x % 2 == 1))
    · intro l hl
      simp only [pOddGeList, List.mem_filter, mem_allPartitions, IsPartition, pred_p_ed_ou_BW,
                 inSeparatedClass, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                 List.all_eq_true, decide_eq_true_eq] at hl ⊢
      rcases hl with ⟨⟨⟨⟨hni, hpos, hsum⟩, ⟨⟨⟨_, hgt_raw⟩, hsubd⟩, _⟩, _⟩, hne⟩, hhd2⟩
      have hsdE : isStrictlyDecreasing (l.filter (fun x => x % 2 == 0)) = true := by
        have hfeq : l.filter (fun x => (x % 2 == 0) == true) = l.filter (fun x => x % 2 == 0) :=
          List.filter_congr (fun x _ => by cases (x % 2 == 0) <;> rfl)
        rw [← hfeq]; rcases hsubd with h | h; contradiction; exact h
      have hE_eq2 : l.filter (fun x => x % 2 == 0) = [2] := by
        cases hE : l.filter (fun x => x % 2 == 0) with
        | nil => rw [hE] at hne; simp at hne
        | cons e es =>
          rw [hE] at hhd2 hsdE
          simp only [List.headD_cons] at hhd2; subst hhd2
          cases es with
          | nil => rfl
          | cons e2 es2 =>
            simp only [isStrictlyDecreasing, Bool.and_eq_true, decide_eq_true_eq] at hsdE
            have hm2 : e2 ∈ l.filter (fun x => x % 2 == 0) := by rw [hE]; exact List.Mem.tail _ (List.Mem.head _)
            have he2_pos := hpos e2 (List.mem_filter.mp hm2).1
            have he2_ev : e2 % 2 = 0 := eq_of_beq (List.mem_filter.mp hm2).2
            omega
      have hgt : ∀ x ∈ l, x % 2 = 1 → ∀ y ∈ l, y % 2 = 0 → x > y :=
        fun x hx hxo y hy hye => hgt_raw x ⟨hx, by simp [hxo]⟩ y ⟨hy, by simp [hye]⟩
      refine ⟨⟨nonInc_filter _ hni,
               fun x hx => hpos x hx.1,
               by have sEO := sum_even_odd_split l; rw [hE_eq2] at sEO; simp at sEO; omega⟩,
              fun x hx => ?_⟩
      have hxo : x % 2 = 1 := eq_of_beq hx.2
      have h2m : 2 ∈ l.filter (fun y => y % 2 == 0) := by rw [hE_eq2]; exact List.Mem.head _
      have hxgt2 : x > 2 := hgt x hx.1 hxo 2 (List.mem_filter.mp h2m).1 (by rfl)
      exact ⟨hxo, by omega⟩
    · intro l1 hl1 l2 hl2 heq
      simp only [List.mem_filter, mem_allPartitions, IsPartition, pred_p_ed_ou_BW,
                 inSeparatedClass, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                 List.all_eq_true, decide_eq_true_eq] at hl1 hl2
      have hE_eq : ∀ l, NonInc l → (∀ x ∈ l, 1 ≤ x) →
          isStrictlyDecreasing (l.filter (fun x => (x % 2 == 0) == true)) = true →
          (l.filter (fun x => x % 2 == 0)).isEmpty = false →
          (l.filter (fun x => x % 2 == 0)).headD 0 = 2 →
          l.filter (fun x => x % 2 == 0) = [2] := by
        intro l _ hpos hsd hne hhd
        have hfeq : l.filter (fun x => (x % 2 == 0) == true) = l.filter (fun x => x % 2 == 0) :=
          List.filter_congr (fun x _ => by cases (x % 2 == 0) <;> rfl)
        rw [hfeq] at hsd
        cases hE : l.filter (fun x => x % 2 == 0) with
        | nil => rw [hE] at hne; simp at hne
        | cons e es =>
          rw [hE] at hhd hsd
          simp only [List.headD_cons] at hhd; subst hhd
          cases es with
          | nil => rfl
          | cons e2 _ =>
            simp only [isStrictlyDecreasing, Bool.and_eq_true, decide_eq_true_eq] at hsd
            have hm2 : e2 ∈ l.filter (fun x => x % 2 == 0) := by rw [hE]; exact List.Mem.tail _ (List.Mem.head _)
            have := hpos e2 (List.mem_filter.mp hm2).1
            have : e2 % 2 = 0 := eq_of_beq (List.mem_filter.mp hm2).2
            omega
      have hsd1 : isStrictlyDecreasing (l1.filter (fun x => (x % 2 == 0) == true)) = true := by
        rcases hl1.1.1.2.1.1.2 with h | h; contradiction; exact h
      have hsd2 : isStrictlyDecreasing (l2.filter (fun x => (x % 2 == 0) == true)) = true := by
        rcases hl2.1.1.2.1.1.2 with h | h; contradiction; exact h
      have hE1 := hE_eq l1 hl1.1.1.1.1 hl1.1.1.1.2.1 hsd1 hl1.1.2 hl1.2
      have hE2 := hE_eq l2 hl2.1.1.1.1 hl2.1.1.1.2.1 hsd2 hl2.1.2 hl2.2
      have hgt1 : ∀ x ∈ l1, x % 2 = 1 → ∀ y ∈ l1, y % 2 = 0 → x > y :=
        fun x hx hxo y hy hye => hl1.1.1.2.1.1.1.2 x ⟨hx, by simp [hxo]⟩ y ⟨hy, by simp [hye]⟩
      have hgt2 : ∀ x ∈ l2, x % 2 = 1 → ∀ y ∈ l2, y % 2 = 0 → x > y :=
        fun x hx hxo y hy hye => hl2.1.1.2.1.1.1.2 x ⟨hx, by simp [hxo]⟩ y ⟨hy, by simp [hye]⟩
      rw [eq_odd_append_even_of_sep hl1.1.1.1.1 hgt1, eq_odd_append_even_of_sep hl2.1.1.1.1 hgt2, hE1, hE2, heq]
  have h4 : (Lne.filter (fun l => !decide ((l.filter (fun x => x % 2 == 0)).headD 0 = 2))).length ≤ eEven (n - 1) := by
    apply length_le_of_inj ((((nodup_allPartitions n).filter _).filter _).filter _) psiMap
    · intro l hl
      simp only [eEvenList, List.mem_filter, mem_allPartitions, IsPartition, pred_p_ed_ou_BW,
                 inSeparatedClass, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                 List.all_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at hl ⊢
      rcases hl with ⟨⟨⟨⟨hni, hpos, hsum⟩, ⟨⟨⟨_, hgt_raw⟩, hsubd⟩, _⟩, _⟩, hne⟩, hhd_ne2⟩
      cases hE : l.filter (fun x => x % 2 == 0) with
      | nil => rw [hE] at hne; simp at hne
      | cons er restE =>
        rw [hE] at hhd_ne2
        simp only [List.headD_cons] at hhd_ne2
        have her_mem : er ∈ l.filter (fun x => x % 2 == 0) := by rw [hE]; exact List.Mem.head _
        have her_pos := hpos er (List.mem_filter.mp her_mem).1
        have her_ev : er % 2 = 0 := eq_of_beq (List.mem_filter.mp her_mem).2
        have her4 : er ≥ 4 := by omega
        have hrest_ev : ∀ e ∈ restE, e ≥ 2 ∧ e % 2 = 0 := by
          intro e he
          have hm : e ∈ l.filter (fun x => x % 2 == 0) := by rw [hE]; exact List.Mem.tail _ he
          have hp := hpos e (List.mem_filter.mp hm).1
          have hv : e % 2 = 0 := eq_of_beq (List.mem_filter.mp hm).2
          exact ⟨by omega, hv⟩
        have hgt : ∀ x ∈ l, x % 2 = 1 → ∀ y ∈ l, y % 2 = 0 → x > y :=
          fun x hx hxo y hy hye => hgt_raw x ⟨hx, by simp [hxo]⟩ y ⟨hy, by simp [hye]⟩
        have hO_gt : ∀ x ∈ l.filter (fun x => x % 2 == 1), x > er := by
          intro x hx
          exact hgt x (List.mem_filter.mp hx).1 (eq_of_beq (List.mem_filter.mp hx).2)
            er (List.mem_filter.mp her_mem).1 her_ev
        have hpsi : psiMap l = sortDesc (l.filter (fun x => x % 2 == 1) ++ [er - 1] ++ glaisherExpand restE) := by
          simp [psiMap, hE]
        rw [hpsi]
        refine ⟨⟨nonInc_sortDesc _, ?_, ?_⟩, ?_, ?_⟩
        · intro x hx
          rw [mem_sortDesc, List.mem_append, List.mem_append] at hx
          rcases hx with (hxO | hx1) | hxG
          · exact hpos x (List.mem_filter.mp hxO).1
          · simp at hx1; omega
          · have := (mem_glaisherExpand hrest_ev hxG).1; omega
        · rw [sum_sortDesc, List.sum_append, List.sum_append, sum_glaisherExpand restE hrest_ev]
          have sEO := sum_even_odd_split l
          rw [hE, List.sum_cons] at sEO
          simp only [List.sum_cons, List.sum_nil]
          omega
        · intro x hx
          rw [mem_sortDesc, List.mem_append, List.mem_append] at hx
          rcases hx with (hxO | hx1) | hxG
          · exact eq_of_beq (List.mem_filter.mp hxO).2
          · simp at hx1; omega
          · exact (mem_glaisherExpand hrest_ev hxG).1
        · rw [count_sortDesc, List.count_append, List.count_append]
          have hcO : (l.filter (fun x => x % 2 == 1)).count 1 = 0 :=
            List.count_eq_zero.mpr (fun hm => by have := hO_gt 1 hm; omega)
          have hc1 : ([er - 1]).count 1 = 0 :=
            List.count_eq_zero.mpr (fun hm => by simp at hm; omega)
          have hcG := count_glaisherExpand_even restE 1 hrest_ev
          omega
    · intro l1 hl1 l2 hl2 heq
      simp only [List.mem_filter, mem_allPartitions, IsPartition, pred_p_ed_ou_BW,
                 inSeparatedClass, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                 List.all_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at hl1 hl2
      cases hE1 : l1.filter (fun x => x % 2 == 0) with
      | nil => rw [hE1] at hl1; simp at hl1
      | cons er1 restE1 =>
        cases hE2 : l2.filter (fun x => x % 2 == 0) with
        | nil => rw [hE2] at hl2; simp at hl2
        | cons er2 restE2 =>
          have hfeq : ∀ l : List Nat, l.filter (fun x => (x % 2 == 0) == true) = l.filter (fun x => x % 2 == 0) :=
            fun l => List.filter_congr (fun x _ => by cases (x % 2 == 0) <;> rfl)
          have hniE1 : NonInc (er1 :: restE1) := hE1 ▸ nonInc_filter _ hl1.1.1.1.1
          have hniE2 : NonInc (er2 :: restE2) := hE2 ▸ nonInc_filter _ hl2.1.1.1.1
          have hsdE1 : isStrictlyDecreasing (er1 :: restE1) = true := by
            rw [← hE1, ← hfeq]; rcases hl1.1.1.2.1.1.2 with h | h; contradiction; exact h
          have hsdE2 : isStrictlyDecreasing (er2 :: restE2) = true := by
            rw [← hE2, ← hfeq]; rcases hl2.1.1.2.1.1.2 with h | h; contradiction; exact h
          have hndE1 : (er1 :: restE1).Nodup := (isStrictlyDecreasing_iff_strict _ hniE1).mp hsdE1
          have hndE2 : (er2 :: restE2).Nodup := (isStrictlyDecreasing_iff_strict _ hniE2).mp hsdE2
          have her1_m : er1 ∈ l1.filter (fun x => x % 2 == 0) := by rw [hE1]; exact List.Mem.head _
          have her2_m : er2 ∈ l2.filter (fun x => x % 2 == 0) := by rw [hE2]; exact List.Mem.head _
          have her1_ev : er1 % 2 = 0 := eq_of_beq (List.mem_filter.mp her1_m).2
          have her2_ev : er2 % 2 = 0 := eq_of_beq (List.mem_filter.mp her2_m).2
          have her1_pos := hl1.1.1.1.2.1 er1 (List.mem_filter.mp her1_m).1
          have her2_pos := hl2.1.1.1.2.1 er2 (List.mem_filter.mp her2_m).1
          have her1_ne2 : er1 ≠ 2 := by rw [hE1] at hl1; exact hl1.2
          have her2_ne2 : er2 ≠ 2 := by rw [hE2] at hl2; exact hl2.2
          have her1_4 : er1 ≥ 4 := by omega
          have her2_4 : er2 ≥ 4 := by omega
          have hrest1_ev : ∀ e ∈ restE1, e ≥ 2 ∧ e % 2 = 0 := fun e he => by
            have hm : e ∈ l1.filter (fun x => x % 2 == 0) := by rw [hE1]; exact List.Mem.tail _ he
            have hp := hl1.1.1.1.2.1 e (List.mem_filter.mp hm).1
            have hv : e % 2 = 0 := eq_of_beq (List.mem_filter.mp hm).2
            exact ⟨by omega, hv⟩
          have hrest2_ev : ∀ e ∈ restE2, e ≥ 2 ∧ e % 2 = 0 := fun e he => by
            have hm : e ∈ l2.filter (fun x => x % 2 == 0) := by rw [hE2]; exact List.Mem.tail _ he
            have hp := hl2.1.1.1.2.1 e (List.mem_filter.mp hm).1
            have hv : e % 2 = 0 := eq_of_beq (List.mem_filter.mp hm).2
            exact ⟨by omega, hv⟩
          have hgt1 : ∀ x ∈ l1, x % 2 = 1 → ∀ y ∈ l1, y % 2 = 0 → x > y :=
            fun x hx hxo y hy hye => hl1.1.1.2.1.1.1.2 x ⟨hx, by simp [hxo]⟩ y ⟨hy, by simp [hye]⟩
          have hgt2 : ∀ x ∈ l2, x % 2 = 1 → ∀ y ∈ l2, y % 2 = 0 → x > y :=
            fun x hx hxo y hy hye => hl2.1.1.2.1.1.1.2 x ⟨hx, by simp [hxo]⟩ y ⟨hy, by simp [hye]⟩
          have hO1_gt : ∀ x ∈ l1.filter (fun x => x % 2 == 1), x > er1 := fun x hx =>
            hgt1 x (List.mem_filter.mp hx).1 (eq_of_beq (List.mem_filter.mp hx).2)
              er1 (List.mem_filter.mp her1_m).1 her1_ev
          have hO2_gt : ∀ x ∈ l2.filter (fun x => x % 2 == 1), x > er2 := fun x hx =>
            hgt2 x (List.mem_filter.mp hx).1 (eq_of_beq (List.mem_filter.mp hx).2)
              er2 (List.mem_filter.mp her2_m).1 her2_ev
          have hG1_lt : ∀ x ∈ glaisherExpand restE1, x < er1 - 1 := fun x hx => by
            rcases mem_glaisherExpand hrest1_ev hx with ⟨_, e, he, hle⟩
            have hpw := (nonInc_iff_pairwise (er1 :: restE1)).mp hniE1
            have her_ge : er1 ≥ e := (List.pairwise_cons.mp hpw).1 e he
            omega
          have hG2_lt : ∀ x ∈ glaisherExpand restE2, x < er2 - 1 := fun x hx => by
            rcases mem_glaisherExpand hrest2_ev hx with ⟨_, e, he, hle⟩
            have hpw := (nonInc_iff_pairwise (er2 :: restE2)).mp hniE2
            have her_ge : er2 ≥ e := (List.pairwise_cons.mp hpw).1 e he
            omega
          have hcnt_eq : ∀ x,
              ((l1.filter (fun z => z % 2 == 1)).count x + ([er1 - 1]).count x + (glaisherExpand restE1).count x) =
              ((l2.filter (fun z => z % 2 == 1)).count x + ([er2 - 1]).count x + (glaisherExpand restE2).count x) := by
            intro x
            have h := congrArg (List.count x) heq
            simp only [psiMap, hE1, hE2, count_sortDesc, List.count_append] at h
            exact h
          have her_eq : er1 = er2 := by
            have hnot_lt : ∀ (a b : Nat) (O1 O2 G1 G2 : List Nat),
                (∀ x ∈ O1, x > a) → (∀ x ∈ G1, x < a - 1) →
                (∀ x ∈ O2, x > b) → (∀ x ∈ G2, x < b - 1) →
                (∀ u, G2.count u % 2 = 0) →
                (O1.count (a - 1) + ([a - 1]).count (a - 1) + G1.count (a - 1) =
                 O2.count (a - 1) + ([b - 1]).count (a - 1) + G2.count (a - 1)) →
                a ≥ 4 → b ≥ 4 → ¬ (a < b) := by
              intro a b O1 O2 G1 G2 hO1 hG1 hO2 _ hG2ev hc ha hb hlt
              have cO1 : O1.count (a - 1) = 0 := List.count_eq_zero.mpr (fun hm => by have := hO1 _ hm; omega)
              have cG1 : G1.count (a - 1) = 0 := List.count_eq_zero.mpr (fun hm => by have := hG1 _ hm; omega)
              have cO2 : O2.count (a - 1) = 0 := List.count_eq_zero.mpr (fun hm => by have := hO2 _ hm; omega)
              have cb : ([b - 1]).count (a - 1) = 0 := List.count_eq_zero.mpr (fun hm => by simp at hm; omega)
              have ca : ([a - 1]).count (a - 1) = 1 := by simp
              have hG2 := hG2ev (a - 1)
              omega
            have h1 := hnot_lt er1 er2 _ _ _ _ hO1_gt hG1_lt hO2_gt hG2_lt
              (fun u => count_glaisherExpand_even restE2 u hrest2_ev) (hcnt_eq (er1 - 1)) her1_4 her2_4
            have h2 := hnot_lt er2 er1 _ _ _ _ hO2_gt hG2_lt hO1_gt hG1_lt
              (fun u => count_glaisherExpand_even restE1 u hrest1_ev) (hcnt_eq (er2 - 1)).symm her2_4 her1_4
            omega
          subst her_eq
          have hO_cnt : ∀ x, (l1.filter (fun z => z % 2 == 1)).count x = (l2.filter (fun z => z % 2 == 1)).count x := by
            intro x
            by_cases hgt_x : x > er1
            · have hc := hcnt_eq x
              have c1 : ([er1 - 1]).count x = 0 := List.count_eq_zero.mpr (fun hm => by simp at hm; omega)
              have g1 : (glaisherExpand restE1).count x = 0 := List.count_eq_zero.mpr (fun hm => by have := hG1_lt x hm; omega)
              have g2 : (glaisherExpand restE2).count x = 0 := List.count_eq_zero.mpr (fun hm => by have := hG2_lt x hm; omega)
              omega
            · have cO1 : (l1.filter (fun z => z % 2 == 1)).count x = 0 :=
                List.count_eq_zero.mpr (fun hm => by have := hO1_gt x hm; omega)
              have cO2 : (l2.filter (fun z => z % 2 == 1)).count x = 0 :=
                List.count_eq_zero.mpr (fun hm => by have := hO2_gt x hm; omega)
              omega
          have hG_cnt : ∀ x, (glaisherExpand restE1).count x = (glaisherExpand restE2).count x := by
            intro x
            have hc := hcnt_eq x
            have ho := hO_cnt x
            omega
          have hni_r1 : NonInc restE1 := by cases restE1 with | nil => trivial | cons _ _ => exact hniE1.2
          have hni_r2 : NonInc restE2 := by cases restE2 with | nil => trivial | cons _ _ => exact hniE2.2
          have hrest_eq : restE1 = restE2 :=
            glaisherExpand_count_inj restE1 restE2 hni_r1 (List.nodup_cons.mp hndE1).2 hrest1_ev
              hni_r2 (List.nodup_cons.mp hndE2).2 hrest2_ev hG_cnt
          have nonInc_eq_of_count : ∀ (a b : List Nat), NonInc a → NonInc b → (∀ x, a.count x = b.count x) → a = b := by
            intro a
            induction a with
            | nil =>
              intro b _ _ hc
              cases b with
              | nil => rfl
              | cons y _ => have := hc y; simp at this
            | cons x xs ih =>
              intro b hnia hnib hc
              cases b with
              | nil => have := hc x; simp at this
              | cons y ys =>
                have hx_in : x ∈ y :: ys := List.count_pos_iff.mp (by rw [← hc x]; simp)
                have hy_in : y ∈ x :: xs := List.count_pos_iff.mp (by rw [hc y]; simp)
                have hxy : x ≤ y := by
                  cases hx_in with
                  | head => exact Nat.le_refl _
                  | tail _ hm => exact (List.pairwise_cons.mp ((nonInc_iff_pairwise (y :: ys)).mp hnib)).1 x hm
                have hyx : y ≤ x := by
                  cases hy_in with
                  | head => exact Nat.le_refl _
                  | tail _ hm => exact (List.pairwise_cons.mp ((nonInc_iff_pairwise (x :: xs)).mp hnia)).1 y hm
                have hxy_eq : x = y := Nat.le_antisymm hxy hyx
                subst hxy_eq
                have hnia' : NonInc xs := by cases xs with | nil => trivial | cons _ _ => exact hnia.2
                have hnib' : NonInc ys := by cases ys with | nil => trivial | cons _ _ => exact hnib.2
                congr 1
                apply ih ys hnia' hnib'
                intro z
                have hz := hc z
                simp only [List.count_cons] at hz
                omega
          have hO_eq : l1.filter (fun z => z % 2 == 1) = l2.filter (fun z => z % 2 == 1) :=
            nonInc_eq_of_count _ _ (nonInc_filter _ hl1.1.1.1.1) (nonInc_filter _ hl2.1.1.1.1) hO_cnt
          rw [eq_odd_append_even_of_sep hl1.1.1.1.1 hgt1, eq_odd_append_even_of_sep hl2.1.1.1.1 hgt2,
              hO_eq, hE1, hE2, hrest_eq]
  omega

def N2List : List Int :=
  [-1, -2, -1, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1]

def N2Fn (j : Nat) : Int := N2List.getD j 0

theorem N2_conv_le_diff (n : Nat) (hn : n ≥ 21) :
    conv N2Fn (fun r => (eEven r : Int)) n ≤ (p_ou_ed_BW n : Int) - 2 * (p_ed_ou_BW n : Int) := by
  have hlb := p_ou_ed_BW_lb n (by omega)
  have hub := p_ed_ou_BW_ub n (by omega)
  have hconv_eq : conv N2Fn (fun r => (eEven r : Int)) n =
      sumInt (fun j => N2Fn j * (eEven (n - j) : Int)) 22 := by
    simp only [conv]
    have htail : ∀ k, k ≥ 22 → sumInt (fun j => N2Fn j * (eEven (n - j) : Int)) k =
        sumInt (fun j => N2Fn j * (eEven (n - j) : Int)) 22 := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ihk =>
        by_cases h22 : k = 21
        · subst h22; rfl
        · rw [sumInt, ihk (by omega)]
          have hz : N2Fn k = 0 := by
            simp only [N2Fn, N2List, List.getD_eq_getElem?_getD]
            rw [List.getElem?_eq_none (by simp; omega)]; rfl
          simp [hz]
    exact htail (n + 1) (by omega)
  rw [hconv_eq]
  have hp0 := pOdd_eq_eEven n
  have hp1 := pOdd_eq_eEven (n - 1)
  have hp6 := pOdd_eq_eEven (n - 6)
  have hp12 := pOdd_eq_eEven (n - 12)
  have hp20 := pOdd_eq_eEven (n - 20)
  have he2 := eEven_rec (n - 2)
  simp only [show n ≥ 1 by omega, show n - 1 ≥ 1 by omega, show n - 6 ≥ 1 by omega,
             show n - 12 ≥ 1 by omega, show n - 20 ≥ 1 by omega, show n - 2 ≥ 2 by omega,
             ↓reduceIte, Nat.sub_sub, Nat.reduceAdd] at hp0 hp1 hp6 hp12 hp20 he2
  simp only [sumInt, N2Fn, N2List, List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero]
  omega

/-! ### Inequality 2 Concrete Certificate (`K = 12, L = 25, U = 139, N = 165`) -/

def N2Init : List Int :=
  N2List ++ List.replicate 143 0

def ineq2Steps : List (Nat × Nat) :=
  [(2, 22), (3, 22), (5, 27), (7, 36), (9, 44), (11, 51),
   (13, 57), (15, 63), (17, 69), (19, 74), (21, 78), (23, 82)]

def S12List : List Int :=
  (ineq2Steps.map Prod.fst).foldl (fun p d => mulInvIntLoop 165 8 d p) N2Init

def a2Nat : List Nat := [1, 2, 3, 5, 5, 10, 9, 16, 17, 24, 29, 37, 45, 54, 68, 79, 99, 114, 140, 161, 195, 223, 267, 306, 360, 413, 481, 550, 636, 726, 832, 948, 1080, 1226, 1389, 1574, 1774, 2004, 2251, 2532, 2836, 3180, 3549, 3968, 4417, 4922, 5465, 6073, 6723, 7451, 8231, 9094, 10026, 11050, 12153, 13364, 14667, 16092, 17622, 19297, 21084, 23045, 25129, 27411, 29833, 32483, 35286, 38348, 41589, 45107, 48843, 52877, 57161, 61770, 66673, 71914, 77504, 83451, 89796, 96519, 103703, 111268, 119372, 127862, 136961, 146455, 156639, 167208, 178558, 190287, 202873, 215839, 229739, 244003, 259275, 274909, 291589, 308639, 326761, 345247, 364809, 384741, 405697, 427040, 449322, 471986, 495461, 519317, 543771, 568607, 593764, 619265, 644732, 670497, 695737, 721213, 745562, 770009, 792604, 815098, 834842, 854189, 869740, 884424, 894102, 902267, 903989, 903319, 894566, 882200, 859882, 832359, 792705, 745795, 684283, 612843, 523997, 421860, 299075, 158801]
def a2Int : List Int := a2Nat.map Int.ofNat ++ List.replicate 25 0
def a2Fn (j : Nat) : Nat := a2Nat.getD j 0

theorem ineq2_stepwise_ok : checkStepwisePosList 165 N2Init ineq2Steps = true := by decide +kernel
theorem ineq2_sweep_ok : checkSweepList 139 (applySweepList 2 25 S12List a2Int) = true := by decide +kernel

theorem ineq2_large (n : Nat) (hn : n > 139) : conv N2Fn (fun r => (eEven r : Int)) n > 0 := by
  let ds := ineq2Steps.map Prod.fst
  let gs : List (Nat → Int) :=
    (fun r => (eEven r : Int)) :: (List.range 12).map (fun i r => (pOddGe (2 * i + 3) r : Int))
  have hconv : conv N2Fn (fun r => (eEven r : Int)) n =
      conv (divSteps ds N2Fn) (fun r => (pOddGe 25 r : Int)) n := by
    have h0 := conv_divSteps ds gs N2Fn (by decide) (by
      intro i hi
      cases i with
      | zero =>
        refine ⟨by simp [ds, ineq2Steps], fun m => ?_⟩
        have hr := eEven_rec m
        simp only [ds, gs, ineq2Steps, List.map_cons, List.getElem_cons_zero,
                   List.getElem!_cons_zero, List.getElem!_cons_succ, List.range_succ_eq_map,
                   List.map_map, Nat.mul_zero, Nat.zero_add]
        split at hr <;> split <;> omega
      | succ i' =>
        have hi11 : i' < 11 := by simp [ds, ineq2Steps] at hi; omega
        have hds_i : ds[i' + 1]'hi = 2 * i' + 3 := by
          revert hi; revert i'; decide
        refine ⟨by omega, fun m => ?_⟩
        have hgi : ∀ r, gs[i' + 1]! r = (pOddGe (2 * i' + 3) r : Int) := fun r => by
          simp [gs, show i' < 12 by omega]
        have hgi1 : ∀ r, gs[i' + 2]! r = (pOddGe (2 * i' + 5) r : Int) := fun r => by
          simp [gs, show i' + 1 < 12 by omega]; rfl
        rw [hgi m, hgi1 m, hds_i]
        have hr := pOddGe_rec (2 * i' + 3) (by omega) m
        split
        · rw [hgi (m - (2 * i' + 3))]; simp_all
        · simp_all) n
    have hhead : gs.headD (fun _ => 0) = fun r => (eEven r : Int) := rfl
    have hlast : gs.getLastD (fun _ => 0) = fun r => (pOddGe 25 r : Int) := rfl
    rw [hhead, hlast] at h0
    exact h0
  rw [hconv]
  have hN2_len : N2List.length = 22 := rfl
  have hN2Init_len : N2Init.length = 165 := by decide +kernel
  have hN2_eq : ∀ j, j < 165 → N2Init.getD j 0 = N2Fn j := by
    intro j hj
    simp only [N2Init, N2Fn, List.getD_eq_getElem?_getD]
    by_cases h22 : j < N2List.length
    · rw [List.getElem?_append_left h22]
    · rw [List.getElem?_append_right (by omega)]
      rw [show N2List[j]? = none from List.getElem?_eq_none (by omega)]
      simp only [List.getElem?_replicate, Option.getD_none]
      split <;> rfl
  have hN2_ge22 : ∀ j, j ≥ 22 → N2Fn j ≥ 0 := by
    intro j hj
    simp only [N2Fn, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]; decide
  have hS12_pos : ∀ j, j ≥ 82 → divSteps ds N2Fn j > 0 :=
    stepwise_pos_list_sound 165 (by omega) ineq2Steps N2Init N2Fn 22
      hN2Init_len hN2_eq hN2_ge22 (by decide) (by decide) ineq2_stepwise_ok (by decide)
  have hS12_list := foldl_mulInvIntLoop_eq_divSteps 165 (by omega) ds N2Init N2Fn
    hN2Init_len (by decide) hN2_eq
  have ha2_len : a2Nat.length = 140 := by decide +kernel
  have ha2Int_len : a2Int.length = 165 := by decide +kernel
  have ha2_eq : ∀ j, j < 165 → a2Int.getD j 0 = (a2Fn j : Int) := by
    intro j hj
    simp only [a2Int, a2Fn, List.getD_eq_getElem?_getD]
    by_cases h140 : j < a2Nat.length
    · rw [List.getElem?_append_left (by simp; exact h140), List.getElem?_map]
      have : a2Nat[j]? = some (a2Nat[j]'h140) := List.getElem?_eq_getElem h140
      rw [this]; rfl
    · rw [List.getElem?_append_right (by simp; omega)]
      rw [show a2Nat[j]? = none from List.getElem?_eq_none (by omega)]
      simp only [List.getElem?_replicate, Option.getD_none]
      split <;> rfl
  have ha2_supp : ∀ j, j > 139 → a2Fn j = 0 := by
    intro j hj
    simp only [a2Fn, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]; rfl
  have hsw := checkSweepList_sound 2 25 139 165 (by omega) S12List a2Int (divSteps ds N2Fn) a2Fn
    hS12_list.1 ha2Int_len (by omega) hS12_list.2 ha2_eq ha2_supp
    (fun j hj => hS12_pos j (by omega)) ineq2_sweep_ok
  apply conv_pos_of_sweep 2 25 139 (divSteps ds N2Fn) (fun r => (pOddGe 25 r : Int)) a2Fn
    (by decide) (fun r => Int.natCast_nonneg _)
    (fun r hr => by
      have hst := pOddGe_le_step 25 (by decide) (by omega) r hr
      by_cases h2 : r ≥ 2 <;> by_cases h25 : r ≥ 25 <;> simp only [h2, h25, ↓reduceIte] at hst ⊢ <;> omega)
    ha2_supp _ (fun _ => rfl) hsw.1 hsw.2 n hn

def eEvenParts (N : Nat) : List Nat :=
  2 :: (List.range ((N - 1) / 2)).map (fun i => 2 * i + 3)

def dpEEven (N : Nat) : List Nat :=
  (eEvenParts N).foldl (fun acc d => mulInvLoop (N + 1) 8 d acc) (1 :: List.replicate N 0)

theorem dpEEven_correct (N : Nat) (hN : N < 256) (hN2 : N ≥ 3) (i : Nat) (hi : i ≤ N) :
    (dpEEven N).getD i 0 = eEven i := by
  let predK (k : Nat) (l : List Nat) : Bool :=
    l.all (fun x => decide (x % 2 = 1 ∧ x ≤ 2 * k + 1)) && decide (l.count 1 % 2 = 0)
  have h0 : (mulInvLoop (N + 1) 8 2 (1 :: List.replicate N 0)).length = N + 1 ∧
      ∀ j, j ≤ N → (mulInvLoop (N + 1) 8 2 (1 :: List.replicate N 0)).getD j 0 =
        ((allPartitions j).filter (predK 0)).length := by
    refine ⟨by rw [length_mulInvLoop]; simp, ?_⟩
    apply eq_of_step_rec 2 (by omega) N
      (fun j => (mulInvLoop (N + 1) 8 2 (1 :: List.replicate N 0)).getD j 0)
      (fun j => ((allPartitions j).filter (predK 0)).length)
      (fun j => (1 :: List.replicate N 0).getD j 0)
    · intro j hj
      exact getD_mulInvLoop_rec (N + 1) 2 (by omega) (by omega) (1 :: List.replicate N 0) (by simp) j (by omega)
    · intro j hj
      have hcnt : ∀ m, ((allPartitions m).filter (predK 0)).length = if m % 2 = 0 then 1 else 0 := by
        intro m
        by_cases hm : m % 2 = 0
        · simp only [hm, ↓reduceIte]
          have hmem : List.replicate m 1 ∈ (allPartitions m).filter (predK 0) := by
            rw [List.mem_filter, mem_allPartitions]
            refine ⟨⟨by
              have aux : ∀ r, NonInc (List.replicate r 1) := by
                intro r; induction r with | zero => trivial | succ r ihr =>
                  cases r with | zero => trivial | succ _ => exact ⟨Nat.le_refl 1, ihr⟩
              exact aux m,
              fun x hx => by have := List.eq_of_mem_replicate hx; omega,
              by rw [sum_replicate]; omega⟩, ?_⟩
            simp only [predK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.count_replicate_self]
            exact ⟨fun x hx => by have := List.eq_of_mem_replicate hx; omega, hm⟩
          have huniq : ∀ l ∈ (allPartitions m).filter (predK 0), l = List.replicate m 1 := by
            intro l hl
            simp only [List.mem_filter, mem_allPartitions, IsPartition, predK, Bool.and_eq_true,
                       List.all_eq_true, decide_eq_true_eq] at hl
            have hall1 : ∀ x ∈ l, x = 1 := fun x hx => by have := hl.1.2.1 x hx; have := (hl.2.1 x hx).2; omega
            have hlen : l.length = m := by
              have hsum : l.sum = l.length := by
                clear hl
                induction l with
                | nil => rfl
                | cons a as ih =>
                  have ha := hall1 a (List.Mem.head _)
                  simp [ha, ih (fun x hx => hall1 x (List.Mem.tail _ hx))]; omega
              omega
            rw [← hlen]
            clear hlen hl
            induction l with
            | nil => rfl
            | cons a as ih =>
              have ha := hall1 a (List.Mem.head _)
              rw [ha, List.length_cons, List.replicate_succ]; congr 1; exact ih (fun x hx => hall1 x (List.Mem.tail _ hx))
          have heq : (allPartitions m).filter (predK 0) = [List.replicate m 1] := by
            have hnd := (nodup_allPartitions m).filter (predK 0)
            cases hf : (allPartitions m).filter (predK 0) with
            | nil => rw [hf] at hmem; exact nomatch hmem
            | cons a as =>
              rw [hf] at hnd huniq
              have ha : a = List.replicate m 1 := huniq a (List.Mem.head _)
              subst ha
              cases as with
              | nil => rfl
              | cons b bs =>
                have hb : b = List.replicate m 1 := huniq b (List.Mem.tail _ (List.Mem.head _))
                rw [List.pairwise_cons] at hnd
                exact False.elim (hnd.1 b (List.Mem.head _) hb.symm)
          rw [heq]; rfl
        · simp only [hm, ↓reduceIte]
          apply List.length_eq_zero_iff.mpr
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro l hl
          simp only [List.mem_filter, mem_allPartitions, IsPartition, predK, Bool.and_eq_true,
                     List.all_eq_true, decide_eq_true_eq] at hl
          have hall1 : ∀ x ∈ l, x = 1 := fun x hx => by have := hl.1.2.1 x hx; have := (hl.2.1 x hx).2; omega
          have hsum_eq_cnt : l.sum = l.count 1 := by
            clear hl
            induction l with
            | nil => rfl
            | cons a as ih =>
              have ha := hall1 a (List.Mem.head _)
              simp [ha, ih (fun x hx => hall1 x (List.Mem.tail _ hx))]; omega
          omega
      cases j with
      | zero => simp [hcnt 0]
      | succ j' =>
        simp only [List.getD_cons_succ]
        have hget0 : (List.replicate N 0).getD j' 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, show j' < N by omega]
        rw [hget0, Nat.add_zero, hcnt (j' + 1)]
        by_cases h2 : j' + 1 ≥ 2
        · simp only [h2, ↓reduceIte, hcnt (j' + 1 - 2)]
          by_cases hm : (j' + 1) % 2 = 0 <;> simp [hm] <;> omega
        · have hj0 : j' = 0 := by omega
          subst hj0; simp
  have hloop : ∀ k,
      (((List.range k).map (fun r => 2 * r + 3)).foldl (fun acc d => mulInvLoop (N + 1) 8 d acc)
        (mulInvLoop (N + 1) 8 2 (1 :: List.replicate N 0))).length = N + 1 ∧
      ∀ j, j ≤ N →
        (((List.range k).map (fun r => 2 * r + 3)).foldl (fun acc d => mulInvLoop (N + 1) 8 d acc)
          (mulInvLoop (N + 1) 8 2 (1 :: List.replicate N 0))).getD j 0 =
        ((allPartitions j).filter (predK k)).length := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by rw [length_mulInvLoop, ih.1], ?_⟩
      apply eq_of_step_rec (2 * k + 3) (by omega) N
        (fun j => (mulInvLoop (N + 1) 8 (2 * k + 3) _).getD j 0)
        (fun j => ((allPartitions j).filter (predK (k + 1))).length)
        (fun j => ((allPartitions j).filter (predK k)).length)
      · intro j hj
        rw [getD_mulInvLoop_rec (N + 1) (2 * k + 3) (by omega) (by omega) _ ih.1 j (by omega), ih.2 j hj]
      · intro j _
        rw [length_filter_split ((allPartitions j).filter (predK (k + 1))) (fun l => decide (2 * k + 3 ∈ l))]
        congr 1
        · split
          · next hge =>
            apply length_eq_of_bij
              (((nodup_allPartitions j).filter _).filter _)
              ((nodup_allPartitions (j - (2 * k + 3))).filter _)
              (fun l => l.erase (2 * k + 3)) (fun l => insertDesc (2 * k + 3) l)
            · intro l hl
              simp only [List.mem_filter, mem_allPartitions, IsPartition, predK, Bool.and_eq_true,
                         List.all_eq_true, decide_eq_true_eq] at hl ⊢
              rcases hl with ⟨⟨⟨hni, hpos, hsum⟩, hall, hev⟩, hmem⟩
              refine ⟨⟨⟨nonInc_erase _ hni, fun x hx => hpos x (List.mem_of_mem_erase hx),
                        by have := sum_erase_of_mem hmem; omega⟩,
                       fun x hx => hall x (List.mem_of_mem_erase hx),
                       by rw [count_erase_ne_self (by omega)]; exact hev⟩,
                      insertDesc_erase_of_mem hni hmem⟩
            · intro l hl
              simp only [List.mem_filter, mem_allPartitions, IsPartition, predK, Bool.and_eq_true,
                         List.all_eq_true, decide_eq_true_eq] at hl ⊢
              rcases hl with ⟨⟨hni, hpos, hsum⟩, hall, hev⟩
              refine ⟨⟨⟨⟨nonInc_insertDesc _ hni,
                         fun x hx => by rw [mem_insertDesc] at hx; rcases hx with rfl | hx'; omega; exact hpos x hx',
                         by rw [sum_insertDesc, hsum]; omega⟩,
                        fun x hx => by rw [mem_insertDesc] at hx; rcases hx with rfl | hx'; exact ⟨by omega, by omega⟩; exact hall x hx',
                        by rw [count_insertDesc]; simp [show ¬ (2 * k + 3 = 1) by omega]; exact hev⟩,
                       (mem_insertDesc _ l _).mpr (Or.inl rfl)⟩,
                      erase_insertDesc _ l hni⟩
          · next hlt =>
            have hempty : (((allPartitions j).filter (predK (k + 1))).filter (fun l => decide (2 * k + 3 ∈ l))) = [] := by
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro l hl
              simp only [List.mem_filter, mem_allPartitions, IsPartition, decide_eq_true_eq] at hl
              have := le_sum_of_mem hl.2; omega
            rw [hempty]; rfl
        · congr 1
          rw [List.filter_filter]
          apply List.filter_congr
          intro l _
          apply Bool.eq_iff_iff.mpr
          simp only [predK, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
                     decide_eq_false_iff_not, decide_eq_true_eq]
          constructor
          · rintro ⟨hnot, hall, hev⟩
            refine ⟨fun x hx => ⟨(hall x hx).1, ?_⟩, hev⟩
            have h1 := (hall x hx).1; have h2 := (hall x hx).2
            have hne : x ≠ 2 * k + 3 := fun h => hnot (h ▸ hx)
            omega
          · rintro ⟨hall, hev⟩
            exact ⟨fun hm => by have := (hall (2 * k + 3) hm).2; omega,
                   fun x hx => ⟨(hall x hx).1, by have := (hall x hx).2; omega⟩, hev⟩
  simp only [dpEEven, eEvenParts, List.foldl_cons]
  rw [(hloop ((N - 1) / 2)).2 i hi]
  simp only [eEven, eEvenList]
  congr 1
  apply List.filter_congr
  intro l hl
  have hsum := ((mem_allPartitions i l).mp hl).2.2
  apply Bool.eq_iff_iff.mpr
  simp only [predK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hall, hev⟩; exact ⟨fun x hx => (hall x hx).1, hev⟩
  · rintro ⟨hall, hev⟩
    refine ⟨fun x hx => ⟨hall x hx, ?_⟩, hev⟩
    have hle := le_sum_of_mem hx
    have hodd := hall x hx
    omega

def checkIneq2_small : Bool :=
  let a := dpSep 107 false false true 1 false
  let b := dpSep 107 true true false 1 false
  decide (a.getD 23 0 = 266 ∧ b.getD 23 0 = 132 ∧ a.getD 24 0 = 320 ∧ b.getD 24 0 = 161) &&
  (List.range 83).all (fun i =>
    let n := i + 25
    decide (a.getD n 0 > 2 * b.getD n 0))

def checkIneq2_mid : Bool :=
  let et := dpEEven 139
  (List.range 32).all (fun i =>
    let n := i + 108
    let val : Int := (List.range 22).foldl (fun acc j => acc + N2Fn j * (et.getD (n - j) 0 : Int)) 0
    decide (val > 0))

theorem ineq2_small_ok : checkIneq2_small = true := by decide +kernel
theorem ineq2_mid_ok : checkIneq2_mid = true := by decide +kernel

/-- Published examples from `source.json` for Convention (BW) (`n = 23` and boundary `n = 24`). -/
theorem check_convBW_n23 : p_ou_ed_BW 23 = 266 ∧ p_ed_ou_BW 23 = 132 := by
  have hok := ineq2_small_ok
  simp only [checkIneq2_small, Bool.and_eq_true, decide_eq_true_eq] at hok
  have ha := dpSep_correct 107 (by omega) false false true 1 (by omega) (by omega) false 23 (by omega)
  have hb := dpSep_correct 107 (by omega) true true false 1 (by omega) (by omega) false 23 (by omega)
  exact ⟨ha.symm.trans hok.1.1, hb.symm.trans hok.1.2.1⟩

theorem check_convBW_n24 : p_ou_ed_BW 24 = 320 ∧ p_ed_ou_BW 24 = 161 := by
  have hok := ineq2_small_ok
  simp only [checkIneq2_small, Bool.and_eq_true, decide_eq_true_eq] at hok
  have ha := dpSep_correct 107 (by omega) false false true 1 (by omega) (by omega) false 24 (by omega)
  have hb := dpSep_correct 107 (by omega) true true false 1 (by omega) (by omega) false 24 (by omega)
  exact ⟨ha.symm.trans hok.1.2.2.1, hb.symm.trans hok.1.2.2.2⟩

/-- COMPLETE PROOF OF PART 2 OF CONJECTURE 10.3! -/
theorem ineq2_proved :
    p_ou_ed_BW 23 > 2 * p_ed_ou_BW 23 ∧
    ∀ n : Nat, n ≥ 25 → p_ou_ed_BW n > 2 * p_ed_ou_BW n := by
  refine ⟨by have ⟨h1, h2⟩ := check_convBW_n23; omega, ?_⟩
  intro n hn
  by_cases h107 : n ≤ 107
  · have hok := ineq2_small_ok
    simp only [checkIneq2_small, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
    have hn_res := hok.2 (n - 25) (List.mem_range.mpr (by omega))
    have hneq : n - 25 + 25 = n := by omega
    rw [hneq] at hn_res
    rw [dpSep_correct 107 (by omega) false false true 1 (by omega) (by omega) false n (by omega)] at hn_res
    rw [dpSep_correct 107 (by omega) true true false 1 (by omega) (by omega) false n (by omega)] at hn_res
    exact hn_res
  · by_cases h139 : n ≤ 139
    · have hok := ineq2_mid_ok
      simp only [checkIneq2_mid, List.all_eq_true, decide_eq_true_eq] at hok
      have hn_res := hok (n - 108) (List.mem_range.mpr (by omega))
      have hneq : n - 108 + 108 = n := by omega
      rw [hneq, foldl_range_eq_sumInt] at hn_res
      have hconv_eq : sumInt (fun j => N2Fn j * ((dpEEven 139).getD (n - j) 0 : Int)) 22 =
          conv N2Fn (fun r => (eEven r : Int)) n := by
        have h1 : sumInt (fun j => N2Fn j * ((dpEEven 139).getD (n - j) 0 : Int)) 22 =
            sumInt (fun j => N2Fn j * (eEven (n - j) : Int)) 22 := by
          apply sumInt_congr; intro j hj
          rw [dpEEven_correct 139 (by omega) (by omega) (n - j) (by omega)]
        rw [h1]
        symm
        simp only [conv]
        have htail : ∀ k, k ≥ 22 → sumInt (fun j => N2Fn j * (eEven (n - j) : Int)) k =
            sumInt (fun j => N2Fn j * (eEven (n - j) : Int)) 22 := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ihk =>
            by_cases h22 : k = 21
            · subst h22; rfl
            · rw [sumInt, ihk (by omega)]
              have hz : N2Fn k = 0 := by
                simp only [N2Fn, N2List, List.getD_eq_getElem?_getD]
                rw [List.getElem?_eq_none (by simp; omega)]; rfl
              simp [hz]
        exact htail (n + 1) (by omega)
      rw [hconv_eq] at hn_res
      have hdiff := N2_conv_le_diff n (by omega)
      omega
    · have hpos := ineq2_large n (by omega)
      have hdiff := N2_conv_le_diff n (by omega)
      omega

end PartitionParityProof

theorem result : Conjecture10_3 :=
  ⟨PartitionParityProof.ineq1_proved, PartitionParityProof.ineq2_proved⟩

#print axioms result
