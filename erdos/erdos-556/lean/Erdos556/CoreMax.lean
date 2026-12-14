import Erdos556.Foundation

namespace Erdos556.Core

abbrev Mask (m : Nat) := Fin m → Bool

variable {m : Nat}

def join (S T : Mask m) : Mask m := fun i => S i || T i

def Apart (S T : Mask m) : Prop := ∀ i, S i = true → T i = false

def size (S : Mask m) : Nat := (List.finRange m).countP S

/-- Each non-loop pair is tested in its increasing orientation only. -/
def edges (c : Coloring m) (r : Color) : List (Fin m × Fin m) :=
  ((List.finRange m).flatMap fun i =>
    (List.finRange m).map fun j => (i, j)).filter
      fun p => decide (p.1 < p.2 ∧ c.color p.1 p.2 = r)

def inside (S : Mask m) (p : Fin m × Fin m) : Bool := S p.1 && S p.2

def across (S T : Mask m) (p : Fin m × Fin m) : Bool :=
  (S p.1 && T p.2) || (T p.1 && S p.2)

def e (c : Coloring m) (r : Color) (S : Mask m) : Nat :=
  (edges c r).countP (inside S)

def cut (c : Coloring m) (r : Color) (S T : Mask m) : Nat :=
  (edges c r).countP (across S T)

def phi (c : Coloring m) (r : Color) (k : Nat) (S : Mask m) : Int :=
  (e c r S : Int) - (↑(k * size S) : Int)

def Bip (c : Coloring m) (r : Color) (S : Mask m) : Prop :=
  ∃ side : Mask m, ∀ i j, i ≠ j → S i = true → S j = true →
    c.color i j = r → side i ≠ side j

structure Optimal (c : Coloring m) (r : Color) (k : Nat)
    (P : Mask m → Prop) (B : Mask m) : Prop where
  ok : P B
  best : ∀ X, P X → phi c r k X ≤ phi c r k B
  least : ∀ X, P X → phi c r k X = phi c r k B → size B ≤ size X

theorem size_join {S T : Mask m} (h : Apart S T) :
    size (join S T) = size S + size T := by
  unfold size
  induction List.finRange m with
  | nil => rfl
  | cons i l ih =>
    have point : (if join S T i then 1 else 0 : Nat) =
        (if S i then 1 else 0) + (if T i then 1 else 0) := by
      have ni := h i
      unfold join
      cases hs : S i <;> cases ht : T i <;> simp_all
    simp only [List.countP_cons, point]
    omega

/-- Pointwise decomposition, valid even before filtering the edge list. -/
private theorem split_indicator {S T : Mask m} (h : Apart S T) (p : Fin m × Fin m) :
    (if inside (join S T) p then 1 else 0 : Nat) =
      (if inside S p then 1 else 0) + (if inside T p then 1 else 0) +
      (if across S T p then 1 else 0) := by
  have ha := h p.1
  have hb := h p.2
  unfold inside join across
  cases sa : S p.1 <;> cases sb : S p.2 <;>
    cases ta : T p.1 <;> cases tb : T p.2 <;> simp_all

theorem e_join (c : Coloring m) (r : Color) {S T : Mask m} (h : Apart S T) :
    e c r (join S T) = e c r S + e c r T + cut c r S T := by
  unfold e cut
  induction edges c r with
  | nil => rfl
  | cons p l ih =>
    simp only [List.countP_cons, split_indicator h p]
    omega

variable {c : Coloring m} {r : Color} {k : Nat}

/-- The change on adjoining X includes all edges of the cut, exactly once. -/
private theorem gain {A X : Mask m} (h : Apart A X) :
    phi c r k (join A X) = phi c r k A + ↑(e c r X + cut c r A X) - ↑(k * size X) := by
  unfold phi
  rw [size_join h, Nat.mul_add, e_join c r h]
  omega

theorem extension {P : Mask m → Prop} {B X : Mask m}
    (opt : Optimal c r k P B) (h : Apart B X) (ok : P (join B X)) :
    e c r X + cut c r B X ≤ k * size X := by
  have cmp := opt.best _ ok
  rw [gain h] at cmp
  omega

private theorem strict_of_smaller {P : Mask m → Prop} {B A : Mask m}
    (opt : Optimal c r k P B) (ok : P A) (sm : size A < size B) :
    phi c r k A < phi c r k B := by
  have le := opt.best _ ok
  have ne : phi c r k A ≠ phi c r k B := fun eq => Nat.not_le_of_gt sm (opt.least _ ok eq)
  omega

theorem bip_deletion {A X : Mask m} (opt : Optimal c r k (Bip c r) (join A X))
    (h : Apart A X) (pos : 0 < size X) :
    k * size X < e c r X + cut c r A X := by
  have ok : Bip c r A := by
    obtain ⟨side, good⟩ := opt.ok
    refine ⟨side, fun i j ne ai aj col => good i j ne ?_ ?_ col⟩
    · simp [join, ai]
    · simp [join, aj]
  have cmp := strict_of_smaller opt ok (by rw [size_join h]; omega)
  rw [gain h] at cmp
  omega

/-- Minimization over any inhabited predicate by descent of a natural rank. -/
private theorem minimum {α : Type} (P : α → Prop) (rank : α → Nat) (x : α) (hx : P x) :
    ∃ y, P y ∧ ∀ z, P z → rank y ≤ rank z := by
  generalize heq : rank x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases h : ∃ y, P y ∧ rank y < rank x
    · obtain ⟨y, hy, lt⟩ := h
      exact ih (rank y) (by omega) y hy rfl
    · refine ⟨x, hx, fun z hz => Nat.le_of_not_gt ?_⟩
      exact fun lt => h ⟨z, hz, lt⟩

/-- Minimize the gap below the total edge count, then minimize size
within that level. No decidability assumption on the predicate is needed. -/
private theorem optimize (c : Coloring m) (r : Color) (k : Nat)
    (P : Mask m → Prop) (x : Mask m) (hx : P x) :
    ∃ B, Optimal c r k P B := by
  let gap := fun S => (edges c r).length - e c r S + k * size S
  have relate (S : Mask m) : (gap S : Int) + phi c r k S = ↑(edges c r).length := by
    have bound : e c r S ≤ (edges c r).length := List.countP_le_length
    unfold gap phi
    omega
  obtain ⟨Y, hy, low⟩ := minimum P gap x hx
  obtain ⟨B, ⟨hb, eq⟩, small⟩ :=
    minimum (fun S => P S ∧ gap S = gap Y) size Y ⟨hy, rfl⟩
  have rb := relate B
  refine ⟨B, hb, ?_, ?_⟩
  · intro X ok
    have rx := relate X
    have cmp := low X ok
    omega
  · intro X ok tie
    have rx := relate X
    exact small X ⟨ok, by omega⟩

theorem bip_core (c : Coloring m) (r : Color) (k : Nat) :
    ∃ B, Optimal c r k (Bip c r) B ∧ (0 < size B → k * size B < e c r B) := by
  let Z : Mask m := fun _ => false
  have ok : Bip c r Z := ⟨Z, fun _ _ _ h => Bool.noConfusion h⟩
  obtain ⟨B, opt⟩ := optimize c r k (Bip c r) Z ok
  refine ⟨B, opt, fun pos => ?_⟩
  have sz : size Z = 0 := List.countP_eq_zero.mpr (by simp [Z])
  have ez : e c r Z = 0 := List.countP_eq_zero.mpr (by simp [inside, Z])
  have cmp := strict_of_smaller opt ok (by omega)
  unfold phi at cmp
  rw [sz, ez, Nat.mul_zero] at cmp
  omega

end Erdos556.Core
