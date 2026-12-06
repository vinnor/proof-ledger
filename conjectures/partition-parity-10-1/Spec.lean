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
