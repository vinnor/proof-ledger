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
