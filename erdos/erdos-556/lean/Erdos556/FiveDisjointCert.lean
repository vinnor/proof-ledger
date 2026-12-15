import Erdos556.Spec
import Lean.Elab.Tactic.Basic

/-!
# A monochromatic pentagon among the chords of a nonagon

The proof generator below uses only ordinary Boolean case analysis. It
emits a tree of applications of `branch`, with a `witness` at every leaf.
The tree search is not trusted: each leaf needs its own legal pentagon
and five equalities proved from hypotheses in scope on that path.
-/

namespace Erdos556.FiveDisjoint

abbrev I := Fin 9
abbrev Edge := I → I → Bool

def legalPair (x y : I) : Prop :=
  (x.val + 1) % 9 ≠ y.val ∧ (y.val + 1) % 9 ≠ x.val

def valid (a b c d f : I) : Prop :=
  [a,b,c,d,f].Nodup ∧ legalPair a b ∧ legalPair b c ∧
    legalPair c d ∧ legalPair d f ∧ legalPair f a

instance (x y : I) : Decidable (legalPair x y) := by
  unfold legalPair
  infer_instance

instance (a b c d f : I) : Decidable (valid a b c d f) := by
  unfold valid
  infer_instance

private def Win (e : Edge) : Prop :=
  ∃ a b c d f, valid a b c d f ∧ e a b = e b c ∧
    e a b = e c d ∧ e a b = e d f ∧ e a b = e f a

private theorem witness (e : Edge) (a b c d f : I) (k : Bool)
    (v : decide (valid a b c d f) = true)
    (ab : e a b = k) (bc : e b c = k) (cd : e c d = k)
    (df : e d f = k) (fa : e f a = k) : Win e :=
  ⟨a,b,c,d,f,of_decide_eq_true v,ab.trans bc.symm,ab.trans cd.symm,
    ab.trans df.symm,ab.trans fa.symm⟩

private theorem orient (e : Edge) (s : ∀ x y, e x y = e y x)
    (a b : I) (k : Bool) (h : e b a = k) : e a b = k :=
  (s a b).trans h

-- Name the two classes by agreement or disagreement with chord (0,2).
private theorem branch (e : Edge) (x y : I)
    (l : e x y = e 0 2 → Win e)
    (r : e x y = (!(e 0 2)) → Win e) : Win e := by
  by_cases h : e x y = e 0 2
  · exact l h
  · apply r
    revert h
    cases e x y <;> cases e 0 2 <;> decide

private def label (i : Nat) : I := ⟨i % 9, Nat.mod_lt _ (by decide)⟩

/-! ## Untrusted proof search

Use one bit per unordered edge, in the upper half of a nine-by-nine grid.
Only chords appear. Cyclic starts and traversal direction are removed by
choosing a least first vertex and putting the smaller neighbor second.
-/

open Lean Elab Tactic

private def index (x y : Nat) := 9 * min x y + max x y

private structure Row where
  vertices : Array Nat
  mask : Nat
  deriving Inhabited

private def chord (x y : Nat) : Bool :=
  x != y && (x+1)%9 != y && (y+1)%9 != x

private def candidates : Array Row := Id.run do
  let mut rows := #[]
  for a in [:9] do
    for b in [a+1:9] do
      if !chord a b then continue
      for c in [a+1:9] do
        if !chord b c then continue
        for d in [a+1:9] do
          if b == d || !chord c d then continue
          for f in [b+1:9] do
            if f == c || !chord d f || !chord f a then continue
            let m := 2 ^ index a b ||| 2 ^ index b c ||| 2 ^ index c d |||
              2 ^ index d f ||| 2 ^ index f a
            rows := rows.push ⟨#[a,b,c,d,f], m⟩
  return rows

private inductive Tree where
  | leaf (row : Row) (same : Bool)
  | cut (edge : Nat) (yes no : Tree)
  deriving Inhabited

-- The returned mask records which previous decisions the proof actually
-- used. If a subtree does not use the current decision, keep it alone.
private def search (rows : Array Row) (yes no : Nat) :
    Nat → Except String (Tree × Nat)
  | 0 => .error "exhausted chord depth"
  | fuel+1 => do
    let mut live := #[]
    let mut scores := Array.replicate 81 0
    let mut unit := 0
    for row in rows do
      let a := row.mask &&& yes
      let b := row.mask &&& no
      if a != 0 && b != 0 then continue
      let free := row.mask ^^^ (a ||| b)
      if free == 0 then return (.leaf row (a != 0), row.mask)
      live := live.push row
      if free &&& (free-1) == 0 then
        unit := free
      else if unit == 0 then
        -- A row with fewer remaining edges has greater weight.
        let mut m := free
        let mut edges := #[]
        for _ in [:5] do
          if m == 0 then break
          let bit := m ^^^ (m &&& (m-1))
          edges := edges.push bit.log2
          m := m - bit
        for i in edges do
          scores := scores.modify i (· + 2 ^ (5 - edges.size))
    if live.isEmpty then throw "uncovered branch"
    let mut i := unit.log2
    if unit == 0 then
      for j in [:81] do
        if scores[j]! > scores[i]! then i := j
    let bit := 2 ^ i
    let (l,lm) ← search live (yes ||| bit) no fuel
    if lm &&& bit == 0 then return (l,lm)
    let (r,rm) ← search live yes (no ||| bit) fuel
    if rm &&& bit == 0 then return (r,rm)
    return (.cut i l r, (lm ||| rm) ^^^ bit)

private def lab (n : Nat) : Expr := mkApp (mkConst ``label) (mkNatLit n)

-- Depths identify the proof variables introduced by branch. Chord 02
-- uses reflexivity instead. No assignment is accepted as evidence.
private def emit (e s : Expr) (depth : Nat) (levels : Array Nat) : Tree → Expr
  | .leaf row same =>
    let base := mkApp2 e (lab 0) (lab 2)
    let k := if same then base else mkApp (mkConst ``Bool.not) base
    let v := row.vertices
    let sides := v.mapIdx fun j x =>
      let y := v[(j+1)%5]!
      let i := index x y
      let h := if i == 2 then
          mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) base
        else mkBVar (depth - levels[i]! - 1)
      if x < y then h else mkApp6 (mkConst ``orient) e s (lab x) (lab y) k h
    let check := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
    mkAppN (mkConst ``witness) (#[e] ++ v.map lab ++ #[k,check] ++ sides)
  | .cut i l r =>
    let x := lab (i / 9)
    let y := lab (i % 9)
    let base := mkApp2 e (lab 0) (lab 2)
    let ty := mkApp2 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) (mkApp2 e x y)
    let next := levels.set! i depth
    mkApp5 (mkConst ``branch) e x y
      (mkLambda `h .default (mkApp ty base) (emit e s (depth+1) next l))
      (mkLambda `h .default (mkApp ty (mkApp (mkConst ``Bool.not) base))
        (emit e s (depth+1) next r))

private def census : Nat × Nat × Nat := Id.run do
  let mut pairs := 0
  let mut usable := 0
  for x in [:9] do
    for y in [x+1:9] do
      pairs := pairs + 1
      if chord x y then usable := usable + 1
  return (pairs, pairs-usable, usable)

private def leaves : Tree → Nat
  | .leaf _ _ => 1
  | .cut _ l r => leaves l + leaves r

elab "proveChordPentagon " e:ident s:ident : tactic => withMainContext do
  let edge ← Term.elabTerm e none
  let sym ← Term.elabTerm s none
  unless census == (36,9,27) && candidates.size == 306 do
    throwError "unexpected chord or pentagon count"
  let .ok (tree, used) := search candidates 4 0 27
    | throwError "pentagon search failed"
  unless used == 4 && leaves tree == 7363 do
    throwError "unexpected proof tree"
  closeMainGoal `proveChordPentagon (emit edge sym 0 (Array.replicate 81 0) tree)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem boolCycle (e : Edge) (s : ∀ x y, e x y = e y x) :
    ∃ a b c d f, valid a b c d f ∧ e a b = e b c ∧
      e a b = e c d ∧ e a b = e d f ∧ e a b = e f a := by
  proveChordPentagon e s

end Erdos556.FiveDisjoint
