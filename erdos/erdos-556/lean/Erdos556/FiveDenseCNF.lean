import Erdos556.FiveDenseNorm
import Erdos556.FiveFinish
import Std.Sat.CNF

/-! Sound typed clauses for the one-colour C₅ search.
Labels of numeric variables are interpreted, not trusted as injective.
No external formula or solver answer forms part of a mathematical premise. -/
namespace Erdos556.FiveDense
open Std.Sat Finset SimpleGraph

abbrev Pair := V × V

/-- Edge bits, agreement through columns less than a cutoff, and lower
thresholds on the number of missing edges in a block. -/
inductive Wire
| edge (p : Pair)
| pref (i j : V) (stop : Nat)
| load (block : List Pair) (threshold : Nat)
deriving DecidableEq

abbrev Clause := CNF.Clause Wire

def missing (c : Coloring 17) (r : Color) (L : List Pair) : Nat :=
  (L.filter fun p => decide (c.color p.1 p.2 ≠ r)).length

def agree (c : Coloring 17) (r : Color) (i j : V) (stop : Nat) : Prop :=
  ∀ k : V, k.val < stop → k ≠ i → k ≠ j → (c.color i k = r ↔ c.color j k = r)

instance (c : Coloring 17) (r : Color) (i j : V) (stop : Nat) :
    Decidable (agree c r i j stop) := by unfold agree; infer_instance

def assign (c : Coloring 17) (r : Color) : Wire → Bool
  | .edge (a,b) => decide (c.color a b = r)
  | .pref i j k => decide (agree c r i j k)
  | .load L t => decide (t ≤ missing c r L)

def edge (a b : V) : Wire := if a ≤ b then .edge (a,b) else .edge (b,a)

variable (c : Coloring 17) (r : Color)

@[simp] theorem assign_edge (a b : V) : assign c r (edge a b) = decide (c.color a b = r) := by
  unfold edge
  split
  · rfl
  · simp [assign,c.symmetric b a]

private theorem miss_bound (norm : Normal c r) (L : List Pair)
    (nd : L.Nodup) (upper : ∀ p ∈ L, p.1 < p.2) : missing c r L ≤ 90 := by
  let G := c.colourGraph r
  let U := (univ : Finset Pair).filter (fun p => p.1 < p.2)
  let E := U.filter (fun p => c.color p.1 p.2 = r)
  let D := (univ : Finset Pair).filter (fun p => G.Adj p.1 p.2)
  have directed : 2 * #G.edgeFinset = #D := by
    rw [two_mul_card_edgeFinset]
  let R := (D.filter (fun p => p.1 < p.2))
  let S := (D.filter (fun p => ¬ p.1 < p.2))
  have reverse : #R = #S := by
    apply card_equiv (Equiv.prodComm V V)
    rintro ⟨x,y⟩
    simp only [R,S,D,mem_filter,mem_univ,true_and,Equiv.prodComm_apply]
    exact ⟨fun h => ⟨h.1.symm,not_lt_of_ge h.2.le⟩,
      fun h => ⟨h.1.symm,lt_of_le_of_ne (le_of_not_gt h.2) h.1.ne.symm⟩⟩
  have same : E = R := by
    ext ⟨x,y⟩
    simp only [E,U,R,D,mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨⟨ne_of_lt h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  have ec : 46 ≤ #E := by
    have lg : 46 ≤ #G.edgeFinset := norm.1
    have dc : #R + #S = #D := card_filter_add_card_filter_not _
    rw [same]
    omega
  have cu : #U = 136 := by decide +kernel
  let M := U.filter (fun p => ¬c.color p.1 p.2 = r)
  have tot : #E + #M = #U := card_filter_add_card_filter_not _
  let F := L.filter (fun p => decide (c.color p.1 p.2 ≠ r))
  have sub : F.toFinset ⊆ M := by
    intro p hp
    obtain ⟨mem,miss⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,upper _ mem⟩,of_decide_eq_true miss⟩
  have size := card_le_card sub
  rw [List.toFinset_card_of_nodup (nd.filter _)] at size
  change F.length ≤ #M at size
  change F.length ≤ 90
  omega

/-- One threshold bit. A leaf of the totalizer is the negative edge literal. -/
def token (L : List Pair) (t : Nat) : Literal Wire :=
  match L,t with
  | [(x,y)],1 => (edge x y,false)
  | _,_ => (.load L t,true)

private theorem token_true (L : List Pair) (t : Nat) :
    (assign c r (token L t).1 = (token L t).2) ↔ t ≤ missing c r L := by
  unfold token
  split
  · rename_i x y
    by_cases h : c.color x y = r <;> simp [missing,h]
  · simp [assign]

def link (a b : List Pair) (p q : Nat) : Clause :=
  [(token a p).negate, (token b q).negate, token (a ++ b) (p+q)]

def raiseLeft (a b : List Pair) (p : Nat) : Clause :=
  [(token a p).negate, token (a ++ b) p]

def raiseRight (a b : List Pair) (q : Nat) : Clause :=
  [(token b q).negate, token (a ++ b) q]

private theorem neg_token (L : List Pair) (t : Nat) :
    (assign c r (token L t).negate.1 = (token L t).negate.2) ↔ ¬t ≤ missing c r L := by
  rw [← token_true]
  simp [Literal.negate]
  cases assign c r (token L t).1 <;> cases (token L t).2 <;> decide

private theorem sum_missing (a b : List Pair) :
    missing c r (a++b) = missing c r a + missing c r b := by
  simp [missing]

private theorem link_ok (a b : List Pair) (p q : Nat) :
    (link a b p q).eval (assign c r) = true := by
  simp only [link,CNF.Clause.eval_cons,CNF.Clause.eval_nil,Bool.or_eq_true,beq_iff_eq,
    neg_token,token_true,sum_missing]
  omega

private theorem left_ok (a b : List Pair) (p : Nat) :
    (raiseLeft a b p).eval (assign c r) = true := by
  simp only [raiseLeft,CNF.Clause.eval_cons,CNF.Clause.eval_nil,Bool.or_eq_true,beq_iff_eq,
    neg_token,token_true,sum_missing]
  omega

private theorem right_ok (a b : List Pair) (q : Nat) :
    (raiseRight a b q).eval (assign c r) = true := by
  simp only [raiseRight,CNF.Clause.eval_cons,CNF.Clause.eval_nil,Bool.or_eq_true,beq_iff_eq,
    neg_token,token_true,sum_missing]
  omega

/-- Empty prior at the first column, otherwise a guard literal. -/
def guarded (i j k : V) (tail : Clause) : Clause :=
  if k.val = 0 then tail else (.pref i j k.val,false) :: tail

private theorem guard_ok (i j k : V) (tail : Clause)
    (f : agree c r i j k.val → tail.eval (assign c r) = true) :
    (guarded i j k tail).eval (assign c r) = true := by
  unfold guarded
  split
  · apply f; intro a ha; omega
  · by_cases eq : agree c r i j k.val
    · rw [CNF.Clause.eval_cons,f eq,Bool.or_true]
    · simp [assign,eq]

def lexClause (i j k : V) := guarded i j k [(edge i k,true),(edge j k,false)]
def prefixClause (i j k : V) (u : Nat) (pol : Bool) :=
  guarded i j k [(edge i k,pol),(edge j k,pol),(.pref i j u,true)]

def Gap (i j k : V) (u : Nat) :=
  ∀ a : V, k.val < a.val → a.val < u → a = i ∨ a = j

instance (i j k : V) (u : Nat) : Decidable (Gap i j k u) := by unfold Gap; infer_instance

private theorem lex_ok (norm : Normal c r) (i j k : V) (pos : 0 < i)
    (ij : i < j) (ki : k ≠ i) (kj : k ≠ j) :
    (lexClause i j k).eval (assign c r) = true := by
  apply guard_ok
  intro prior
  by_cases jk : c.color j k = r
  · simp [norm.2.2 i j k pos ij ki kj prior jk]
  · simp [jk]

private theorem prefix_ok (i j k : V) (u : Nat) (pol : Bool) (skip : Gap i j k u) :
    (prefixClause i j k u pol).eval (assign c r) = true := by
  apply guard_ok
  intro prior
  by_cases both : c.color i k = r ↔ c.color j k = r
  · have step : agree c r i j u := by
      intro a lt ai aj
      rcases lt_trichotomy a.val k.val with h|h|h
      · exact prior a h ai aj
      · rw [Fin.ext h]; exact both
      · exact False.elim ((skip a h lt).elim ai aj)
    simp [assign,step]
  · cases pol <;> by_cases h : c.color i k = r <;> by_cases g : c.color j k = r <;>
      simp_all

def avoid5 (f : Fin 5 → V) : Clause :=
  (List.finRange 5).map fun i => (edge (f i) (f (next i)),false)

private theorem avoid_ok (h : ¬HasMonoCycle c 5) (f : Fin 5 → V)
    (inj : Function.Injective f) : (avoid5 f).eval (assign c r) = true := by
  unfold avoid5 CNF.Clause.eval
  apply List.any_eq_true.mpr
  by_contra! bad
  apply h
  refine ⟨f,r,fun i j e => inj e,?_⟩
  intro i
  have := bad (edge (f i) (f (next i)),false)
    (List.mem_map.mpr ⟨i,by simp,rfl⟩)
  simpa using this

abbrev I := FiveDisjoint.I

def chords : List (I × I) :=
  ((List.finRange 9).flatMap fun a => (List.finRange 9).map fun b => (a,b)).filter
    fun p => decide (p.1 < p.2 ∧ (p.1.val+1)%9 ≠ p.2.val ∧ (p.2.val+1)%9 ≠ p.1.val)

private theorem chord_mem (x y : I) (xy : x < y) (ok : FiveDisjoint.legalPair x y) :
    (x,y) ∈ chords := by
  simp [chords,xy,ok.1,ok.2]

def cut (f : I → V) : Clause :=
  chords.map fun p => (edge (f p.1) (f p.2),true)

private theorem cut_ok (h : ¬HasMonoCycle c 5) (f : I → V)
    (inj : Function.Injective f) : (cut f).eval (assign c r) = true := by
  unfold cut CNF.Clause.eval
  apply List.any_eq_true.mpr
  by_contra! bad
  apply h
  refine FiveFinish.ring c r f (fun _ _ e => inj e) ?_
  have get (x y : I) (xy : x < y) (ok : FiveDisjoint.legalPair x y) :
      c.color (f x) (f y) ≠ r := by
    have := bad (edge (f x) (f y),true) (List.mem_map.mpr ⟨(x,y),chord_mem x y xy ok,rfl⟩)
    simpa using this
  intro x y ne ok
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact get x y lt ok
  · rw [c.symmetric]; exact get y x gt ⟨ok.2,ok.1⟩


/-- Exactly the families needed by the unsplit instance. It is sufficient
to supply a subset of the clauses, e.g. those used by a trimmed proof. -/
inductive Base : Clause → Prop
| unit (i : V) (pos : 0 < i) (hi : i.val ≤ 6) : Base [(edge 0 i,true)]
| cycle (f : Fin 5 → V) (inj : Function.Injective f) : Base (avoid5 f)
| ring (f : I → V) (inj : Function.Injective f) : Base (cut f)
| lex (i j k : V) (pos : 0 < i) (ij : i < j) (ki : k ≠ i) (kj : k ≠ j) :
    Base (lexClause i j k)
| step (i j k : V) (u : Nat) (pol : Bool) (gap : Gap i j k u) :
    Base (prefixClause i j k u pol)
| both (a b : List Pair) (p q : Nat) : Base (link a b p q)
| left (a b : List Pair) (p : Nat) : Base (raiseLeft a b p)
| right (a b : List Pair) (q : Nat) : Base (raiseRight a b q)
| bound (L : List Pair) (nd : L.Nodup) (upper : ∀ p ∈ L, p.1 < p.2) :
    Base [(.load L 91,false)]

theorem base_true (norm : Normal c r) (avoid : ¬ HasMonoCycle c 5)
    {cl : Clause} (valid : Base cl) : cl.eval (assign c r) = true := by
  cases valid with
  | unit i pos hi => simp [norm.2.1 i pos hi]
  | cycle f inj => exact avoid_ok c r avoid f inj
  | ring f inj => exact cut_ok c r avoid f inj
  | lex i j k pos ij ki kj => exact lex_ok c r norm i j k pos ij ki kj
  | step i j k u pol gap => exact prefix_ok c r i j k u pol gap
  | both a b p q => exact link_ok c r a b p q
  | left a b p => exact left_ok c r a b p
  | right a b q => exact right_ok c r a b q
  | bound L nd upper =>
    have lt := miss_bound c r norm L nd upper
    simp [assign]; omega

/-- The numeric variables have a single interpretation shared by all
clauses. Any verified refutation of a formula satisfying this interface
proves the unrestricted C₅ case. -/
theorem suffice_unsat (F : CNF Nat) (decode : Nat → Wire)
    (valid : ∀ cl ∈ F.clauses, Base (cl.relabel decode))
    (unsat : F.Unsat) : RamseyCycle 5 17 := by
  apply suffice_normal
  intro c r norm
  by_contra avoid
  have sat : F.eval (assign c r ∘ decode) = true := by
    rw [CNF.eval,Array.all_eq_true]
    intro i hi
    rw [← CNF.Clause.eval_relabel]
    exact base_true c r norm avoid (valid F.clauses[i] (Array.getElem_mem hi))
  rw [unsat _] at sat
  contradiction

#print axioms base_true
#print axioms suffice_unsat
end Erdos556.FiveDense
