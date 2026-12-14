import Std.Sat.CNF

/-!
# Mask-based reverse unit propagation

For an assignment `a`, the only data carried in an accepted proof are natural
numbers. Bit `2*i + b` denotes the literal `(i,b)`. A row starts by assuming all
its target literals false. At each hint, a known true clause must be contained
in the current false set plus a nominated pivot literal, so the opposite of
the pivot can safely be added to the false set. The final hint must be a
known true clause entirely inside the false set, a contradiction.

Neither the choice of pivots nor the generation, numbering, or trimming of
hints is trusted. References to prior clauses are proofs at this same
assignment, not assumed lookup successes.
-/
namespace Erdos556.FiveDense.RUP
open Std.Sat

def bit (i : Nat) : Nat := Nat.shiftLeft 1 i

def index (x : Nat) (b : Bool) := 2*x + b.toNat

def encode : CNF.Clause Nat → Nat
  | [] => 0
  | (v,b) :: c => Nat.lor (bit (index v b)) (encode c)

/-- At least one set bit names a literal satisfied by `a`. -/
def Holds (a : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit (index i (a i)) = true

theorem bit_test (k i : Nat) : (bit k).testBit i = true ↔ k = i := by
  change (1 <<< k : Nat).testBit i = true ↔ _
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem of_clause (a : Nat → Bool) (c : CNF.Clause Nat)
    (h : c.eval a = true) : Holds a (encode c) := by
  induction c with
  | nil => simp at h
  | cons l c ih =>
    rcases l with ⟨x,b⟩
    change (a x == b || CNF.Clause.eval a c) = true at h
    change Holds a (bit (index x b) ||| encode c)
    rcases Bool.or_eq_true_iff.mp h with hb | hc
    · refine ⟨x, ?_⟩
      rw [Nat.testBit_or, bit_test _ _ |>.mpr (by rw [beq_iff_eq.mp hb])]
      rfl
    · obtain ⟨x',hx⟩ := ih hc
      exact ⟨x', by rw [Nat.testBit_or, hx, Bool.or_true]⟩

theorem empty (a : Nat → Bool) (h : Holds a 0) : False := by
  obtain ⟨i,hi⟩ := h
  simp at hi

theorem flip_index (x : Nat) (b : Bool) : index x b ^^^ 1 = index x (!b) := by
  have he : (2*x) ^^^ 1 = 2*x + 1 := by
    have hx := Nat.xor_div_two (a := 2*x) (b := 1)
    have hy : (2*x ^^^ 1) % 2 = 1 := by simp
    simp at hx
    omega
  cases b
  · exact he
  · change (2*x+1) ^^^ 1 = 2*x
    rw [← he, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

def add (s c k : Nat) : Nat :=
  bif Nat.beq (Nat.land c (Nat.lor s (bit k))) c then
    Nat.lor s (bit (Nat.xor k 1))
  else s

theorem sub (a : Nat → Bool) (s c : Nat) (h : Holds a c)
    (he : Nat.beq (Nat.land c s) c = true) : Holds a s := by
  obtain ⟨v,hv⟩ := h
  have hh : c &&& s = c := Nat.eq_of_beq_eq_true he
  have h' : (c &&& s).testBit (index v (a v)) = true := by rw [hh, hv]
  rw [Nat.testBit_and, hv, Bool.true_and] at h'
  exact ⟨v,h'⟩

theorem propagate (a : Nat → Bool) (s c k : Nat) (h : Holds a c)
    (hs : ¬ Holds a s) : ¬ Holds a (add s c k) := by
  unfold add
  cases ha : Nat.beq (Nat.land c (Nat.lor s (bit k))) c with
  | false => exact hs
  | true =>
    obtain ⟨x,hx⟩ := sub a (s ||| bit k) c h ha
    rw [Nat.testBit_or, Bool.or_eq_true_iff] at hx
    have hk := (bit_test _ _).mp (hx.resolve_left (fun h' => hs ⟨x,h'⟩))
    rintro ⟨v,hv⟩
    change (s ||| bit (k ^^^ 1)).testBit (index v (a v)) = true at hv
    rw [Nat.testBit_or, Bool.or_eq_true_iff] at hv
    have h' := (bit_test _ _).mp (hv.resolve_left (fun h' => hs ⟨v,h'⟩))
    rw [hk, flip_index] at h'
    unfold index at h'
    have hvx : v = x := by
      cases he : a v <;> cases he' : a x <;> simp [he,he'] at h' <;> omega
    subst v
    cases he : a x <;> simp [he] at h'

inductive Hints (a : Nat → Bool) where
  | done (c : Nat) (h : Holds a c)
  | use (c : Nat) (h : Holds a c) (k : Nat) (tail : Hints a)

def check {a : Nat → Bool} (s : Nat) : Hints a → Bool
  | .done c _ => Nat.beq (Nat.land c s) c
  | .use c _ k tail => check (add s c k) tail

theorem check_sound (a : Nat → Bool) (s : Nat) (hs : Hints a)
    (ht : check s hs = true) : Holds a s := by
  induction hs generalizing s with
  | done c h => exact sub a s c h ht
  | use c h k tail ih =>
    apply Classical.byContradiction
    exact fun hneg => propagate a s c k h hneg (ih _ ht)

theorem finish (F : CNF Nat) (h : ∀ a, F.eval a = true → Holds a 0) : F.Unsat := by
  intro a
  cases he : F.eval a
  · rfl
  · exact (empty a (h a he)).elim

end Erdos556.FiveDense.RUP
#print axioms Erdos556.FiveDense.RUP.of_clause
#print axioms Erdos556.FiveDense.RUP.check_sound
#print axioms Erdos556.FiveDense.RUP.finish
