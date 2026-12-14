import Erdos556.LevelsArithmetic

/-! Finite arithmetic for the early odd cases. A simultaneous absolute
bound allows a cut to use the relative bound on just one of its pieces. -/
namespace Erdos556.OddEarly

open Levels

def absolute (k n : Nat) :=
  if n < 4*k then min (pairs n) (k*(n-1)) else n*n/4

def base (k n : Nat) :=
  let s := 2*k+3
  if n < 4*k then absolute k n else k*n +
    max (if 8*k-1 ≤ n then 2*k+1 else 0) (3*(n-s)+2-(k-1)*s)

def baseLine (k n : Nat) : Bool :=
  if n < 2*k+1 then decide (pairs n ≤ absolute k n ∧ pairs n ≤ base k n) else
  decide (absolute k (n-1)+k ≤ absolute k n ∧ base k (n-1)+k ≤ base k n ∧
    n*n/4 ≤ absolute k n ∧ min (n*n/4) (k*n) ≤ base k n) &&
  allTo (fun a => let b := n+1-a
    decide (a < 2) || decide (b < 2) ||
      decide (absolute k a+absolute k b ≤ absolute k n ∧
        (absolute k a+base k b ≤ base k n ∨ base k a+absolute k b ≤ base k n))) n &&
  allTo (fun r => let cost := r+2+3*(n-r)
    decide (r < 2*k+3) || decide
      (absolute k (n-r)+cost ≤ absolute k n ∧ base k (n-r)+cost ≤ base k n)) n

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
theorem baseChecks : ∀ i : Fin 5, allTo (baseLine (i.val+5)) (8*(i.val+5)+1) = true := by
  decide +kernel

theorem atBase {k n : Nat} (lo : 5 ≤ k) (hi : k ≤ 9) (small : n ≤ 8*k+1) :
    baseLine k n = true := by
  have b := baseChecks ⟨k-5,by omega⟩
  change allTo (baseLine (k-5+5)) (8*(k-5+5)+1) = true at b
  rw [Nat.sub_add_cancel lo] at b
  exact extract b small

#print axioms Erdos556.OddEarly.atBase
end Erdos556.OddEarly
