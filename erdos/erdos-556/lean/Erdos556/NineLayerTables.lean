import Erdos556.NineLayerCheck

/-! Exact thin-cycle budgets for the three nested H classes.
The seven-cycle threshold includes fifteen-edge exceptional graphs. -/
namespace Erdos556.Nine.Gap

open Levels

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option Elab.async false

def base (n : Nat) : Nat :=
  ([0,0,1,3,6,10,15,21,28,32,36,40,44,48,52,56,64,68,72,76,80,84,90,97,104,111,118,125,132,139,146,153,160,169] : List Nat)[n]?.getD 0

def five (n : Nat) : Nat :=
  ([0,0,1,3,6,10,15,21,28,32,36,40,44,48,52,56,64,68,72,76,81,90,95,100,106,113,122,128,134,142,150,159,166,174] : List Nat)[n]?.getD 0

def seven (n : Nat) : Nat :=
  ([0,0,1,3,6,10,15,21,28,32,36,40,44,48,52,56,64,69,74,79,84,90,95,103,109,116,122,129,136,143,152,159,167,175] : List Nat)[n]?.getD 0

def rows (n : Nat) : Bool :=
  if n < 9 then true else
    check five 5 (n-5) (five n-7) && check seven 7 (n-7) (seven n-15)


def denseTest (p : Nat → Nat) (ℓ b n : Nat) : Bool :=
  let m := n-ℓ
  allTo (fun u => decide (u < 4) || decide (ℓ = 7 ∧ m = 8 ∧ u = 8) ||
    decide (b+m+p u+4*(m-u) ≤ p n)) m

def baseTest (n : Nat) : Bool :=
  if n < 9 then decide (pairs n ≤ base n) else
    decide (base (n-1)+4 ≤ base n ∧ min (n*n/4) (4*n) ≤ base n) &&
    allTo (fun i => decide (i < 2) || decide (base i + base (n+1-i) ≤ base n)) (n-1) &&
    allTo (fun i => decide (i < 11) ||
      decide (i+2 + 3*(n-i) + base (n-i) ≤ base n)) n

def bridgeTest (n : Nat) : Bool :=
  decide (base n ≤ five n ∧ five n ≤ seven n) &&
    if n < 9 then true else
      decide (five (n-1)+4 ≤ five n ∧ seven (n-1)+4 ≤ seven n ∧
        7 ≤ five n ∧ 15 ≤ seven n) &&
      denseTest five 5 10 n && denseTest seven 7 23 n

theorem baseTable : allTo baseTest 33 = true := by decide +kernel
theorem bridgeTable : allTo bridgeTest 33 = true := by decide +kernel

theorem rows0 : allTo rows 0 = true := by decide +kernel

theorem rows1 : allTo rows 1 = true := by 
  rw [allTo, rows0, Bool.and_true]
  decide +kernel

theorem rows2 : allTo rows 2 = true := by 
  rw [allTo, rows1, Bool.and_true]
  decide +kernel

theorem rows3 : allTo rows 3 = true := by 
  rw [allTo, rows2, Bool.and_true]
  decide +kernel

theorem rows4 : allTo rows 4 = true := by 
  rw [allTo, rows3, Bool.and_true]
  decide +kernel

theorem rows5 : allTo rows 5 = true := by 
  rw [allTo, rows4, Bool.and_true]
  decide +kernel

theorem rows6 : allTo rows 6 = true := by 
  rw [allTo, rows5, Bool.and_true]
  decide +kernel

theorem rows7 : allTo rows 7 = true := by 
  rw [allTo, rows6, Bool.and_true]
  decide +kernel

theorem rows8 : allTo rows 8 = true := by 
  rw [allTo, rows7, Bool.and_true]
  decide +kernel

theorem rows9 : allTo rows 9 = true := by 
  rw [allTo, rows8, Bool.and_true]
  decide +kernel

theorem rows10 : allTo rows 10 = true := by 
  rw [allTo, rows9, Bool.and_true]
  decide +kernel

theorem rows11 : allTo rows 11 = true := by 
  rw [allTo, rows10, Bool.and_true]
  decide +kernel

theorem rows12 : allTo rows 12 = true := by 
  rw [allTo, rows11, Bool.and_true]
  decide +kernel

theorem rows13 : allTo rows 13 = true := by 
  rw [allTo, rows12, Bool.and_true]
  decide +kernel

theorem rows14 : allTo rows 14 = true := by 
  rw [allTo, rows13, Bool.and_true]
  decide +kernel

theorem rows15 : allTo rows 15 = true := by 
  rw [allTo, rows14, Bool.and_true]
  decide +kernel

theorem rows16 : allTo rows 16 = true := by 
  rw [allTo, rows15, Bool.and_true]
  decide +kernel

theorem rows17 : allTo rows 17 = true := by 
  rw [allTo, rows16, Bool.and_true]
  decide +kernel

theorem rows18 : allTo rows 18 = true := by 
  rw [allTo, rows17, Bool.and_true]
  decide +kernel

theorem rows19 : allTo rows 19 = true := by 
  rw [allTo, rows18, Bool.and_true]
  decide +kernel

theorem rows20 : allTo rows 20 = true := by 
  rw [allTo, rows19, Bool.and_true]
  decide +kernel

theorem rows21 : allTo rows 21 = true := by 
  rw [allTo, rows20, Bool.and_true]
  decide +kernel

theorem rows22 : allTo rows 22 = true := by 
  rw [allTo, rows21, Bool.and_true]
  decide +kernel

theorem rows23 : allTo rows 23 = true := by 
  rw [allTo, rows22, Bool.and_true]
  decide +kernel

theorem rows24 : allTo rows 24 = true := by 
  rw [allTo, rows23, Bool.and_true]
  decide +kernel

theorem rows25 : allTo rows 25 = true := by 
  rw [allTo, rows24, Bool.and_true]
  decide +kernel

theorem rows26 : allTo rows 26 = true := by 
  rw [allTo, rows25, Bool.and_true]
  decide +kernel

theorem rows27 : allTo rows 27 = true := by 
  rw [allTo, rows26, Bool.and_true]
  decide +kernel

theorem rows28 : allTo rows 28 = true := by 
  rw [allTo, rows27, Bool.and_true]
  decide +kernel

theorem rows29 : allTo rows 29 = true := by 
  rw [allTo, rows28, Bool.and_true]
  decide +kernel

theorem rows30 : allTo rows 30 = true := by 
  rw [allTo, rows29, Bool.and_true]
  decide +kernel

theorem rows31 : allTo rows 31 = true := by 
  rw [allTo, rows30, Bool.and_true]
  decide +kernel

theorem rows32 : allTo rows 32 = true := by 
  rw [allTo, rows31, Bool.and_true]
  decide +kernel

theorem rows33 : allTo rows 33 = true := by 
  rw [allTo, rows32, Bool.and_true]
  decide +kernel

theorem thin (m : Nat) (low : 9 ≤ m) (high : m ≤ 33) :
    (∀ H L E A, Layers five H L 5 (m-5) E A → E+A ≤ five m-7) ∧
    (∀ H L E A, Layers seven H L 7 (m-7) E A → E+A ≤ seven m-15) := by
  have row := extract rows33 high
  rw [rows,if_neg (by omega),Bool.and_eq_true] at row
  exact ⟨fun _ _ _ _ s => checkSound row.1 (Or.inl rfl) s,
    fun _ _ _ _ s => checkSound row.2 (Or.inr rfl) s⟩

theorem top : seven 33 = 175 := by decide +kernel

#print axioms Erdos556.Nine.Gap.thin
#print axioms Erdos556.Nine.Gap.baseTable
#print axioms Erdos556.Nine.Gap.bridgeTable

end Erdos556.Nine.Gap
