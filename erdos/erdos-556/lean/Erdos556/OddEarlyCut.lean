import Erdos556.OddEarly
import Erdos556.OddEarlyLarge

/-! Restrict the optimizer to sets with at least eight outsiders.
Beyond the cutoff only the base case for a bipartite graph itself needs
a new charge. It follows by averaging, not by extending the optimizer. -/
namespace Erdos556.OddEarly

open Finset Six Levels OddBlock Nine.Gap.Thin
open private Erdos556.OddEarly.removeOdd from Erdos556.OddEarly

def cutBase (k n : Nat) :=
  max (base k n) (if 8*k-7 < n then k*n*(n-1)/(8*k-8) else 0)

private def testCut (k n : Nat) : Bool :=
  decide (n ≤ 8*k-7) ||
    (decide (cutBase k (n-1)+k ≤ cutBase k n) &&
      allTo (fun i => decide (i < 2) || decide (n ≤ i) ||
        decide (cutBase k i + cutBase k (n+1-i) ≤ cutBase k n)) n &&
      allTo (fun i => decide (i < 2*k+3) ||
        decide (cutBase k (n-i)+(i+2+3*(n-i)) ≤ cutBase k n)) n)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private theorem cert : ∀ i : Fin 3, allTo (testCut (i.val+5)) (8*(i.val+5)+1) = true := by
  decide +kernel

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C : Finset V} {k : Nat}

theorem cutBound (lo : 5 ≤ k) (hi : k ≤ 7)
    (small : #S ≤ 8*k+1) (none : Without G k S) (bip : SmallCap G k S) :
    edges G S ≤ cutBase k #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases big : 8*k-7 < #S
    case neg =>
      have cap : BipCap G k 0 S := fun T sub h =>
        bip T sub ((card_le_card sub).trans (le_of_not_gt big)) h
      exact (noShort lo (by omega) small none cap).2.trans (le_max_left ..)
    by_cases odd : OddIn G S
    case neg =>
      rw [cutBase,if_pos big]
      exact (average lo hi small big bip odd).trans (le_max_right ..)
    have c := cert ⟨k-5,by omega⟩
    change allTo (testCut (k-5+5)) (8*(k-5+5)+1) = true at c
    rw [Nat.sub_add_cancel lo] at c
    have line := extract c small
    simp only [testCut,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at line
    obtain ⟨⟨low,cuts⟩,price⟩ := line.resolve_left big.not_ge
    have sub (T) (h : T ⊂ S) : edges G T ≤ cutBase k #T :=
      ih T h ((card_lt_card h).le.trans small) (none.mono h.1) (bip.mono h.1)
    by_cases high : ∀ x ∈ S, k+1 ≤ d G S x
    case neg =>
      push Not at high
      obtain ⟨x,hx,h⟩ := high
      have e := split_edges G (singleton_subset_iff.mpr hx)
      have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
      rw [sdiff_singleton_eq_erase,one,sum_singleton,OddPaths.own_drop] at e
      have a := sub _ (erase_ssubset hx)
      rw [card_erase_of_mem hx] at a
      omega
    by_cases nc : NoCut G S
    case neg =>
      obtain ⟨A,B,a,b,h,e⟩ := cutSplit nc
      have x := card_lt_card a
      have y := card_lt_card b
      have w := extract cuts x.le
      simp only [show #S+1-#A = #B by omega,Bool.or_eq_true,decide_eq_true_eq] at w
      have u := sub _ a
      have v := sub _ b
      omega
    obtain ⟨C,cs,t,cost⟩ := Erdos556.OddEarly.removeOdd lo odd nc (by omega) high none
    have w := extract price (card_le_card cs)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at w
    have a := sub (S \ C) (strictCard sdiff_subset (by rw [card_sdiff_of_subset cs];omega))
    rw [card_sdiff_of_subset cs] at a
    omega

#print axioms Erdos556.OddEarly.cutBound
end Erdos556.OddEarly
