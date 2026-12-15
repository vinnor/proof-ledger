import Erdos556.OrderFoundation
import Erdos556.LevelsClosure
import Erdos556.EvenRamsey
import Erdos556.EvenMid
import Erdos556.EightFinish
import Erdos556.OddTwelve
import Erdos556.OddSmallJoin
import Erdos556.OddEarlyEnd
import Erdos556.SevenComplete
import Erdos556.NineFinal
import Erdos556.OddFiveRound
import Erdos556.OddEarlyFinish

/-! Combine the even and odd families. The five-cycle bound is supplied
by a separate verified certificate. -/
namespace Erdos556

/-- Every even order at the exact claimed host size. -/
theorem even_all (n : Nat) (lo : 4 ≤ n) (parity : n % 2 = 0) : OrderBound n := by
  by_cases h : 14 ≤ n
  · by_cases hi : n ≤ 48
    · exact Mid.ramsey_mid n h hi parity
    · exact EvenCore.ramsey_even_large n (by omega) parity
  have cases : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact order_four
  · exact Six.ramsey_six
  · exact Eight.ramsey_eight
  · exact Levels.ramsey_ten
  · exact Levels.ramsey_twelve

/-- Exact odd upper family from the two independent cutoff proofs. -/
theorem odd_all21 (n : ℕ) (lo : 21 ≤ n) (odd : n%2=1) : OrderBound n := by
  by_cases hi : n ≤ 23
  · exact OddSmall.Join.ramsey_odd10 n lo hi odd
  exact OddTwelve.ramsey_odd12 n (by omega) odd

/-- Exact upper family starting at seventeen, with no auxiliary hypotheses. -/
theorem odd_all17 (n : ℕ) (lo : 17 ≤ n) (odd : n%2=1) : OrderBound n := by
  by_cases hi : 21 ≤ n
  · exact odd_all21 n hi odd
  rcases show n = 17 ∨ n = 19 by omega with rfl | rfl
  · exact ramsey_seventeen
  · exact ramsey_nineteen


/-- Exact family without auxiliary assumptions. -/
theorem odd_all7 (n : Nat) (lo : 7 ≤ n) (odd : n%2=1) : OrderBound n := by
  by_cases hi : 17 ≤ n
  · exact odd_all17 n hi odd
  rcases show n=7 ∨ n=9 ∨ n=11 ∨ n=13 ∨ n=15 by omega with rfl | rfl | rfl | rfl | rfl
  · exact SevenAlt.ramsey_seven
  · exact ramsey_nine
  · exact OddEarly.Five.ramsey_eleven
  · exact ramsey_thirteen
  · exact ramsey_fifteen

/-- The only terminal input is the exact unrestricted K17 five-cycle result. -/
theorem assemble_with_five (five : RamseyCycle 5 17) : Statement := by
  intro n hn
  by_cases even : n%2=0
  · exact even_all n hn even
  by_cases upper : 7 ≤ n
  · exact odd_all7 n upper (by omega)
  have eq : n = 5 := by omega
  subst n
  exact five

#print axioms Erdos556.odd_all17
#print axioms Erdos556.odd_all21
#print axioms Erdos556.odd_all7
#print axioms Erdos556.even_all
#print axioms Erdos556.assemble_with_five
end Erdos556
