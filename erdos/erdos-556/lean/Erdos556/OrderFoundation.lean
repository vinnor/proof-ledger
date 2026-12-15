import Erdos556.Four

namespace Erdos556

/-- The exact target for one length. The lower cutoff belongs to Statement. -/
def OrderBound (n : Nat) : Prop := RamseyCycle n (4 * n - 3)

theorem order_four : OrderBound 4 := Four.ramsey_four

end Erdos556
