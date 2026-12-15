import Erdos556.C5Replay14

open Erdos556.FiveDense

theorem RupTest.unsat : Std.Sat.CNF.Unsat F :=
  RUP.finish F RupTest.row131230

#print axioms RupTest.unsat
theorem Erdos556.FiveFinish.ramsey_five : Erdos556.RamseyCycle 5 17 :=
  numeric_suffices RupTest.unsat
#print axioms Erdos556.FiveFinish.ramsey_five

