import Erdos556.NineGlue
import Erdos556.NineChordRows

/-! The exact nine-cycle case of the three-colour Ramsey bound. -/
namespace Erdos556

theorem ramsey_nine : RamseyCycle 9 33 :=
  Nine.ramsey_nine_of_catalogue (fun G => Nine.Gap.catalogue G)

#print axioms Erdos556.ramsey_nine

end Erdos556
