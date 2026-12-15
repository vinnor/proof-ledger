import Erdos556.FiveDisjointCert
namespace Erdos556.Five
def bit (r x : Color) : Bool := decide (x.val = (r.val + 1) % 3)

theorem bit_inj : ∀ (r x y : Color), x ≠ r → y ≠ r → bit r x = bit r y → x = y := by
  decide

abbrev I := FiveDisjoint.I
abbrev Edge := FiveDisjoint.Edge
abbrev valid := FiveDisjoint.valid

theorem boolCycle (e : Edge) (s : ∀ x y, e x y = e y x) :
    ∃ a b c d f, valid a b c d f ∧ e a b = e b c ∧ e a b = e c d ∧
      e a b = e d f ∧ e a b = e f a :=
  FiveDisjoint.boolCycle e s

end Erdos556.Five
