import Erdos556.ColourCount
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Erdos556.Seven

/-! A C₇ obstruction for K₁₃ with three mutually exceptional vertices.
The local case tree has an explicit witness at every leaf; no solver
result forms a premise of the theorem. -/
namespace Erdos556.SevenAlt
open Finset Seven

/-- Only the edge between positions 5 and 6 may be missing. -/
def allowed (x y : I) := ¬ (x = 5 ∧ y = 6) ∧ ¬ (x = 6 ∧ y = 5)
def valid (a b c d f t u : I) := [a,b,c,d,f,t,u].Nodup ∧
  allowed a b ∧ allowed b c ∧ allowed c d ∧ allowed d f ∧
  allowed f t ∧ allowed t u ∧ allowed u a
instance (a b c d f t u : I) : Decidable (valid a b c d f t u) := by
  unfold valid allowed
  infer_instance

def WeakAvoid (e : Edge) : Prop :=
  ∀ (a b c d f g h : I) (r : Bool), valid a b c d f g h →
    ordered e a b = r → ordered e b c = r → ordered e c d = r → ordered e d f = r →
    ordered e f g = r → ordered e g h = r → ordered e h a = r → False

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem high_pair (e : Edge) (a : WeakAvoid e) (k : Bool)
    (h1 : e 0 1 = k) (h10 : e 1 2 = k) (h18 : e 2 3 = k) (h25 : e 3 4 = k)
    (h4 : e 0 4 = k) (r5 : ban (row e 5) (!k)) (r6 : ban (row e 6) (!k)) : False :=
  splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => a 0 1 2 5 3 4 6 k (by decide) h1 h10 h20 h26 h25 h32 h6)
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => a 0 4 3 5 2 1 6 k (by decide) h4 h25 h26 h20 h10 h14 h6)
  (fun h14 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h13 => a 0 4 3 5 1 2 6 k (by decide) h4 h25 h26 h13 h10 h21 h6)
  (fun h13 => splitEdge (e 4 5) k
  (fun h31 => a 0 1 2 5 4 3 6 k (by decide) h1 h10 h20 h31 h25 h27 h6)
  (fun h31 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 4) k
  (fun h12 => a 0 1 4 3 6 2 5 k (by decide) h1 h12 h25 h27 h21 h20 h5)
  (fun h12 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 4 9 5 k (by decide) h1 h10 h18 h25 h35 h39 h5)
  (fun h35 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 5 9 3 4 k (by decide) h1 h10 h20 h39 h30 h25 h4)
  (fun h30 => splitEdge (e 1 9) k
  (fun h17 => a 0 1 9 5 2 3 4 k (by decide) h1 h17 h39 h20 h18 h25 h4)
  (fun h17 => splitEdge (e 6 9) k
  (fun h42 => a 0 4 3 2 6 9 5 k (by decide) h4 h25 h18 h21 h42 h39 h5)
  (fun h42 => splitEdge (e 5 7) k
  (fun h37 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 3 4 7 5 k (by decide) h1 h10 h18 h25 h33 h37 h5)
  (fun h33 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 2 7 5 3 4 k (by decide) h1 h10 h22 h37 h26 h25 h4)
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 5 2 3 4 k (by decide) h1 h15 h37 h20 h18 h25 h4)
  (fun h15 => splitEdge (e 6 7) k
  (fun h40 => a 0 4 3 2 6 7 5 k (by decide) h4 h25 h18 h21 h40 h37 h5)
  (fun h40 => splitEdge (e 5 8) k
  (fun h38 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 3 4 8 5 k (by decide) h1 h10 h18 h25 h34 h38 h5)
  (fun h34 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 2 8 5 3 4 k (by decide) h1 h10 h23 h38 h26 h25 h4)
  (fun h23 => a 1 4 8 2 7 6 9 (!k) (by decide) h12 h34 h23 h22 h40 h42 h17)))
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 6 8 3 4 k (by decide) h1 h10 h21 h41 h29 h25 h4)
  (fun h29 => a 3 8 5 4 7 6 9 (!k) (by decide) h29 h38 h31 h33 h40 h42 h30))
  (fun h41 => a 1 7 6 8 5 4 9 (!k) (by decide) h15 h40 h41 h38 h31 h35 h17)))))))
  (fun h37 => splitEdge (e 5 8) k
  (fun h38 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 3 4 8 5 k (by decide) h1 h10 h18 h25 h34 h38 h5)
  (fun h34 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 2 8 5 3 4 k (by decide) h1 h10 h23 h38 h26 h25 h4)
  (fun h23 => splitEdge (e 1 8) k
  (fun h16 => a 0 1 8 5 2 3 4 k (by decide) h1 h16 h38 h20 h18 h25 h4)
  (fun h16 => splitEdge (e 7 8) k
  (fun h43 => splitEdge (e 2 7) k
  (fun h22 => a 0 4 3 2 7 8 5 k (by decide) h4 h25 h18 h22 h43 h38 h5)
  (fun h22 => splitEdge (e 3 7) k
  (fun h28 => a 0 1 2 3 7 8 5 k (by decide) h1 h10 h18 h28 h43 h38 h5)
  (fun h28 => a 1 6 9 3 7 2 8 (!k) (by decide) h14 h42 h30 h28 h22 h23 h16)))
  (fun h43 => a 1 5 7 8 4 9 6 (!k) (by decide) h13 h37 h43 h34 h35 h42 h14)))))
  (fun h38 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 3 4 7 6 k (by decide) h1 h10 h18 h25 h33 h40 h6)
  (fun h33 => splitEdge (e 3 7) k
  (fun h28 => a 0 1 2 6 7 3 4 k (by decide) h1 h10 h21 h40 h28 h25 h4)
  (fun h28 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 2 7 6 3 4 k (by decide) h1 h10 h22 h40 h27 h25 h4)
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 6 2 3 4 k (by decide) h1 h15 h40 h21 h18 h25 h4)
  (fun h15 => splitEdge (e 8 9) k
  (fun h45 => splitEdge (e 2 8) k
  (fun h23 => a 0 4 3 2 8 9 5 k (by decide) h4 h25 h18 h23 h45 h39 h5)
  (fun h23 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 3 8) k
  (fun h29 => a 0 4 3 8 1 2 6 k (by decide) h4 h25 h29 h16 h10 h21 h6)
  (fun h29 => a 1 4 9 3 8 2 7 (!k) (by decide) h12 h35 h30 h29 h23 h22 h15))
  (fun h16 => a 1 6 9 3 7 2 8 (!k) (by decide) h14 h42 h30 h28 h22 h23 h16)))
  (fun h45 => a 1 4 7 3 9 8 5 (!k) (by decide) h12 h33 h28 h30 h45 h38 h13))))))
  (fun h40 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 3 4 8 6 k (by decide) h1 h10 h18 h25 h34 h41 h6)
  (fun h41 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 6 3 8 4 k (by decide) h1 h10 h21 h27 h29 h34 h4)
  (fun h29 => splitEdge (e 4 7) k
  (fun h33 => a 0 4 7 1 2 3 5 k (by decide) h4 h33 h15 h10 h18 h26 h5)
  (fun h33 => a 3 8 5 4 7 6 9 (!k) (by decide) h29 h38 h31 h33 h40 h42 h30)))
  (fun h15 => a 1 7 6 8 5 4 9 (!k) (by decide) h15 h40 h41 h38 h31 h35 h17)))
  (fun h34 => splitEdge (e 7 8) k
  (fun h43 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 7 8 2 3 4 k (by decide) h1 h15 h43 h23 h18 h25 h4)
  (fun h23 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 7 2 5 3 4 k (by decide) h1 h15 h22 h20 h26 h25 h4)
  (fun h22 => a 1 4 8 2 7 6 9 (!k) (by decide) h12 h34 h23 h22 h40 h42 h17)))
  (fun h15 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 6 8 3 4 k (by decide) h1 h10 h21 h41 h29 h25 h4)
  (fun h29 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 2 8 6 3 4 k (by decide) h1 h10 h23 h41 h27 h25 h4)
  (fun h23 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 7 4 3 5 k (by decide) h1 h10 h22 h33 h25 h26 h5)
  (fun h33 => a 3 8 5 4 7 6 9 (!k) (by decide) h29 h38 h31 h33 h40 h42 h30))
  (fun h22 => a 1 4 8 2 7 6 9 (!k) (by decide) h12 h34 h23 h22 h40 h42 h17))))
  (fun h41 => a 1 7 6 8 5 4 9 (!k) (by decide) h15 h40 h41 h38 h31 h35 h17)))
  (fun h43 => a 1 5 7 8 4 9 6 (!k) (by decide) h13 h37 h43 h34 h35 h42 h14))))))))))
  (fun h39 => splitEdge (e 5 8) k
  (fun h38 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 3 4 8 5 k (by decide) h1 h10 h18 h25 h34 h38 h5)
  (fun h34 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 5 8 3 4 k (by decide) h1 h10 h20 h38 h29 h25 h4)
  (fun h29 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 2 8 5 3 4 k (by decide) h1 h10 h23 h38 h26 h25 h4)
  (fun h23 => splitEdge (e 1 8) k
  (fun h16 => a 0 1 8 5 2 3 4 k (by decide) h1 h16 h38 h20 h18 h25 h4)
  (fun h16 => splitEdge (e 6 8) k
  (fun h41 => a 0 4 3 2 6 8 5 k (by decide) h4 h25 h18 h21 h41 h38 h5)
  (fun h41 => splitEdge (e 5 7) k
  (fun h37 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 3 4 7 5 k (by decide) h1 h10 h18 h25 h33 h37 h5)
  (fun h33 => splitEdge (e 3 7) k
  (fun h28 => a 0 1 2 5 7 3 4 k (by decide) h1 h10 h20 h37 h28 h25 h4)
  (fun h28 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 2 7 5 3 4 k (by decide) h1 h10 h22 h37 h26 h25 h4)
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 5 2 3 4 k (by decide) h1 h15 h37 h20 h18 h25 h4)
  (fun h15 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 6 9 3 4 k (by decide) h1 h10 h21 h42 h30 h25 h4)
  (fun h42 => splitEdge (e 6 7) k
  (fun h40 => a 0 4 3 2 6 7 5 k (by decide) h4 h25 h18 h21 h40 h37 h5)
  (fun h40 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 1 9) k
  (fun h17 => a 0 1 9 2 5 3 4 k (by decide) h1 h17 h24 h20 h26 h25 h4)
  (fun h17 => a 1 4 8 2 7 6 9 (!k) (by decide) h12 h34 h23 h22 h40 h42 h17))
  (fun h24 => a 2 8 6 7 4 5 9 (!k) (by decide) h23 h41 h40 h33 h31 h39 h24))))
  (fun h30 => a 1 7 3 9 5 4 8 (!k) (by decide) h15 h28 h30 h39 h31 h34 h16))))))
  (fun h37 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 3 4 9 6 k (by decide) h1 h10 h18 h25 h35 h42 h6)
  (fun h42 => splitEdge (e 2 9) k
  (fun h24 => a 0 1 2 9 4 3 5 k (by decide) h1 h10 h24 h35 h25 h26 h5)
  (fun h24 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 7 6 3 4 k (by decide) h1 h10 h22 h40 h27 h25 h4)
  (fun h40 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 7 4 3 5 k (by decide) h1 h10 h22 h33 h25 h26 h5)
  (fun h33 => a 2 8 6 7 4 5 9 (!k) (by decide) h23 h41 h40 h33 h31 h39 h24)))
  (fun h22 => a 1 6 9 5 7 2 8 (!k) (by decide) h14 h42 h39 h37 h22 h23 h16))))
  (fun h35 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 6 7 3 4 k (by decide) h1 h10 h21 h40 h28 h25 h4)
  (fun h40 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 2 9) k
  (fun h24 => a 0 1 2 9 7 3 4 k (by decide) h1 h10 h24 h44 h28 h25 h4)
  (fun h24 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 5 3 7 4 k (by decide) h1 h10 h20 h26 h28 h33 h4)
  (fun h33 => a 2 8 6 7 4 5 9 (!k) (by decide) h23 h41 h40 h33 h31 h39 h24)))
  (fun h44 => a 1 4 8 6 7 9 5 (!k) (by decide) h12 h34 h41 h40 h44 h39 h13)))
  (fun h28 => a 3 7 5 9 4 6 8 (!k) (by decide) h28 h37 h39 h35 h32 h41 h29)))))))))
  (fun h38 => splitEdge (e 5 7) k
  (fun h37 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 3 4 7 5 k (by decide) h1 h10 h18 h25 h33 h37 h5)
  (fun h33 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 2 7 5 3 4 k (by decide) h1 h10 h22 h37 h26 h25 h4)
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 5 2 3 4 k (by decide) h1 h15 h37 h20 h18 h25 h4)
  (fun h15 => splitEdge (e 6 7) k
  (fun h40 => a 0 4 3 2 6 7 5 k (by decide) h4 h25 h18 h21 h40 h37 h5)
  (fun h40 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 9 6 3 4 k (by decide) h1 h10 h24 h42 h27 h25 h4)
  (fun h42 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 9 4 3 5 k (by decide) h1 h10 h24 h35 h25 h26 h5)
  (fun h35 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 3 4 8 6 k (by decide) h1 h10 h18 h25 h34 h41 h6)
  (fun h34 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 2 8 6 3 4 k (by decide) h1 h10 h23 h41 h27 h25 h4)
  (fun h23 => splitEdge (e 1 9) k
  (fun h17 => a 0 1 9 2 5 3 4 k (by decide) h1 h17 h24 h20 h26 h25 h4)
  (fun h17 => a 1 4 8 2 7 6 9 (!k) (by decide) h12 h34 h23 h22 h40 h42 h17))))
  (fun h41 => a 1 6 8 5 9 4 7 (!k) (by decide) h14 h41 h38 h39 h35 h33 h15))))
  (fun h24 => a 1 4 6 7 2 9 5 (!k) (by decide) h12 h32 h40 h22 h24 h39 h13))))))
  (fun h37 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 3 4 9 6 k (by decide) h1 h10 h18 h25 h35 h42 h6)
  (fun h42 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 5 3 9 4 k (by decide) h1 h10 h20 h26 h30 h35 h4)
  (fun h30 => splitEdge (e 2 9) k
  (fun h24 => a 0 1 2 9 4 3 5 k (by decide) h1 h10 h24 h35 h25 h26 h5)
  (fun h24 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 3 7) k
  (fun h28 => a 0 1 2 6 7 3 4 k (by decide) h1 h10 h21 h40 h28 h25 h4)
  (fun h28 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 2 7 6 3 4 k (by decide) h1 h10 h22 h40 h27 h25 h4)
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 6 2 3 4 k (by decide) h1 h15 h40 h21 h18 h25 h4)
  (fun h15 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 8 6 2 3 4 k (by decide) h1 h16 h41 h21 h18 h25 h4)
  (fun h41 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 8 7 6 3 4 k (by decide) h1 h16 h43 h40 h27 h25 h4)
  (fun h43 => a 2 7 8 6 4 5 9 (!k) (by decide) h22 h43 h41 h32 h31 h39 h24)))
  (fun h16 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 3 4 8 6 k (by decide) h1 h10 h18 h25 h34 h41 h6)
  (fun h41 => splitEdge (e 7 8) k
  (fun h43 => splitEdge (e 2 8) k
  (fun h23 => a 0 4 3 2 8 7 6 k (by decide) h4 h25 h18 h23 h43 h40 h6)
  (fun h23 => a 1 6 9 3 7 2 8 (!k) (by decide) h14 h42 h30 h28 h22 h23 h16))
  (fun h43 => a 2 7 8 6 4 5 9 (!k) (by decide) h22 h43 h41 h32 h31 h39 h24)))
  (fun h34 => a 1 7 3 9 5 4 8 (!k) (by decide) h15 h28 h30 h39 h31 h34 h16))))))
  (fun h40 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 7 4 3 5 k (by decide) h1 h10 h22 h33 h25 h26 h5)
  (fun h33 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 6 8 3 4 k (by decide) h1 h10 h21 h41 h29 h25 h4)
  (fun h41 => splitEdge (e 8 9) k
  (fun h45 => a 0 1 2 3 8 9 4 k (by decide) h1 h10 h18 h29 h45 h35 h4)
  (fun h45 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 6 3 8 4 k (by decide) h1 h10 h21 h27 h29 h34 h4)
  (fun h34 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 3 7) k
  (fun h28 => a 0 1 2 3 7 9 4 k (by decide) h1 h10 h18 h28 h44 h35 h4)
  (fun h28 => a 1 4 7 3 9 8 5 (!k) (by decide) h12 h33 h28 h30 h45 h38 h13))
  (fun h44 => a 1 4 8 6 7 9 5 (!k) (by decide) h12 h34 h41 h40 h44 h39 h13)))))
  (fun h29 => a 3 8 5 4 7 6 9 (!k) (by decide) h29 h38 h31 h33 h40 h42 h30)))
  (fun h22 => a 1 4 6 7 2 9 5 (!k) (by decide) h12 h32 h40 h22 h24 h39 h13))))))
  (fun h35 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 7 6 2 3 4 k (by decide) h1 h15 h40 h21 h18 h25 h4)
  (fun h40 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 7 2 5 3 4 k (by decide) h1 h15 h22 h20 h26 h25 h4)
  (fun h22 => splitEdge (e 3 7) k
  (fun h28 => a 0 4 3 7 1 2 6 k (by decide) h4 h25 h28 h15 h10 h21 h6)
  (fun h28 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 9 6 3 4 k (by decide) h1 h10 h24 h42 h27 h25 h4)
  (fun h42 => splitEdge (e 7 9) k
  (fun h44 => a 0 1 7 9 2 3 4 k (by decide) h1 h15 h44 h24 h18 h25 h4)
  (fun h44 => splitEdge (e 4 7) k
  (fun h33 => a 0 4 7 1 2 3 5 k (by decide) h4 h33 h15 h10 h18 h26 h5)
  (fun h33 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 8 6 2 3 4 k (by decide) h1 h16 h41 h21 h18 h25 h4)
  (fun h41 => splitEdge (e 3 8) k
  (fun h29 => a 0 4 3 8 1 2 6 k (by decide) h4 h25 h29 h16 h10 h21 h6)
  (fun h29 => a 3 7 5 9 4 6 8 (!k) (by decide) h28 h37 h39 h35 h32 h41 h29)))
  (fun h16 => a 1 6 9 7 4 5 8 (!k) (by decide) h14 h42 h44 h33 h31 h38 h16)))))
  (fun h24 => a 1 4 6 7 2 9 5 (!k) (by decide) h12 h32 h40 h22 h24 h39 h13)))))
  (fun h15 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 8 6 2 3 4 k (by decide) h1 h16 h41 h21 h18 h25 h4)
  (fun h41 => splitEdge (e 3 8) k
  (fun h29 => a 0 4 3 8 1 2 6 k (by decide) h4 h25 h29 h16 h10 h21 h6)
  (fun h29 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 5 3 7 4 k (by decide) h1 h10 h20 h26 h28 h33 h4)
  (fun h33 => a 1 6 8 5 9 4 7 (!k) (by decide) h14 h41 h38 h39 h35 h33 h15))
  (fun h28 => a 3 7 5 9 4 6 8 (!k) (by decide) h28 h37 h39 h35 h32 h41 h29))))
  (fun h16 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 3 4 7 6 k (by decide) h1 h10 h18 h25 h33 h40 h6)
  (fun h40 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 2 7 4 3 5 k (by decide) h1 h10 h22 h33 h25 h26 h5)
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 9 6 3 4 k (by decide) h1 h10 h24 h42 h27 h25 h4)
  (fun h42 => splitEdge (e 1 9) k
  (fun h17 => a 0 1 9 2 5 3 4 k (by decide) h1 h17 h24 h20 h26 h25 h4)
  (fun h17 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 3 4 8 6 k (by decide) h1 h10 h18 h25 h34 h41 h6)
  (fun h34 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 2 8 6 3 4 k (by decide) h1 h10 h23 h41 h27 h25 h4)
  (fun h23 => a 1 4 8 2 7 6 9 (!k) (by decide) h12 h34 h23 h22 h40 h42 h17)))
  (fun h41 => a 1 7 6 8 5 4 9 (!k) (by decide) h15 h40 h41 h38 h31 h35 h17))))
  (fun h24 => a 1 4 6 7 2 9 5 (!k) (by decide) h12 h32 h40 h22 h24 h39 h13))))
  (fun h33 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 3 4 8 6 k (by decide) h1 h10 h18 h25 h34 h41 h6)
  (fun h34 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 2 8 6 3 4 k (by decide) h1 h10 h23 h41 h27 h25 h4)
  (fun h23 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 6 9 3 4 k (by decide) h1 h10 h21 h42 h30 h25 h4)
  (fun h30 => splitEdge (e 2 9) k
  (fun h24 => a 0 1 2 9 6 3 4 k (by decide) h1 h10 h24 h42 h27 h25 h4)
  (fun h24 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 6 7 3 4 k (by decide) h1 h10 h21 h40 h28 h25 h4)
  (fun h40 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 7 9) k
  (fun h44 => a 0 4 3 2 7 9 6 k (by decide) h4 h25 h18 h22 h44 h42 h6)
  (fun h44 => a 2 8 5 4 6 7 9 (!k) (by decide) h23 h38 h31 h32 h40 h44 h24))
  (fun h22 => a 1 4 6 7 2 9 5 (!k) (by decide) h12 h32 h40 h22 h24 h39 h13)))
  (fun h28 => a 1 7 3 9 5 4 8 (!k) (by decide) h15 h28 h30 h39 h31 h34 h16))))
  (fun h42 => splitEdge (e 7 8) k
  (fun h43 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 3 7) k
  (fun h28 => a 0 1 2 3 7 8 6 k (by decide) h1 h10 h18 h28 h43 h41 h6)
  (fun h28 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 2 7 9 3 4 k (by decide) h1 h10 h22 h44 h30 h25 h4)
  (fun h22 => a 1 6 9 5 7 2 8 (!k) (by decide) h14 h42 h39 h37 h22 h23 h16))
  (fun h30 => a 1 7 3 9 5 4 8 (!k) (by decide) h15 h28 h30 h39 h31 h34 h16)))
  (fun h44 => a 1 6 9 7 4 5 8 (!k) (by decide) h14 h42 h44 h33 h31 h38 h16))
  (fun h43 => a 1 5 7 8 4 9 6 (!k) (by decide) h13 h37 h43 h34 h35 h42 h14)))))
  (fun h41 => a 1 6 8 5 9 4 7 (!k) (by decide) h14 h41 h38 h39 h35 h33 h15))))))))))
  (fun h5 => r5 0 1 4 (by decide) h5 h13 h31))))
  (fun h27 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h21 => r6 1 2 4 (by decide) h14 h21 h32))))
  (fun h6 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 6) k
  (fun h21 => a 0 1 6 2 5 3 4 k (by decide) h1 h14 h21 h20 h26 h25 h4)
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => a 0 1 2 5 3 6 4 k (by decide) h1 h10 h20 h26 h27 h32 h4)
  (fun h32 => r6 0 2 4 (by decide) h6 h21 h32))
  (fun h27 => r6 0 2 3 (by decide) h6 h21 h27)))
  (fun h14 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => a 0 1 2 5 3 6 4 k (by decide) h1 h10 h20 h26 h27 h32 h4)
  (fun h32 => r6 0 1 4 (by decide) h6 h14 h32))
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27))))
  (fun h20 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => a 0 4 5 3 2 1 6 k (by decide) h4 h31 h26 h18 h10 h14 h6)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => a 0 1 6 2 3 5 4 k (by decide) h1 h14 h21 h18 h26 h31 h4)
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 0 5) k
  (fun h5 => a 0 4 6 1 2 3 5 k (by decide) h4 h32 h14 h10 h18 h26 h5)
  (fun h5 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 2) k
  (fun h2 => a 0 1 6 4 5 3 2 k (by decide) h1 h14 h32 h31 h26 h18 h2)
  (fun h2 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 2 8 5 3 4 k (by decide) h1 h10 h23 h38 h26 h25 h4)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 8 6 3 4 k (by decide) h1 h10 h23 h41 h27 h25 h4)
  (fun h41 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 5 3 2 8 4 k (by decide) h1 h13 h26 h18 h23 h34 h4)
  (fun h34 => splitEdge (e 0 8) k
  (fun h8 => a 0 4 3 5 1 2 8 k (by decide) h4 h25 h26 h13 h10 h23 h8)
  (fun h8 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 8 3 5 4 k (by decide) h1 h10 h23 h29 h26 h31 h4)
  (fun h29 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 5 9) k
  (fun h39 => a 0 1 2 9 5 3 4 k (by decide) h1 h10 h24 h39 h26 h25 h4)
  (fun h39 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 9 6 3 4 k (by decide) h1 h10 h24 h42 h27 h25 h4)
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => a 0 4 3 5 1 2 9 k (by decide) h4 h25 h26 h13 h10 h24 h9)
  (fun h9 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 6 3 2 9 4 k (by decide) h1 h14 h27 h18 h24 h35 h4)
  (fun h35 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 2 7 5 3 4 k (by decide) h1 h10 h22 h37 h26 h25 h4)
  (fun h37 => splitEdge (e 3 7) k
  (fun h28 => a 0 1 2 7 3 5 4 k (by decide) h1 h10 h22 h28 h26 h31 h4)
  (fun h28 => a 0 5 7 3 8 6 9 (!k) (by decide) h5 h37 h28 h29 h41 h42 h9)))
  (fun h22 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 3 6 7 4 k (by decide) h1 h10 h18 h27 h40 h33 h4)
  (fun h40 => a 0 2 7 6 9 5 8 (!k) (by decide) h2 h22 h40 h42 h39 h38 h8))
  (fun h33 => a 0 8 5 2 7 4 9 (!k) (by decide) h8 h38 h20 h22 h33 h35 h9)))))))
  (fun h24 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 2 7 5 3 4 k (by decide) h1 h10 h22 h37 h26 h25 h4)
  (fun h37 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 7 6 3 4 k (by decide) h1 h10 h22 h40 h27 h25 h4)
  (fun h40 => splitEdge (e 3 7) k
  (fun h28 => a 0 1 2 7 3 5 4 k (by decide) h1 h10 h22 h28 h26 h31 h4)
  (fun h28 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 3 9 6 4 k (by decide) h1 h10 h18 h30 h42 h32 h4)
  (fun h30 => splitEdge (e 7 9) k
  (fun h44 => a 0 1 2 7 9 6 4 k (by decide) h1 h10 h22 h44 h42 h32 h4)
  (fun h44 => a 0 5 7 9 3 8 6 (!k) (by decide) h5 h37 h44 h30 h29 h41 h6)))
  (fun h42 => a 2 5 8 3 7 6 9 (!k) (by decide) h20 h38 h29 h28 h40 h42 h24)))))
  (fun h22 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => a 0 1 2 3 4 5 9 k (by decide) h1 h10 h18 h25 h31 h39 h9)
  (fun h9 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 5 9 4 k (by decide) h1 h10 h18 h26 h39 h35 h4)
  (fun h35 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 3 9 5 4 k (by decide) h1 h10 h18 h30 h39 h31 h4)
  (fun h30 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 2 3 5 7 4 k (by decide) h1 h10 h18 h26 h37 h33 h4)
  (fun h37 => splitEdge (e 7 9) k
  (fun h44 => a 1 2 3 4 7 9 5 k (by decide) h10 h18 h25 h33 h44 h39 h13)
  (fun h44 => a 0 5 7 9 3 8 6 (!k) (by decide) h5 h37 h44 h30 h29 h41 h6)))
  (fun h33 => a 0 8 5 2 7 4 9 (!k) (by decide) h8 h38 h20 h22 h33 h35 h9)))))
  (fun h39 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 3 6 7 4 k (by decide) h1 h10 h18 h27 h40 h33 h4)
  (fun h33 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => a 0 1 2 3 4 6 9 k (by decide) h1 h10 h18 h25 h32 h42 h9)
  (fun h9 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 6 9 4 k (by decide) h1 h10 h18 h27 h42 h35 h4)
  (fun h35 => a 0 8 5 2 7 4 9 (!k) (by decide) h8 h38 h20 h22 h33 h35 h9)))
  (fun h42 => a 0 6 9 2 7 4 8 (!k) (by decide) h6 h42 h24 h22 h33 h34 h8)))
  (fun h40 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 6 9 4 k (by decide) h1 h10 h18 h27 h42 h35 h4)
  (fun h35 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 3 9 6 4 k (by decide) h1 h10 h18 h30 h42 h32 h4)
  (fun h30 => splitEdge (e 8 9) k
  (fun h45 => a 0 1 2 8 9 6 4 k (by decide) h1 h10 h23 h45 h42 h32 h4)
  (fun h45 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 2 3 5 7 4 k (by decide) h1 h10 h18 h26 h37 h33 h4)
  (fun h37 => splitEdge (e 7 9) k
  (fun h44 => a 1 2 3 4 7 9 6 k (by decide) h10 h18 h25 h33 h44 h42 h14)
  (fun h44 => a 0 5 7 9 3 8 6 (!k) (by decide) h5 h37 h44 h30 h29 h41 h6)))
  (fun h33 => a 2 5 8 9 4 7 6 (!k) (by decide) h20 h38 h45 h35 h33 h40 h21)))))
  (fun h42 => a 0 2 7 6 9 5 8 (!k) (by decide) h2 h22 h40 h42 h39 h38 h8)))))))))))
  (fun h23 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 2 7 5 3 4 k (by decide) h1 h10 h22 h37 h26 h25 h4)
  (fun h37 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 7 6 3 4 k (by decide) h1 h10 h22 h40 h27 h25 h4)
  (fun h40 => splitEdge (e 3 7) k
  (fun h28 => a 0 1 2 7 3 5 4 k (by decide) h1 h10 h22 h28 h26 h31 h4)
  (fun h28 => splitEdge (e 0 7) k
  (fun h7 => a 0 4 3 5 1 2 7 k (by decide) h4 h25 h26 h13 h10 h22 h7)
  (fun h7 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 2 3 6 4 k (by decide) h1 h15 h22 h18 h27 h32 h4)
  (fun h15 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 6 3 2 7 4 k (by decide) h1 h14 h27 h18 h22 h33 h4)
  (fun h33 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 5 9) k
  (fun h39 => a 0 1 2 9 5 3 4 k (by decide) h1 h10 h24 h39 h26 h25 h4)
  (fun h39 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 9 6 3 4 k (by decide) h1 h10 h24 h42 h27 h25 h4)
  (fun h42 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 9 3 6 4 k (by decide) h1 h10 h24 h30 h27 h32 h4)
  (fun h30 => splitEdge (e 8 9) k
  (fun h45 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 9 8 3 4 k (by decide) h1 h10 h24 h45 h29 h25 h4)
  (fun h29 => a 0 2 8 3 9 5 7 (!k) (by decide) h2 h23 h29 h30 h39 h37 h7))
  (fun h45 => a 0 2 8 9 6 7 5 (!k) (by decide) h2 h23 h45 h42 h40 h37 h5)))))
  (fun h24 => splitEdge (e 5 8) k
  (fun h38 => splitEdge (e 0 8) k
  (fun h8 => a 0 1 2 3 4 5 8 k (by decide) h1 h10 h18 h25 h31 h38 h8)
  (fun h8 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 3 5 8 4 k (by decide) h1 h10 h18 h26 h38 h34 h4)
  (fun h34 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 3 8 5 4 k (by decide) h1 h10 h18 h29 h38 h31 h4)
  (fun h29 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 2 7 8 5 4 k (by decide) h1 h10 h22 h43 h38 h31 h4)
  (fun h43 => splitEdge (e 6 8) k
  (fun h41 => a 1 2 3 4 5 8 6 k (by decide) h10 h18 h25 h31 h38 h41 h14)
  (fun h41 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 7 9) k
  (fun h44 => a 0 1 9 7 2 3 4 k (by decide) h1 h17 h44 h22 h18 h25 h4)
  (fun h44 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 5 9) k
  (fun h39 => a 0 1 2 3 9 5 4 k (by decide) h1 h10 h18 h30 h39 h31 h4)
  (fun h39 => a 0 6 2 5 9 7 8 (!k) (by decide) h6 h21 h20 h39 h44 h43 h8))
  (fun h30 => a 0 5 7 9 3 8 6 (!k) (by decide) h5 h37 h44 h30 h29 h41 h6)))
  (fun h17 => a 1 7 4 8 6 2 9 (!k) (by decide) h15 h33 h34 h41 h21 h24 h17)))))))
  (fun h38 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 6 9 4 k (by decide) h1 h10 h18 h27 h42 h35 h4)
  (fun h35 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 3 9 6 4 k (by decide) h1 h10 h18 h30 h42 h32 h4)
  (fun h30 => splitEdge (e 8 9) k
  (fun h45 => splitEdge (e 7 9) k
  (fun h44 => a 0 1 2 7 9 6 4 k (by decide) h1 h10 h22 h44 h42 h32 h4)
  (fun h44 => splitEdge (e 1 8) k
  (fun h16 => a 1 2 3 4 6 9 8 k (by decide) h10 h18 h25 h32 h42 h45 h16)
  (fun h16 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 0 8) k
  (fun h8 => a 0 4 3 2 1 9 8 k (by decide) h4 h25 h18 h10 h17 h45 h8)
  (fun h8 => splitEdge (e 6 8) k
  (fun h41 => a 1 2 3 4 6 8 9 k (by decide) h10 h18 h25 h32 h41 h45 h17)
  (fun h41 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 2 7 8 3 4 k (by decide) h1 h10 h22 h43 h29 h25 h4)
  (fun h43 => a 0 6 2 9 4 7 8 (!k) (by decide) h6 h21 h24 h35 h33 h43 h8))
  (fun h29 => a 0 5 7 9 3 8 6 (!k) (by decide) h5 h37 h44 h30 h29 h41 h6))))
  (fun h17 => a 1 8 2 6 7 3 9 (!k) (by decide) h16 h23 h21 h40 h28 h30 h17))))
  (fun h45 => a 2 5 8 9 4 7 6 (!k) (by decide) h20 h38 h45 h35 h33 h40 h21))))
  (fun h42 => a 0 6 9 2 8 5 7 (!k) (by decide) h6 h42 h24 h23 h38 h37 h7))))))))))
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 5 9) k
  (fun h39 => a 0 1 2 9 5 3 4 k (by decide) h1 h10 h24 h39 h26 h25 h4)
  (fun h39 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 9 6 3 4 k (by decide) h1 h10 h24 h42 h27 h25 h4)
  (fun h42 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 9 3 6 4 k (by decide) h1 h10 h24 h30 h27 h32 h4)
  (fun h30 => splitEdge (e 0 9) k
  (fun h9 => a 0 4 3 5 1 2 9 k (by decide) h4 h25 h26 h13 h10 h24 h9)
  (fun h9 => splitEdge (e 1 9) k
  (fun h17 => a 0 1 9 2 3 5 4 k (by decide) h1 h17 h24 h18 h26 h31 h4)
  (fun h17 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 6 3 2 9 4 k (by decide) h1 h14 h27 h18 h24 h35 h4)
  (fun h35 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 3 6 7 4 k (by decide) h1 h10 h18 h27 h40 h33 h4)
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 5 7 6 3 4 k (by decide) h1 h13 h37 h40 h27 h25 h4)
  (fun h37 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 0 8) k
  (fun h8 => a 0 4 5 3 2 1 8 k (by decide) h4 h31 h26 h18 h10 h16 h8)
  (fun h8 => splitEdge (e 5 8) k
  (fun h38 => a 1 2 3 6 4 5 8 k (by decide) h10 h18 h27 h32 h31 h38 h16)
  (fun h38 => a 0 8 5 2 7 4 9 (!k) (by decide) h8 h38 h20 h22 h33 h35 h9)))
  (fun h16 => a 1 8 2 5 7 4 9 (!k) (by decide) h16 h23 h20 h37 h33 h35 h17))))
  (fun h40 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 2 3 5 8 4 k (by decide) h1 h10 h18 h26 h38 h34 h4)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 3 6 8 4 k (by decide) h1 h10 h18 h27 h41 h34 h4)
  (fun h41 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 8) k
  (fun h16 => a 0 4 5 3 2 1 8 k (by decide) h4 h31 h26 h18 h10 h16 h8)
  (fun h16 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 2 3 7 5 4 k (by decide) h1 h10 h18 h28 h37 h31 h4)
  (fun h37 => splitEdge (e 7 9) k
  (fun h44 => a 0 1 2 9 7 3 4 k (by decide) h1 h10 h24 h44 h28 h25 h4)
  (fun h44 => splitEdge (e 3 8) k
  (fun h29 => a 0 4 5 1 2 3 8 k (by decide) h4 h31 h13 h10 h18 h29 h8)
  (fun h29 => a 0 5 7 9 3 8 6 (!k) (by decide) h5 h37 h44 h30 h29 h41 h6))))
  (fun h28 => a 1 8 2 6 7 3 9 (!k) (by decide) h16 h23 h21 h40 h28 h30 h17)))
  (fun h8 => a 0 2 7 6 9 5 8 (!k) (by decide) h2 h22 h40 h42 h39 h38 h8))))
  (fun h34 => a 0 6 7 2 8 4 9 (!k) (by decide) h6 h40 h22 h23 h34 h35 h9)))))))))
  (fun h24 => splitEdge (e 5 8) k
  (fun h38 => splitEdge (e 0 8) k
  (fun h8 => a 0 1 2 3 4 5 8 k (by decide) h1 h10 h18 h25 h31 h38 h8)
  (fun h8 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 3 5 8 4 k (by decide) h1 h10 h18 h26 h38 h34 h4)
  (fun h34 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 3 8 5 4 k (by decide) h1 h10 h18 h29 h38 h31 h4)
  (fun h29 => splitEdge (e 6 8) k
  (fun h41 => a 1 2 3 4 5 8 6 k (by decide) h10 h18 h25 h31 h38 h41 h14)
  (fun h41 => splitEdge (e 1 8) k
  (fun h16 => a 1 2 3 6 4 5 8 k (by decide) h10 h18 h27 h32 h31 h38 h16)
  (fun h16 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 3 6 7 4 k (by decide) h1 h10 h18 h27 h40 h33 h4)
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 5 7 6 3 4 k (by decide) h1 h13 h37 h40 h27 h25 h4)
  (fun h37 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 6 9 4 k (by decide) h1 h10 h18 h27 h42 h35 h4)
  (fun h35 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 3 9 6 4 k (by decide) h1 h10 h18 h30 h42 h32 h4)
  (fun h30 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 7 9) k
  (fun h44 => a 0 1 9 7 6 3 4 k (by decide) h1 h17 h44 h40 h27 h25 h4)
  (fun h44 => a 0 5 7 9 3 8 6 (!k) (by decide) h5 h37 h44 h30 h29 h41 h6))
  (fun h17 => a 1 8 2 5 7 4 9 (!k) (by decide) h16 h23 h20 h37 h33 h35 h17))))
  (fun h42 => a 0 6 9 2 7 4 8 (!k) (by decide) h6 h42 h24 h22 h33 h34 h8))))
  (fun h40 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => a 0 1 2 3 4 5 9 k (by decide) h1 h10 h18 h25 h31 h39 h9)
  (fun h9 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 5 9 4 k (by decide) h1 h10 h18 h26 h39 h35 h4)
  (fun h35 => a 0 6 7 2 8 4 9 (!k) (by decide) h6 h40 h22 h23 h34 h35 h9)))
  (fun h39 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 2 3 5 8 7 k (by decide) h1 h10 h18 h26 h38 h43 h7)
  (fun h43 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 4 9 7 k (by decide) h1 h10 h18 h25 h35 h44 h7)
  (fun h35 => a 0 2 9 4 8 7 6 (!k) (by decide) h2 h24 h35 h34 h43 h40 h6))
  (fun h44 => a 0 6 2 5 9 7 8 (!k) (by decide) h6 h21 h20 h39 h44 h43 h8)))
  (fun h7 => splitEdge (e 8 9) k
  (fun h45 => splitEdge (e 1 9) k
  (fun h17 => a 1 2 3 4 5 8 9 k (by decide) h10 h18 h25 h31 h38 h45 h17)
  (fun h17 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 5 8 9 3 4 k (by decide) h1 h13 h38 h45 h30 h25 h4)
  (fun h30 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 2 3 7 5 4 k (by decide) h1 h10 h18 h28 h37 h31 h4)
  (fun h37 => a 0 2 8 3 9 5 7 (!k) (by decide) h2 h23 h29 h30 h39 h37 h7))
  (fun h28 => a 1 8 2 6 7 3 9 (!k) (by decide) h16 h23 h21 h40 h28 h30 h17))))
  (fun h45 => a 0 5 9 8 2 6 7 (!k) (by decide) h5 h39 h45 h23 h21 h40 h7))))))))))
  (fun h38 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 0 7) k
  (fun h7 => a 0 1 2 3 4 6 7 k (by decide) h1 h10 h18 h25 h32 h40 h7)
  (fun h7 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 3 6 7 4 k (by decide) h1 h10 h18 h27 h40 h33 h4)
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 5 7 6 3 4 k (by decide) h1 h13 h37 h40 h27 h25 h4)
  (fun h37 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => a 0 1 2 3 4 6 9 k (by decide) h1 h10 h18 h25 h32 h42 h9)
  (fun h9 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 6 9 4 k (by decide) h1 h10 h18 h27 h42 h35 h4)
  (fun h35 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 3 9 6 4 k (by decide) h1 h10 h18 h30 h42 h32 h4)
  (fun h30 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 3 4 6 8 k (by decide) h1 h10 h18 h25 h32 h41 h8)
  (fun h41 => splitEdge (e 1 8) k
  (fun h16 => a 0 4 5 3 2 1 8 k (by decide) h4 h31 h26 h18 h10 h16 h8)
  (fun h16 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 7 9) k
  (fun h44 => a 0 1 9 7 6 3 4 k (by decide) h1 h17 h44 h40 h27 h25 h4)
  (fun h44 => splitEdge (e 3 8) k
  (fun h29 => a 0 4 5 1 2 3 8 k (by decide) h4 h31 h13 h10 h18 h29 h8)
  (fun h29 => a 0 5 7 9 3 8 6 (!k) (by decide) h5 h37 h44 h30 h29 h41 h6)))
  (fun h17 => a 1 8 2 5 7 4 9 (!k) (by decide) h16 h23 h20 h37 h33 h35 h17))))
  (fun h8 => a 0 8 5 2 7 4 9 (!k) (by decide) h8 h38 h20 h22 h33 h35 h9)))))
  (fun h42 => a 0 6 9 2 8 5 7 (!k) (by decide) h6 h42 h24 h23 h38 h37 h7)))))
  (fun h40 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => a 0 1 2 3 4 6 9 k (by decide) h1 h10 h18 h25 h32 h42 h9)
  (fun h9 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 6 9 4 k (by decide) h1 h10 h18 h27 h42 h35 h4)
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => a 1 2 3 4 5 9 6 k (by decide) h10 h18 h25 h31 h39 h42 h14)
  (fun h39 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 8 9) k
  (fun h45 => a 1 2 3 4 8 9 6 k (by decide) h10 h18 h25 h34 h45 h42 h14)
  (fun h45 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 0 7) k
  (fun h7 => a 0 1 2 3 6 4 7 k (by decide) h1 h10 h18 h27 h32 h33 h7)
  (fun h7 => a 0 5 9 8 2 6 7 (!k) (by decide) h5 h39 h45 h23 h21 h40 h7))
  (fun h33 => a 2 5 8 9 4 7 6 (!k) (by decide) h20 h38 h45 h35 h33 h40 h21)))
  (fun h34 => a 0 6 7 2 8 4 9 (!k) (by decide) h6 h40 h22 h23 h34 h35 h9)))))
  (fun h42 => splitEdge (e 7 8) k
  (fun h43 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 2 3 4 5 7 k (by decide) h1 h10 h18 h25 h31 h37 h7)
  (fun h37 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 3 4 8 7 k (by decide) h1 h10 h18 h25 h34 h43 h7)
  (fun h34 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 3 6 4 7 k (by decide) h1 h10 h18 h27 h32 h33 h7)
  (fun h33 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 3 6 8 7 k (by decide) h1 h10 h18 h27 h41 h43 h7)
  (fun h41 => splitEdge (e 8 9) k
  (fun h45 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 1 7) k
  (fun h15 => a 0 4 3 2 1 7 8 k (by decide) h4 h25 h18 h10 h15 h43 h8)
  (fun h15 => splitEdge (e 1 9) k
  (fun h17 => a 0 4 3 2 1 9 8 k (by decide) h4 h25 h18 h10 h17 h45 h8)
  (fun h17 => a 1 7 4 8 6 2 9 (!k) (by decide) h15 h33 h34 h41 h21 h24 h17)))
  (fun h8 => a 0 6 9 2 7 4 8 (!k) (by decide) h6 h42 h24 h22 h33 h34 h8))
  (fun h45 => a 0 2 8 9 6 7 5 (!k) (by decide) h2 h23 h45 h42 h40 h37 h5))))))
  (fun h7 => splitEdge (e 5 7) k
  (fun h37 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 3 5 7 4 k (by decide) h1 h10 h18 h26 h37 h33 h4)
  (fun h33 => splitEdge (e 3 7) k
  (fun h28 => a 0 1 2 3 7 5 4 k (by decide) h1 h10 h18 h28 h37 h31 h4)
  (fun h28 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 0 8) k
  (fun h8 => a 0 4 5 1 2 3 8 k (by decide) h4 h31 h13 h10 h18 h29 h8)
  (fun h8 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => a 0 1 2 3 4 5 9 k (by decide) h1 h10 h18 h25 h31 h39 h9)
  (fun h9 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 5 9 4 k (by decide) h1 h10 h18 h26 h39 h35 h4)
  (fun h35 => a 0 8 5 2 7 4 9 (!k) (by decide) h8 h38 h20 h22 h33 h35 h9)))
  (fun h39 => a 0 2 7 6 9 5 8 (!k) (by decide) h2 h22 h40 h42 h39 h38 h8)))
  (fun h29 => a 2 5 8 3 7 6 9 (!k) (by decide) h20 h38 h29 h28 h40 h42 h24))))
  (fun h37 => a 0 6 9 2 8 5 7 (!k) (by decide) h6 h42 h24 h23 h38 h37 h7)))
  (fun h43 => a 0 5 8 7 2 9 6 (!k) (by decide) h5 h38 h43 h22 h24 h42 h6)))))))))
  (fun h13 => r5 0 1 2 (by decide) h5 h13 h20)))
  (fun h32 => r6 0 2 4 (by decide) h6 h21 h32))
  (fun h27 => r6 0 2 3 (by decide) h6 h21 h27))))
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => a 0 1 2 3 5 4 6 k (by decide) h1 h10 h18 h26 h31 h32 h6)
  (fun h32 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 1 5) k
  (fun h13 => a 0 4 3 5 1 2 6 k (by decide) h4 h25 h26 h13 h10 h21 h6)
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => a 0 1 2 6 3 4 5 k (by decide) h1 h10 h21 h27 h25 h31 h5)
  (fun h5 => r5 0 1 2 (by decide) h5 h13 h20)))
  (fun h27 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h21 => r6 1 2 4 (by decide) h14 h21 h32)))
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 1 5) k
  (fun h13 => a 0 1 5 3 2 6 4 k (by decide) h1 h13 h26 h18 h21 h32 h4)
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => a 0 1 2 3 6 4 5 k (by decide) h1 h10 h18 h27 h32 h31 h5)
  (fun h5 => r5 0 1 2 (by decide) h5 h13 h20)))
  (fun h32 => r6 0 1 4 (by decide) h6 h14 h32))
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21))))
  (fun h31 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 4 6) k
  (fun h32 => a 0 1 5 3 2 6 4 k (by decide) h1 h13 h26 h18 h21 h32 h4)
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => a 0 4 3 2 6 1 5 k (by decide) h4 h25 h18 h21 h14 h13 h5)
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => a 0 4 3 5 1 2 6 k (by decide) h4 h25 h26 h13 h10 h21 h6)
  (fun h6 => r6 0 1 4 (by decide) h6 h14 h32))))
  (fun h21 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 3 6) k
  (fun h27 => a 0 4 6 3 2 1 5 k (by decide) h4 h32 h27 h18 h10 h13 h5)
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => a 0 5 1 2 3 4 6 k (by decide) h5 h13 h10 h18 h25 h32 h6)
  (fun h6 => r6 0 2 3 (by decide) h6 h21 h27)))
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 2 4) k
  (fun h19 => a 0 4 2 3 5 1 6 k (by decide) h4 h19 h18 h26 h13 h14 h6)
  (fun h19 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 9 6 3 4 k (by decide) h1 h10 h24 h42 h27 h25 h4)
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => a 0 4 3 5 1 2 9 k (by decide) h4 h25 h26 h13 h10 h24 h9)
  (fun h9 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 9 4 3 5 k (by decide) h1 h10 h24 h35 h25 h26 h5)
  (fun h35 => splitEdge (e 1 9) k
  (fun h17 => a 0 4 3 2 9 1 6 k (by decide) h4 h25 h18 h24 h17 h14 h6)
  (fun h17 => splitEdge (e 3 9) k
  (fun h30 => a 0 4 3 9 2 1 6 k (by decide) h4 h25 h30 h24 h10 h14 h6)
  (fun h30 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 3 4 7 6 k (by decide) h1 h10 h18 h25 h33 h40 h6)
  (fun h40 => splitEdge (e 3 7) k
  (fun h28 => a 0 4 7 3 2 1 6 k (by decide) h4 h33 h28 h18 h10 h14 h6)
  (fun h28 => splitEdge (e 1 7) k
  (fun h15 => a 0 4 7 1 2 3 5 k (by decide) h4 h33 h15 h10 h18 h26 h5)
  (fun h15 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 2 8 5 3 4 k (by decide) h1 h10 h23 h38 h26 h25 h4)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 8 6 3 4 k (by decide) h1 h10 h23 h41 h27 h25 h4)
  (fun h41 => a 1 7 6 8 5 4 9 (!k) (by decide) h15 h40 h41 h38 h31 h35 h17)))
  (fun h23 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => a 0 4 3 2 1 8 5 k (by decide) h4 h25 h18 h10 h16 h38 h5)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => a 0 4 3 2 1 8 6 k (by decide) h4 h25 h18 h10 h16 h41 h6)
  (fun h41 => a 1 7 6 8 5 4 9 (!k) (by decide) h15 h40 h41 h38 h31 h35 h17)))
  (fun h16 => a 1 8 2 6 7 3 9 (!k) (by decide) h16 h23 h21 h40 h28 h30 h17))))))
  (fun h33 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 2 8 5 3 4 k (by decide) h1 h10 h23 h38 h26 h25 h4)
  (fun h38 => splitEdge (e 3 8) k
  (fun h29 => a 0 4 3 8 2 1 5 k (by decide) h4 h25 h29 h23 h10 h13 h5)
  (fun h29 => splitEdge (e 0 8) k
  (fun h8 => a 0 4 3 5 1 2 8 k (by decide) h4 h25 h26 h13 h10 h23 h8)
  (fun h8 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 7 6 3 4 k (by decide) h1 h10 h22 h40 h27 h25 h4)
  (fun h40 => a 3 8 5 4 7 6 9 (!k) (by decide) h29 h38 h31 h33 h40 h42 h30))
  (fun h22 => a 0 8 5 2 7 4 9 (!k) (by decide) h8 h38 h20 h22 h33 h35 h9)))))
  (fun h23 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 2 7 6 3 4 k (by decide) h1 h10 h22 h40 h27 h25 h4)
  (fun h22 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 2 3 6 7 5 k (by decide) h1 h10 h18 h27 h40 h37 h5)
  (fun h37 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 8 9) k
  (fun h45 => a 0 1 8 9 2 3 4 k (by decide) h1 h16 h45 h24 h18 h25 h4)
  (fun h45 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 8 7 6 3 4 k (by decide) h1 h16 h43 h40 h27 h25 h4)
  (fun h43 => a 2 5 4 6 9 8 7 (!k) (by decide) h20 h31 h32 h42 h45 h43 h22)))
  (fun h16 => a 1 8 2 5 7 4 9 (!k) (by decide) h16 h23 h20 h37 h33 h35 h17))))
  (fun h40 => splitEdge (e 5 8) k
  (fun h38 => splitEdge (e 1 8) k
  (fun h16 => a 0 4 3 2 1 8 5 k (by decide) h4 h25 h18 h10 h16 h38 h5)
  (fun h16 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 7 9) k
  (fun h44 => a 0 1 2 9 7 3 4 k (by decide) h1 h10 h24 h44 h28 h25 h4)
  (fun h44 => splitEdge (e 5 7) k
  (fun h37 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 2 7 5 3 4 k (by decide) h1 h10 h22 h37 h26 h25 h4)
  (fun h22 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 8 9) k
  (fun h45 => a 0 1 2 9 8 3 4 k (by decide) h1 h10 h24 h45 h29 h25 h4)
  (fun h45 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 2 3 7 8 5 k (by decide) h1 h10 h18 h28 h43 h38 h5)
  (fun h43 => a 2 5 4 6 9 8 7 (!k) (by decide) h20 h31 h32 h42 h45 h43 h22)))
  (fun h29 => a 2 5 4 7 9 3 8 (!k) (by decide) h20 h31 h33 h44 h30 h29 h23)))
  (fun h37 => a 1 8 2 5 7 4 9 (!k) (by decide) h16 h23 h20 h37 h33 h35 h17)))
  (fun h28 => a 1 8 2 6 7 3 9 (!k) (by decide) h16 h23 h21 h40 h28 h30 h17)))
  (fun h38 => splitEdge (e 8 9) k
  (fun h45 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 9 8 3 4 k (by decide) h1 h10 h24 h45 h29 h25 h4)
  (fun h29 => a 3 8 5 4 7 6 9 (!k) (by decide) h29 h38 h31 h33 h40 h42 h30))
  (fun h45 => a 2 5 8 9 4 7 6 (!k) (by decide) h20 h38 h45 h35 h33 h40 h21)))))))))))
  (fun h24 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 2 3 4 7 5 k (by decide) h1 h10 h18 h25 h33 h37 h5)
  (fun h37 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 3 4 7 6 k (by decide) h1 h10 h18 h25 h33 h40 h6)
  (fun h40 => splitEdge (e 0 7) k
  (fun h7 => a 0 5 1 2 3 4 7 k (by decide) h5 h13 h10 h18 h25 h33 h7)
  (fun h7 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 2 7 4 3 5 k (by decide) h1 h10 h22 h33 h25 h26 h5)
  (fun h22 => splitEdge (e 3 7) k
  (fun h28 => a 0 4 7 3 2 1 6 k (by decide) h4 h33 h28 h18 h10 h14 h6)
  (fun h28 => splitEdge (e 1 7) k
  (fun h15 => a 0 4 7 1 2 3 5 k (by decide) h4 h33 h15 h10 h18 h26 h5)
  (fun h15 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 2 8 5 3 4 k (by decide) h1 h10 h23 h38 h26 h25 h4)
  (fun h38 => splitEdge (e 3 8) k
  (fun h29 => a 0 4 3 8 2 1 5 k (by decide) h4 h25 h29 h23 h10 h13 h5)
  (fun h29 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 5 3 2 8 4 k (by decide) h1 h13 h26 h18 h23 h34 h4)
  (fun h34 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => a 0 4 3 2 1 6 9 k (by decide) h4 h25 h18 h10 h14 h42 h9)
  (fun h9 => a 0 7 3 8 4 2 9 (!k) (by decide) h7 h28 h29 h34 h19 h24 h9))
  (fun h42 => a 2 5 8 3 7 6 9 (!k) (by decide) h20 h38 h29 h28 h40 h42 h24)))))
  (fun h23 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 3 5 9 6 k (by decide) h1 h10 h18 h26 h39 h42 h6)
  (fun h42 => splitEdge (e 7 9) k
  (fun h44 => a 1 2 3 4 7 9 5 k (by decide) h10 h18 h25 h33 h44 h39 h13)
  (fun h44 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 2 3 4 8 5 k (by decide) h1 h10 h18 h25 h34 h38 h5)
  (fun h38 => a 2 8 5 4 6 7 9 (!k) (by decide) h23 h38 h31 h32 h40 h44 h24))
  (fun h34 => a 2 5 7 9 6 4 8 (!k) (by decide) h20 h37 h44 h42 h32 h34 h23))))
  (fun h39 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 2 3 4 8 5 k (by decide) h1 h10 h18 h25 h34 h38 h5)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 3 4 8 6 k (by decide) h1 h10 h18 h25 h34 h41 h6)
  (fun h41 => splitEdge (e 7 8) k
  (fun h43 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 3 8 7 4 k (by decide) h1 h10 h18 h29 h43 h33 h4)
  (fun h29 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 3 4 9 6 k (by decide) h1 h10 h18 h25 h35 h42 h6)
  (fun h42 => a 2 5 8 3 7 6 9 (!k) (by decide) h20 h38 h29 h28 h40 h42 h24))
  (fun h35 => a 3 7 5 9 4 6 8 (!k) (by decide) h28 h37 h39 h35 h32 h41 h29)))
  (fun h43 => a 2 4 6 7 8 5 9 (!k) (by decide) h19 h32 h40 h43 h38 h39 h24))))
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => splitEdge (e 1 8) k
  (fun h16 => a 0 4 3 2 1 8 5 k (by decide) h4 h25 h18 h10 h16 h38 h5)
  (fun h16 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 3 5 8 6 k (by decide) h1 h10 h18 h26 h38 h41 h6)
  (fun h41 => splitEdge (e 7 8) k
  (fun h43 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 3 8 7 4 k (by decide) h1 h10 h18 h29 h43 h33 h4)
  (fun h29 => splitEdge (e 4 9) k
  (fun h35 => a 0 4 9 3 2 1 6 k (by decide) h4 h35 h30 h18 h10 h14 h6)
  (fun h35 => a 3 7 5 9 4 6 8 (!k) (by decide) h28 h37 h39 h35 h32 h41 h29)))
  (fun h43 => a 2 7 8 6 4 5 9 (!k) (by decide) h22 h43 h41 h32 h31 h39 h24)))
  (fun h30 => a 1 7 3 9 5 4 8 (!k) (by decide) h15 h28 h30 h39 h31 h34 h16)))
  (fun h38 => splitEdge (e 7 8) k
  (fun h43 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 3 8 7 4 k (by decide) h1 h10 h18 h29 h43 h33 h4)
  (fun h29 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => a 0 4 3 2 1 6 9 k (by decide) h4 h25 h18 h10 h14 h42 h9)
  (fun h9 => a 0 7 3 8 4 2 9 (!k) (by decide) h7 h28 h29 h34 h19 h24 h9))
  (fun h42 => a 2 5 8 3 7 6 9 (!k) (by decide) h20 h38 h29 h28 h40 h42 h24)))
  (fun h43 => a 2 4 6 7 8 5 9 (!k) (by decide) h19 h32 h40 h43 h38 h39 h24))))))))))))
  (fun h33 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 2 8 5 3 4 k (by decide) h1 h10 h23 h38 h26 h25 h4)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 8 6 3 4 k (by decide) h1 h10 h23 h41 h27 h25 h4)
  (fun h41 => splitEdge (e 3 8) k
  (fun h29 => a 0 4 3 8 2 1 5 k (by decide) h4 h25 h29 h23 h10 h13 h5)
  (fun h29 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 5 3 2 8 4 k (by decide) h1 h13 h26 h18 h23 h34 h4)
  (fun h34 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 2 7 6 3 4 k (by decide) h1 h10 h22 h40 h27 h25 h4)
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => a 0 4 3 2 1 7 6 k (by decide) h4 h25 h18 h10 h15 h40 h6)
  (fun h15 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => a 0 4 3 2 1 9 5 k (by decide) h4 h25 h18 h10 h17 h39 h5)
  (fun h39 => splitEdge (e 7 8) k
  (fun h43 => a 0 4 3 2 8 7 6 k (by decide) h4 h25 h18 h23 h43 h40 h6)
  (fun h43 => a 2 7 8 6 4 5 9 (!k) (by decide) h22 h43 h41 h32 h31 h39 h24)))
  (fun h17 => a 1 7 4 8 6 2 9 (!k) (by decide) h15 h33 h34 h41 h21 h24 h17))))
  (fun h40 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 3 4 9 6 k (by decide) h1 h10 h18 h25 h35 h42 h6)
  (fun h42 => splitEdge (e 3 7) k
  (fun h28 => a 0 1 2 3 7 9 4 k (by decide) h1 h10 h18 h28 h44 h35 h4)
  (fun h28 => a 2 5 8 3 7 6 9 (!k) (by decide) h20 h38 h29 h28 h40 h42 h24)))
  (fun h35 => splitEdge (e 8 9) k
  (fun h45 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 8 9 3 4 k (by decide) h1 h10 h23 h45 h30 h25 h4)
  (fun h30 => splitEdge (e 1 9) k
  (fun h17 => a 0 1 9 8 2 3 4 k (by decide) h1 h17 h45 h23 h18 h25 h4)
  (fun h17 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 7 8 2 3 4 k (by decide) h1 h15 h43 h23 h18 h25 h4)
  (fun h43 => a 2 4 9 3 8 7 6 (!k) (by decide) h19 h35 h30 h29 h43 h40 h21))
  (fun h15 => a 1 7 4 8 6 2 9 (!k) (by decide) h15 h33 h34 h41 h21 h24 h17))))
  (fun h45 => a 2 5 8 9 4 7 6 (!k) (by decide) h20 h38 h45 h35 h33 h40 h21)))
  (fun h44 => a 2 5 8 4 6 7 9 (!k) (by decide) h20 h38 h34 h32 h40 h44 h24)))))))
  (fun h23 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 2 7 6 3 4 k (by decide) h1 h10 h22 h40 h27 h25 h4)
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => a 0 4 3 2 1 7 6 k (by decide) h4 h25 h18 h10 h15 h40 h6)
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 2 3 6 7 5 k (by decide) h1 h10 h18 h27 h40 h37 h5)
  (fun h37 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 2 3 4 8 5 k (by decide) h1 h10 h18 h25 h34 h38 h5)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 3 4 8 6 k (by decide) h1 h10 h18 h25 h34 h41 h6)
  (fun h41 => splitEdge (e 0 8) k
  (fun h8 => a 0 6 1 2 3 4 8 k (by decide) h6 h14 h10 h18 h25 h34 h8)
  (fun h8 => splitEdge (e 7 8) k
  (fun h43 => a 1 2 3 4 8 7 6 k (by decide) h10 h18 h25 h34 h43 h40 h14)
  (fun h43 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 4 9 5 k (by decide) h1 h10 h18 h25 h35 h39 h5)
  (fun h35 => splitEdge (e 0 9) k
  (fun h9 => a 0 4 3 2 1 5 9 k (by decide) h4 h25 h18 h10 h13 h39 h9)
  (fun h9 => a 0 8 5 2 7 4 9 (!k) (by decide) h8 h38 h20 h22 h33 h35 h9)))
  (fun h39 => a 2 7 8 6 4 5 9 (!k) (by decide) h22 h43 h41 h32 h31 h39 h24))))))
  (fun h34 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 3 4 9 6 k (by decide) h1 h10 h18 h25 h35 h42 h6)
  (fun h42 => splitEdge (e 7 9) k
  (fun h44 => a 1 2 3 4 9 7 6 k (by decide) h10 h18 h25 h35 h44 h40 h14)
  (fun h44 => a 2 5 7 9 6 4 8 (!k) (by decide) h20 h37 h44 h42 h32 h34 h23)))
  (fun h35 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 1 8) k
  (fun h16 => a 0 4 3 2 1 8 6 k (by decide) h4 h25 h18 h10 h16 h41 h6)
  (fun h16 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 6 9) k
  (fun h42 => a 0 4 3 2 1 9 6 k (by decide) h4 h25 h18 h10 h17 h42 h6)
  (fun h42 => splitEdge (e 7 9) k
  (fun h44 => a 0 1 9 7 6 3 4 k (by decide) h1 h17 h44 h40 h27 h25 h4)
  (fun h44 => a 2 5 7 9 6 4 8 (!k) (by decide) h20 h37 h44 h42 h32 h34 h23)))
  (fun h17 => a 1 8 2 5 7 4 9 (!k) (by decide) h16 h23 h20 h37 h33 h35 h17)))
  (fun h41 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 6 9) k
  (fun h42 => a 0 4 3 2 1 9 6 k (by decide) h4 h25 h18 h10 h17 h42 h6)
  (fun h42 => splitEdge (e 7 9) k
  (fun h44 => a 0 1 9 7 6 3 4 k (by decide) h1 h17 h44 h40 h27 h25 h4)
  (fun h44 => a 2 5 7 9 6 4 8 (!k) (by decide) h20 h37 h44 h42 h32 h34 h23)))
  (fun h17 => a 1 7 4 8 6 2 9 (!k) (by decide) h15 h33 h34 h41 h21 h24 h17))))))))
  (fun h40 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 2 3 4 8 5 k (by decide) h1 h10 h18 h25 h34 h38 h5)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 3 4 8 6 k (by decide) h1 h10 h18 h25 h34 h41 h6)
  (fun h41 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 4 9 5 k (by decide) h1 h10 h18 h25 h35 h39 h5)
  (fun h35 => splitEdge (e 1 9) k
  (fun h17 => a 0 4 3 2 1 9 5 k (by decide) h4 h25 h18 h10 h17 h39 h5)
  (fun h17 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => a 0 4 3 2 1 7 5 k (by decide) h4 h25 h18 h10 h15 h37 h5)
  (fun h37 => splitEdge (e 1 8) k
  (fun h16 => a 0 4 8 1 2 3 6 k (by decide) h4 h34 h16 h10 h18 h27 h6)
  (fun h16 => a 1 8 2 5 7 4 9 (!k) (by decide) h16 h23 h20 h37 h33 h35 h17)))
  (fun h15 => a 1 7 6 8 5 4 9 (!k) (by decide) h15 h40 h41 h38 h31 h35 h17))))
  (fun h39 => a 2 8 6 7 4 5 9 (!k) (by decide) h23 h41 h40 h33 h31 h39 h24))))
  (fun h34 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => a 0 1 2 3 4 9 5 k (by decide) h1 h10 h18 h25 h35 h39 h5)
  (fun h39 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 1 8) k
  (fun h16 => a 0 4 3 2 1 8 6 k (by decide) h4 h25 h18 h10 h16 h41 h6)
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 2 3 5 8 6 k (by decide) h1 h10 h18 h26 h38 h41 h6)
  (fun h38 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 3 7) k
  (fun h28 => a 0 1 2 3 7 9 4 k (by decide) h1 h10 h18 h28 h44 h35 h4)
  (fun h28 => splitEdge (e 3 9) k
  (fun h30 => a 0 4 9 3 2 1 6 k (by decide) h4 h35 h30 h18 h10 h14 h6)
  (fun h30 => splitEdge (e 1 9) k
  (fun h17 => a 0 4 9 1 2 3 5 k (by decide) h4 h35 h17 h10 h18 h26 h5)
  (fun h17 => a 1 8 2 6 7 3 9 (!k) (by decide) h16 h23 h21 h40 h28 h30 h17))))
  (fun h44 => a 2 5 8 4 6 7 9 (!k) (by decide) h20 h38 h34 h32 h40 h44 h24))))
  (fun h41 => a 2 8 6 7 4 5 9 (!k) (by decide) h23 h41 h40 h33 h31 h39 h24)))
  (fun h35 => splitEdge (e 5 8) k
  (fun h38 => splitEdge (e 1 8) k
  (fun h16 => a 0 4 3 2 1 8 5 k (by decide) h4 h25 h18 h10 h16 h38 h5)
  (fun h16 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 3 5 8 6 k (by decide) h1 h10 h18 h26 h38 h41 h6)
  (fun h41 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 1 9) k
  (fun h17 => a 0 4 3 2 1 9 5 k (by decide) h4 h25 h18 h10 h17 h39 h5)
  (fun h17 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => a 0 4 3 2 1 7 5 k (by decide) h4 h25 h18 h10 h15 h37 h5)
  (fun h37 => a 1 8 2 5 7 4 9 (!k) (by decide) h16 h23 h20 h37 h33 h35 h17))
  (fun h15 => a 1 7 4 8 6 2 9 (!k) (by decide) h15 h33 h34 h41 h21 h24 h17)))
  (fun h39 => a 2 8 6 7 4 5 9 (!k) (by decide) h23 h41 h40 h33 h31 h39 h24))))
  (fun h38 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 8 9) k
  (fun h45 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => a 0 4 3 2 1 5 9 k (by decide) h4 h25 h18 h10 h13 h39 h9)
  (fun h9 => splitEdge (e 1 9) k
  (fun h17 => a 0 4 3 2 1 9 5 k (by decide) h4 h25 h18 h10 h17 h39 h5)
  (fun h17 => splitEdge (e 0 8) k
  (fun h8 => a 0 1 2 3 5 9 8 k (by decide) h1 h10 h18 h26 h39 h45 h8)
  (fun h8 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 2 7 5 3 4 k (by decide) h1 h10 h22 h37 h26 h25 h4)
  (fun h37 => splitEdge (e 1 7) k
  (fun h15 => a 0 4 3 2 7 1 6 k (by decide) h4 h25 h18 h22 h15 h14 h6)
  (fun h15 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 1 8) k
  (fun h16 => a 0 4 3 2 1 8 6 k (by decide) h4 h25 h18 h10 h16 h41 h6)
  (fun h16 => a 1 8 2 5 7 4 9 (!k) (by decide) h16 h23 h20 h37 h33 h35 h17))
  (fun h41 => a 1 7 4 8 6 2 9 (!k) (by decide) h15 h33 h34 h41 h21 h24 h17))))
  (fun h22 => a 0 8 5 2 7 4 9 (!k) (by decide) h8 h38 h20 h22 h33 h35 h9)))))
  (fun h39 => splitEdge (e 7 8) k
  (fun h43 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 0 8) k
  (fun h8 => a 0 4 3 2 1 6 8 k (by decide) h4 h25 h18 h10 h14 h41 h8)
  (fun h8 => splitEdge (e 1 8) k
  (fun h16 => a 0 4 3 2 1 8 6 k (by decide) h4 h25 h18 h10 h16 h41 h6)
  (fun h16 => splitEdge (e 3 7) k
  (fun h28 => a 0 1 2 3 7 8 6 k (by decide) h1 h10 h18 h28 h43 h41 h6)
  (fun h28 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 3 9 8 6 k (by decide) h1 h10 h18 h30 h45 h41 h6)
  (fun h30 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 0 9) k
  (fun h9 => a 0 4 3 2 1 7 9 k (by decide) h4 h25 h18 h10 h15 h44 h9)
  (fun h9 => splitEdge (e 2 7) k
  (fun h22 => a 0 4 3 2 7 1 6 k (by decide) h4 h25 h18 h22 h15 h14 h6)
  (fun h22 => a 0 8 5 2 7 4 9 (!k) (by decide) h8 h38 h20 h22 h33 h35 h9)))
  (fun h15 => a 1 7 3 9 5 4 8 (!k) (by decide) h15 h28 h30 h39 h31 h34 h16))))))
  (fun h41 => a 2 8 6 7 4 5 9 (!k) (by decide) h23 h41 h40 h33 h31 h39 h24))
  (fun h43 => a 2 4 6 7 8 5 9 (!k) (by decide) h19 h32 h40 h43 h38 h39 h24)))
  (fun h45 => a 2 5 8 9 4 7 6 (!k) (by decide) h20 h38 h45 h35 h33 h40 h21))
  (fun h44 => a 2 5 8 4 6 7 9 (!k) (by decide) h20 h38 h34 h32 h40 h44 h24))))))))))
  (fun h27 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h14 => r6 1 2 4 (by decide) h14 h21 h32))
  (fun h6 => r6 0 2 4 (by decide) h6 h21 h32))))
  (fun h13 => r5 1 2 4 (by decide) h13 h20 h31))
  (fun h5 => r5 0 2 4 (by decide) h5 h20 h31))))
  (fun h26 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => a 0 1 5 2 3 6 4 k (by decide) h1 h13 h20 h18 h27 h32 h4)
  (fun h32 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 0 5) k
  (fun h5 => a 0 4 3 6 2 1 5 k (by decide) h4 h25 h27 h21 h10 h13 h5)
  (fun h5 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => a 0 1 2 5 4 3 6 k (by decide) h1 h10 h20 h31 h25 h27 h6)
  (fun h6 => splitEdge (e 1 6) k
  (fun h14 => a 0 1 6 3 2 5 4 k (by decide) h1 h14 h27 h18 h20 h31 h4)
  (fun h14 => r6 0 1 4 (by decide) h6 h14 h32)))
  (fun h31 => r5 0 3 4 (by decide) h5 h26 h31)))
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h14 => a 0 4 3 2 5 1 6 k (by decide) h4 h25 h18 h20 h13 h14 h6)
  (fun h14 => r6 1 2 4 (by decide) h14 h21 h32))
  (fun h6 => r6 0 2 4 (by decide) h6 h21 h32))))
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h14 => a 0 4 3 2 5 1 6 k (by decide) h4 h25 h18 h20 h13 h14 h6)
  (fun h14 => splitEdge (e 4 6) k
  (fun h32 => a 0 1 5 2 3 4 6 k (by decide) h1 h13 h20 h18 h25 h32 h6)
  (fun h32 => r6 1 3 4 (by decide) h14 h27 h32)))
  (fun h6 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 0 5) k
  (fun h5 => a 0 4 3 2 6 1 5 k (by decide) h4 h25 h18 h21 h14 h13 h5)
  (fun h5 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 3) k
  (fun h3 => a 0 1 6 4 5 2 3 k (by decide) h1 h14 h32 h31 h20 h18 h3)
  (fun h3 => splitEdge (e 0 8) k
  (fun h8 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 2 3 4 5 8 k (by decide) h1 h10 h18 h25 h31 h38 h8)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 3 4 6 8 k (by decide) h1 h10 h18 h25 h32 h41 h8)
  (fun h41 => splitEdge (e 1 8) k
  (fun h16 => a 0 4 3 2 5 1 8 k (by decide) h4 h25 h18 h20 h13 h16 h8)
  (fun h16 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 5 4 3 8 k (by decide) h1 h10 h20 h31 h25 h29 h8)
  (fun h29 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 6 4 3 2 8 k (by decide) h1 h14 h32 h25 h18 h23 h8)
  (fun h23 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 3 7 6 4 k (by decide) h1 h10 h18 h28 h40 h32 h4)
  (fun h40 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 3 2 6 4 k (by decide) h1 h15 h28 h18 h21 h32 h4)
  (fun h15 => a 0 3 6 7 1 8 5 (!k) (by decide) h3 h27 h40 h15 h16 h38 h5)))
  (fun h28 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 5 7 2 3 4 k (by decide) h1 h13 h37 h22 h18 h25 h4)
  (fun h37 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 6 7 2 3 4 k (by decide) h1 h14 h40 h22 h18 h25 h4)
  (fun h40 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 7 8) k
  (fun h43 => a 0 4 3 2 1 7 8 k (by decide) h4 h25 h18 h10 h15 h43 h8)
  (fun h43 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 7 9) k
  (fun h44 => a 0 4 3 2 1 7 9 k (by decide) h4 h25 h18 h10 h15 h44 h9)
  (fun h44 => splitEdge (e 3 9) k
  (fun h30 => a 0 4 6 1 2 3 9 k (by decide) h4 h32 h14 h10 h18 h30 h9)
  (fun h30 => a 0 5 7 9 3 8 6 (!k) (by decide) h5 h37 h44 h30 h29 h41 h6)))
  (fun h9 => splitEdge (e 8 9) k
  (fun h45 => splitEdge (e 1 9) k
  (fun h17 => a 0 4 3 2 1 9 8 k (by decide) h4 h25 h18 h10 h17 h45 h8)
  (fun h17 => a 0 3 7 5 8 1 9 (!k) (by decide) h3 h28 h37 h38 h16 h17 h9))
  (fun h45 => a 0 6 3 5 7 8 9 (!k) (by decide) h6 h27 h26 h37 h43 h45 h9))))
  (fun h15 => a 0 3 6 7 1 8 5 (!k) (by decide) h3 h27 h40 h15 h16 h38 h5))))
  (fun h22 => a 0 5 3 7 2 8 6 (!k) (by decide) h5 h26 h28 h22 h23 h41 h6))))))))
  (fun h8 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 2 3 4 5 7 k (by decide) h1 h10 h18 h25 h31 h37 h7)
  (fun h37 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 3 4 6 7 k (by decide) h1 h10 h18 h25 h32 h40 h7)
  (fun h40 => splitEdge (e 3 7) k
  (fun h28 => a 0 1 2 5 4 3 7 k (by decide) h1 h10 h20 h31 h25 h28 h7)
  (fun h28 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 5 2 3 4 7 k (by decide) h1 h13 h20 h18 h25 h33 h7)
  (fun h33 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 6 4 3 2 7 k (by decide) h1 h14 h32 h25 h18 h22 h7)
  (fun h22 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 1 8) k
  (fun h16 => a 0 1 8 6 2 3 4 k (by decide) h1 h16 h41 h21 h18 h25 h4)
  (fun h16 => splitEdge (e 7 8) k
  (fun h43 => a 0 4 3 2 6 8 7 k (by decide) h4 h25 h18 h21 h41 h43 h7)
  (fun h43 => splitEdge (e 5 8) k
  (fun h38 => a 1 2 3 4 5 8 6 k (by decide) h10 h18 h25 h31 h38 h41 h14)
  (fun h38 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 3 4 6 9 k (by decide) h1 h10 h18 h25 h32 h42 h9)
  (fun h42 => splitEdge (e 7 9) k
  (fun h44 => a 0 4 3 2 1 7 9 k (by decide) h4 h25 h18 h10 h15 h44 h9)
  (fun h44 => a 0 6 9 7 3 5 8 (!k) (by decide) h6 h42 h44 h28 h26 h38 h8)))
  (fun h9 => splitEdge (e 8 9) k
  (fun h45 => splitEdge (e 1 9) k
  (fun h17 => a 1 2 3 4 6 8 9 k (by decide) h10 h18 h25 h32 h41 h45 h17)
  (fun h17 => a 0 3 7 5 8 1 9 (!k) (by decide) h3 h28 h37 h38 h16 h17 h9))
  (fun h45 => a 0 6 3 5 7 8 9 (!k) (by decide) h6 h27 h26 h37 h43 h45 h9)))
  (fun h15 => a 0 3 6 7 1 8 5 (!k) (by decide) h3 h27 h40 h15 h16 h38 h5)))))
  (fun h41 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 5 8 2 3 4 k (by decide) h1 h13 h38 h23 h18 h25 h4)
  (fun h38 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 3 9 5 4 k (by decide) h1 h10 h18 h30 h39 h31 h4)
  (fun h30 => splitEdge (e 2 9) k
  (fun h24 => a 0 1 5 9 2 3 4 k (by decide) h1 h13 h39 h24 h18 h25 h4)
  (fun h24 => a 0 3 9 2 7 6 8 (!k) (by decide) h3 h30 h24 h22 h40 h41 h8)))
  (fun h39 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 4 9 7 k (by decide) h1 h10 h18 h25 h35 h44 h7)
  (fun h35 => splitEdge (e 1 9) k
  (fun h17 => a 0 4 3 2 1 9 7 k (by decide) h4 h25 h18 h10 h17 h44 h7)
  (fun h17 => splitEdge (e 6 9) k
  (fun h42 => a 0 4 3 2 6 9 7 k (by decide) h4 h25 h18 h21 h42 h44 h7)
  (fun h42 => splitEdge (e 2 4) k
  (fun h19 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 4 3 9 7 k (by decide) h1 h10 h19 h25 h30 h44 h7)
  (fun h30 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 9 2 3 4 k (by decide) h1 h15 h44 h24 h18 h25 h4)
  (fun h15 => splitEdge (e 1 3) k
  (fun h11 => a 0 4 3 1 2 9 7 k (by decide) h4 h25 h11 h10 h24 h44 h7)
  (fun h11 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 2 3 4 8 7 k (by decide) h1 h10 h18 h25 h34 h43 h7)
  (fun h43 => a 1 3 5 9 6 8 7 (!k) (by decide) h11 h26 h39 h42 h41 h43 h15))
  (fun h34 => a 1 3 7 4 8 5 9 (!k) (by decide) h11 h28 h33 h34 h38 h39 h17))))
  (fun h24 => a 0 3 9 2 7 6 8 (!k) (by decide) h3 h30 h24 h22 h40 h41 h8)))
  (fun h19 => a 2 4 9 5 8 6 7 (!k) (by decide) h19 h35 h39 h38 h41 h40 h22)))))
  (fun h44 => a 0 5 9 7 3 6 8 (!k) (by decide) h5 h39 h44 h28 h27 h41 h8))))
  (fun h23 => a 0 5 3 7 2 8 6 (!k) (by decide) h5 h26 h28 h22 h23 h41 h6))))))))
  (fun h7 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 2 3 7 5 4 k (by decide) h1 h10 h18 h28 h37 h31 h4)
  (fun h37 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 3 7 6 4 k (by decide) h1 h10 h18 h28 h40 h32 h4)
  (fun h40 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 5 2 3 7 4 k (by decide) h1 h13 h20 h18 h28 h33 h4)
  (fun h33 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 6 2 7 3 4 k (by decide) h1 h14 h21 h22 h28 h25 h4)
  (fun h22 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 3 2 6 4 k (by decide) h1 h15 h28 h18 h21 h32 h4)
  (fun h15 => splitEdge (e 5 8) k
  (fun h38 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 3 8 5 4 k (by decide) h1 h10 h18 h29 h38 h31 h4)
  (fun h29 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 5 8 2 3 4 k (by decide) h1 h13 h38 h23 h18 h25 h4)
  (fun h23 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 5 8 7 3 4 k (by decide) h1 h13 h38 h43 h28 h25 h4)
  (fun h43 => splitEdge (e 6 8) k
  (fun h41 => a 1 2 3 4 5 8 6 k (by decide) h10 h18 h25 h31 h38 h41 h14)
  (fun h41 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 3 4 6 9 k (by decide) h1 h10 h18 h25 h32 h42 h9)
  (fun h42 => splitEdge (e 8 9) k
  (fun h45 => a 0 4 3 2 5 8 9 k (by decide) h4 h25 h18 h20 h38 h45 h9)
  (fun h45 => a 0 5 3 6 9 8 7 (!k) (by decide) h5 h26 h27 h42 h45 h43 h7)))
  (fun h9 => splitEdge (e 8 9) k
  (fun h45 => splitEdge (e 1 9) k
  (fun h17 => a 1 2 3 4 5 8 9 k (by decide) h10 h18 h25 h31 h38 h45 h17)
  (fun h17 => splitEdge (e 1 3) k
  (fun h11 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 5 8 9 3 4 k (by decide) h1 h13 h38 h45 h30 h25 h4)
  (fun h30 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 3 2 5 8 4 k (by decide) h1 h11 h18 h20 h38 h34 h4)
  (fun h34 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 7 9) k
  (fun h44 => a 0 1 2 3 7 9 4 k (by decide) h1 h10 h18 h28 h44 h35 h4)
  (fun h44 => a 0 5 7 9 3 8 6 (!k) (by decide) h5 h37 h44 h30 h29 h41 h6))
  (fun h35 => a 2 7 5 3 9 4 8 (!k) (by decide) h22 h37 h26 h30 h35 h34 h23))))
  (fun h11 => a 0 7 8 6 3 1 9 (!k) (by decide) h7 h43 h41 h27 h11 h17 h9)))
  (fun h45 => a 0 6 3 5 7 8 9 (!k) (by decide) h6 h27 h26 h37 h43 h45 h9)))))))
  (fun h38 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 8 6 2 3 4 k (by decide) h1 h16 h41 h21 h18 h25 h4)
  (fun h41 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 8 3 2 6 4 k (by decide) h1 h16 h29 h18 h21 h32 h4)
  (fun h29 => splitEdge (e 3 9) k
  (fun h30 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 3 9 6 4 k (by decide) h1 h10 h18 h30 h42 h32 h4)
  (fun h42 => splitEdge (e 2 9) k
  (fun h24 => a 0 1 6 2 9 3 4 k (by decide) h1 h14 h21 h24 h30 h25 h4)
  (fun h24 => splitEdge (e 7 8) k
  (fun h43 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 3 7 8 4 k (by decide) h1 h10 h18 h28 h43 h34 h4)
  (fun h34 => a 0 6 9 2 7 4 8 (!k) (by decide) h6 h42 h24 h22 h33 h34 h8))
  (fun h43 => a 0 5 8 7 2 9 6 (!k) (by decide) h5 h38 h43 h22 h24 h42 h6))))
  (fun h30 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 2 9) k
  (fun h24 => a 0 1 2 9 7 3 4 k (by decide) h1 h10 h24 h44 h28 h25 h4)
  (fun h24 => a 0 3 9 2 7 6 8 (!k) (by decide) h3 h30 h24 h22 h40 h41 h8))
  (fun h44 => a 0 5 7 9 3 8 6 (!k) (by decide) h5 h37 h44 h30 h29 h41 h6)))))
  (fun h16 => a 0 3 6 7 1 8 5 (!k) (by decide) h3 h27 h40 h15 h16 h38 h5))))))))
  (fun h28 => splitEdge (e 0 9) k
  (fun h9 => splitEdge (e 6 9) k
  (fun h42 => a 0 1 2 3 4 6 9 k (by decide) h1 h10 h18 h25 h32 h42 h9)
  (fun h42 => splitEdge (e 3 9) k
  (fun h30 => a 0 4 6 1 2 3 9 k (by decide) h4 h32 h14 h10 h18 h30 h9)
  (fun h30 => splitEdge (e 1 9) k
  (fun h17 => a 0 4 3 2 5 1 9 k (by decide) h4 h25 h18 h20 h13 h17 h9)
  (fun h17 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 8 5 2 3 4 k (by decide) h1 h16 h38 h20 h18 h25 h4)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 8 6 2 3 4 k (by decide) h1 h16 h41 h21 h18 h25 h4)
  (fun h41 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 8 3 2 6 4 k (by decide) h1 h16 h29 h18 h21 h32 h4)
  (fun h29 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 7 5 2 3 4 k (by decide) h1 h15 h37 h20 h18 h25 h4)
  (fun h37 => splitEdge (e 7 9) k
  (fun h44 => a 0 4 3 2 1 7 9 k (by decide) h4 h25 h18 h10 h15 h44 h9)
  (fun h44 => a 0 5 7 9 3 8 6 (!k) (by decide) h5 h37 h44 h30 h29 h41 h6)))
  (fun h15 => a 0 7 1 9 3 5 8 (!k) (by decide) h7 h15 h17 h30 h26 h38 h8)))))
  (fun h16 => a 0 7 3 6 9 1 8 (!k) (by decide) h7 h28 h27 h42 h17 h16 h8)))))
  (fun h9 => splitEdge (e 3 8) k
  (fun h29 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 2 3 8 5 4 k (by decide) h1 h10 h18 h29 h38 h31 h4)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 3 8 6 4 k (by decide) h1 h10 h18 h29 h41 h32 h4)
  (fun h41 => splitEdge (e 1 8) k
  (fun h16 => a 0 1 8 3 2 6 4 k (by decide) h1 h16 h29 h18 h21 h32 h4)
  (fun h16 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 3 9 6 4 k (by decide) h1 h10 h18 h30 h42 h32 h4)
  (fun h30 => splitEdge (e 1 9) k
  (fun h17 => a 0 1 9 6 2 3 4 k (by decide) h1 h17 h42 h21 h18 h25 h4)
  (fun h17 => splitEdge (e 5 7) k
  (fun h37 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 5 2 3 4 k (by decide) h1 h15 h37 h20 h18 h25 h4)
  (fun h15 => a 0 7 1 9 3 5 8 (!k) (by decide) h7 h15 h17 h30 h26 h38 h8))
  (fun h37 => a 0 3 7 5 8 1 9 (!k) (by decide) h3 h28 h37 h38 h16 h17 h9))))
  (fun h42 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 9 7 2 3 4 k (by decide) h1 h17 h44 h22 h18 h25 h4)
  (fun h22 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 8 9) k
  (fun h45 => a 0 1 9 8 2 3 4 k (by decide) h1 h17 h45 h23 h18 h25 h4)
  (fun h45 => splitEdge (e 7 8) k
  (fun h43 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 8 2 3 4 k (by decide) h1 h15 h43 h23 h18 h25 h4)
  (fun h15 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 6 7 8 3 4 k (by decide) h1 h14 h40 h43 h29 h25 h4)
  (fun h40 => a 0 3 6 7 1 8 5 (!k) (by decide) h3 h27 h40 h15 h16 h38 h5)))
  (fun h43 => a 0 5 3 6 9 8 7 (!k) (by decide) h5 h26 h27 h42 h45 h43 h7)))
  (fun h23 => a 0 5 3 7 2 8 6 (!k) (by decide) h5 h26 h28 h22 h23 h41 h6)))
  (fun h44 => a 0 6 9 7 3 5 8 (!k) (by decide) h6 h42 h44 h28 h26 h38 h8))
  (fun h17 => a 0 7 3 6 9 1 8 (!k) (by decide) h7 h28 h27 h42 h17 h16 h8))))))
  (fun h29 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 3 9 6 4 k (by decide) h1 h10 h18 h30 h42 h32 h4)
  (fun h30 => splitEdge (e 2 9) k
  (fun h24 => a 0 1 6 9 2 3 4 k (by decide) h1 h14 h42 h24 h18 h25 h4)
  (fun h24 => splitEdge (e 1 9) k
  (fun h17 => a 0 1 9 6 2 3 4 k (by decide) h1 h17 h42 h21 h18 h25 h4)
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => a 1 2 3 4 5 9 6 k (by decide) h10 h18 h25 h31 h39 h42 h14)
  (fun h39 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 1 8) k
  (fun h16 => a 0 1 8 6 2 3 4 k (by decide) h1 h16 h41 h21 h18 h25 h4)
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => a 1 2 3 4 5 8 6 k (by decide) h10 h18 h25 h31 h38 h41 h14)
  (fun h38 => splitEdge (e 5 7) k
  (fun h37 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 5 2 3 4 k (by decide) h1 h15 h37 h20 h18 h25 h4)
  (fun h15 => a 0 7 1 9 3 5 8 (!k) (by decide) h7 h15 h17 h30 h26 h38 h8))
  (fun h37 => a 0 3 7 5 8 1 9 (!k) (by decide) h3 h28 h37 h38 h16 h17 h9))))
  (fun h41 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 2 7 9 6 4 k (by decide) h1 h10 h22 h44 h42 h32 h4)
  (fun h22 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 5 8 2 3 4 k (by decide) h1 h13 h38 h23 h18 h25 h4)
  (fun h38 => splitEdge (e 6 7) k
  (fun h40 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 6 2 3 4 k (by decide) h1 h15 h40 h21 h18 h25 h4)
  (fun h15 => a 0 7 1 9 3 5 8 (!k) (by decide) h7 h15 h17 h30 h26 h38 h8))
  (fun h40 => a 0 3 9 2 7 6 8 (!k) (by decide) h3 h30 h24 h22 h40 h41 h8)))
  (fun h23 => a 0 5 3 7 2 8 6 (!k) (by decide) h5 h26 h28 h22 h23 h41 h6)))
  (fun h44 => a 0 5 9 7 3 6 8 (!k) (by decide) h5 h39 h44 h28 h27 h41 h8)))))))
  (fun h42 => splitEdge (e 5 8) k
  (fun h38 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 5 8 2 3 4 k (by decide) h1 h13 h38 h23 h18 h25 h4)
  (fun h23 => splitEdge (e 6 8) k
  (fun h41 => a 1 2 3 4 5 8 6 k (by decide) h10 h18 h25 h31 h38 h41 h14)
  (fun h41 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 5 7 2 3 4 k (by decide) h1 h13 h37 h22 h18 h25 h4)
  (fun h37 => a 0 5 7 3 8 6 9 (!k) (by decide) h5 h37 h28 h29 h41 h42 h9))
  (fun h22 => a 0 5 3 7 2 8 6 (!k) (by decide) h5 h26 h28 h22 h23 h41 h6))))
  (fun h38 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 5 7) k
  (fun h37 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 5 7 2 3 4 k (by decide) h1 h13 h37 h22 h18 h25 h4)
  (fun h22 => splitEdge (e 2 9) k
  (fun h24 => a 0 1 2 9 7 5 4 k (by decide) h1 h10 h24 h44 h37 h31 h4)
  (fun h24 => splitEdge (e 7 8) k
  (fun h43 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 2 8 7 5 4 k (by decide) h1 h10 h23 h43 h37 h31 h4)
  (fun h23 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 5 7 8 4 k (by decide) h1 h10 h20 h37 h43 h34 h4)
  (fun h34 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 4 7) k
  (fun h33 => a 1 2 3 4 7 8 6 k (by decide) h10 h18 h25 h33 h43 h41 h14)
  (fun h33 => a 0 6 9 2 7 4 8 (!k) (by decide) h6 h42 h24 h22 h33 h34 h8))
  (fun h41 => a 0 5 3 7 2 8 6 (!k) (by decide) h5 h26 h28 h22 h23 h41 h6))))
  (fun h43 => a 0 5 8 7 2 9 6 (!k) (by decide) h5 h38 h43 h22 h24 h42 h6))))
  (fun h37 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 1 8) k
  (fun h16 => a 0 1 8 6 2 3 4 k (by decide) h1 h16 h41 h21 h18 h25 h4)
  (fun h16 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 8 9) k
  (fun h45 => a 1 2 3 4 6 8 9 k (by decide) h10 h18 h25 h32 h41 h45 h17)
  (fun h45 => splitEdge (e 7 8) k
  (fun h43 => splitEdge (e 1 7) k
  (fun h15 => a 1 2 3 4 6 8 7 k (by decide) h10 h18 h25 h32 h41 h43 h15)
  (fun h15 => splitEdge (e 6 7) k
  (fun h40 => a 1 2 3 4 6 7 9 k (by decide) h10 h18 h25 h32 h40 h44 h17)
  (fun h40 => a 0 3 6 7 1 8 5 (!k) (by decide) h3 h27 h40 h15 h16 h38 h5)))
  (fun h43 => a 0 6 3 5 7 8 9 (!k) (by decide) h6 h27 h26 h37 h43 h45 h9)))
  (fun h17 => a 0 7 3 6 9 1 8 (!k) (by decide) h7 h28 h27 h42 h17 h16 h8)))
  (fun h41 => a 0 5 7 3 8 6 9 (!k) (by decide) h5 h37 h28 h29 h41 h42 h9)))
  (fun h44 => a 0 6 9 7 3 5 8 (!k) (by decide) h6 h42 h44 h28 h26 h38 h8))))))))))
  (fun h31 => r5 0 3 4 (by decide) h5 h26 h31)))
  (fun h32 => r6 0 3 4 (by decide) h6 h27 h32))
  (fun h21 => r6 0 2 3 (by decide) h6 h21 h27))
  (fun h14 => r6 0 1 3 (by decide) h6 h14 h27))))
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => a 0 5 4 3 2 1 6 k (by decide) h5 h31 h25 h18 h10 h14 h6)
  (fun h6 => splitEdge (e 3 6) k
  (fun h27 => a 0 4 3 6 1 2 5 k (by decide) h4 h25 h27 h14 h10 h20 h5)
  (fun h27 => splitEdge (e 2 6) k
  (fun h21 => a 0 1 6 2 3 4 5 k (by decide) h1 h14 h21 h18 h25 h31 h5)
  (fun h21 => r6 0 2 3 (by decide) h6 h21 h27))))
  (fun h14 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => a 0 1 2 3 6 4 5 k (by decide) h1 h10 h18 h27 h32 h31 h5)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => a 0 1 2 5 4 3 6 k (by decide) h1 h10 h20 h31 h25 h27 h6)
  (fun h6 => r6 0 1 4 (by decide) h6 h14 h32)))
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 1 3) k
  (fun h11 => a 0 5 4 3 1 2 6 k (by decide) h5 h31 h25 h11 h10 h21 h6)
  (fun h11 => splitEdge (e 1 8) k
  (fun h16 => splitEdge (e 5 8) k
  (fun h38 => a 0 1 8 5 2 3 4 k (by decide) h1 h16 h38 h20 h18 h25 h4)
  (fun h38 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 8 6 2 3 4 k (by decide) h1 h16 h41 h21 h18 h25 h4)
  (fun h41 => splitEdge (e 3 8) k
  (fun h29 => a 0 4 3 8 1 2 6 k (by decide) h4 h25 h29 h16 h10 h21 h6)
  (fun h29 => splitEdge (e 0 8) k
  (fun h8 => a 0 6 4 3 2 1 8 k (by decide) h6 h32 h25 h18 h10 h16 h8)
  (fun h8 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 8 2 3 4 6 k (by decide) h1 h16 h23 h18 h25 h32 h6)
  (fun h23 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 8 4 3 2 6 k (by decide) h1 h16 h34 h25 h18 h21 h6)
  (fun h34 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 3 7 6 4 k (by decide) h1 h10 h18 h28 h40 h32 h4)
  (fun h40 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 3 7 4 5 k (by decide) h1 h10 h18 h28 h33 h31 h5)
  (fun h33 => a 1 3 5 8 4 7 6 (!k) (by decide) h11 h26 h38 h34 h33 h40 h14)))
  (fun h28 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 8 7 2 3 4 k (by decide) h1 h16 h43 h22 h18 h25 h4)
  (fun h43 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 1 9) k
  (fun h17 => a 0 1 9 6 2 3 4 k (by decide) h1 h17 h42 h21 h18 h25 h4)
  (fun h17 => splitEdge (e 2 9) k
  (fun h24 => a 0 5 4 3 2 9 6 k (by decide) h5 h31 h25 h18 h24 h42 h6)
  (fun h24 => a 1 5 3 6 8 2 9 (!k) (by decide) h13 h26 h27 h41 h23 h24 h17)))
  (fun h42 => splitEdge (e 5 7) k
  (fun h37 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 3 4 7 5 k (by decide) h1 h10 h18 h25 h33 h37 h5)
  (fun h33 => splitEdge (e 6 7) k
  (fun h40 => a 0 4 3 2 6 7 5 k (by decide) h4 h25 h18 h21 h40 h37 h5)
  (fun h40 => a 1 3 5 8 4 7 6 (!k) (by decide) h11 h26 h38 h34 h33 h40 h14)))
  (fun h37 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => a 0 1 2 3 4 9 5 k (by decide) h1 h10 h18 h25 h35 h39 h5)
  (fun h39 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 0 7) k
  (fun h7 => a 0 1 2 3 4 9 7 k (by decide) h1 h10 h18 h25 h35 h44 h7)
  (fun h7 => splitEdge (e 1 9) k
  (fun h17 => a 0 1 9 7 2 3 4 k (by decide) h1 h17 h44 h22 h18 h25 h4)
  (fun h17 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 3 4 7 6 k (by decide) h1 h10 h18 h25 h33 h40 h6)
  (fun h40 => a 0 7 6 9 1 3 8 (!k) (by decide) h7 h40 h42 h17 h11 h29 h8))
  (fun h33 => a 1 3 7 4 8 5 9 (!k) (by decide) h11 h28 h33 h34 h38 h39 h17))))
  (fun h44 => a 1 3 8 5 7 9 6 (!k) (by decide) h11 h29 h38 h37 h44 h42 h14)))
  (fun h35 => a 1 5 7 8 4 9 6 (!k) (by decide) h13 h37 h43 h34 h35 h42 h14)))))
  (fun h22 => a 1 5 3 7 2 8 6 (!k) (by decide) h13 h26 h28 h22 h23 h41 h14)))))))))
  (fun h16 => splitEdge (e 3 7) k
  (fun h28 => splitEdge (e 5 7) k
  (fun h37 => a 0 1 2 3 7 5 4 k (by decide) h1 h10 h18 h28 h37 h31 h4)
  (fun h37 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 3 7 6 4 k (by decide) h1 h10 h18 h28 h40 h32 h4)
  (fun h40 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 3 7 4 5 k (by decide) h1 h10 h18 h28 h33 h31 h5)
  (fun h33 => splitEdge (e 0 7) k
  (fun h7 => a 0 1 2 5 4 3 7 k (by decide) h1 h10 h20 h31 h25 h28 h7)
  (fun h7 => splitEdge (e 1 7) k
  (fun h15 => a 0 4 3 7 1 2 6 k (by decide) h4 h25 h28 h15 h10 h21 h6)
  (fun h15 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => a 0 1 2 3 4 6 9 k (by decide) h1 h10 h18 h25 h32 h42 h9)
  (fun h9 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 3 9 6 4 k (by decide) h1 h10 h18 h30 h42 h32 h4)
  (fun h30 => splitEdge (e 1 9) k
  (fun h17 => a 0 1 9 6 2 3 4 k (by decide) h1 h17 h42 h21 h18 h25 h4)
  (fun h17 => splitEdge (e 2 9) k
  (fun h24 => a 0 5 4 3 2 9 6 k (by decide) h5 h31 h25 h18 h24 h42 h6)
  (fun h24 => splitEdge (e 7 8) k
  (fun h43 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 2 8 7 3 4 k (by decide) h1 h10 h23 h43 h28 h25 h4)
  (fun h23 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 3 7 8 6 k (by decide) h1 h10 h18 h28 h43 h41 h6)
  (fun h41 => a 1 5 3 6 8 2 9 (!k) (by decide) h13 h26 h27 h41 h23 h24 h17)))
  (fun h43 => a 0 7 8 1 5 3 9 (!k) (by decide) h7 h43 h16 h13 h26 h30 h9))))))
  (fun h42 => splitEdge (e 5 8) k
  (fun h38 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 3 4 8 5 k (by decide) h1 h10 h18 h25 h34 h38 h5)
  (fun h34 => splitEdge (e 6 8) k
  (fun h41 => a 0 4 3 2 6 8 5 k (by decide) h4 h25 h18 h21 h41 h38 h5)
  (fun h41 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 2 3 7 8 5 k (by decide) h1 h10 h18 h28 h43 h38 h5)
  (fun h43 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => a 0 1 2 3 4 9 5 k (by decide) h1 h10 h18 h25 h35 h39 h5)
  (fun h39 => a 1 3 5 9 6 8 7 (!k) (by decide) h11 h26 h39 h42 h41 h43 h15))
  (fun h35 => a 1 5 7 8 4 9 6 (!k) (by decide) h13 h37 h43 h34 h35 h42 h14)))))
  (fun h38 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 3 4 8 6 k (by decide) h1 h10 h18 h25 h34 h41 h6)
  (fun h41 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 2 3 7 8 4 k (by decide) h1 h10 h18 h28 h43 h34 h4)
  (fun h43 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 3 8 4 5 k (by decide) h1 h10 h18 h29 h34 h31 h5)
  (fun h29 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 7 9 4 k (by decide) h1 h10 h18 h28 h44 h35 h4)
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => a 0 1 2 3 4 5 9 k (by decide) h1 h10 h18 h25 h31 h39 h9)
  (fun h9 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 3 9 5 4 k (by decide) h1 h10 h18 h30 h39 h31 h4)
  (fun h30 => a 0 7 8 1 5 3 9 (!k) (by decide) h7 h43 h16 h13 h26 h30 h9)))
  (fun h39 => a 1 6 8 5 9 4 7 (!k) (by decide) h14 h41 h38 h39 h35 h33 h15)))
  (fun h44 => a 1 3 8 5 7 9 6 (!k) (by decide) h11 h29 h38 h37 h44 h42 h14)))))
  (fun h34 => a 1 3 5 8 4 7 6 (!k) (by decide) h11 h26 h38 h34 h33 h40 h14)))))))))
  (fun h28 => splitEdge (e 6 9) k
  (fun h42 => splitEdge (e 0 9) k
  (fun h9 => a 0 1 2 3 4 6 9 k (by decide) h1 h10 h18 h25 h32 h42 h9)
  (fun h9 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 4 9 6 k (by decide) h1 h10 h18 h25 h35 h42 h6)
  (fun h35 => splitEdge (e 1 9) k
  (fun h17 => a 0 1 9 6 2 3 4 k (by decide) h1 h17 h42 h21 h18 h25 h4)
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => a 0 4 3 2 6 9 5 k (by decide) h4 h25 h18 h21 h42 h39 h5)
  (fun h39 => splitEdge (e 2 9) k
  (fun h24 => a 0 5 4 3 2 9 6 k (by decide) h5 h31 h25 h18 h24 h42 h6)
  (fun h24 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 3 4 8 6 k (by decide) h1 h10 h18 h25 h34 h41 h6)
  (fun h34 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 3 8 6 4 k (by decide) h1 h10 h18 h29 h41 h32 h4)
  (fun h29 => splitEdge (e 5 8) k
  (fun h38 => a 0 4 3 2 6 8 5 k (by decide) h4 h25 h18 h21 h41 h38 h5)
  (fun h38 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 6 7) k
  (fun h40 => a 0 1 2 3 4 7 6 k (by decide) h1 h10 h18 h25 h33 h40 h6)
  (fun h40 => splitEdge (e 7 9) k
  (fun h44 => a 0 1 2 6 9 7 4 k (by decide) h1 h10 h21 h42 h44 h33 h4)
  (fun h44 => a 1 5 8 3 6 7 9 (!k) (by decide) h13 h38 h29 h27 h40 h44 h17)))
  (fun h33 => a 1 3 7 4 8 5 9 (!k) (by decide) h11 h28 h33 h34 h38 h39 h17)))))
  (fun h41 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 6 9 7 4 k (by decide) h1 h10 h21 h42 h44 h33 h4)
  (fun h33 => splitEdge (e 0 7) k
  (fun h7 => a 0 4 3 2 6 9 7 k (by decide) h4 h25 h18 h21 h42 h44 h7)
  (fun h7 => splitEdge (e 5 8) k
  (fun h38 => a 0 5 8 2 3 4 6 k (by decide) h5 h38 h23 h18 h25 h32 h6)
  (fun h38 => splitEdge (e 1 7) k
  (fun h15 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 7 8 2 3 4 k (by decide) h1 h15 h43 h23 h18 h25 h4)
  (fun h43 => a 0 7 8 6 3 1 9 (!k) (by decide) h7 h43 h41 h27 h11 h17 h9))
  (fun h15 => a 1 6 8 5 9 4 7 (!k) (by decide) h14 h41 h38 h39 h35 h33 h15)))))
  (fun h23 => a 1 5 3 6 8 2 9 (!k) (by decide) h13 h26 h27 h41 h23 h24 h17))
  (fun h44 => a 1 5 9 7 3 6 8 (!k) (by decide) h13 h39 h44 h28 h27 h41 h16))))))))
  (fun h42 => splitEdge (e 5 8) k
  (fun h38 => splitEdge (e 0 8) k
  (fun h8 => a 0 1 2 3 4 5 8 k (by decide) h1 h10 h18 h25 h31 h38 h8)
  (fun h8 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 3 4 8 5 k (by decide) h1 h10 h18 h25 h34 h38 h5)
  (fun h34 => splitEdge (e 6 8) k
  (fun h41 => a 0 4 3 2 6 8 5 k (by decide) h4 h25 h18 h21 h41 h38 h5)
  (fun h41 => splitEdge (e 2 8) k
  (fun h23 => a 0 5 8 2 3 4 6 k (by decide) h5 h38 h23 h18 h25 h32 h6)
  (fun h23 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 2 7 8 5 4 k (by decide) h1 h10 h22 h43 h38 h31 h4)
  (fun h43 => splitEdge (e 5 7) k
  (fun h37 => splitEdge (e 0 7) k
  (fun h7 => a 0 1 2 3 4 5 7 k (by decide) h1 h10 h18 h25 h31 h37 h7)
  (fun h7 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 5 2 3 4 k (by decide) h1 h15 h37 h20 h18 h25 h4)
  (fun h15 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 5 9) k
  (fun h39 => a 0 1 9 5 2 3 4 k (by decide) h1 h17 h39 h20 h18 h25 h4)
  (fun h39 => a 1 3 5 9 6 8 7 (!k) (by decide) h11 h26 h39 h42 h41 h43 h15))
  (fun h17 => a 0 7 3 6 9 1 8 (!k) (by decide) h7 h28 h27 h42 h17 h16 h8))))
  (fun h37 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 5 9) k
  (fun h39 => a 0 1 2 3 4 9 5 k (by decide) h1 h10 h18 h25 h35 h39 h5)
  (fun h39 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 0 7) k
  (fun h7 => a 0 1 2 3 4 9 7 k (by decide) h1 h10 h18 h25 h35 h44 h7)
  (fun h7 => splitEdge (e 1 9) k
  (fun h17 => a 0 1 9 7 2 3 4 k (by decide) h1 h17 h44 h22 h18 h25 h4)
  (fun h17 => a 0 7 3 6 9 1 8 (!k) (by decide) h7 h28 h27 h42 h17 h16 h8)))
  (fun h44 => a 1 5 9 7 3 6 8 (!k) (by decide) h13 h39 h44 h28 h27 h41 h16)))
  (fun h35 => a 1 5 7 8 4 9 6 (!k) (by decide) h13 h37 h43 h34 h35 h42 h14))))
  (fun h22 => a 1 5 3 7 2 8 6 (!k) (by decide) h13 h26 h28 h22 h23 h41 h14))))))
  (fun h38 => splitEdge (e 5 7) k
  (fun h37 => splitEdge (e 0 7) k
  (fun h7 => a 0 1 2 3 4 5 7 k (by decide) h1 h10 h18 h25 h31 h37 h7)
  (fun h7 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 3 4 7 5 k (by decide) h1 h10 h18 h25 h33 h37 h5)
  (fun h33 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 5 2 3 4 k (by decide) h1 h15 h37 h20 h18 h25 h4)
  (fun h15 => splitEdge (e 6 7) k
  (fun h40 => a 0 4 3 2 6 7 5 k (by decide) h4 h25 h18 h21 h40 h37 h5)
  (fun h40 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 3 4 8 6 k (by decide) h1 h10 h18 h25 h34 h41 h6)
  (fun h41 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 2 5 7 8 4 k (by decide) h1 h10 h20 h37 h43 h34 h4)
  (fun h43 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => a 0 1 2 3 4 5 9 k (by decide) h1 h10 h18 h25 h31 h39 h9)
  (fun h9 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 3 9 5 4 k (by decide) h1 h10 h18 h30 h39 h31 h4)
  (fun h30 => a 0 7 8 1 5 3 9 (!k) (by decide) h7 h43 h16 h13 h26 h30 h9)))
  (fun h39 => a 1 3 5 9 6 8 7 (!k) (by decide) h11 h26 h39 h42 h41 h43 h15))))
  (fun h34 => a 1 3 5 8 4 7 6 (!k) (by decide) h11 h26 h38 h34 h33 h40 h14))))))
  (fun h37 => splitEdge (e 5 9) k
  (fun h39 => splitEdge (e 0 9) k
  (fun h9 => a 0 1 2 3 4 5 9 k (by decide) h1 h10 h18 h25 h31 h39 h9)
  (fun h9 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 4 9 5 k (by decide) h1 h10 h18 h25 h35 h39 h5)
  (fun h35 => splitEdge (e 3 9) k
  (fun h30 => a 0 1 2 3 9 5 4 k (by decide) h1 h10 h18 h30 h39 h31 h4)
  (fun h30 => splitEdge (e 1 9) k
  (fun h17 => a 0 1 9 5 2 3 4 k (by decide) h1 h17 h39 h20 h18 h25 h4)
  (fun h17 => splitEdge (e 0 3) k
  (fun h3 => splitEdge (e 2 9) k
  (fun h24 => a 0 1 2 9 5 4 3 k (by decide) h1 h10 h24 h39 h31 h25 h3)
  (fun h24 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 8 3 4 5 k (by decide) h1 h10 h23 h29 h25 h31 h5)
  (fun h29 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 0 7) k
  (fun h7 => a 0 4 3 2 5 9 7 k (by decide) h4 h25 h18 h20 h39 h44 h7)
  (fun h7 => splitEdge (e 6 8) k
  (fun h41 => a 0 1 2 8 6 4 3 k (by decide) h1 h10 h23 h41 h32 h25 h3)
  (fun h41 => splitEdge (e 7 8) k
  (fun h43 => a 2 3 4 5 9 7 8 k (by decide) h18 h25 h31 h39 h44 h43 h23)
  (fun h43 => a 0 7 8 6 3 1 9 (!k) (by decide) h7 h43 h41 h27 h11 h17 h9))))
  (fun h44 => a 1 3 8 5 7 9 6 (!k) (by decide) h11 h29 h38 h37 h44 h42 h14)))
  (fun h23 => splitEdge (e 2 7) k
  (fun h22 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 3 4 8 6 k (by decide) h1 h10 h18 h25 h34 h41 h6)
  (fun h34 => splitEdge (e 7 8) k
  (fun h43 => a 0 1 2 7 8 6 4 k (by decide) h1 h10 h22 h43 h41 h32 h4)
  (fun h43 => a 1 5 7 8 4 9 6 (!k) (by decide) h13 h37 h43 h34 h35 h42 h14)))
  (fun h41 => a 1 5 3 6 8 2 9 (!k) (by decide) h13 h26 h27 h41 h23 h24 h17))
  (fun h22 => a 1 6 9 3 7 2 8 (!k) (by decide) h14 h42 h30 h28 h22 h23 h16))))
  (fun h3 => a 0 3 7 5 8 1 9 (!k) (by decide) h3 h28 h37 h38 h16 h17 h9))))))
  (fun h39 => splitEdge (e 8 9) k
  (fun h45 => splitEdge (e 6 8) k
  (fun h41 => splitEdge (e 0 8) k
  (fun h8 => a 0 1 2 3 4 6 8 k (by decide) h1 h10 h18 h25 h32 h41 h8)
  (fun h8 => splitEdge (e 4 8) k
  (fun h34 => a 0 1 2 3 4 8 6 k (by decide) h1 h10 h18 h25 h34 h41 h6)
  (fun h34 => splitEdge (e 3 8) k
  (fun h29 => a 0 1 2 3 8 6 4 k (by decide) h1 h10 h18 h29 h41 h32 h4)
  (fun h29 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 1 9) k
  (fun h17 => a 1 2 3 4 6 8 9 k (by decide) h10 h18 h25 h32 h41 h45 h17)
  (fun h17 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 4 9 7 k (by decide) h1 h10 h18 h25 h35 h44 h7)
  (fun h35 => splitEdge (e 7 8) k
  (fun h43 => a 0 4 3 2 6 8 7 k (by decide) h4 h25 h18 h21 h41 h43 h7)
  (fun h43 => a 1 5 7 8 4 9 6 (!k) (by decide) h13 h37 h43 h34 h35 h42 h14)))
  (fun h7 => a 0 7 3 6 9 1 8 (!k) (by decide) h7 h28 h27 h42 h17 h16 h8)))
  (fun h44 => a 1 3 8 5 7 9 6 (!k) (by decide) h11 h29 h38 h37 h44 h42 h14)))))
  (fun h41 => splitEdge (e 7 9) k
  (fun h44 => splitEdge (e 1 9) k
  (fun h17 => splitEdge (e 2 7) k
  (fun h22 => a 0 1 9 7 2 3 4 k (by decide) h1 h17 h44 h22 h18 h25 h4)
  (fun h22 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 9 8 2 3 4 k (by decide) h1 h17 h45 h23 h18 h25 h4)
  (fun h23 => a 1 5 3 7 2 8 6 (!k) (by decide) h13 h26 h28 h22 h23 h41 h14)))
  (fun h17 => splitEdge (e 4 8) k
  (fun h34 => splitEdge (e 0 9) k
  (fun h9 => a 0 1 2 3 4 8 9 k (by decide) h1 h10 h18 h25 h34 h45 h9)
  (fun h9 => splitEdge (e 0 3) k
  (fun h3 => splitEdge (e 2 9) k
  (fun h24 => a 0 1 2 9 8 4 3 k (by decide) h1 h10 h24 h45 h34 h25 h3)
  (fun h24 => splitEdge (e 2 8) k
  (fun h23 => splitEdge (e 4 7) k
  (fun h33 => a 0 1 2 8 9 7 4 k (by decide) h1 h10 h23 h45 h44 h33 h4)
  (fun h33 => splitEdge (e 0 7) k
  (fun h7 => splitEdge (e 4 9) k
  (fun h35 => a 0 1 2 3 4 9 7 k (by decide) h1 h10 h18 h25 h35 h44 h7)
  (fun h35 => splitEdge (e 1 7) k
  (fun h15 => a 0 5 4 3 2 1 7 k (by decide) h5 h31 h25 h18 h10 h15 h7)
  (fun h15 => a 1 6 8 5 9 4 7 (!k) (by decide) h14 h41 h38 h39 h35 h33 h15)))
  (fun h7 => splitEdge (e 7 8) k
  (fun h43 => splitEdge (e 1 7) k
  (fun h15 => a 0 1 7 8 2 3 4 k (by decide) h1 h15 h43 h23 h18 h25 h4)
  (fun h15 => splitEdge (e 4 9) k
  (fun h35 => splitEdge (e 0 8) k
  (fun h8 => a 0 1 2 3 4 9 8 k (by decide) h1 h10 h18 h25 h35 h45 h8)
  (fun h8 => a 0 7 3 6 9 1 8 (!k) (by decide) h7 h28 h27 h42 h17 h16 h8))
  (fun h35 => a 1 6 8 5 9 4 7 (!k) (by decide) h14 h41 h38 h39 h35 h33 h15)))
  (fun h43 => a 0 7 8 6 3 1 9 (!k) (by decide) h7 h43 h41 h27 h11 h17 h9))))
  (fun h23 => a 1 5 3 6 8 2 9 (!k) (by decide) h13 h26 h27 h41 h23 h24 h17)))
  (fun h3 => a 0 3 7 5 8 1 9 (!k) (by decide) h3 h28 h37 h38 h16 h17 h9)))
  (fun h34 => splitEdge (e 4 7) k
  (fun h33 => splitEdge (e 0 9) k
  (fun h9 => a 0 1 2 3 4 7 9 k (by decide) h1 h10 h18 h25 h33 h44 h9)
  (fun h9 => splitEdge (e 2 8) k
  (fun h23 => a 0 1 2 8 9 7 4 k (by decide) h1 h10 h23 h45 h44 h33 h4)
  (fun h23 => splitEdge (e 2 9) k
  (fun h24 => splitEdge (e 0 3) k
  (fun h3 => a 0 1 2 9 7 4 3 k (by decide) h1 h10 h24 h44 h33 h25 h3)
  (fun h3 => a 0 3 7 5 8 1 9 (!k) (by decide) h3 h28 h37 h38 h16 h17 h9))
  (fun h24 => a 1 5 3 6 8 2 9 (!k) (by decide) h13 h26 h27 h41 h23 h24 h17))))
  (fun h33 => a 1 3 7 4 8 5 9 (!k) (by decide) h11 h28 h33 h34 h38 h39 h17))))
  (fun h44 => a 1 5 9 7 3 6 8 (!k) (by decide) h13 h39 h44 h28 h27 h41 h16)))
  (fun h45 => a 1 6 3 7 5 9 8 (!k) (by decide) h14 h27 h28 h37 h39 h45 h16)))))))))
  (fun h32 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h21 => r6 1 2 3 (by decide) h14 h21 h27))
  (fun h6 => r6 0 1 3 (by decide) h6 h14 h27))))
  (fun h31 => r5 1 3 4 (by decide) h13 h26 h31))
  (fun h5 => r5 0 1 3 (by decide) h5 h13 h26)))
  (fun h20 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => a 0 4 6 3 2 1 5 k (by decide) h4 h32 h27 h18 h10 h13 h5)
  (fun h32 => splitEdge (e 2 6) k
  (fun h21 => a 0 4 3 6 2 1 5 k (by decide) h4 h25 h27 h21 h10 h13 h5)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => a 0 4 5 1 2 3 6 k (by decide) h4 h31 h13 h10 h18 h27 h6)
  (fun h6 => r6 0 2 4 (by decide) h6 h21 h32))))
  (fun h27 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => a 0 5 4 3 2 1 6 k (by decide) h5 h31 h25 h18 h10 h14 h6)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => a 0 4 3 2 6 1 5 k (by decide) h4 h25 h18 h21 h14 h13 h5)
  (fun h21 => r6 0 2 3 (by decide) h6 h21 h27)))
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => a 0 5 1 2 3 4 6 k (by decide) h5 h13 h10 h18 h25 h32 h6)
  (fun h32 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h6 => r6 0 1 3 (by decide) h6 h14 h27))))
  (fun h31 => r5 2 3 4 (by decide) h20 h26 h31))
  (fun h13 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h5 => r5 0 2 3 (by decide) h5 h20 h26)))
#print axioms high_pair

/-- Edges not incident with S may be absent. -/
def SafeOn (S : Finset V) (e : E) :=
  ∀ (p : Fin 7 → V) (k : Bool), Function.Injective p →
    (∀ i, p i ∈ S ∨ p (next i) ∈ S) → (∀ i, e (p i) (p (next i)) = k) → False

private theorem minority (f : Fin 5 → Bool) (k : Bool) (h : ¬ ban f k) :
    ban f (!k) := by
  have cap (r : Bool) (hr : ¬ban f r) :
      3 ≤ #(univ.filter (fun i => f i = r)) := by
    unfold ban at hr
    push Not at hr
    obtain ⟨a,b,c,nd,ha,hb,hc⟩ := hr
    simp at nd
    exact two_lt_card.mpr ⟨a,by simp [ha],b,by simp [hb],c,by simp [hc],nd.1.1,nd.1.2,nd.2⟩
  intro a b c nd ha hb hc
  have h' := cap (!k) (fun u => u a b c nd ha hb hc)
  have m := cap k h
  have q := card_filter_add_card_filter_not (s:=univ) (fun i => f i = k)
  have n (i : Fin 5) : f i ≠ k ↔ f i = (!k) := by cases f i <;> cases k <;> decide
  simp only [n,card_univ,Fintype.card_fin] at q
  omega

private theorem liftCycle {S : Finset V} {e : E} (sym : ∀ a b, e a b = e b a)
    (safe : SafeOn S e) {g : I → V} (gi : Function.Injective g)
    (a b c d f t u : I) (k : Bool) (nd : [a,b,c,d,f,t,u].Nodup)
    (cover : ∀ i ∈ [a,b,c,d,f,t,u], ∀ j ∈ [a,b,c,d,f,t,u],
      i ≠ j → allowed i j → g i ∈ S ∨ g j ∈ S)
    (opt : valid a b c d f t u ∨ (∀ i j, i ≠ j → g i ∈ S ∨ g j ∈ S))
    (ab : ordered (fun i j => e (g i) (g j)) a b = k)
    (bc : ordered (fun i j => e (g i) (g j)) b c = k)
    (cd : ordered (fun i j => e (g i) (g j)) c d = k)
    (df : ordered (fun i j => e (g i) (g j)) d f = k)
    (ft : ordered (fun i j => e (g i) (g j)) f t = k)
    (tu : ordered (fun i j => e (g i) (g j)) t u = k)
    (ua : ordered (fun i j => e (g i) (g j)) u a = k) : False := by
  have eq (i j : I) : ordered (fun i j => e (g i) (g j)) i j = e (g i) (g j) := by
    unfold ordered
    split
    · rfl
    · exact sym _ _
  rw [eq] at ab bc cd df ft tu ua
  let z : Fin 7 → I := [a,b,c,d,f,t,u].get
  have zi : Function.Injective z := List.nodup_iff_injective_get.mp nd
  apply safe (g ∘ z) k (gi.comp zi)
  · intro i
    have ne : z i ≠ z (next i) := zi.ne (next_ne_self (by decide) i).symm
    rcases opt with valid'|all
    · apply cover _ (List.get_mem _ _) _ (List.get_mem _ _) ne
      obtain ⟨_,v1,v2,v3,v4,v5,v6,v7⟩ := valid'
      fin_cases i
      · exact v1
      · exact v2
      · exact v3
      · exact v4
      · exact v5
      · exact v6
      · exact v7
    · exact all _ _ ne
  · simp only [Fin.forall_fin_succ]
    exact ⟨ab,bc,cd,df,ft,tu,ua,fun i => Fin.elim0 i⟩

/-- Select two required clean vertices and a fifth, unrestricted clean
vertex outside the four already used. -/
private theorem extend (R S : Finset V) (rs : 4 ≤ #R)
    (ss : 5 ≤ #S) (x y : V) (xy : x ≠ y) :
    ∃ z ∈ R, ∃ w ∈ R, ∃ t ∈ S, [x,y,z,w,t].Nodup := by
  have bound : 1 < #(R \ {x,y}) := by
    have : #R ≤ #(R \ {x,y}) + #({x,y} : Finset V) := card_le_card_sdiff_add_card
    rw [card_pair xy] at this
    omega
  obtain ⟨z,hz,w,hw,zw⟩ := one_lt_card.mp bound
  have cap : #({x,y,z,w} : Finset V) < #S := by
    have c1 := card_insert_le x ({y,z,w} : Finset V)
    have c2 := card_insert_le y ({z,w} : Finset V)
    have c3 := card_pair zw
    omega
  obtain ⟨t,ht,nt⟩ := exists_mem_notMem_of_card_lt_card cap
  simp at hz hw nt
  exact ⟨z,hz.1,w,hw.1,t,ht,by simp; grind⟩

private theorem finishLow (S L : Finset V) (e : E) (k : Bool) (safe : SafeOn S e)
    (size : 7 ≤ #L) (clean : 4 ≤ #(L ∩ S))
    (clique : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → (x ∈ S ∨ y ∈ S) → e x y = k) : False := by
  obtain ⟨A,inc,a4⟩ := exists_subset_card_eq clean
  have inL : A ⊆ L := inc.trans inter_subset_left
  have inS : A ⊆ S := inc.trans inter_subset_right
  have total := card_sdiff_add_card_eq_card inL
  obtain ⟨B,sub,b3⟩ := exists_subset_card_eq (show 3 ≤ #(L \ A) by omega)
  let f : Fin 4 → V := fun i => ((A.equivFinOfCardEq a4).symm i).val
  let g : Fin 3 → V := fun i => ((B.equivFinOfCardEq b3).symm i).val
  have fi : Function.Injective f := fun _ _ h =>
    (A.equivFinOfCardEq a4).symm.injective (Subtype.ext h)
  have gi : Function.Injective g := fun _ _ h =>
    (B.equivFinOfCardEq b3).symm.injective (Subtype.ext h)
  have fm (i) : f i ∈ A := ((A.equivFinOfCardEq a4).symm i).property
  have gm (i) : g i ∈ L \ A := sub ((B.equivFinOfCardEq b3).symm i).property
  let q : Fin 7 → V := [f 0,g 0,f 1,g 1,f 2,g 2,f 3].get
  have fg (i j) : f i ≠ g j := fun eq => (mem_sdiff.mp (gm j)).2 (eq ▸ fm i)
  have gf (i j) : g i ≠ f j := (fg j i).symm
  have inj : Function.Injective q := by
    apply List.nodup_iff_injective_get.mp
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff fi,Function.Injective.eq_iff gi]
    simp [fg,gf]
  have mem (i) : q i ∈ L := by
    have a (j) := inL (fm j)
    have b (j) := (mem_sdiff.mp (gm j)).1
    fin_cases i
    · exact a 0
    · exact b 0
    · exact a 1
    · exact b 1
    · exact a 2
    · exact b 2
    · exact a 3
  have cov (i) : q i ∈ S ∨ q (next i) ∈ S := by
    have a (j) := inS (fm j)
    fin_cases i
    · exact .inl (a 0)
    · exact .inr (a 1)
    · exact .inl (a 1)
    · exact .inr (a 2)
    · exact .inl (a 2)
    · exact .inr (a 3)
    · exact .inl (a 3)
  exact safe q k inj cov fun i =>
    clique _ (mem i) _ (mem (next i)) (inj.ne (next_ne_self (by decide) i).symm) (cov i)

set_option maxHeartbeats 1500000 in
private theorem fromFive
    (light : ∀ (e : Edge), Avoid e → ∀ (k : Bool),
      e 0 1 = k → e 1 2 = k → e 2 3 = k → e 3 4 = k → e 0 4 = k →
      ban (row e 5) k → ban (row e 6) k → ban (row e 7) k → ban (row e 8) k →
      e 5 6 = (!k) → False)
    (S : Finset V) (ss : #S = 10) (e : E) (sym : ∀ a b, e a b = e b a)
    (safe : SafeOn S e) (f : Fin 5 → V) (inj : Function.Injective f)
    (fm : ∀ i, f i ∈ S) (k : Bool) (red : ∀ i, e (f i) (f (next i)) = k) : False := by
  classical
  let U := (univ : Finset V) \ univ.image f
  let C := S \ univ.image f
  have cu : C ⊆ U := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  have cs : C ⊆ S := sdiff_subset
  have hu : #U = 8 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj]
    simp
  have hc : #C = 5 := by
    unfold C
    rw [card_sdiff_of_subset (image_subset_iff.mpr (fun i _ => fm i)),
      card_image_of_injective _ inj,ss]; simp
  let r := fun x i => e (f i) x
  let L := U.filter fun x => ban (r x) k
  let H := U.filter fun x => ¬ban (r x) k
  have sizes : #L + #H = 8 :=
    (card_filter_add_card_filter_not (s:=U) (fun x => ban (r x) k)).trans hu
  let g := fun x y z w t : V => (fun i : Fin 10 =>
    [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t].get i)
  have ok (x y z w t : V) (sub : ∀ a ∈ [x,y,z,w,t], a ∈ U)
      (nd : [x,y,z,w,t].Nodup) : Function.Injective (g x y z w t) := by
    refine (List.nodup_iff_injective_get (l := [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t])).mp ?_
    change ([f 0,f 1,f 2,f 3,f 4] ++ [x,y,z,w,t]).Nodup
    rw [List.nodup_append]
    refine ⟨?_,nd,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
        Function.Injective.eq_iff inj]
      decide
    · intro a ha b hb eq
      have q := (mem_sdiff.mp (sub b hb)).2
      apply q
      rw [← eq]
      simp only [List.mem_cons,List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl <;> exact mem_image_of_mem f (mem_univ _)
  have roweq (x y z w t a : V) (i : I) (hi : g x y z w t i = a) :
      row (fun j l => e (g x y z w t j) (g x y z w t l)) i = r a := by
    funext j
    unfold row r
    change e (g x y z w t (Fin.castAdd 5 j)) (g x y z w t i) = _
    rw [hi]
    fin_cases j <;> rfl
  have last : e (f 0) (f 4) = k := (sym _ _).trans (red 4)
  have clean (x y z w t : V) (hz : z ∈ C) (hw : w ∈ C) (ht : t ∈ C)
      (i : I) : g x y z w t i ∈ S ∨ (i = 5 ∧ x ∉ S) ∨ (i = 6 ∧ y ∉ S) := by
    fin_cases i
    · exact .inl (fm 0)
    · exact .inl (fm 1)
    · exact .inl (fm 2)
    · exact .inl (fm 3)
    · exact .inl (fm 4)
    · by_cases h : x ∈ S
      · exact .inl h
      · exact .inr (.inl ⟨rfl,h⟩)
    · by_cases h : y ∈ S
      · exact .inl h
      · exact .inr (.inr ⟨rfl,h⟩)
    · exact .inl (cs hz)
    · exact .inl (cs hw)
    · exact .inl (cs ht)
  have high (x : V) (hx : x ∈ H) := minority (r x) k (mem_filter.mp hx).2
  have tiny : #H ≤ 1 := by
    by_contra! nh
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp nh
    obtain ⟨z,hz,w,hw,t,ht,nd⟩ := extend C C (by omega) (by omega) x y xy
    have sub (a) (ha : a ∈ [x,y,z,w,t]) : a ∈ U := by
      have xa := (mem_filter.mp hx).1
      have ya := (mem_filter.mp hy).1
      have za := cu hz
      have wa := cu hw
      have ta := cu ht
      simp at ha; grind
    have weak : WeakAvoid (fun i j => e (g x y z w t i) (g x y z w t j)) := by
      intro a b c d p m n l v
      apply liftCycle sym safe (ok _ _ _ _ _ sub nd) _ _ _ _ _ _ _ _ v.1 _ (.inl v)
      intro i _ j _ ne allow
      have u := clean x y z w t hz hw ht i
      have v' := clean x y z w t hz hw ht j
      unfold allowed at allow
      grind
    apply high_pair _ weak k (red 0) (red 1) (red 2) (red 3) last
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact high x hx
    · exact high y hy
  have cap : 4 ≤ #(C ∩ L) := by
    have cover : C ⊆ (C ∩ L) ∪ H := by
      intro x hx
      by_cases b : ban (r x) k
      · exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨cu hx,b⟩⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨cu hx,b⟩)
    have := (card_le_card cover).trans (card_union_le _ _)
    omega
  have clique (x) (hx : x ∈ L) (y) (hy : y ∈ L) (ne : x ≠ y) (cover : x ∈ S ∨ y ∈ S) :
      e x y = k := by
    obtain ⟨z,hz,w,hw,t,ht,nd⟩ := extend (C ∩ L) C cap (by omega) x y ne
    obtain ⟨zc,zl⟩ := mem_inter.mp hz
    obtain ⟨wc,wl⟩ := mem_inter.mp hw
    have sub (a) (ha : a ∈ [x,y,z,w,t]) : a ∈ U := by
      have xa := (mem_filter.mp hx).1
      have ya := (mem_filter.mp hy).1
      have za := cu zc
      have wa := cu wc
      have ta := cu ht
      simp at ha; grind
    have all (i j : I) (ne' : i ≠ j) : g x y z w t i ∈ S ∨ g x y z w t j ∈ S := by
      have u := clean x y z w t zc wc ht i
      have v' := clean x y z w t zc wc ht j
      grind
    have av : Avoid (fun i j => e (g x y z w t i) (g x y z w t j)) := by
      intro a b c d p m n l v
      exact liftCycle sym safe (ok _ _ _ _ _ sub nd) _ _ _ _ _ _ _ _ v
        (fun i _ j _ nn _ => all i j nn) (.inr all)
    by_contra hn
    have blue : e x y = (!k) := by
      exact (show ∀ a b : Bool, a ≠ b → a = (!b) by decide) _ _ hn
    apply light _ av k (red 0) (red 1) (red 2) (red 3) last _ _ _ _ blue
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact (mem_filter.mp hx).2
    · exact (mem_filter.mp hy).2
    · exact (mem_filter.mp zl).2
    · exact (mem_filter.mp wl).2
  refine finishLow S L e k safe (by omega) ?_ clique
  exact cap.trans (card_le_card (show C ∩ L ⊆ L ∩ S by
    intro x hx; exact mem_inter.mpr ⟨(mem_inter.mp hx).2,cs (mem_inter.mp hx).1⟩))


/-- Two colours on the edges of K₁₃ other than the three edges on its
exceptional triple already force a C₇. -/
theorem minusTriangle (S : Finset V) (ss : #S = 10) (e : E) (sym : ∀ a b, e a b = e b a) :
    ¬ SafeOn S e := by
  intro safe
  obtain ⟨A,sub,a9⟩ := exists_subset_card_eq (show 9 ≤ #S by omega)
  let j : Fin 9 → V := fun i => ((A.equivFinOfCardEq a9).symm i).val
  have jm (i) : j i ∈ S := sub ((A.equivFinOfCardEq a9).symm i).property
  have ji : Function.Injective j :=
    fun _ _ eq => (A.equivFinOfCardEq a9).symm.injective (Subtype.ext eq)
  let pair : Five.Edge := fun a b => e (j a) (j b)
  obtain ⟨a,b,c,d,f,h,ab,bc,cd,df⟩ := Five.boolCycle pair (fun _ _ => sym _ _)
  let p : Fin 5 → Fin 9 := [a,b,c,d,f].get
  have pi : Function.Injective p := List.nodup_iff_injective_get.mp h.1
  apply fromFive Erdos556.Seven.cert_light S ss e sym safe (j ∘ p)
    (ji.comp pi) (fun i => jm (p i)) (pair a b)
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl,ab.symm,bc.symm,cd.symm,df.symm,fun i => Fin.elim0 i⟩

#print axioms minusTriangle
end Erdos556.SevenAlt

namespace Erdos556.SevenAlt
open SimpleGraph Finset

variable {α : Type} {G : SimpleGraph α}

/-- Labelled cycles; no absence of chords is required. -/
def Ring (G : SimpleGraph α) (n : Nat) : Prop :=
  ∃ f : Fin n → α, Function.Injective f ∧ ∀ i, G.Adj (f i) (f (next i))

/-- Vertex subsets will be handled via the induced graph. -/
def Split (G : SimpleGraph α) : Prop := ∃ b : α → Bool, ∀ x y, G.Adj x y → b x ≠ b y

private theorem oddLoop (no : ¬ Split G) :
    ∃ n : Nat, n % 2 = 1 ∧ ∃ x : α, ∃ p : G.Walk x x, p.length = n := by
  classical
  have reps (C : G.ConnectedComponent) : ∃ x, G.connectedComponentMk x = C :=
    ConnectedComponent.ind (fun x => ⟨x,rfl⟩) C
  choose r hr using reps
  let a := fun x => r (G.connectedComponentMk x)
  have h (x : α) : Nonempty (G.Walk (a x) x) := ConnectedComponent.exact (hr _)
  let p := fun x => Classical.choice (h x)
  by_contra bad
  apply no
  refine ⟨fun x => decide ((p x).length % 2 = 0),?_⟩
  intro x y hxy same
  have eq : a x = a y := congrArg r (ConnectedComponent.sound hxy.reachable)
  let w := (p x).append (Walk.cons hxy ((p y).reverse.copy rfl eq.symm))
  apply bad
  refine ⟨_,?_,_,w,rfl⟩
  simp only [w,Walk.length_append,Walk.length_cons,Walk.length_copy,Walk.length_reverse]
  simp at same
  omega

private theorem segment {u v : α} (p : G.Walk u v) (i j : Nat) (ij : i ≤ j)
    (jl : j ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j), q.length = j-i := by
  induction j,ij using Nat.le_induction with
  | base => exact ⟨.nil,by simp⟩
  | succ j ij ih =>
    obtain ⟨q,hq⟩ := ih (by omega)
    exact ⟨q.append (p.adj_getVert_succ jl).toWalk,by
      rw [Walk.length_append,hq]; simp; omega⟩

private theorem shortcut {u : α} (p : G.Walk u u) (odd : p.length % 2 = 1)
    (short : ∀ v (q : G.Walk v v), q.length % 2 = 1 → p.length ≤ q.length)
    (i j : Fin p.length) (ij : i < j)
    (d : G.Walk (p.getVert i.val) (p.getVert j.val)) (even : d.length % 2 = 0) :
    j.val - i.val ≤ d.length ∨ p.length - (j.val - i.val) ≤ d.length := by
  obtain ⟨a,ha⟩ := segment p i j (by omega) (by omega)
  obtain ⟨b,hb⟩ := segment p j p.length (by omega) le_rfl
  obtain ⟨c,hc⟩ := segment p 0 i (by omega) (by omega)
  have h := short _ (a.append d.reverse)
  have k := short _ ((d.append b).append (c.copy
    (p.getVert_zero.trans (p.getVert_of_length_le le_rfl).symm) rfl))
  simp only [Walk.length_append,Walk.length_reverse,Walk.length_copy,ha,hb,hc] at h k
  omega

private theorem odd_ring {u : α} (p : G.Walk u u) (odd : p.length % 2 = 1)
    (short : ∀ v (q : G.Walk v v), q.length % 2 = 1 → p.length ≤ q.length) :
    Ring G p.length := by
  let f := fun i : Fin p.length => p.getVert i.val
  have diff (i j : Fin p.length) (lt : i < j) : f i ≠ f j := by
    intro eq
    have h := shortcut p odd short i j lt (Walk.nil.copy rfl eq) (by simp)
    simp only [Walk.length_copy,Walk.length_nil] at h
    omega
  refine ⟨f,?_,?_⟩
  · intro i j eq
    exact le_antisymm (le_of_not_gt (fun gt => diff j i gt eq.symm))
      (le_of_not_gt (fun gt => diff i j gt eq))
  intro i
  have a := p.adj_getVert_succ i.isLt
  unfold f next
  by_cases lt : i.val + 1 < p.length
  · simpa only [Nat.mod_eq_of_lt lt] using a
  have e : i.val + 1 = p.length := by omega
  rw [e,p.getVert_of_length_le le_rfl] at a
  simpa only [e,Nat.mod_self,Walk.getVert_zero] using a

variable [Fintype α] [DecidableRel G.Adj]

def SixMin (G : SimpleGraph α) [DecidableRel G.Adj] : Prop :=
  ∀ x, 6 ≤ #(univ.filter (G.Adj x))

omit [Fintype α] in
private theorem countContacts {β : Type} (s : Finset β) (t : Finset α)
    (f : β → α) :
    ∑ i ∈ s, #(t.filter (G.Adj (f i))) =
      ∑ x ∈ t, #(s.filter (fun i => G.Adj (f i) x)) := by
  simp only [card_filter]
  exact sum_comm

set_option maxHeartbeats 1200000 in
private theorem odd_short {u : α} (p : G.Walk u u) (odd : p.length % 2 = 1)
    (short : ∀ v (q : G.Walk v v), q.length % 2 = 1 → p.length ≤ q.length)
    (small : Fintype.card α ≤ 25) (deg : SixMin G) : p.length ≤ 8 := by
  by_contra! big
  let f := fun i : Fin p.length => p.getVert i.val
  have sep (x : α) (i j : Fin p.length) (a : G.Adj (f i) x) (b : G.Adj (f j) x)
      (ij : i < j) : j.val = i.val+2 ∨ j.val+2 = i.val+p.length := by
    let d := Walk.cons a (Walk.cons b.symm Walk.nil)
    have de : d.length = 2 := rfl
    have h := shortcut p odd short i j ij d (by rw [de])
    have h1 := p.adj_getVert_succ i.isLt
    have h2 := p.adj_getVert_succ j.isLt
    have nt (a b c : α) (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False := by
      have lo := short _ (.cons ab (.cons bc (.cons ca .nil))) (by simp)
      simp only [Walk.length_cons,Walk.length_nil] at lo
      omega
    rw [de] at h
    by_cases e : j.val = i.val+1
    · rw [← e] at h1
      exact (nt _ _ _ h1 b a.symm).elim
    by_cases e' : j.val+1 = p.length
    · rw [e',p.getVert_of_length_le le_rfl] at h2
      by_cases z : i.val = 0
      · unfold f at a
        rw [z,Walk.getVert_zero] at a
        exact (nt _ _ _ h2 a b.symm).elim
      omega
    omega
  have cap (x : α) : #(univ.filter (fun i => G.Adj (f i) x)) ≤ 2 := by
    by_contra! more
    obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp more
    simp only [mem_filter,mem_univ,true_and] at hi hj hk
    have h1 := sep x i j hi hj
    have h2 := sep x i k hi hk
    have h3 := sep x j k hj hk
    have h4 := sep x j i hj hi
    have h5 := sep x k i hk hi
    have h6 := sep x k j hk hj
    omega
  have count := (sum_le_sum (s:=univ) (fun i _ => deg (f i))).trans
    ((countContacts (G:=G) univ univ f).le.trans (sum_le_sum (fun x _ => cap x)))
  simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at count
  omega

/-- Minimum degree six on at most 25 vertices leaves only odd-girth
three or five if there is no seven-cycle and no bipartition. -/
theorem dense_odd (small : Fintype.card α ≤ 25) (deg : SixMin G) (seven : ¬ Ring G 7)
    (no : ¬ Split G) : Ring G 3 ∨ Ring G 5 := by
  classical
  have h := oddLoop no
  obtain ⟨odd,u,p,len⟩ := Nat.find_spec h
  rw [← len] at odd
  have short (v) (q : G.Walk v v) (qo : q.length % 2 = 1) : p.length ≤ q.length :=
    len.le.trans (Nat.find_min' h ⟨qo,_,q,rfl⟩)
  have size := odd_short p odd short small deg
  have ring := odd_ring p odd short
  have ne : p.length ≠ 1 := by
    intro l
    rw [l] at ring
    obtain ⟨f,_,a⟩ := ring
    exact (a 0).ne rfl
  rcases (show p.length = 3 ∨ p.length = 5 ∨ p.length = 7 by omega) with k|k|k
  · exact .inl (k ▸ ring)
  · exact .inr (k ▸ ring)
  · exact (seven (k ▸ ring)).elim

#print axioms dense_odd
end Erdos556.SevenAlt

namespace Erdos556.SevenAlt
open SimpleGraph Finset

variable {α : Type} {G : SimpleGraph α}

private theorem noTriangle (tri : ¬Ring G 3) {x y z : α}
    (xy : G.Adj x y) (yz : G.Adj y z) (zx : G.Adj z x) : False := by
  apply tri
  let f : Fin 3 → α := [x,y,z].get
  have d : [x,y,z].Nodup := by simp [xy.ne,yz.ne,zx.ne.symm]
  refine ⟨f,List.nodup_iff_injective_get.mp d,?_⟩
  simp only [Fin.forall_fin_succ]
  exact ⟨xy,yz,zx,fun i => Fin.elim0 i⟩

private theorem noSeven (seven : ¬Ring G 7) {a b c d e g h : α}
    (nd : [a,b,c,d,e,g,h].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (eg : G.Adj e g) (gh : G.Adj g h) (ha : G.Adj h a) : False := by
  apply seven
  let f : Fin 7 → α := [a,b,c,d,e,g,h].get
  refine ⟨f,List.nodup_iff_injective_get.mp nd,?_⟩
  simp only [Fin.forall_fin_succ]
  exact ⟨ab,bc,cd,de,eg,gh,ha,fun i => Fin.elim0 i⟩

private abbrev J := Fin 5
private def Far (i j : J) := i ≠ j ∧ next i ≠ j ∧ next j ≠ i
private instance (i j : J) : Decidable (Far i j) := by unfold Far; infer_instance

/-- Every third vertex of a five-cycle touches at least one endpoint
of a given diagonal, unless it already is that endpoint. -/
private theorem diagonal : ∀ i j k : J, Far i j → ¬ (Far i k ∧ Far j k) := by decide

private theorem twoDiagonals : ∀ i j k l : J, Far i j → Far k l →
    Far i k ∨ Far i l ∨ Far j k ∨ Far j l := by decide

variable {f : J → α}
private def Outside (f : J → α) (x : α) := ∀ i, x ≠ f i

private theorem contact {x : α} (tri : ¬Ring G 3) (red : ∀ i, G.Adj (f i) (f (next i)))
    {i j : J} (ij : i ≠ j) (a : G.Adj (f i) x) (b : G.Adj (f j) x) : Far i j := by
  refine ⟨ij,fun e => ?_,fun e => ?_⟩
  · exact noTriangle tri (red i) (e.symm ▸ b) a.symm
  · exact noTriangle tri (red j) (e.symm ▸ a) b.symm

private theorem shortCross {x y : α} (seven : ¬Ring G 7)
    (fi : Function.Injective f) (red : ∀ i, G.Adj (f i) (f (next i)))
    (xo : Outside f x) (yo : Outside f y) (xy : G.Adj x y)
    (i : J) (a : G.Adj (f i) x) (b : G.Adj (f (next i)) y) : False := by
  let j := next i
  let k := next j
  let l := next k
  let m := next l
  have mi : next m = i := (show ∀ i : J, next (next (next (next (next i)))) = i by decide) i
  have nd : [i,j,k,l,m].Nodup :=
    (show ∀ i : J, [i,next i,next (next i),next (next (next i)),
      next (next (next (next i)))].Nodup by decide) i
  have end' : G.Adj (f m) (f i) := mi ▸ red m
  have d : [x,y,f j,f k,f l,f m,f i].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff fi] at nd ⊢
    unfold Outside at xo yo
    have := xy.ne
    grind
  exact noSeven seven d xy b.symm (red j) (red k) (red l) end' a

private theorem cross {x y : α} (tri : ¬Ring G 3) (seven : ¬Ring G 7)
    (fi : Function.Injective f) (red : ∀ i, G.Adj (f i) (f (next i)))
    (xo : Outside f x) (yo : Outside f y) (xy : G.Adj x y)
    {i j : J} (a : G.Adj (f i) x) (b : G.Adj (f j) y) : Far i j := by
  refine ⟨fun e => noTriangle tri a xy ((e.symm ▸ b : G.Adj (f i) y).symm),
    fun e => ?_,fun e => ?_⟩
  · exact shortCross seven fi red xo yo xy i a (e.symm ▸ b)
  · exact shortCross seven fi red yo xo xy.symm j b (e.symm ▸ a)

private theorem longCross {x y z : α} (seven : ¬Ring G 7)
    (fi : Function.Injective f) (red : ∀ i, G.Adj (f i) (f (next i)))
    (xo : Outside f x) (yo : Outside f y) (zo : Outside f z)
    (xy : x ≠ y) (xz : G.Adj x z) (zy : G.Adj z y) (i : J)
    (a : G.Adj (f i) x) (b : G.Adj (f (next (next i))) y) : False := by
  let j := next (next i)
  let k := next j
  let l := next k
  have li : next l = i := (show ∀ i : J, next (next (next (next (next i)))) = i by decide) i
  have nd : [i,j,k,l].Nodup :=
    (show ∀ i : J, [i,next (next i),next (next (next i)),
      next (next (next (next i)))].Nodup by decide) i
  have end' : G.Adj (f l) (f i) := li ▸ red l
  have d : [x,z,y,f j,f k,f l,f i].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff fi] at nd ⊢
    unfold Outside at xo yo zo
    have := xz.ne
    have := zy.ne
    grind
  exact noSeven seven d xz zy b.symm (red j) (red k) end' a

private theorem noBridge {x y z : α} (seven : ¬Ring G 7)
    (fi : Function.Injective f) (red : ∀ i, G.Adj (f i) (f (next i)))
    (xo : Outside f x) (yo : Outside f y) (zo : Outside f z)
    (xy : x ≠ y) (xz : G.Adj x z) (yz : G.Adj y z)
    {i j : J} (a : G.Adj (f i) x) (b : G.Adj (f j) y) (far : Far i j) : False := by
  rcases (show ∀ i j : J, Far i j → next (next i) = j ∨ next (next j) = i
      by decide) i j far with h|h
  · exact longCross seven fi red xo yo zo xy xz yz.symm i a (h.symm ▸ b)
  · exact longCross seven fi red yo xo zo xy.symm yz xz.symm j b (h.symm ▸ a)

variable [Fintype α] [DecidableEq α] [DecidableRel G.Adj]

private def exterior (f : J → α) := univ \ univ.image f
private def labels (G : SimpleGraph α) [DecidableRel G.Adj] (f : J → α) (x : α) :=
  univ.filter (fun i => G.Adj (f i) x)

omit [DecidableRel G.Adj] in
private theorem out {x : α} (xo : x ∈ exterior f) : Outside f x := by
  intro i eq
  exact (mem_sdiff.mp xo).2 (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)

omit [Fintype α] [DecidableEq α] in
private theorem label_cap (tri : ¬Ring G 3) (red : ∀ i, G.Adj (f i) (f (next i))) (x : α) :
    #(labels G f x) ≤ 2 := by
  by_contra! hi
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp hi
  simp only [labels,mem_filter,mem_univ,true_and] at hi hj hk
  exact diagonal i j k (contact tri red ij hi hj)
    ⟨contact tri red ik hi hk,contact tri red jk hj hk⟩

private theorem four_out (tri : ¬Ring G 3) (red : ∀ i, G.Adj (f i) (f (next i)))
    (deg : SixMin G) (x : α) : 4 ≤ #((exterior f).filter (G.Adj x)) := by
  have inc : univ.filter (G.Adj x) ⊆
      (exterior f).filter (G.Adj x) ∪ (labels G f x).image f := by
    intro y hy
    by_cases h : y ∈ univ.image f
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image_of_mem f
        (mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hy).2.symm⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,(mem_filter.mp hy).2⟩)
  have a := (deg x).trans ((card_le_card inc).trans (card_union_le _ _))
  have b := (card_image_le (f:=f) (s:=labels G f x)).trans (label_cap tri red x)
  omega

/-- The off-cycle neighbours of a double-contact vertex have no pentagon contact.
Also two different double-contact vertices have disjoint exterior neighbourhoods. -/
private theorem doubles (tri : ¬Ring G 3) (seven : ¬Ring G 7)
    (fi : Function.Injective f) (red : ∀ i, G.Adj (f i) (f (next i)))
    (deg : SixMin G) :
    4 * #((exterior f).filter (fun x => 1 < #(labels G f x))) ≤
      #((exterior f).filter (fun x => #(labels G f x) = 0)) := by
  let D := (exterior f).filter (fun x => 1 < #(labels G f x))
  let F := (exterior f).filter (fun x => #(labels G f x) = 0)
  have aux (x) (hx : x ∈ D) :
      Outside f x ∧ ∃ i j : J, Far i j ∧ G.Adj (f i) x ∧ G.Adj (f j) x := by
    obtain ⟨o,h⟩ := mem_filter.mp hx
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp h
    simp only [labels,mem_filter,mem_univ,true_and] at hi hj
    exact ⟨out o,i,j,contact tri red ij hi hj,hi,hj⟩
  have lo (x) (hx : x ∈ D) : 4 ≤ #(F.filter (G.Adj x)) := by
    obtain ⟨xo,i,j,ij,a,b⟩ := aux x hx
    apply (four_out tri red deg x).trans
    apply card_le_card
    intro z hz
    obtain ⟨zo,xz⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨zo,?_⟩,xz⟩
    by_contra ne
    obtain ⟨k,hk⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    have c := (mem_filter.mp hk).2
    exact diagonal i j k ij ⟨cross tri seven fi red xo (out zo) xz a c,
      cross tri seven fi red xo (out zo) xz b c⟩
  have hi (z) (hz : z ∈ F) : #(D.filter (fun x => G.Adj x z)) ≤ 1 := by
    by_contra! bad
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp bad
    obtain ⟨dx,xz⟩ := mem_filter.mp hx
    obtain ⟨dy,yz⟩ := mem_filter.mp hy
    obtain ⟨xo,i,j,ij,a,b⟩ := aux x dx
    obtain ⟨yo,k,l,kl,c,d⟩ := aux y dy
    have zo := out (mem_filter.mp hz).1
    have nb := @noBridge _ _ _ _ _ _ seven fi red xo yo zo xy xz yz
    rcases twoDiagonals i j k l ij kl with q|q|q|q
    · exact nb a c q
    · exact nb a d q
    · exact nb b c q
    · exact nb b d q
  have h := (sum_le_sum lo).trans
    ((countContacts (G:=G) D F id).le.trans (sum_le_sum hi))
  simpa only [sum_const,Nat.nsmul_eq_mul,mul_one,Nat.mul_comm _ 4] using h

/-- Equality in the incidence bound forces exactly one contact for
every exterior vertex and exactly four exterior neighbours for each
vertex of the pentagon. -/
private theorem rigid (small : Fintype.card α ≤ 25) (tri : ¬Ring G 3) (seven : ¬Ring G 7)
    (fi : Function.Injective f) (red : ∀ i, G.Adj (f i) (f (next i))) (deg : SixMin G) :
    (∀ x ∈ exterior f, #(labels G f x) = 1) ∧
    ∀ i, #((exterior f).filter (G.Adj (f i))) = 4 := by
  let O := exterior f
  let d := fun x => #(labels G f x)
  let D := O.filter (fun x => 1 < d x)
  let F := O.filter (fun x => d x = 0)
  have big : 4*#D ≤ #F := doubles tri seven fi red deg
  have size : #O ≤ 20 := by
    unfold O exterior
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ fi,card_univ,
      card_univ,Fintype.card_fin]
    omega
  have aux (x) (_ : x ∈ O) :
      d x + (if d x = 0 then 1 else 0) ≤ 1 + (if 1 < d x then 1 else 0) := by
    have cap : d x ≤ 2 := label_cap tri red x
    split <;> split <;> omega
  have cap : (∑ x ∈ O, d x) + #F ≤ #O + #D := by
    have hh := sum_le_sum aux
    simp only [sum_add_distrib,sum_boole,sum_const,Nat.nsmul_eq_mul,mul_one,Nat.cast_id] at hh
    exact hh
  have eq : (∑ i, #(O.filter (G.Adj (f i)))) = ∑ x ∈ O, d x :=
    countContacts (G:=G) univ O f
  have lo : 20 ≤ ∑ x ∈ O, d x := by
    rw [← eq]
    have h := sum_le_sum (s:=univ) (fun i _ => four_out tri red deg (f i))
    simpa only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using h
  constructor
  · intro x hx
    by_contra ne
    change d x ≠ 1 at ne
    by_cases z : d x = 0
    · have : 0 < #F := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,z⟩⟩
      omega
    have : 0 < #D := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by omega⟩⟩
    omega
  intro i
  by_contra ne
  have h := sum_lt_sum (s:=univ) (fun i _ => four_out tri red deg (f i))
    ⟨i,mem_univ _,lt_of_le_of_ne (four_out tri red deg (f i)) (Ne.symm ne)⟩
  simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at h
  change 20 < ∑ i, #(O.filter (G.Adj (f i))) at h
  omega

/-- Choose three exterior neighbours, then two of the same label. -/
private theorem twins (tri : ¬Ring G 3) (seven : ¬Ring G 7)
    (fi : Function.Injective f) (red : ∀ i, G.Adj (f i) (f (next i)))
    (deg : SixMin G) (one : ∀ x ∈ exterior f, #(labels G f x) = 1)
    {y : α} (yo : y ∈ exterior f) {b : J} (by' : G.Adj (f b) y) :
    ∃ a x z, x ∈ exterior f ∧ z ∈ exterior f ∧ x ≠ z ∧
      G.Adj (f a) x ∧ G.Adj (f a) z ∧ G.Adj y x ∧ G.Adj y z := by
  have aux (x) (hx : x ∈ (exterior f).filter (G.Adj y)) :
      ∃ a : J, Far b a ∧ G.Adj (f a) x := by
    obtain ⟨xo,yx⟩ := mem_filter.mp hx
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(labels G f x) by rw [one x xo]; decide)
    have ax := (mem_filter.mp ha).2
    exact ⟨a,cross tri seven fi red (out yo) (out xo) yx by' ax,ax⟩
  obtain ⟨x,hx,z,hz,t,ht,xz,xt,zt⟩ := two_lt_card.mp
    ((show 2 < 4 by decide).trans_le (four_out tri red deg y))
  obtain ⟨a,ba,ax⟩ := aux x hx
  obtain ⟨c,bc,cz⟩ := aux z hz
  obtain ⟨d,bd,dt⟩ := aux t ht
  simp only [mem_filter] at hx hz ht
  rcases (show ∀ b a c d : J, Far b a → Far b c → Far b d →
      a = c ∨ a = d ∨ c = d by decide) b a c d ba bc bd with e|e|e
  · exact ⟨a,x,z,hx.1,hz.1,xz,ax,e.symm ▸ cz,hx.2,hz.2⟩
  · exact ⟨a,x,t,hx.1,ht.1,xt,ax,e.symm ▸ dt,hx.2,ht.2⟩
  · exact ⟨c,z,t,hz.1,ht.1,zt,cz,e.symm ▸ dt,hz.2,ht.2⟩

/-- A vertex with five exterior neighbours cannot send them all to one group. -/
private theorem spread (deg : SixMin G) (one : ∀ x ∈ exterior f, #(labels G f x) = 1)
    (four : ∀ i, #((exterior f).filter (G.Adj (f i))) = 4)
    {x : α} (xo : x ∈ exterior f) (b : J) :
    ∃ c w, w ∈ exterior f ∧ b ≠ c ∧ G.Adj (f c) w ∧ G.Adj x w := by
  have inc : univ.filter (G.Adj x) ⊆
      (exterior f).filter (G.Adj x) ∪ (labels G f x).image f := by
    intro y hy
    by_cases h : y ∈ univ.image f
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image_of_mem f
        (mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hy).2.symm⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,(mem_filter.mp hy).2⟩)
  have a := (deg x).trans ((card_le_card inc).trans (card_union_le _ _))
  have h := (card_image_le (f:=f) (s:=labels G f x)).trans (one x xo).le
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
    (show #((exterior f).filter (G.Adj (f b))) < #((exterior f).filter (G.Adj x)) by
      rw [four]; omega)
  obtain ⟨wo,xw⟩ := mem_filter.mp hw
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < #(labels G f w) by rw [one w wo]; decide)
  have cw := (mem_filter.mp hc).2
  exact ⟨c,w,wo,fun e => nw (mem_filter.mpr ⟨wo,e.symm ▸ cw⟩),cw,xw⟩

set_option maxHeartbeats 600000 in
private theorem pentagon (small : Fintype.card α ≤ 25) (tri : ¬Ring G 3)
    (seven : ¬Ring G 7) (deg : SixMin G) (five : Ring G 5) : False := by
  obtain ⟨f,fi,red⟩ := five
  obtain ⟨one,four⟩ := rigid small tri seven fi red deg
  obtain ⟨y,hy⟩ := card_pos.mp
    (show 0 < #((exterior f).filter (G.Adj (f 0))) by rw [four]; decide)
  obtain ⟨yo,by'⟩ := mem_filter.mp hy
  obtain ⟨a,x,z,xo,zo,xz,ax,az,yx,yz⟩ := twins tri seven fi red deg one yo by'
  obtain ⟨c,w,wo,bc,cw,xw⟩ := spread deg one four xo 0
  obtain ⟨d,v,vo,ad,dv,wv⟩ := spread deg one four wo a
  have ba := cross tri seven fi red (out yo) (out xo) yx by' ax
  have ac := cross tri seven fi red (out xo) (out wo) xw ax cw
  have cd := cross tri seven fi red (out wo) (out vo) wv cw dv
  obtain ⟨bd,edge⟩ := (show ∀ a c d : J, Far 0 a → Far a c → Far c d →
    0 ≠ c → a ≠ d → 0 ≠ d ∧ (next a = d ∨ next d = a)
      by decide) a c d ba ac cd bc ad
  have da : G.Adj (f d) (f a) := by
    rcases edge with e|e
    · rw [← e]; exact (red _).symm
    · rw [← e]; exact red _
  have distinct {i j : J} {p q : α} (po : p ∈ exterior f) (ij : i ≠ j)
      (ip : G.Adj (f i) p) (jq : G.Adj (f j) q) : p ≠ q := by
    intro e
    have m : 1 < #(labels G f p) := one_lt_card.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,ip⟩,j,mem_filter.mpr ⟨mem_univ _,e.symm ▸ jq⟩,ij⟩
    rw [one p po] at m; omega
  have zw := distinct zo ac.1 az cw
  have zv := distinct zo ad az dv
  have yw := distinct yo bc by' cw
  have yv := distinct yo bd by' dv
  have xv := distinct xo ad ax dv
  have nd : [z,y,x,w,v,f d,f a].Nodup := by
    have o1 := out xo
    have o2 := out yo
    have o3 := out zo
    have o4 := out wo
    have o5 := out vo
    unfold Outside at o1 o2 o3 o4 o5
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or]
    have := yz.ne
    have := yx.ne
    have := xw.ne
    have := wv.ne
    have := da.ne
    grind
  exact noSeven seven nd yz.symm yx xw wv dv.symm da az

omit [DecidableEq α] in
/-- The triangle-free branch of the dense reduction on at most 25 vertices. -/
theorem dense_split (small : Fintype.card α ≤ 25) (tri : ¬Ring G 3)
    (seven : ¬Ring G 7) (deg : SixMin G) : Split G := by
  classical
  by_contra no
  exact pentagon small tri seven deg ((dense_odd small deg seven no).resolve_left tri)

#print axioms dense_split

/-- Full-order consequence for any colour, not just a densest colour. -/
theorem triangle_or_seven (c : Coloring 25) (r : Color) (deg : SixMin (c.colourGraph r)) :
    Ring (c.colourGraph r) 3 ∨ HasMonoCycle c 7 := by
  by_cases tri : Ring (c.colourGraph r) 3
  · exact .inl tri
  right
  by_contra avoid
  have seven : ¬Ring (c.colourGraph r) 7 := by
    rintro ⟨f,fi,mono⟩
    exact avoid ⟨f,r,fun _ _ e => fi e,fun i => (mono i).2⟩
  obtain ⟨b,side⟩ := dense_split (by simp) tri seven deg
  apply avoid
  apply Seven.bipartiteColour c r
  exact ⟨b,fun i j ne _ _ col => side i j ⟨ne,col⟩⟩

#print axioms triangle_or_seven
end Erdos556.SevenAlt
namespace Erdos556.SevenAlt
open Finset SimpleGraph
variable {α : Type} {G : SimpleGraph α}

/-- A designated four-clique. -/
structure Quad (G : SimpleGraph α) where
  f : Fin 4 → α
  links : ∀ i j, i ≠ j → G.Adj (f i) (f j)

namespace Quad
variable (Q : Quad G)
def Off (x : α) := ∀ i, x ≠ Q.f i
def Hit (x : α) (i : Fin 4) := Q.Off x ∧ G.Adj (Q.f i) x
def Mark (x : α) := ∃ i, Q.Hit x i
def Blank (x : α) := Q.Off x ∧ ¬ Q.Mark x
def Diff (x y : α) := ∃ i j, i ≠ j ∧ Q.Hit x i ∧ Q.Hit y j

private theorem inj : Function.Injective Q.f :=
  fun i j e => by_contra fun ne => (Q.links i j ne).ne e

private theorem diff_rev {x y : α} (d : Q.Diff x y) : Q.Diff y x := by
  obtain ⟨i,j,ij,a,b⟩ := d
  exact ⟨j,i,ij.symm,b,a⟩

private theorem outside_mark {x : α} (h : Q.Mark x) : Q.Off x := by
  obtain ⟨_,a,_⟩ := h
  exact a

private theorem diff2 (seven : ¬Ring G 7) {x y z : α}
    (d : Q.Diff x y) (xy : x ≠ y) (o : Q.Off z) (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  obtain ⟨i,j,ij,⟨a,b⟩,⟨c,d⟩⟩ := d
  obtain ⟨k,l,nd⟩ := (show ∀ i j : Fin 4, i ≠ j → ∃ k l, [j,k,l,i].Nodup by decide) i j ij
  simp at nd
  have list : [x,z,y,Q.f j,Q.f k,Q.f l,Q.f i].Nodup := by
    unfold Off at a c o
    have := xz.ne
    have := yz.ne
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff Q.inj]
    grind
  exact Erdos556.SevenAlt.noSeven seven list xz yz.symm d.symm (Q.links _ _ (by grind))
    (Q.links _ _ (by grind)) (Q.links _ _ (by grind)) b

private theorem diff3 (seven : ¬Ring G 7) {x y z w : α}
    (d : Q.Diff x y) (nd : [x,z,w,y].Nodup) (zo : Q.Off z) (wo : Q.Off w)
    (xz : G.Adj x z) (zw : G.Adj z w) (yw : G.Adj y w) : False := by
  obtain ⟨i,j,ij,⟨a,b⟩,⟨c,d⟩⟩ := d
  obtain ⟨k,q⟩ := (show ∀ i j : Fin 4, i ≠ j → ∃ k, [j,k,i].Nodup by decide) i j ij
  simp at q
  have list : [x,z,w,y,Q.f j,Q.f k,Q.f i].Nodup := by
    unfold Off at a c zo wo
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff Q.inj] at nd ⊢
    grind
  exact Erdos556.SevenAlt.noSeven seven list xz zw yw.symm d.symm (Q.links _ _ (by grind))
    (Q.links _ _ (by grind)) b

private theorem diff4 (seven : ¬Ring G 7) {x y z w t : α}
    (d : Q.Diff x y) (nd : [x,z,t,w,y].Nodup) (zo : Q.Off z) (to' : Q.Off t) (wo : Q.Off w)
    (xz : G.Adj x z) (zt : G.Adj z t) (wt : G.Adj w t) (yw : G.Adj y w) : False := by
  obtain ⟨i,j,ij,⟨a,b⟩,⟨c,d⟩⟩ := d
  have list : [x,z,t,w,y,Q.f j,Q.f i].Nodup := by
    unfold Off at a c zo wo to'
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff Q.inj] at nd ⊢
    grind
  exact Erdos556.SevenAlt.noSeven seven list xz zt wt.symm yw.symm d.symm (Q.links _ _ ij.symm) b

/-- The closed exterior neighborhoods of blank neighbors of incompatible
distinct representatives have to be disjoint. -/
private theorem separate (seven : ¬Ring G 7) {x y z w t : α}
    (d : Q.Diff x y) (xy : x ≠ y) (bz : Q.Blank z) (bw : Q.Blank w)
    (xz : G.Adj x z) (yw : G.Adj y w) (to' : Q.Off t)
    (zt : z = t ∨ G.Adj z t) (wt : w = t ∨ G.Adj w t) : False := by
  have mx : Q.Mark x := by obtain ⟨i,j,_,h,_⟩ := d; exact ⟨i,h⟩
  have my : Q.Mark y := by obtain ⟨i,j,_,_,h⟩ := d; exact ⟨j,h⟩
  have xw : x ≠ w := fun e => bw.2 (e ▸ mx)
  have yz : y ≠ z := fun e => bz.2 (e ▸ my)
  have zw : z ≠ w := fun e => Q.diff2 seven d xy bz.1 xz (e.symm ▸ yw)
  have bad (e : G.Adj z w) := Q.diff3 seven d
    (by have := xz.ne; have := yw.ne; simp; grind) bz.1 bw.1 xz e yw
  rcases zt with rfl|zt
  · exact wt.elim (Ne.symm zw) (fun e => bad e.symm)
  rcases wt with rfl|wt
  · exact bad zt
  by_cases xt : x = t
  · exact Q.diff2 seven d xy bw.1 (xt.symm ▸ wt.symm) yw
  by_cases yt : y = t
  · exact Q.diff2 seven d xy bz.1 xz (yt.symm ▸ zt.symm)
  apply Q.diff4 seven d _ bz.1 to' bw.1 xz zt wt yw
  have := xz.ne
  have := yw.ne
  have := zt.ne
  have := wt.ne
  simp
  grind

def Lit (x : α) := ∃ y, Q.Blank y ∧ G.Adj x y
def Dark (x : α) := ¬Q.Lit x ∧ ∃ y, Q.Diff x y ∧ G.Adj x y
def Ready (x : α) := Q.Lit x ∨ Q.Dark x
def Single (x : α) (i : Fin 4) := Q.Hit x i ∧ ∀ j, Q.Hit x j → j = i

variable [Fintype α] [DecidableEq α] [DecidableRel G.Adj]

private def world := (univ : Finset α) \ univ.image Q.f
private def near (x : α) := Q.world.filter (G.Adj x)
private def ball (x : α) := insert x (Q.near x)
private noncomputable def leaves (x : α) : Finset α := by
  classical
  exact insert x ((Q.near x).filter Q.Blank)

omit [DecidableRel G.Adj] in
private theorem mem_world {x : α} : x ∈ Q.world ↔ Q.Off x := by
  simp [world,Off,ne_comm]

private theorem mem_near {x y : α} : y ∈ Q.near x ↔ Q.Off y ∧ G.Adj x y := by
  simp [near,Q.mem_world]

private theorem mem_ball {x y : α} : y ∈ Q.ball x ↔ y = x ∨ (Q.Off y ∧ G.Adj x y) := by
  simp [ball,Q.mem_near]

private theorem mem_leaves {x y : α} :
    y ∈ Q.leaves x ↔ y = x ∨ (Q.Blank y ∧ G.Adj x y) := by
  classical
  simp only [leaves,mem_insert,mem_filter,Q.mem_near,Blank]
  tauto

omit [DecidableRel G.Adj] in
private theorem smallWorld (small : Fintype.card α ≤ 25) : #Q.world ≤ 21 := by
  unfold world
  rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ Q.inj,
    card_univ,card_univ,Fintype.card_fin]
  omega

private theorem near_bound (deg : SixMin G) (x : α) (A : Finset (Fin 4))
    (inc : ∀ i, G.Adj (Q.f i) x → i ∈ A) : 6 ≤ #(Q.near x) + #A := by
  have sub : univ.filter (G.Adj x) ⊆ Q.near x ∪ A.image Q.f := by
    intro y hy
    have xy := (mem_filter.mp hy).2
    by_cases o : Q.Off y
    · exact mem_union_left _ (Q.mem_near.mpr ⟨o,xy⟩)
    unfold Off at o
    push Not at o
    obtain ⟨i,rfl⟩ := o
    exact mem_union_right _ (mem_image_of_mem _ (inc i xy.symm))
  exact (deg x).trans ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _)))

private theorem two (deg : SixMin G) (x : α) : 2 ≤ #(Q.near x) := by
  have h := Q.near_bound deg x univ (fun i _ => mem_univ i)
  rw [card_univ,Fintype.card_fin] at h
  omega

private theorem five (deg : SixMin G) {x : α} {i : Fin 4} (a : Q.Single x i) :
    5 ≤ #(Q.near x) := by
  have h := Q.near_bound deg x {i} (fun j p =>
    mem_singleton.mpr (a.2 j ⟨a.1.1,p⟩))
  rw [card_singleton] at h
  omega

private theorem litPack (deg : SixMin G) {x : α} (a : Q.Blank x) :
    Q.ball x ⊆ Q.world ∧ 7 ≤ #(Q.ball x) := by
  have h := Q.near_bound deg x ∅ (fun i p => (a.2 ⟨i,a.1,p⟩).elim)
  rw [card_empty] at h
  have no : x ∉ Q.near x := fun m => (Q.mem_near.mp m).2.ne rfl
  constructor
  · exact insert_subset_iff.mpr ⟨Q.mem_world.mpr a.1,filter_subset _ _⟩
  unfold ball
  rw [card_insert_of_notMem no]
  omega

private theorem litDisjoint (seven : ¬Ring G 7) {x y z w : α}
    (d : Q.Diff x y) (xy : x ≠ y) (bz : Q.Blank z) (bw : Q.Blank w)
    (xz : G.Adj x z) (yw : G.Adj y w) :
    Disjoint (Q.ball z) (Q.ball w) := by
  apply Finset.disjoint_left.mpr
  intro t ht ht'
  have a : Q.Off t ∧ (z = t ∨ G.Adj z t) := by
    rcases Q.mem_ball.mp ht with rfl|h
    · exact ⟨bz.1,.inl rfl⟩
    · exact ⟨h.1,.inr h.2⟩
  exact Q.separate seven d xy bz bw xz yw a.1 a.2
    ((Q.mem_ball.mp ht').imp Eq.symm And.right)

private theorem sprouts (seven : ¬Ring G 7) (deg : SixMin G)
    {x : α} (d : Q.Dark x) :
    ∃ i b, Q.Hit x i ∧ i ≠ b ∧ ∀ y ∈ Q.near x, Q.Single y b := by
  obtain ⟨dark,y,⟨i,b,ib,hx,hy⟩,xy⟩ := d
  have mark (z) (hz : z ∈ Q.near x) : Q.Mark z := by
    obtain ⟨o,xz⟩ := Q.mem_near.mp hz
    by_contra no
    exact dark ⟨z,⟨o,no⟩,xz⟩
  have same {u v} (hu : u ∈ Q.near x) (hv : v ∈ Q.near x) (ne : u ≠ v)
      {j k} (a : Q.Hit u j) (c : Q.Hit v k) : j = k := by
    by_contra nk
    exact Q.diff2 seven ⟨j,k,nk,a,c⟩ ne hx.1
      (Q.mem_near.mp hu).2.symm (Q.mem_near.mp hv).2.symm
  have ym : y ∈ Q.near x := Q.mem_near.mpr ⟨hy.1,xy⟩
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
    (show #({y} : Finset α) < #(Q.near x) by rw [card_singleton]; exact Q.two deg x)
  have wy : w ≠ y := fun e => nw (mem_singleton.mpr e)
  obtain ⟨k,hk⟩ := mark w hw
  have kb := same hw ym wy hk hy
  have unique (z) (hz : z ∈ Q.near x) (j) (hj : Q.Hit z j) : j = b := by
    by_cases zy : z = y
    · subst z
      exact (same ym hw wy.symm hj hk).trans kb
    exact same hz ym zy hj hy
  refine ⟨i,b,hx,ib,?_⟩
  intro z hz
  obtain ⟨j,hj⟩ := mark z hz
  exact ⟨unique z hz j hj ▸ hj,unique z hz⟩

/-- Each neighbor in this fan has at least four private blank neighbors. -/
private theorem fanCost (seven : ¬Ring G 7) (deg : SixMin G) {x : α}
    {i b : Fin 4} (hx : Q.Hit x i) (ib : i ≠ b)
    (fan : ∀ y ∈ Q.near x, Q.Single y b) {y} (hy : y ∈ Q.near x) :
    Q.Lit y ∧ Q.leaves y ⊆ Q.world ∧ 5 ≤ #(Q.leaves y) := by
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
    (show #({y} : Finset α) < #(Q.near x) by rw [card_singleton]; exact Q.two deg x)
  have wy : w ≠ y := fun e => nw (mem_singleton.mpr e)
  obtain ⟨yo,xy⟩ := Q.mem_near.mp hy
  obtain ⟨wo,xw⟩ := Q.mem_near.mp hw
  have blank (t) (ht : t ∈ (Q.near y).erase x) : Q.Blank t := by
    obtain ⟨tx,m⟩ := mem_erase.mp ht
    obtain ⟨to',yt⟩ := Q.mem_near.mp m
    refine ⟨to',?_⟩
    rintro ⟨j,hj⟩
    have ji : j = i := by
      by_contra ne
      exact Q.diff2 seven ⟨j,i,ne,hj,hx⟩ tx yo yt.symm xy
    subst j
    have tw : t ≠ w := fun e => ib ((fan w hw).2 _ (e ▸ hj))
    apply Q.diff3 seven ⟨i,b,ib,hj,(fan w hw).1⟩ _ yo hx.1 yt.symm xy.symm xw.symm
    have := xy.ne
    have := xw.ne
    have := yt.ne
    simp
    grind
  have size : 4 ≤ #((Q.near y).erase x) := by
    have h := Q.five deg (fan y hy)
    rw [card_erase_of_mem (Q.mem_near.mpr ⟨hx.1,xy.symm⟩)]
    omega
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < #((Q.near y).erase x) by omega)
  refine ⟨⟨t,blank t ht,(Q.mem_near.mp (mem_erase.mp ht).2).2⟩,?_,?_⟩
  · intro z hz
    apply Q.mem_world.mpr
    rcases Q.mem_leaves.mp hz with rfl|⟨a,_⟩
    · exact yo
    exact a.1
  have notin : y ∉ (Q.near y).erase x :=
    fun h => (Q.mem_near.mp (mem_erase.mp h).2).2.ne rfl
  have sub : insert y ((Q.near y).erase x) ⊆ Q.leaves y := by
    intro z hz
    apply Q.mem_leaves.mpr
    rcases mem_insert.mp hz with eq|m
    · exact .inl eq
    exact .inr ⟨blank z m,(Q.mem_near.mp (mem_erase.mp m).2).2⟩
  have := card_le_card sub
  rw [card_insert_of_notMem notin] at this
  omega

private theorem fanDisjoint (seven : ¬Ring G 7) {x y z : α}
    (d : Q.Diff x z) (my : Q.Mark y) (mz : Q.Mark z)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : y ≠ z) :
    Disjoint (Q.leaves y) (Q.leaves z) := by
  apply Finset.disjoint_left.mpr
  intro t ht ht'
  rcases Q.mem_leaves.mp ht with rfl|⟨a,yt⟩
  · rcases Q.mem_leaves.mp ht' with eq|⟨b,_⟩
    · exact yz eq
    exact b.2 my
  rcases Q.mem_leaves.mp ht' with eq|⟨_,zt⟩
  · exact a.2 (eq.symm ▸ mz)
  apply Q.diff3 seven d _ (Q.outside_mark my) a.1 xy yt zt
  have := xy.ne
  have := xz.ne
  have := yt.ne
  have := zt.ne
  have xt : x ≠ t := by
    intro e
    obtain ⟨i,j,_,h,_⟩ := d
    exact a.2 ⟨i,e ▸ h⟩
  simp
  grind

private def FanMember (x : α) (b : Fin 4) (t : α) :=
  ∃ y, Q.Single y b ∧ Q.Lit y ∧ G.Adj x y ∧ (t = y ∨ Q.Blank t ∧ G.Adj y t)

private theorem makeFan (seven : ¬Ring G 7) (deg : SixMin G) {x} (d : Q.Dark x) :
    ∃ (b : Fin 4) (A : Finset α), A ⊆ Q.world ∧ 10 ≤ #A ∧ ∀ t ∈ A, Q.FanMember x b t := by
  obtain ⟨i,b,hx,ib,fan⟩ := Q.sprouts seven deg d
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp (Q.two deg x)
  have xy := (Q.mem_near.mp hy).2
  have xz := (Q.mem_near.mp hz).2
  obtain ⟨ly,sy,cy⟩ := Q.fanCost seven deg hx ib fan hy
  obtain ⟨lz,sz,cz⟩ := Q.fanCost seven deg hx ib fan hz
  have disj := Q.fanDisjoint seven ⟨i,b,ib,hx,(fan z hz).1⟩
    ⟨b,(fan y hy).1⟩ ⟨b,(fan z hz).1⟩ xy xz yz
  refine ⟨b,Q.leaves y ∪ Q.leaves z,union_subset sy sz,?_,?_⟩
  · rw [card_union_of_disjoint disj]; omega
  intro t ht
  rcases mem_union.mp ht with h|h
  · exact ⟨y,fan y hy,ly,xy,Q.mem_leaves.mp h⟩
  exact ⟨z,fan z hz,lz,xz,Q.mem_leaves.mp h⟩

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
private theorem marked_dark {x} (d : Q.Dark x) : Q.Mark x := by
  obtain ⟨_,_,⟨i,_,_,a,_⟩,_⟩ := d
  exact ⟨i,a⟩

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
private theorem root_free {x y b} (dx : Q.Dark x) (m : Q.FanMember y b x) : False := by
  obtain ⟨z,_,lz,_,rfl|⟨h,_⟩⟩ := m
  · exact dx.1 lz
  exact h.2 (Q.marked_dark dx)

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
private theorem disjointFans (seven : ¬Ring G 7)
    {x y t b c} (dx : Q.Dark x) (dy : Q.Dark y) (xy : x ≠ y) (d : Q.Diff x y)
    (mt : Q.FanMember x b t) (nt : Q.FanMember y c t) : False := by
  obtain ⟨z,hz,lz,xz,r⟩ := mt
  obtain ⟨w,hw,lw,yw,s⟩ := nt
  have zw : z ≠ w := fun e => Q.diff2 seven d xy hz.1.1 xz (e.symm ▸ yw)
  rcases r with rfl|⟨a,zt⟩
  · rcases s with e|⟨b',_⟩
    · exact zw e
    exact b'.2 ⟨b,hz.1⟩
  rcases s with e|⟨_,wt⟩
  · exact a.2 ⟨c,e.symm ▸ hw.1⟩
  apply Q.diff4 seven d _ hz.1.1 a.1 hw.1.1 xz zt wt yw
  have xw : x ≠ w := fun e => dx.1 (e.symm ▸ lw)
  have yz : y ≠ z := fun e => dy.1 (e.symm ▸ lz)
  have xt : x ≠ t := fun e => a.2 (e ▸ Q.marked_dark dx)
  have yt : y ≠ t := fun e => a.2 (e ▸ Q.marked_dark dy)
  have := zt.ne
  have := wt.ne
  have := xz.ne
  have := yw.ne
  simp
  grind

private theorem oneDark (small : Fintype.card α ≤ 25) (seven : ¬Ring G 7)
    (deg : SixMin G) {x y} (dx : Q.Dark x) (dy : Q.Dark y)
    (xy : x ≠ y) (d : Q.Diff x y) : False := by
  obtain ⟨b,A,sa,ca,ma⟩ := Q.makeFan seven deg dx
  obtain ⟨c,B,sb,cb,mb⟩ := Q.makeFan seven deg dy
  have xa : x ∉ A := fun h => Q.root_free dx (ma _ h)
  have yb : y ∉ B := fun h => Q.root_free dy (mb _ h)
  have disj : Disjoint (insert x A) (insert y B) := by
    apply Finset.disjoint_left.mpr
    intro t ht kt
    rcases mem_insert.mp ht with rfl|ha
    · rcases mem_insert.mp kt with e|h
      · exact xy e
      exact Q.root_free dx (mb _ h)
    rcases mem_insert.mp kt with rfl|hb
    · exact Q.root_free dy (ma _ ha)
    exact Q.disjointFans seven dx dy xy d (ma _ ha) (mb _ hb)
  have ax := insert_subset_iff.mpr
    ⟨Q.mem_world.mpr (Q.outside_mark (Q.marked_dark dx)),sa⟩
  have by' := insert_subset_iff.mpr
    ⟨Q.mem_world.mpr (Q.outside_mark (Q.marked_dark dy)),sb⟩
  have size := (card_le_card (union_subset ax by')).trans (Q.smallWorld small)
  rw [card_union_of_disjoint disj,card_insert_of_notMem xa,card_insert_of_notMem yb] at size
  omega

private theorem disjointLight (seven : ¬Ring G 7) {x y z t b j}
    (m : Q.FanMember x b t) (hj : Q.Hit y j) (ne : b ≠ j)
    (bz : Q.Blank z) (yz : G.Adj y z) (mem : t ∈ Q.ball z) : False := by
  obtain ⟨w,hw,_,_,r⟩ := m
  have d : Q.Diff w y := ⟨b,j,ne,hw.1,hj⟩
  have wy : w ≠ y := fun e => ne ((hw.2 j (e.symm ▸ hj)).symm)
  have wz : w ≠ z := fun e => bz.2 ⟨b,e ▸ hw.1⟩
  rcases r with rfl|⟨bt,wt⟩
  · rcases Q.mem_ball.mp mem with e|⟨_,zw⟩
    · exact wz e
    exact Q.diff2 seven d wy bz.1 zw.symm yz
  rcases Q.mem_ball.mp mem with rfl|⟨_,zt⟩
  · exact Q.diff2 seven d wy bz.1 wt yz
  apply Q.diff3 seven d _ bt.1 bz.1 wt zt.symm yz
  have yt : y ≠ t := fun e => bt.2 ⟨j,e ▸ hj⟩
  have := yz.ne
  have := zt.ne
  have := wt.ne
  simp
  grind

/-- If the chosen representative only sees vertices marked with its own
label, follow them until a ready representative or a forbidden cycle. -/
private theorem upgrade (seven : ¬Ring G 7) (deg : SixMin G)
    {x i} (h : Q.Hit x i) : ∃ z, Q.Hit z i ∧ Q.Ready z ∧ (z = x ∨ Q.Single z i) := by
  by_contra no
  have step {u} (a : Q.Hit u i) (hu : u = x ∨ Q.Single u i)
      {y} (m : y ∈ Q.near u) : Q.Single y i := by
    obtain ⟨yo,uy⟩ := Q.mem_near.mp m
    have nr : ¬Q.Ready u := fun r => no ⟨u,a,r,hu⟩
    have dark : ¬Q.Lit u := fun e => nr (.inl e)
    have my : Q.Mark y := by
      by_contra n
      exact dark ⟨y,⟨yo,n⟩,uy⟩
    have unique (j) (b : Q.Hit y j) : j = i := by
      by_contra ne
      exact nr (.inr ⟨dark,y,⟨i,j,Ne.symm ne,a,b⟩,uy⟩)
    obtain ⟨j,b⟩ := my
    exact ⟨unique j b ▸ b,unique⟩
  obtain ⟨a,ma⟩ := card_pos.mp ((show 0 < 2 by decide).trans_le (Q.two deg x))
  have ha := step h (.inl rfl) ma
  have xa := (Q.mem_near.mp ma).2
  have next' {u} (hu : Q.Single u i) (L : List α) (l : L.length ≤ 4) :
      ∃ y, Q.Single y i ∧ G.Adj u y ∧ y ∉ L := by
    have size := (List.toFinset_card_le (l:=L)).trans l
    obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
      (size.trans_lt ((show 4 < 5 by decide).trans_le (Q.five deg hu)))
    exact ⟨y,step hu.1 (.inr hu) hy,(Q.mem_near.mp hy).2,fun m => ny (List.mem_toFinset.mpr m)⟩
  obtain ⟨b,hb,ab,nb⟩ := next' ha [x] (by simp)
  obtain ⟨c,hc,bc,nc⟩ := next' hb [x,a] (by simp)
  obtain ⟨d,hd,cd,nd⟩ := next' hc [x,a,b] (by simp)
  obtain ⟨e,he,de,ne⟩ := next' hd [x,a,b,c] (by simp)
  apply Erdos556.SevenAlt.noSeven seven _ h.2 xa ab bc cd de he.1.2.symm
  have := xa.ne
  have := ab.ne
  have := bc.ne
  have := cd.ne
  have := de.ne
  have := h.2.ne
  have := ha.1.2.ne
  have := hb.1.2.ne
  have := hc.1.2.ne
  have := hd.1.2.ne
  have := he.1.2.ne
  simp at nb nc nd ne ⊢
  grind

omit [Fintype α] [DecidableRel G.Adj] in
private theorem sdr (S : Fin 4 → Finset α) (big : ∀ i, 3 ≤ #(S i))
    (rich : ∃ i j, ∃ x ∈ S i, x ∉ S j) :
    ∃ r : Fin 4 → α, Function.Injective r ∧ ∀ i, r i ∈ S i := by
  obtain ⟨i,j,x,xi,nj⟩ := rich
  have ij : i ≠ j := fun e => nj (e ▸ xi)
  obtain ⟨k,l,nd,cov⟩ := (show ∀ i j : Fin 4, i ≠ j →
    ∃ k l, [i,j,k,l].Nodup ∧ ∀ a, a ∈ [i,j,k,l] by decide) i j ij
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x} : Finset α) < #(S k) by rw [card_singleton]; exact lt_of_lt_of_le (by decide : 1 < 3) (big _))
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    ((show #({x,y} : Finset α) ≤ 2 from card_le_two).trans_lt (big l))
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
    ((show #({y,z} : Finset α) ≤ 2 from card_le_two).trans_lt (big j))
  have wx : w ≠ x := fun e => nj (e ▸ hw)
  let q := fun a : Fin 4 => if a = i then x else if a = k then y else if a = l then z else w
  simp at nd cov ny nz nw
  refine ⟨q,?_,?_⟩
  · intro a b eq
    have ca := cov a
    have cb := cov b
    unfold q at eq
    grind
  intro a
  have m := cov a
  unfold q
  grind

private theorem reps (seven : ¬Ring G 7) (deg : SixMin G) :
    ∃ r : Fin 4 → α, Function.Injective r ∧ ∀ i, Q.Hit (r i) i ∧ Q.Ready (r i) := by
  let S := fun i => Q.near (Q.f i)
  have big (i) : 3 ≤ #(S i) := by
    have h := Q.near_bound deg (Q.f i) (univ.erase i) (fun j a =>
      mem_erase.mpr ⟨fun e => a.ne (e ▸ rfl),mem_univ _⟩)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
    unfold S
    omega
  have rich : ∃ i j, ∃ x ∈ S i, x ∉ S j := by
    by_contra n
    push Not at n
    obtain ⟨x,mx,y,my,z,mz,xy,xz,yz⟩ := two_lt_card.mp (big 0)
    have a (i) := Q.mem_near.mp (n 0 i x mx)
    have b (i) := Q.mem_near.mp (n 0 i y my)
    have c (i) := Q.mem_near.mp (n 0 i z mz)
    apply Erdos556.SevenAlt.noSeven seven _ (a 0).2 (a 1).2.symm (b 1).2
      (b 2).2.symm (c 2).2 (c 3).2.symm (Q.links 3 0 (by decide))
    have u := (a 0).1
    have v := (b 0).1
    have w := (c 0).1
    unfold Off at u v w
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff Q.inj]
    grind
  obtain ⟨r,ri,rm⟩ := sdr S big rich
  choose z hz rz alt using fun i => Q.upgrade seven deg (show Q.Hit (r i) i from Q.mem_near.mp (rm i))
  refine ⟨z,?_,fun i => ⟨hz i,rz i⟩⟩
  intro i j eq
  rcases alt i with ei|si
  · rcases alt j with ej|sj
    · exact ri (ei.symm.trans (eq.trans ej))
    exact sj.2 _ (eq ▸ hz i)
  exact (si.2 _ (eq.symm ▸ hz j)).symm

/-- At most three active representatives can coexist: each needs its
own seven exterior positions. -/
private theorem crowded (small : Fintype.card α ≤ 25) (seven : ¬Ring G 7)
    (deg : SixMin G) (r : Fin 4 → α) (ri : Function.Injective r)
    (h : ∀ i, Q.Hit (r i) i) (light : ∀ i, Q.Lit (r i)) : False := by
  choose z bz rz using light
  let A := fun i => Q.ball (z i)
  have disj (i j) (ne : i ≠ j) : Disjoint (A i) (A j) :=
    Q.litDisjoint seven ⟨i,j,ne,h i,h j⟩ (ri.ne ne) (bz i) (bz j) (rz i) (rz j)
  have h1 (i) : A i ⊆ Q.world := (Q.litPack deg (bz i)).1
  have h2 (i) : 7 ≤ #(A i) := (Q.litPack deg (bz i)).2
  have a := union_subset (union_subset (h1 0) (h1 1)) (union_subset (h1 2) (h1 3))
  have u := (card_le_card a).trans (Q.smallWorld small)
  have d : Disjoint (A 0 ∪ A 1) (A 2 ∪ A 3) := by
    simp only [Finset.disjoint_union_left,Finset.disjoint_union_right]
    exact ⟨⟨disj _ _ (by decide),disj _ _ (by decide)⟩,
      disj _ _ (by decide),disj _ _ (by decide)⟩
  rw [card_union_of_disjoint d,card_union_of_disjoint (disj 0 1 (by decide)),
    card_union_of_disjoint (disj 2 3 (by decide))] at u
  have := h2 0
  have := h2 1
  have := h2 2
  have := h2 3
  omega

/-- At most one dark representative can occur; its two fans consume
ten places, leaving no room for two active labels distinct from the
common label of its leaves. -/
private theorem dim (small : Fintype.card α ≤ 25) (seven : ¬Ring G 7)
    (deg : SixMin G) (r : Fin 4 → α) (ri : Function.Injective r)
    (h : ∀ i, Q.Hit (r i) i) (ready : ∀ i, Q.Ready (r i))
    (i : Fin 4) (dark : Q.Dark (r i)) : False := by
  obtain ⟨b,A,sa,ca,ma⟩ := Q.makeFan seven deg dark
  obtain ⟨j,k,ij,ik,bj,bk,jk⟩ := (show ∀ i b : Fin 4,
    ∃ j k, i ≠ j ∧ i ≠ k ∧ b ≠ j ∧ b ≠ k ∧ j ≠ k by decide) i b
  have lit (p) (ne : i ≠ p) : Q.Lit (r p) := by
    rcases ready p with l|d
    · exact l
    exact (Q.oneDark small seven deg dark d (ri.ne ne) ⟨i,p,ne,h i,h p⟩).elim
  obtain ⟨z,bz,rz⟩ := lit j ij
  obtain ⟨w,bw,rw'⟩ := lit k ik
  obtain ⟨sz,cz⟩ := Q.litPack deg bz
  obtain ⟨sw,cw⟩ := Q.litPack deg bw
  have d := Q.litDisjoint seven ⟨j,k,jk,h j,h k⟩ (ri.ne jk) bz bw rz rw'
  have da : Disjoint A (Q.ball z ∪ Q.ball w) := by
    apply Finset.disjoint_left.mpr
    intro t ht mt
    rcases mem_union.mp mt with hz|hw
    · exact Q.disjointLight seven (ma _ ht) (h j) bj bz rz hz
    exact Q.disjointLight seven (ma _ ht) (h k) bk bw rw' hw
  have u := (card_le_card (union_subset sa (union_subset sz sw))).trans (Q.smallWorld small)
  rw [card_union_of_disjoint da,card_union_of_disjoint d] at u
  omega

omit [DecidableEq α] in
/-- In minimum degree at least six and order at most 25, a four-clique
forces a seven-cycle. -/
theorem seven_of_quad (small : Fintype.card α ≤ 25) (deg : SixMin G)
    (block : Quad G) : Ring G 7 := by
  classical
  by_contra seven
  obtain ⟨r,ri,hr⟩ := block.reps seven deg
  have h := fun i => (hr i).1
  have a := fun i => (hr i).2
  apply block.crowded small seven deg r ri h
  intro i
  exact (a i).resolve_right (block.dim small seven deg r ri h a i)

#print axioms seven_of_quad
end Quad
end Erdos556.SevenAlt

namespace Erdos556.SevenAlt
open Finset SimpleGraph

namespace Peel

abbrev T := Vertex 25
variable (c : Coloring 25) (r : Color)

/-- Loops are omitted in all counts. -/
def count (U : Finset T) (x : T) := #(U.filter ((c.colourGraph r).Adj x))
def mass (U : Finset T) := ∑ x ∈ U, count c r U x

private theorem mass_all :
    mass c r univ = 2 * #((c.colourGraph r).edgeFinset) := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  unfold mass count
  apply sum_congr rfl
  intro x _
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp

private theorem count_add {A B : Finset T} (d : Disjoint A B) (x : T) :
    count c r (A ∪ B) x = count c r A x + count c r B x := by
  unfold count
  rw [filter_union,card_union_of_disjoint]
  exact d.mono (filter_subset _ _) (filter_subset _ _)

private theorem count_swap (A B : Finset T) :
    ∑ x ∈ A, count c r B x = ∑ y ∈ B, count c r A y := by
  unfold count
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases h : (c.colourGraph r).Adj x y
  · simp [h,h.symm]
  · simp [h,show ¬(c.colourGraph r).Adj y x from fun a => h a.symm]

private theorem mass_add {A B : Finset T} (d : Disjoint A B) :
    mass c r (A ∪ B) = mass c r A + mass c r B + 2 * ∑ y ∈ B, count c r A y := by
  unfold mass
  rw [sum_union d]
  simp only [count_add c r d,sum_add_distrib]
  rw [count_swap c r A B]
  omega

private theorem mass_insert {A : Finset T} {x : T} (nx : x ∉ A) :
    mass c r (insert x A) = mass c r A + 2 * count c r A x := by
  have d : Disjoint A {x} := Finset.disjoint_singleton_right.mpr nx
  have e : insert x A = A ∪ {x} := by ext; simp
  have s : mass c r {x} = 0 := by simp [mass,count]
  rw [e,mass_add c r d,s,sum_singleton,Nat.add_zero]

private theorem mass_drop {A : Finset T} {x : T} (m : x ∈ A) :
    mass c r A = mass c r (A.erase x) + 2 * count c r A x := by
  have a := mass_insert c r (notMem_erase x A)
  rw [insert_erase m] at a
  have eq : count c r (A.erase x) x = count c r A x := by
    unfold count
    congr 1
    ext y
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  rwa [eq] at a

/-- For every subset of the peeled vertices, adding that subset back
costs at most five edges per added vertex. -/
def Bound (S : Finset T) : Prop :=
  ∀ U : Finset T, S ⊆ U → mass c r U + 10 * #S ≤ mass c r S + 10 * #U

variable {c r}

theorem Bound.next {S : Finset T} (h : Bound c r S) {x : T} (hx : x ∈ S)
    (low : count c r S x ≤ 5) : Bound c r (S.erase x) := by
  intro U hu
  have n := mass_drop c r hx
  have card := card_erase_of_mem hx
  have pos := card_pos.mpr ⟨x,hx⟩
  by_cases mem : x ∈ U
  · have sub : S ⊆ U := by
      rw [← insert_erase hx]
      exact insert_subset_iff.mpr ⟨mem,hu⟩
    have := h U sub
    omega
  have sub : S ⊆ insert x U := by
    conv_lhs => rw [← insert_erase hx]
    exact insert_subset_insert x hu
  have le := h _ sub
  have cmp : count c r S x ≤ count c r U x := by
    apply card_le_card
    intro y m
    obtain ⟨my,e⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨hu (mem_erase.mpr ⟨e.ne.symm,my⟩),e⟩
  rw [mass_insert c r mem,card_insert_of_notMem mem] at le
  omega

theorem Bound.outside {S : Finset T} (h : Bound c r S) {x : T} (nx : x ∉ S) :
    count c r S x ≤ 5 := by
  have a := h _ (subset_insert x S)
  rw [mass_insert c r nx,card_insert_of_notMem nx] at a
  omega

/-- Stop at the prescribed size or when the minimum degree reaches six. -/
private theorem finish {cut : Nat} (S : Finset T) (h : Bound c r S) (hc : cut ≤ #S) :
    ∃ U : Finset T, Bound c r U ∧ cut ≤ #U ∧
      (#U = cut ∨ ∀ x ∈ U, 6 ≤ count c r U x) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : #S = cut
    · exact ⟨S,h,hc,.inl e⟩
    by_cases sat : ∀ x ∈ S, 6 ≤ count c r S x
    · exact ⟨S,h,hc,.inr sat⟩
    push Not at sat
    obtain ⟨x,hx,lo⟩ := sat
    exact ih _ (erase_ssubset hx) (h.next hx (by omega)) (by rw [card_erase_of_mem hx]; omega)

/-- The full density is retained as well as the subsetwise deletion bound. -/
theorem terminal (c : Coloring 25) (cut : Nat) (le : cut ≤ 25) :
    ∃ (r : Color) (U : Finset T), 200 ≤ mass c r univ ∧ Bound c r U ∧
      cut ≤ #U ∧ 10 * #U ≤ mass c r U + 50 ∧
      (#U = cut ∨ ∀ x ∈ U, 6 ≤ count c r U x) := by
  obtain ⟨r,high⟩ := exists_colour_above c (B := 99) (by decide)
  have dense : 200 ≤ mass c r univ := by rw [mass_all]; omega
  have h : Bound c r univ := by
    intro U su
    rw [show U = univ from Subset.antisymm (subset_univ _) su]
  obtain ⟨U,b,m,s⟩ := finish univ h (by simpa using le : cut ≤ #(univ : Finset T))
  have b' := b _ (subset_univ _)
  rw [card_univ,Fintype.card_fin] at b'
  exact ⟨r,U,dense,b,m,by omega,s⟩

#print axioms terminal
variable {A B : Finset T}

theorem outside_count {x : T} (nx : x ∉ A) :
    count c r A x = #(A.filter (fun z => c.color x z = r)) := by
  unfold count
  congr 1
  ext z
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun e => nx (e.symm ▸ h.1),h.2⟩⟩

theorem erased_count (x : T) :
    count c r A x = #((A.erase x).filter (fun z => c.color x z = r)) := by
  unfold count
  congr 1
  ext z
  simp only [mem_filter,mem_erase]
  exact ⟨fun h => ⟨⟨h.2.1.symm,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1.symm,h.2⟩⟩

private theorem empty_mass (mis : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c.color x y ≠ r) :
    mass c r A = 0 := by
  apply sum_eq_zero
  intro x hx
  unfold count
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro y m
  obtain ⟨hy,e⟩ := mem_filter.mp m
  exact mis x hx y hy e.1 e.2

private theorem split_mass (d : Disjoint A B)
    (a : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c.color x y ≠ r)
    (b : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → c.color x y ≠ r) :
    mass c r (A ∪ B) ≤ 2 * #A * #B := by
  have h : ∑ y ∈ B, count c r A y ≤ ∑ _ ∈ B, #A :=
    sum_le_sum fun _ _ => card_filter_le _ _
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at h
  rw [mass_add c r d,empty_mass a,empty_mass b,mul_assoc]
  omega

/-- Exact exterior budget and each vertex's cap into the core. The
right side deliberately uses the diagonal-erased exterior. -/
theorem budget (dense : 200 ≤ mass c r univ) (bound : Bound c r (A ∪ B))
    (d : Disjoint A B)
    (a : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c.color x y ≠ r)
    (b : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → c.color x y ≠ r) :
    let U := A ∪ B
    let O := univ \ U
    (200 ≤ (∑ x ∈ O, (2 * #(U.filter (fun z => c.color x z = r)) +
      #((O.erase x).filter (fun z => c.color x z = r)))) + 2 * #A * #B) ∧
      ∀ x ∈ O, #(U.filter (fun z => c.color x z = r)) ≤ 5 := by
  intro U O
  have ext' (x) (hx : x ∈ O) : x ∉ U := (mem_sdiff.mp hx).2
  have sep : Disjoint U O := Finset.disjoint_left.mpr (fun x h k => ext' x k h)
  have eq := mass_add c r sep
  rw [show U ∪ O = univ from union_sdiff_of_subset (subset_univ _)] at eq
  constructor
  · have swap : (∑ x ∈ O, (2 * #(U.filter (fun z => c.color x z = r)) +
        #((O.erase x).filter (fun z => c.color x z = r)))) =
        2 * (∑ x ∈ O, count c r U x) + mass c r O := by
      rw [mul_sum,mass,← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      rw [outside_count (ext' x hx),erased_count]
    rw [swap]
    have cap : mass c r U ≤ 2 * #A * #B := split_mass d a b
    omega
  intro x hx
  rw [← outside_count (ext' x hx)]
  exact bound.outside (ext' x hx)

#print axioms budget

/-- The budget applies to every exterior subset, with no connectivity
or incidence restriction. -/
theorem subset_budget {U : Finset T} (bound : Bound c r U) (H : Finset T)
    (sub : H ⊆ univ \ U) :
    (∑ x ∈ H, (2 * #(U.filter (fun z => c.color x z = r)) +
      #((H.erase x).filter (fun z => c.color x z = r)))) ≤ 10 * #H := by
  have ext' (x) (hx : x ∈ H) : x ∉ U := (mem_sdiff.mp (sub hx)).2
  have sep : Disjoint U H := Finset.disjoint_left.mpr (fun x h k => ext' x k h)
  have b := bound (U ∪ H) subset_union_left
  rw [mass_add c r sep,card_union_of_disjoint sep] at b
  have swap : (∑ x ∈ H, (2 * #(U.filter (fun z => c.color x z = r)) +
      #((H.erase x).filter (fun z => c.color x z = r)))) =
      2 * (∑ x ∈ H, count c r U x) + mass c r H := by
    rw [mul_sum,mass,← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [outside_count (ext' x hx),erased_count]
  rw [swap]
  omega

#print axioms subset_budget
end Peel
end Erdos556.SevenAlt
namespace Erdos556.SevenAlt.Peel
open Finset SimpleGraph

variable {c : Coloring 25} {r : Color} {U : Finset T}

abbrev coreGraph (c : Coloring 25) (r : Color) (U : Finset T) :=
  SimpleGraph.induce (U : Set T) (c.colourGraph r)

private theorem core_count (x : ↥U) :
    count c r U x = #(univ.filter ((coreGraph c r U).Adj x)) := by
  symm
  refine card_bij (fun (y : ↥U) _ => y.val) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨y.property,(mem_filter.mp hy).2⟩
  · intro a _ b _ eq
    exact Subtype.ext eq
  · intro y hy
    obtain ⟨m,e⟩ := mem_filter.mp hy
    exact ⟨⟨y,m⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩

theorem core_mass (c : Coloring 25) (r : Color) (U : Finset T) :
    mass c r U = 2 * #((coreGraph c r U).edgeFinset) := by
  rw [← sum_degrees_eq_twice_card_edges,mass,← sum_coe_sort]
  apply sum_congr rfl
  intro x _
  rw [core_count,← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp

theorem split_blocks (h : Split (coreGraph c r U)) :
    ∃ (A B : Finset T), A ∪ B = U ∧ Disjoint A B ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → c.color x y ≠ r) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → c.color x y ≠ r) := by
  obtain ⟨side,opp⟩ := h
  let m := fun x : T => if h : x ∈ U then side ⟨x,h⟩ else false
  let S := fun a : Bool => U.filter fun x => m x = a
  have mono (a) (x) (hx : x ∈ S a) (y) (hy : y ∈ S a) (ne : x ≠ y)
      (e : c.color x y = r) : False := by
    obtain ⟨xu,mx⟩ := mem_filter.mp hx
    obtain ⟨yu,my⟩ := mem_filter.mp hy
    apply opp ⟨x,xu⟩ ⟨y,yu⟩ ⟨ne,e⟩
    simpa only [m,dif_pos xu,dif_pos yu] using mx.trans my.symm
  refine ⟨S true,S false,?_,?_,mono true,mono false⟩
  · ext x
    cases eq : m x <;> simp [S,eq]
  · refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact Bool.noConfusion ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

/-- A hypothetical counterexample has a dense terminal core. The alternatives
are a bipartite core, a dense nonbipartite order-twelve graph, or a triangle
but no four-clique in minimum degree six. No assertion about the unresolved
branches is used here. -/
theorem residual (c : Coloring 25) (avoid : ¬ HasMonoCycle c 7) :
    ∃ (r : Color) (U : Finset T), 200 ≤ mass c r univ ∧ Bound c r U ∧
      12 ≤ #U ∧ 10 * #U ≤ mass c r U + 50 ∧
      (#U = 12 ∨ ∀ x ∈ U, 6 ≤ count c r U x) ∧
      ¬Ring (coreGraph c r U) 7 ∧
      (Split (coreGraph c r U) ∨
        (¬Split (coreGraph c r U) ∧ #U = 12 ∧ 35 ≤ #((coreGraph c r U).edgeFinset)) ∨
        (¬Split (coreGraph c r U) ∧ 13 ≤ #U ∧ SixMin (coreGraph c r U) ∧
          Ring (coreGraph c r U) 3 ∧ ¬Nonempty (Quad (coreGraph c r U)))) := by
  obtain ⟨r,U,d,b,m,n,t⟩ := terminal c 12 (by decide)
  have seven : ¬Ring (coreGraph c r U) 7 := by
    rintro ⟨f,fi,mono⟩
    exact avoid ⟨fun i => (f i).val,r,fun _ _ e => fi (Subtype.ext e),fun i => (mono i).2⟩
  refine ⟨r,U,d,b,m,n,t,seven,?_⟩
  by_cases h : Split (coreGraph c r U)
  · exact .inl h
  right
  by_cases e : #U = 12
  · rw [core_mass] at n
    exact .inl ⟨h,e,by omega⟩
  have deg : SixMin (coreGraph c r U) := by
    intro x
    rw [← core_count]
    exact t.resolve_left e x x.property
  have small : Fintype.card ↥U ≤ 25 := by
    rw [Fintype.card_coe]
    exact (card_le_univ U).trans (by simp)
  have tri : Ring (coreGraph c r U) 3 :=
    by_contra fun no => h (dense_split small no seven deg)
  exact .inr ⟨h,by omega,deg,tri,fun ⟨q⟩ => seven (Quad.seven_of_quad small deg q)⟩

#print axioms residual
#print axioms split_blocks
end Erdos556.SevenAlt.Peel

namespace Erdos556.SevenAlt
open Finset SimpleGraph

variable {α : Type} {G : SimpleGraph α}

/-- Exterior of a triangle with no diamond. The marked vertices have
exactly one label among the three corners. The blank vertices have none. -/
structure Zone (G : SimpleGraph α) where
  M : Finset α
  B : Finset α
  tag : α → Fin 3
  dis : Disjoint M B
  small : #B ≤ 10
  big : ∀ i, 4 ≤ #(M.filter (fun x => tag x = i))
  same : ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, G.Adj x y → G.Adj x z →
    tag x = tag y → tag x = tag z → y = z
  three : ∀ x ∈ M, ∀ y ∈ M, ∀ a, (a ∈ M ∨ a ∈ B) → ∀ b, (b ∈ M ∨ b ∈ B) → [x,a,b,y].Nodup →
    G.Adj x a → G.Adj a b → G.Adj b y → tag x = tag y
  four : ∀ x ∈ M, ∀ y ∈ M, ∀ a ∈ B, ∀ b ∈ M, ∀ c ∈ B, [x,a,b,c,y].Nodup →
    G.Adj x a → G.Adj a b → G.Adj b c → G.Adj c y → tag x = tag y

namespace Zone
variable [DecidableEq α] [DecidableRel G.Adj] (Z : Zone G)

private def group (i : Fin 3) := Z.M.filter (fun x => Z.tag x = i)
private def marked (x : α) := Z.M.filter (G.Adj x)
private def blanks (x : α) := Z.B.filter (G.Adj x)
private def Busy (x : α) := ∃ y ∈ Z.marked x, Z.tag x ≠ Z.tag y
private def fives := ∀ x ∈ Z.M, 5 ≤ #(Z.marked x) + #(Z.blanks x)

omit [DecidableRel G.Adj] [DecidableEq α] in
private theorem sep {x y} (a : x ∈ Z.M) (b : y ∈ Z.B) : x ≠ y :=
  fun e => Finset.disjoint_left.mp Z.dis (e ▸ a) b

omit [DecidableRel G.Adj] in
private theorem sum_pack (S : Finset α) (F : α → Finset α)
    (sub : ∀ x ∈ S, F x ⊆ Z.B)
    (disj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (F x) (F y)) :
    ∑ x ∈ S, #(F x) ≤ 10 := by
  have h : (↑S : Set α).PairwiseDisjoint F :=
    fun x hx y hy ne => disj x hx y hy ne
  rw [← card_biUnion h]
  exact (card_le_card (biUnion_subset.mpr sub)).trans Z.small

omit [DecidableEq α] in
private theorem chain {x y z t} (mx : x ∈ Z.M) (p : y ∈ Z.marked x)
    (q : z ∈ Z.marked x) (r : t ∈ Z.marked y) (yz : y ≠ z) (tx : t ≠ x) :
    Z.tag t = Z.tag z := by
  by_cases e : t = z
  · rw [e]
  obtain ⟨my,xy⟩ := mem_filter.mp p
  obtain ⟨mz,xz⟩ := mem_filter.mp q
  obtain ⟨mt,yt⟩ := mem_filter.mp r
  apply Z.three _ mt _ mz _ (.inl my) _ (.inl mx) _ yt.symm xy.symm xz
  have := xy.ne
  have := xz.ne
  have := yt.ne
  simp; grind

omit [DecidableEq α] in
private theorem avoidShare {x y z} (mx : x ∈ Z.M) (p : y ∈ Z.marked x)
    (mz : z ∈ Z.M) (yz : y ≠ z) (xz : Z.tag x ≠ Z.tag z) :
    Disjoint (Z.blanks y) (Z.blanks z) := by
  apply Finset.disjoint_left.mpr
  intro t ht kt
  obtain ⟨my,xy⟩ := mem_filter.mp p
  obtain ⟨bt,yt⟩ := mem_filter.mp ht
  have zt := (mem_filter.mp kt).2
  apply xz
  apply Z.three _ mx _ mz _ (.inl my) _ (.inr bt) _ xy yt zt.symm
  have := xy.ne
  have := Z.sep mx bt
  have := yt.ne
  have := zt.ne
  have ne : x ≠ z := fun e => xz (congrArg Z.tag e)
  simp
  grind

omit [DecidableEq α] in
private theorem sibling {x y z} (mx : x ∈ Z.M) (p : y ∈ Z.marked x)
    (q : z ∈ Z.marked x) (yz : y ≠ z) :
    Disjoint (Z.blanks y) (Z.blanks z) := by
  by_cases d : Z.tag x = Z.tag z
  · have e : Z.tag x ≠ Z.tag y := fun e => yz
      (Z.same x mx _ (mem_filter.mp p).1 _ (mem_filter.mp q).1
        (mem_filter.mp p).2 (mem_filter.mp q).2 e d)
    exact (Z.avoidShare mx q (mem_filter.mp p).1 yz.symm e).symm
  exact Z.avoidShare mx p (mem_filter.mp q).1 yz d

private theorem cost4 (deg : Z.fives) {x y z w}
    (mx : x ∈ Z.M) (p : y ∈ Z.marked x) (q : z ∈ Z.marked x) (r : w ∈ Z.marked x)
    (yz : y ≠ z) (yw : y ≠ w) (d : Z.tag z ≠ Z.tag w) :
    4 ≤ #(Z.blanks y) := by
  have sub : Z.marked y ⊆ {x} := by
    intro t h
    by_cases e : t = x
    · exact mem_singleton.mpr e
    exact (d ((Z.chain mx p q h yz e).symm.trans (Z.chain mx p r h yw e))).elim
  have cap := card_le_card sub
  rw [card_singleton] at cap
  have := deg y (mem_filter.mp p).1
  omega

private theorem over (deg : Z.fives) {x t} (mx : x ∈ Z.M)
    (n : t ∈ Z.marked x) {i : Fin 3} (ti : Z.tag t ≠ i)
    (S : Finset α) (sub : S ⊆ Z.marked x) (tags : ∀ y ∈ S, Z.tag y = i)
    (many : 3 ≤ #S) : False := by
  have four (y) (hy : y ∈ S) : 4 ≤ #(Z.blanks y) := by
    obtain ⟨z,hz,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show #({y} : Finset α) < #S by rw [card_singleton]; omega)
    exact Z.cost4 deg mx (sub hy) (sub hz) n
      (fun e => ne (mem_singleton.mpr e.symm))
      (fun e => ti (e ▸ tags y hy)) (fun e => ti (e.symm.trans (tags z hz)))
  have lo := sum_le_sum four
  rw [sum_const,Nat.nsmul_eq_mul] at lo
  have hi := Z.sum_pack S Z.blanks (fun _ _ => filter_subset _ _)
    (fun _ a _ b ne => Z.sibling mx (sub a) (sub b) ne)
  omega

private theorem max3 (deg : Z.fives) {x} (mx : x ∈ Z.M) : #(Z.marked x) ≤ 3 := by
  by_contra! large
  have three (y) (my : y ∈ Z.marked x) : 3 ≤ #(Z.blanks y) := by
    have m := (mem_filter.mp my).1
    by_contra! small
    have d := deg _ m
    have n : 1 < #((Z.marked y).erase x) := by
      have hm : x ∈ Z.marked y := mem_filter.mpr ⟨mx,(mem_filter.mp my).2.symm⟩
      rw [card_erase_of_mem hm]
      omega
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp n
    obtain ⟨t,ht,tx,ti⟩ : ∃ t ∈ Z.marked y, t ≠ x ∧ Z.tag y ≠ Z.tag t := by
      obtain ⟨ax,ma⟩ := mem_erase.mp ha
      obtain ⟨bx,mb⟩ := mem_erase.mp hb
      by_cases u : Z.tag y = Z.tag a
      · refine ⟨b,mb,bx,fun v => ab ?_⟩
        exact Z.same _ m _ (mem_filter.mp ma).1 _ (mem_filter.mp mb).1
          (mem_filter.mp ma).2 (mem_filter.mp mb).2 u v
      exact ⟨a,ma,ax,u⟩
    apply Z.over deg mx my ti ((Z.marked x).erase y) (erase_subset _ _)
    · intro z hz
      exact (Z.chain mx my (mem_erase.mp hz).2 ht (mem_erase.mp hz).1.symm tx).symm
    rw [card_erase_of_mem my]; omega
  have lo := sum_le_sum three
  rw [sum_const,Nat.nsmul_eq_mul] at lo
  have hi := Z.sum_pack (Z.marked x) Z.blanks (fun _ _ => filter_subset _ _)
    (fun _ a _ b ne => Z.sibling mx a b ne)
  omega

omit [DecidableEq α] in
private theorem few (deg : Z.fives) {x} (m : x ∈ Z.M) (h : ¬Z.Busy x) :
    4 ≤ #(Z.blanks x) := by
  have same (y) (a : y ∈ Z.marked x) : Z.tag x = Z.tag y :=
    by_contra fun d => h ⟨y,a,d⟩
  have cap : #(Z.marked x) ≤ 1 := by
    by_contra! n
    obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp n
    exact ne (Z.same x m _ (mem_filter.mp hy).1 _ (mem_filter.mp hz).1
      (mem_filter.mp hy).2 (mem_filter.mp hz).2 (same y hy) (same z hz))
  have := deg x m
  omega

omit [DecidableEq α] in
private theorem privateBusy {x y} (mx : x ∈ Z.M) (my : y ∈ Z.M) (xy : x ≠ y)
    (eq : Z.tag x = Z.tag y) (busy : Z.Busy x) :
    Disjoint (Z.blanks x) (Z.blanks y) := by
  obtain ⟨u,m,d⟩ := busy
  obtain ⟨mu,xu⟩ := mem_filter.mp m
  exact Z.avoidShare mu (mem_filter.mpr ⟨mx,xu.symm⟩) my xy (fun h => d (eq.trans h.symm))

/-- Repeated neighbours in one class impose a common budget: every
other member of that class either uses at least four distinct blanks,
or has at least two private ones. -/
private theorem surplus (deg : Z.fives) {i} {S : Finset α}
    (sub : S ⊆ Z.group i) (busy : ∀ y ∈ S, Z.Busy y)
    (heavy : 8 ≤ ∑ y ∈ S, #(Z.blanks y))
    (strict : 10 < (∑ y ∈ S, #(Z.blanks y)) + 2 * (4 - #S)) : False := by
  have split : (↑S : Set α).PairwiseDisjoint Z.blanks := by
    intro x hx y hy ne
    obtain ⟨a,h⟩ := mem_filter.mp (sub hx)
    obtain ⟨b,k⟩ := mem_filter.mp (sub hy)
    exact Z.privateBusy a b ne (h.trans k.symm) (busy x hx)
  have all (y) (hy : y ∈ Z.group i) : Z.Busy y := by
    obtain ⟨m,t⟩ := mem_filter.mp hy
    by_contra no
    have cost := Z.few deg m no
    have d : Disjoint (S.biUnion Z.blanks) (Z.blanks y) := by
      apply Finset.disjoint_left.mpr
      intro z hz hzy
      obtain ⟨x,hx,hzx⟩ := mem_biUnion.mp hz
      obtain ⟨mx,h⟩ := mem_filter.mp (sub hx)
      exact Finset.disjoint_left.mp (Z.privateBusy mx m (fun e => no (e ▸ busy _ hx)) (h.trans t.symm) (busy _ hx)) hzx hzy
    have bound : S.biUnion Z.blanks ∪ Z.blanks y ⊆ Z.B :=
      union_subset (biUnion_subset.mpr (fun _ _ => filter_subset _ _)) (filter_subset _ _)
    have c := (card_le_card bound).trans Z.small
    rw [card_union_of_disjoint d,card_biUnion split] at c
    omega
  have packed := Z.sum_pack (Z.group i) Z.blanks (fun _ _ => filter_subset _ _) (by
    intro x hx y hy ne
    obtain ⟨a,h⟩ := mem_filter.mp hx
    obtain ⟨b,k⟩ := mem_filter.mp hy
    exact Z.privateBusy a b ne (h.trans k.symm) (all x hx))
  have two (x) (hx : x ∈ Z.group i \ S) : 2 ≤ #(Z.blanks x) := by
    have m := (mem_filter.mp (mem_sdiff.mp hx).1).1
    have := deg _ m
    have := Z.max3 deg m
    omega
  have lo := sum_le_sum two
  rw [sum_const,Nat.nsmul_eq_mul] at lo
  have q := sum_sdiff sub (f:=fun x => #(Z.blanks x))
  have h := card_sdiff_add_card_eq_card sub
  have big : 4 ≤ #(Z.group i) := Z.big i
  omega

private theorem cost3 (deg : Z.fives) {x y z}
    (mx : x ∈ Z.M) (p : y ∈ Z.marked x) (q : z ∈ Z.marked x)
    (yz : y ≠ z) (same : Z.tag y = Z.tag z) :
    3 ≤ #(Z.blanks y) := by
  obtain ⟨m,xy⟩ := mem_filter.mp p
  have cap : #((Z.marked y).erase x) ≤ 1 := by
    by_contra! n
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp n
    obtain ⟨ax,pa⟩ := mem_erase.mp ha
    obtain ⟨bx,pb⟩ := mem_erase.mp hb
    exact ab (Z.same y m _ (mem_filter.mp pa).1 _ (mem_filter.mp pb).1
      (mem_filter.mp pa).2 (mem_filter.mp pb).2
      (same.trans (Z.chain mx p q pa yz ax).symm)
      (same.trans (Z.chain mx p q pb yz bx).symm))
  rw [card_erase_of_mem (show x ∈ Z.marked y from mem_filter.mpr ⟨mx,xy.symm⟩)] at cap
  have := deg y m
  omega

private theorem repeatLabel (deg : Z.fives) {x y z w}
    (mx : x ∈ Z.M) (p : y ∈ Z.marked x) (q : z ∈ Z.marked x) (r : w ∈ Z.marked x)
    (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) (same : Z.tag y = Z.tag z) : False := by
  have d : Z.tag x ≠ Z.tag y := fun e => yz (Z.same _ mx
    _ (mem_filter.mp p).1 _ (mem_filter.mp q).1 (mem_filter.mp p).2 (mem_filter.mp q).2
    e (e.trans same))
  have busy (t) (m : t ∈ Z.marked x) (h : Z.tag t = Z.tag y) : Z.Busy t :=
    ⟨x,mem_filter.mpr ⟨mx,(mem_filter.mp m).2.symm⟩,fun eq => d (eq.symm.trans h)⟩
  have my : y ∈ Z.group (Z.tag y) := mem_filter.mpr ⟨(mem_filter.mp p).1,rfl⟩
  have mz : z ∈ Z.group (Z.tag y) := mem_filter.mpr ⟨(mem_filter.mp q).1,same.symm⟩
  have by' := busy y p rfl
  have bz := busy z q same.symm
  by_cases e : Z.tag y = Z.tag w
  · have mw : w ∈ Z.group (Z.tag y) := mem_filter.mpr ⟨(mem_filter.mp r).1,e.symm⟩
    have bw := busy w r e.symm
    have a := Z.cost3 deg mx p q yz same
    have b := Z.cost3 deg mx q p yz.symm same.symm
    have c := Z.cost3 deg mx r p yw.symm e.symm
    apply Z.surplus deg (i:=Z.tag y) (S:={y,z,w})
    · exact insert_subset_iff.mpr ⟨my,insert_subset_iff.mpr ⟨mz,singleton_subset_iff.mpr mw⟩⟩
    · intro t ht
      simp at ht
      rcases ht with rfl|rfl|rfl <;> assumption
    · simp [yz,yw,zw]; omega
    · simp [yz,yw,zw]; omega
  have a := Z.cost4 deg mx p q r yz yw (fun h => e (same.trans h))
  have b := Z.cost4 deg mx q p r yz.symm zw e
  apply Z.surplus deg (i:=Z.tag y) (S:={y,z})
  · exact insert_subset_iff.mpr ⟨my,singleton_subset_iff.mpr mz⟩
  · intro t ht
    simp at ht
    rcases ht with rfl|rfl <;> assumption
  · simp [yz]; omega
  · simp [yz]; omega

private theorem max2 (deg : Z.fives) {x} (mx : x ∈ Z.M) : #(Z.marked x) ≤ 2 := by
  by_contra! n
  obtain ⟨y,p,z,q,w,r,yz,yw,zw⟩ := two_lt_card.mp n
  have ij := Z.repeatLabel deg mx p q r yz yw zw
  have ik := Z.repeatLabel deg mx p r q yw yz zw.symm
  have jk := Z.repeatLabel deg mx q r p zw yz.symm yw.symm
  have a := Z.cost4 deg mx p q r yz yw jk
  have b := Z.cost4 deg mx q p r yz.symm zw ik
  have c := Z.cost4 deg mx r p q yw.symm zw.symm ij
  have sub : ({y,z,w} : Finset α) ⊆ Z.marked x :=
    insert_subset_iff.mpr ⟨p,insert_subset_iff.mpr ⟨q,singleton_subset_iff.mpr r⟩⟩
  have h := Z.sum_pack {y,z,w} Z.blanks (fun _ _ => filter_subset _ _)
    (fun _ h _ k e => Z.sibling mx (sub h) (sub k) e)
  simp [yz,yw,zw] at h
  omega

private noncomputable def stock (i : Fin 3) (x : α) : Finset α := by
  classical
  exact (Z.blanks x).filter fun z => ∀ y ∈ Z.group i, G.Adj y z → y = x

private noncomputable def exclusive (i : Fin 3) : Finset α := by
  classical
  exact Z.B.filter fun z => (∃ x ∈ Z.group i, G.Adj x z) ∧
    ∀ y ∈ Z.M, G.Adj y z → Z.tag y = i

private theorem small_stock (i : Fin 3) : ∃ x ∈ Z.group i, #(Z.stock i x) ≤ 2 := by
  classical
  by_contra! many
  have d (x) (_ : x ∈ Z.group i) (y) (m : y ∈ Z.group i) (ne : x ≠ y) :
      Disjoint (Z.stock i x) (Z.stock i y) := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    exact ne ((mem_filter.mp hz).2 y m (mem_filter.mp (mem_filter.mp h).1).2).symm
  have hi := Z.sum_pack (Z.group i) (Z.stock i)
    (fun _ _ => (filter_subset _ _).trans (filter_subset _ _)) d
  have lo := sum_le_sum (show ∀ x ∈ Z.group i, 3 ≤ #(Z.stock i x) from many)
  rw [sum_const,Nat.nsmul_eq_mul] at lo
  have big : 4 ≤ #(Z.group i) := Z.big i
  omega

private theorem fourExclusive (deg : Z.fives) (i : Fin 3) : 4 ≤ #(Z.exclusive i) := by
  classical
  obtain ⟨x,mx,cap⟩ := Z.small_stock i
  obtain ⟨m,t⟩ := mem_filter.mp mx
  have free : ¬Z.Busy x := by
    intro busy
    have sub : Z.blanks x ⊆ Z.stock i x := by
      intro z hz
      refine mem_filter.mpr ⟨hz,?_⟩
      intro y my yz
      by_contra ne
      obtain ⟨n,s⟩ := mem_filter.mp my
      have dis := Z.privateBusy m n (Ne.symm ne) (t.trans s.symm) busy
      exact Finset.disjoint_left.mp dis hz (mem_filter.mpr ⟨(mem_filter.mp hz).1,yz⟩)
    have := (card_le_card sub).trans cap
    have := Z.max2 deg m
    have := deg x m
    omega
  have cost := Z.few deg m free
  have rich : 1 < #(Z.blanks x \ Z.stock i x) := by
    have h := card_sdiff_add_card_eq_card (show Z.stock i x ⊆ Z.blanks x from filter_subset _ _)
    omega
  apply cost.trans
  apply card_le_card
  intro z hz
  obtain ⟨bz,xz⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨bz,⟨x,mx,xz⟩,?_⟩
  intro y my yz
  by_contra d
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
    (show #({z} : Finset α) < #(Z.blanks x \ Z.stock i x) by rw [card_singleton]; exact rich)
  obtain ⟨ow,n⟩ := mem_sdiff.mp hw
  have wz : w ≠ z := fun e => nw (mem_singleton.mpr e)
  have claim : ¬(∀ a ∈ Z.group i, G.Adj a w → a = x) :=
    fun h => n (mem_filter.mpr ⟨ow,h⟩)
  push Not at claim
  obtain ⟨a,ma,aw,ax⟩ := claim
  obtain ⟨am,ai⟩ := mem_filter.mp ma
  obtain ⟨bw,xw⟩ := mem_filter.mp ow
  have h : Z.tag y = Z.tag a := by
    apply Z.four _ my _ am _ bz _ m _ bw _ yz xz.symm xw aw.symm
    have := Z.sep my bz
    have := Z.sep my bw
    have := Z.sep m bz
    have := Z.sep m bw
    have := Z.sep am bz
    have := Z.sep am bw
    simp
    grind
  exact d (h.trans ai)

private theorem impossible (deg : Z.fives) : False := by
  classical
  have disj (i j : Fin 3) (ne : i ≠ j) : Disjoint (Z.exclusive i) (Z.exclusive j) := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    obtain ⟨x,hx,xz⟩ := (mem_filter.mp hz).2.1
    have := (mem_filter.mp h).2.2 x (mem_filter.mp hx).1 xz
    exact ne ((mem_filter.mp hx).2.symm.trans this)
  have sub (i) : Z.exclusive i ⊆ Z.B := filter_subset _ _
  have big := card_le_card (union_subset (sub 0) (union_subset (sub 1) (sub 2)))
  have d : Disjoint (Z.exclusive 0) (Z.exclusive 1 ∪ Z.exclusive 2) :=
    Finset.disjoint_union_right.mpr ⟨disj _ _ (by decide),disj _ _ (by decide)⟩
  rw [card_union_of_disjoint d,card_union_of_disjoint (disj 1 2 (by decide))] at big
  have := Z.fourExclusive deg 0
  have := Z.fourExclusive deg 1
  have := Z.fourExclusive deg 2
  have := Z.small
  omega

end Zone

/-- Two triangles sharing an edge; the edge between their tips is not required. -/
def Diamond (G : SimpleGraph α) : Prop :=
  ∃ x y z w, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ G.Adj x w ∧ G.Adj y w ∧ z ≠ w

namespace Zone
variable [Fintype α] [DecidableRel G.Adj]

set_option maxHeartbeats 1500000 in
/-- Under the dense-core assumptions an existing triangle cannot be
isolated from the other triangles in the sense of edge sharing. -/
theorem diamond_of_triangle (small : Fintype.card α ≤ 25) (deg : SixMin G)
    (seven : ¬ Ring G 7) (tri : Ring G 3) : Diamond G := by
  classical
  by_contra no
  have sparse {a b x y : α} (ab : G.Adj a b) (ax : G.Adj a x) (bx : G.Adj b x)
      (ay : G.Adj a y) (by' : G.Adj b y) : x = y :=
    by_contra fun ne => no ⟨a,b,x,y,ab,ax,bx,ay,by',ne⟩
  obtain ⟨f,fi,cyc⟩ := tri
  have adj (i j : Fin 3) (ne : i ≠ j) : G.Adj (f i) (f j) := by
    rcases (show ∀ i j : Fin 3, i ≠ j → next i = j ∨ next j = i by decide) i j ne with e|e
    · exact e ▸ cyc i
    exact e ▸ (cyc j).symm
  let X := univ \ univ.image f
  let M := X.filter (fun x => ∃ i, G.Adj (f i) x)
  let B := X \ M
  have off {x} (h : x ∈ X) (i) : x ≠ f i :=
    fun e => (mem_sdiff.mp h).2 (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
  have uniq {x} (h : x ∈ X) {i j} (a : G.Adj (f i) x) (b : G.Adj (f j) x) : i = j := by
    by_contra ne
    obtain ⟨k,ik,jk⟩ := (show ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k by decide) i j ne
    exact off h k (sparse (adj i j ne) a b (adj i k ik) (adj j k jk))
  have mark (x : α) (hx : x ∈ M) := (mem_filter.mp hx).2
  let tag := fun x => if h : x ∈ M then (mark x h).choose else (0 : Fin 3)
  have lab {x} (hx : x ∈ M) : G.Adj (f (tag x)) x := by
    unfold tag
    rw [dif_pos hx]
    exact (mark x hx).choose_spec
  have group (i) : 4 ≤ #(M.filter (fun x => tag x = i)) := by
    have sub : univ.filter (G.Adj (f i)) ⊆
        (M.filter (fun x => tag x = i)) ∪ (univ.erase i).image f := by
      intro x m
      have e := (mem_filter.mp m).2
      by_cases h : x ∈ univ.image f
      · obtain ⟨j,_,rfl⟩ := mem_image.mp h
        have ji : j ≠ i := fun eq => e.ne (eq ▸ rfl)
        exact mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr ⟨ji,mem_univ _⟩))
      have o : x ∈ X := mem_sdiff.mpr ⟨mem_univ _,h⟩
      have p : x ∈ M := mem_filter.mpr ⟨o,i,e⟩
      exact mem_union_left _ (mem_filter.mpr ⟨p,uniq o (lab p) e⟩)
    have h := (deg _).trans ((card_le_card sub).trans (card_union_le _ _))
    rw [card_image_of_injective _ fi,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin] at h
    omega
  have mb : M ∪ B = X := union_sdiff_of_subset (filter_subset _ _)
  have sep : Disjoint M B := Finset.disjoint_left.mpr (fun _ h k => (mem_sdiff.mp k).2 h)
  have size : #B ≤ 10 := by
    let A := fun i => M.filter (fun x => tag x = i)
    have disj (i j : Fin 3) (ne : i ≠ j) : Disjoint (A i) (A j) :=
      Finset.disjoint_left.mpr (fun _ h k => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2))
    have bound : A 0 ∪ (A 1 ∪ A 2) ⊆ M :=
      union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _))
    have d : Disjoint (A 0) (A 1 ∪ A 2) :=
      Finset.disjoint_union_right.mpr ⟨disj _ _ (by decide),disj _ _ (by decide)⟩
    have m := card_le_card bound
    rw [card_union_of_disjoint d,card_union_of_disjoint (disj 1 2 (by decide))] at m
    have xs : #X ≤ 22 := by
      unfold X
      rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ fi,card_univ,
        card_univ,Fintype.card_fin]
      omega
    rw [← mb,card_union_of_disjoint sep] at xs
    have : 4 ≤ #(A 0) := group 0
    have : 4 ≤ #(A 1) := group 1
    have : 4 ≤ #(A 2) := group 2
    omega
  have same (x) (mx : x ∈ M) (y) (my : y ∈ M) (z) (mz : z ∈ M)
      (xy : G.Adj x y) (xz : G.Adj x z) (e : tag x = tag y) (k : tag x = tag z) :
      y = z := sparse (lab mx) (e.symm ▸ lab my) xy (k.symm ▸ lab mz) xz
  have three (x) (mx : x ∈ M) (y) (my : y ∈ M)
      (a) (ma : a ∈ M ∨ a ∈ B) (b) (nb : b ∈ M ∨ b ∈ B)
      (nd : [x,a,b,y].Nodup) (xa : G.Adj x a) (ab : G.Adj a b) (by' : G.Adj b y) :
      tag x = tag y := by
    by_contra ne
    obtain ⟨k,ik,jk⟩ := (show ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k
      by decide) (tag x) (tag y) ne
    have xo := off (mem_filter.mp mx).1
    have yo := off (mem_filter.mp my).1
    have ao := off (mb ▸ mem_union.mpr ma)
    have bo := off (mb ▸ mem_union.mpr nb)
    apply Erdos556.SevenAlt.noSeven seven _ xa ab by' (lab my).symm (adj _ _ jk)
      (adj _ _ ik.symm) (lab mx)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff fi] at nd ⊢
    grind
  have four (x) (mx : x ∈ M) (y) (my : y ∈ M)
      (a) (ma : a ∈ B) (b) (nb : b ∈ M) (z) (nz : z ∈ B)
      (nd : [x,a,b,z,y].Nodup) (xa : G.Adj x a) (ab : G.Adj a b)
      (bz : G.Adj b z) (zy : G.Adj z y) : tag x = tag y := by
    by_contra ne
    have xo := off (mem_filter.mp mx).1
    have yo := off (mem_filter.mp my).1
    have ao := off (mem_sdiff.mp ma).1
    have bo := off (mem_filter.mp nb).1
    have zo := off (mem_sdiff.mp nz).1
    apply Erdos556.SevenAlt.noSeven seven _ xa ab bz zy (lab my).symm (adj _ _ (Ne.symm ne)) (lab mx)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff fi] at nd ⊢
    grind
  let Z : Zone G := ⟨M,B,tag,sep,size,group,same,three,four⟩
  apply Z.impossible
  intro x hx
  change x ∈ M at hx
  change 5 ≤ #(M.filter (G.Adj x)) + #(B.filter (G.Adj x))
  have sub : univ.filter (G.Adj x) ⊆ X.filter (G.Adj x) ∪ {f (tag x)} := by
    intro y hy
    have e := (mem_filter.mp hy).2
    by_cases h : y ∈ univ.image f
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have it := uniq (mem_filter.mp hx).1 e.symm (lab hx)
      exact mem_union_right _ (mem_singleton.mpr (congrArg f it))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,e⟩)
  have cap := (deg _).trans ((card_le_card sub).trans (card_union_le _ _))
  rw [← mb,filter_union,card_union_of_disjoint (sep.mono (filter_subset _ _) (filter_subset _ _)),
    card_singleton] at cap
  omega

#print axioms diamond_of_triangle
end Zone
end Erdos556.SevenAlt
