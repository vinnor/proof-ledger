import Erdos556.NineCatalogue

/-! Candidate paths for the ordinary cases. The generated rows are untrusted;
both path certificates and exhaustive coverage are checked by the kernel. -/
namespace Erdos556.Nine.Gap.Chords
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
set_option Elab.async false

def book5 : Book 5 where
  chords := [(0,2),(0,3),(1,3),(1,4),(2,4)]
  short i := match i.val with
    | 1 => [(2,[0,3,2,1]),
        (16,[0,4,2,1]),
        (5,[0,2,3,1])]
    | 2 => [(0,[0,4,3,2])]
    | 3 => [(0,[0,1,2,3])]
    | 4 => [(16,[0,1,2,4]),
        (4,[0,1,3,4]),
        (9,[0,2,1,4])]
    | _ => []
  long i := match i.val with
    | 1 => [(0,[0,4,3,2,1])]
    | 2 => [(8,[0,1,4,3,2]),
        (4,[0,4,3,1,2])]
    | 3 => [(16,[0,1,2,4,3]),
        (8,[0,4,1,2,3])]
    | 4 => [(0,[0,1,2,3,4])]
    | _ => []

theorem checked5 : checked book5 = true := by decide +kernel

def book7 : Book 7 where
  chords := [(0,2),(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(3,5),(3,6),(4,6)]
  short i := match i.val with
    | 1 => [(8,[0,5,4,3,2,1]),
        (8192,[0,6,4,3,2,1]),
        (2048,[0,6,5,3,2,1]),
        (256,[0,6,5,4,2,1]),
        (16,[0,6,5,4,3,1]),
        (65,[0,2,3,4,5,1])]
    | 2 => [(0,[0,6,5,4,3,2])]
    | 3 => [(512,[0,1,2,5,4,3]),
        (128,[0,1,6,5,4,3]),
        (64,[0,6,5,1,2,3]),
        (256,[0,6,5,4,2,3]),
        (9216,[0,1,2,6,4,3]),
        (4128,[0,1,4,5,6,3])]
    | 4 => [(2048,[0,1,2,3,5,4]),
        (1024,[0,1,2,6,5,4]),
        (128,[0,6,1,2,3,4]),
        (512,[0,6,5,2,3,4]),
        (12288,[0,1,2,3,6,4]),
        (81,[0,2,3,1,5,4])]
    | 5 => [(0,[0,1,2,3,4,5])]
    | 6 => [(8192,[0,1,2,3,4,6]),
        (2048,[0,1,2,3,5,6]),
        (256,[0,1,2,4,5,6]),
        (16,[0,1,3,4,5,6]),
        (1,[0,2,3,4,5,6]),
        (1056,[0,1,4,3,2,6])]
    | _ => []
  long i := match i.val with
    | 1 => [(0,[0,6,5,4,3,2,1])]
    | 2 => [(128,[0,1,6,5,4,3,2]),
        (16,[0,6,5,4,3,1,2]),
        (4128,[0,1,4,5,6,3,2]),
        (8256,[0,1,5,6,4,3,2]),
        (2080,[0,6,5,3,4,1,2]),
        (4160,[0,6,3,4,5,1,2]),
        (1122,[0,3,4,1,5,6,2])]
    | 3 => [(1024,[0,1,2,6,5,4,3]),
        (32,[0,6,5,4,1,2,3]),
        (4352,[0,1,2,4,5,6,3]),
        (8704,[0,1,2,5,6,4,3]),
        (129,[0,2,1,6,5,4,3]),
        (132,[0,4,5,6,1,2,3]),
        (8257,[0,2,1,5,6,4,3]),
        (320,[0,6,5,1,2,4,3])]
    | 4 => [(4096,[0,1,2,3,6,5,4]),
        (64,[0,6,5,1,2,3,4]),
        (10240,[0,1,2,3,5,6,4]),
        (1040,[0,1,3,2,6,5,4]),
        (640,[0,1,6,5,2,3,4]),
        (130,[0,3,2,1,6,5,4]),
        (528,[0,6,5,2,1,3,4]),
        (3072,[0,1,2,6,5,3,4])]
    | 5 => [(8192,[0,1,2,3,4,6,5]),
        (128,[0,6,1,2,3,4,5]),
        (4352,[0,1,2,4,3,6,5]),
        (1056,[0,1,4,3,2,6,5]),
        (1040,[0,6,2,1,3,4,5]),
        (4128,[0,6,3,2,1,4,5]),
        (5120,[0,1,2,6,3,4,5])]
    | 6 => [(0,[0,1,2,3,4,5,6])]
    | _ => []

theorem checked7 : checked book7 = true := by decide +kernel

#print axioms Erdos556.Nine.Gap.Chords.checked5
#print axioms Erdos556.Nine.Gap.Chords.checked7

end Erdos556.Nine.Gap.Chords

namespace Erdos556.Nine.Gap

open Levels

/-- The ordinary dense-cycle branches needed by Supplement H.
All seven-cycles with at most fifteen induced edges belong to the
thin-side arithmetic, independently of other path configurations. -/
theorem catalogue {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S C : Finset V} {ℓ : Nat} (s : Rim G S C ℓ)
    (ord : ℓ = 5 ∨ ℓ = 7) (dense : (if ℓ = 5 then 8 else 16) ≤ edges G C) :
    ∃ k, Catalogue G S C ℓ k := by
  rcases ord with rfl|rfl
  · exact Chords.build Chords.checked5 s (Or.inl rfl) dense
  · exact Chords.build Chords.checked7 s (Or.inr rfl) dense

#print axioms Erdos556.Nine.Gap.catalogue

end Erdos556.Nine.Gap
