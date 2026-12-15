import Erdos556.NineCircular

/-! A bounded arithmetic checker for the thin-cycle contact profile.
The first four levels are enumerated explicitly. Each higher level has
size zero or one, and its sharpest possible index follows from pair_cap. -/
namespace Erdos556.Nine.Gap

open Levels

variable {p H L : Nat → Nat} {ℓ m E A t : Nat}

def tailBound (ℓ h k r : Nat) : Nat :=
  if r = 0 then 0
  else if ℓ = 5 then if h ≤ 1 then 1 else 0
  else if 2 ≤ r then 0 else if 2 ≤ k then 1 else if 2 ≤ h then 2 else 3

def fourth (ℓ k : Nat) : Nat :=
  if ℓ = 5 then if k ≤ 1 then k else 0 else k

/-- If the desired bound t fails, D is a lower bound on exterior edges.
Three different tests can refute that lower bound. -/
def trial (p : Nat → Nat) (ℓ m t y h k r u : Nat) : Bool :=
  let A := y+h+k+r+u
  let D := t+1-A
  let w := if ℓ = 5 then k else r
  decide (p m < D) || decide (m+p (m-w) < D) ||
    decide (ℓ*m < A + (D-(p (m-y)+(m-y)*(y-h))) +
      (D-p (m-h)) + (D-p (m-k)) + (D-p (m-r)) + u*(D-p (m-1)))

def check (p : Nat → Nat) (ℓ m t : Nat) : Bool :=
  allTo (fun y => decide (y+y+y+y+3+p m ≤ t) ||
    allTo (fun h => decide (y+h+h+h+3+p m ≤ t) ||
      allTo (fun k => decide (y+h+k+k+3+p m ≤ t) ||
        allTo (fun r =>
          allTo (trial p ℓ m t y h k r) (tailBound ℓ h k r))
          (fourth ℓ k)) h) y) m

namespace Layers

theorem shape (s : Layers p H L ℓ m E A) (ord : ℓ = 5 ∨ ℓ = 7) :
    H 3 ≤ fourth ℓ (H 2) ∧
    H 4 + H 5 + H 6 ≤ tailBound ℓ (H 1) (H 2) (H 3) ∧
    H 4 ≤ 1 ∧ H 5 ≤ 1 ∧ H 6 ≤ 1 := by
  have m2 : H 3 ≤ H 2 := s.mono 2
  have m3 : H 4 ≤ H 3 := s.mono 3
  have m4 : H 5 ≤ H 4 := s.mono 4
  have m5 : H 6 ≤ H 5 := s.mono 5
  have p23 := s.pair 2 3
  have p34 := s.pair 3 4
  have p25 := s.pair 2 5
  have p16 := s.pair 1 6
  have p14 := s.pair 1 4
  have c5 := s.ceil 5
  unfold fourth tailBound
  constructor
  · split <;> [split <;> omega;omega]
  have a4 : H 4 ≤ 1 := by omega
  refine ⟨?_,a4,by omega,by omega⟩
  split
  · omega
  split
  · split <;> omega
  split
  · omega
  split
  · omega
  split <;> omega

private theorem singleton (s : Layers p H L ℓ m E A) (i : Nat) (hi : 1 ≤ i)
    (cap : H i ≤ 1) : H i * (E-p (m-1)) ≤ L i := by
  rcases Nat.eq_zero_or_pos (H i) with z|z
  · simp [z]
  have e : H i = 1 := by omega
  have b := s.high i hi
  rw [e] at b
  rw [e,Nat.one_mul]
  omega

theorem tailCost (s : Layers p H L ℓ m E A) (ord : ℓ = 5 ∨ ℓ = 7) :
    (H 4 + H 5 + H 6)*(E-p (m-1)) ≤ L 4 + L 5 + L 6 := by
  obtain ⟨_,_,a,b,c⟩ := s.shape ord
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (s.singleton 4 (by decide) a)
    (s.singleton 5 (by decide) b)) (s.singleton 6 (by decide) c)

end Layers

theorem trialSound (s : Layers p H L ℓ m E A) (ord : ℓ = 5 ∨ ℓ = 7)
    (pass : trial p ℓ m t (H 0) (H 1) (H 2) (H 3) (H 4 + H 5 + H 6) = true) :
    E + A ≤ t := by
  have a : A = H 0 + H 1 + H 2 + H 3 + (H 4 + H 5 + H 6) := by
    have e := s.area
    simp only [prefixSum,Nat.reduceAdd] at e
    omega
  have b := s.cost
  simp only [prefixSum,Nat.reduceAdd] at b
  have w : (if ℓ = 5 then H 2 else H 3) = H (ℓ/2) := by rcases ord with rfl|rfl <;> rfl
  have sc := s.scarce
  have e := s.exterior
  by_contra bad
  have d : t+1-A ≤ E := by omega
  have u := Nat.mul_le_mul_left (H 4 + H 5 + H 6) (Nat.sub_le_sub_right d (p (m-1)))
  replace u := u.trans (s.tailCost ord)
  simp only [trial,Bool.or_eq_true,decide_eq_true_eq,←a,w] at pass
  have z := s.low
  have h := s.high 1 (by decide)
  have k := s.high 2 (by decide)
  have r := s.high 3 (by decide)
  omega

theorem checkSound (pass : check p ℓ m t = true)
    (ord : ℓ = 5 ∨ ℓ = 7) (s : Layers p H L ℓ m E A) : E + A ≤ t := by
  have hy : H 1 ≤ H 0 := s.mono 0
  have hk : H 2 ≤ H 1 := s.mono 1
  have hr : H 3 ≤ H 2 := s.mono 2
  obtain ⟨fr,tu,a4,a5,a6⟩ := s.shape ord
  have a := s.area
  simp only [prefixSum,Nat.reduceAdd] at a
  have e := s.exterior
  unfold check at pass
  have pq := extract pass s.top
  rw [Bool.or_eq_true] at pq
  rcases pq with h|p1
  · have := of_decide_eq_true h; omega
  have pq := extract p1 hy
  rw [Bool.or_eq_true] at pq
  rcases pq with h|p2
  · have := of_decide_eq_true h; omega
  have pq := extract p2 hk
  rw [Bool.or_eq_true] at pq
  rcases pq with h|p3
  · have := of_decide_eq_true h; omega
  have p4 := extract p3 fr
  exact trialSound s ord (extract p4 tu)

#print axioms Erdos556.Nine.Gap.checkSound
end Erdos556.Nine.Gap
