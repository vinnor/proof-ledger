import Erdos556.OddSmallRound
import Erdos556.OddSmallLow

/-! Strict-core overlap for k from 12 through 15. Each bipartite
core has order at most 6k by the two-shore argument. Vertices lying
in all three cores have distinct three-bit labels, so their number
is at most eight. The exact remaining convex budget is checked by
an ordinary kernel reduction over two ordered excesses and a prefix
maximum for the third. No bound on strict-core gain is assumed
outside the explicit premise of ofGain. -/
namespace Erdos556.OddTeenRound
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddSmallRound
open private Erdos556.OddSmallRound.value Erdos556.OddSmallRound.sumCross
  Erdos556.OddSmallRound.arrange Erdos556.OddSmallRound.allThree
  Erdos556.OddSmallRound.edgeTotal Erdos556.OddSmallRound.individual
  Erdos556.OddSmallRound.balance from Erdos556.OddSmallRound

variable {m k : ℕ} {c : Coloring m}

def budget (k s : ℕ) : ℕ :=
  if s=0 then 240+20*(k-12)
  else if 5*k ≤ s then
    min (if k=12 then 79 else if k=13 then 90 else if k=14 then 101 else 113) (k+2+(k-2)*(6*k-s))
  else 120+35*(k-12)

private def fee (k x : ℕ) := budget k (if x=0 then 0 else 4*k+x)
private def score (k x : ℕ) := Erdos556.OddSmallRound.value k x + 4*fee k x

private def best (k : ℕ) : ℕ → ℕ
  | 0 => score k 0
  | n+1 => max (score k (n+1)) (best k n)

private theorem le_best {n z : ℕ} (le : z ≤ n) : score k z ≤ best k n := by
  induction n with
  | zero => simp [show z=0 by omega,best]
  | succ n ih =>
    rw [best]
    by_cases eq : z = n+1
    · rw [eq];exact le_max_left ..
    exact (ih (by omega)).trans (le_max_right ..)

private def slack (k : ℕ) := if k≤13 then 12 else if k=14 then 22 else 44

private def check (k : ℕ) : Bool :=
  (List.range (2*k+1)).all fun x => (List.range (x+1)).all fun y =>
    decide (score k x + score k y + best k (min y (4*k+10-(x+y))) + slack k ≤ 4*k*(8*k+1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem checked : ∀ k ∈ [12,13,14,15], check k = true := by
  rw [← List.all_eq_true]
  decide +kernel

private theorem arithmetic {x y z : ℕ} (hk : 12 ≤ k) (up : k ≤ 15)
    (a : x ≤ 2*k) (b : y ≤ x) (d : z ≤ y) (sz : x+y+z ≤ 4*k+10) :
    score k x + score k y + score k z < 4*k*(8*k+1) := by
  have h := checked k (by simp;omega)
  unfold check at h
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have q := of_decide_eq_true (List.all_eq_true.mp p y (List.mem_range.mpr (by omega)))
  have v : score k z ≤ best k (min y (4*k+10-(x+y))) := le_best (by omega)
  have pos : 0 < slack k := by unfold slack;split_ifs <;> decide
  omega

private theorem size (c : Coloring m)
    {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    {A B C : Finset (Vertex m)} {s t u : Vertex m → Bool}
    (sa : Low.Bip (c.colourGraph i) A s)
    (tb : Low.Bip (c.colourGraph j) B t)
    (uc : Low.Bip (c.colourGraph g) C u) :
    #A + #B + #C ≤ 2*m+8 := by
  let U := A ∩ B
  let v := fun x => (s x,t x,u x)
  have dist : Set.InjOn v ↑(U ∩ C : Finset (Vertex m)) := by
    intro x hx y hy e
    have a : s x=s y ∧ t x=t y ∧ u x=u y := by simpa [v] using e
    obtain ⟨xv,xc⟩ := mem_inter.mp hx
    obtain ⟨yv,yc⟩ := mem_inter.mp hy
    obtain ⟨xa,xb⟩ := mem_inter.mp xv
    obtain ⟨ya,yb⟩ := mem_inter.mp yv
    by_contra ne
    rcases Erdos556.OddSmallRound.allThree i j g ij ig jg (c.color x y) with h|h|h
    · exact sa x xa y ya ⟨ne,h⟩ a.1
    · exact tb x xb y yb ⟨ne,h⟩ a.2.1
    exact uc x xc y yc ⟨ne,h⟩ a.2.2
  have sm : #(U ∩ C) ≤ 8 := by
    rw [← card_image_of_injOn dist]
    exact (card_le_univ _).trans (by decide)
  have a : #(A ∪ B) ≤ m := (card_le_univ _).trans (by simp)
  have b : #(U ∪ C) ≤ m := (card_le_univ _).trans (by simp)
  have p : #(A ∪ B) + #U = #A + #B := card_union_add_card_inter A B
  have q := card_union_add_card_inter U C
  omega

/-- Round strict-core gains via the two-shore limit and the three-bit injection. -/
theorem ofGain (hk : 12 ≤ k) (up : k ≤ 15) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (gain : ∀ g : Color, ∀ H : Finset (Vertex m), strict (c.colourGraph g) k H →
      ∃ B : Finset (Vertex m), strict (c.colourGraph g) k B ∧
        ¬OddBlock.OddIn (c.colourGraph g) B ∧
        edges (c.colourGraph g) H + k * #B ≤ edges (c.colourGraph g) B + k * #H +
          budget k #B) : False := by
  have cores (g : Color) : ∃ B : Finset (Vertex m), ∃ s : Vertex m → Bool,
      Low.Bip (c.colourGraph g) B s ∧ #B ≤ 6*k ∧ (B = ∅ ∨ 4*k < #B) ∧
      edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
        k * #(univ \ B) + budget k #B := by
    let G := c.colourGraph g
    obtain ⟨H,_,hs,opt⟩ := optimize G univ k
    obtain ⟨B,st,free,lo⟩ := gain g H hs
    obtain ⟨s,col⟩ := OddBip.bipOfNoOdd _ free
    have a := Low.bipartitePaths (by omega : 10 ≤ k) up eq avoid st col
    refine ⟨B,s,col,a.1,?_,?_⟩
    · by_cases z : B = ∅
      · exact Or.inl z
      right
      have p := st ∅ (empty_ssubset.mpr (nonempty_iff_ne_empty.mpr z))
      rw [card_empty,Nat.mul_zero] at p
      have t := OddBlock.mantel G free
      by_contra! small
      have u := Nat.mul_le_mul_right (#B) small
      rw [Nat.mul_assoc] at u
      unfold G at t
      omega
    · have t := congrArg (fun u => k*u) (card_sdiff_add_card_eq_card (subset_univ B))
      rw [Nat.mul_add] at t
      unfold G at opt
      omega
  choose B s side upper order pay using cores
  obtain ⟨i,j,g,ij,ig,jg,h₁,h₂⟩ := Erdos556.OddSmallRound.arrange fun a => #(B a)
  have edgesAll := Erdos556.OddSmallRound.edgeTotal c ij ig jg eq
  have sum := size c ij ig jg (side i) (side j) (side g)
  have left (a : Color) :
      4*edges (c.colourGraph a) univ ≤ score k (#(B a)-4*k) + 4*k*m := by
    have h := Erdos556.OddSmallRound.individual c (side a)
    have p := Erdos556.OddSmallRound.sumCross (B a) (s a)
    have q := Erdos556.OddSmallRound.balance (order a)
    have f := pay a
    have e : fee k (#(B a)-4*k) = budget k #(B a) := by
      unfold fee
      congr 1
      rcases order a with z|big
      · simp [z]
      split <;> omega
    unfold score
    rw [e]
    omega
  have le (a : Color) : #(B a)-4*k ≤ 2*k := by have := upper a;omega
  have total : #(B i)-4*k + (#(B j)-4*k) + (#(B g)-4*k) ≤ 4*k+10 := by
    have := le i;have := le j;have := le g
    omega
  have ar := arithmetic hk up (le i) (Nat.sub_le_sub_right h₁ (4*k))
    (Nat.sub_le_sub_right h₂ (4*k)) total
  rw [← eq] at ar
  have p := left i
  have q := left j
  have r := left g
  omega

#print axioms Erdos556.OddTeenRound.ofGain
end Erdos556.OddTeenRound
