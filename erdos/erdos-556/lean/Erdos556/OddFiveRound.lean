import Erdos556.OddFivePrice
import Erdos556.OddEarlyPaths
import Erdos556.OddEarlyCut
import Erdos556.OddEarlyGain
import Erdos556.OddEarlyShort

/-! Truncated bipartite-core packing at order eleven. The comparison
with a larger bipartite set is used only after its cardinality has
been bounded by thirty. The numerical packing uses the two projections
of the triple overlap from OddMidLowRound. -/
namespace Erdos556.OddEarly.Five
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddSmall.Low OddBlock
  Repair.TwoColour
open private Erdos556.OddSmallRound.arrange Erdos556.OddSmallRound.edgeTotal
  Erdos556.OddSmallRound.balance Erdos556.OddSmallRound.value from Erdos556.OddSmallRound
open private Erdos556.OddLowRound.shore from Erdos556.OddLowRound
open private Erdos556.OddMidLowRound.together Erdos556.OddMidLowRound.penalty from Erdos556.OddMidLowRound
open private Erdos556.OddEarly.fromSeed from Erdos556.OddEarlyPaths

private def score (x : ℕ) := x*x + 20*x + 4*budget (if x=0 then 0 else 20+x)

private def check : Bool :=
  (List.range 11).all fun x => (List.range (x+1)).all fun y =>
    (List.range (y+1)).all fun z =>
      decide (score x + score y + score z <
        820 + 2*Erdos556.OddMidLowRound.penalty 5 x y z)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem checked : check = true := by decide +kernel

private theorem arithmetic (x y z : ℕ) (a : x ≤ 10) (b : y ≤ x) (d : z ≤ y) :
    score x + score y + score z < 820+2*Erdos556.OddMidLowRound.penalty 5 x y z := by
  have h := checked
  unfold check at h
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have q := List.all_eq_true.mp p y (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp q z (List.mem_range.mpr (by omega)))

variable {c : Coloring 41} {g : Color} {B : Finset (Vertex 41)} {s : Vertex 41 → Bool}

private theorem finish (avoid : ¬HasMonoCycle c 11)
    (cores : ∀ g : Color, ∃ B : Finset (Vertex 41), ∃ s : Vertex 41 → Bool,
      Supply c g B s 5 5 ∧ #B ≤ 30 ∧ (B = ∅ ∨ 20 < #B) ∧
      edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
        5 * #(univ \ B) + budget #B) : False := by
  choose B s supply upper order pay using cores
  obtain ⟨i,j,g,ij,ig,jg,h₁,h₂⟩ := Erdos556.OddSmallRound.arrange fun a => #(B a)
  have edgesAll := Erdos556.OddSmallRound.edgeTotal c ij ig jg (k:=5) rfl
  have left (a : Color) :
      4*edges (c.colourGraph a) univ + #(B a)*#(B a) ≤
        4*edges (c.colourGraph a) (B a) + score (#(B a)-20) + 820 := by
    have q := Erdos556.OddSmallRound.balance (k:=5) (order a)
    have h := pay a
    have e : (if #(B a)-20=0 then 0 else 20+(#(B a)-20)) = #(B a) := by
      rcases order a with z|big
      · simp [z]
      split <;> omega
    unfold score
    rw [e]
    unfold Erdos556.OddSmallRound.value at q
    simp only [show 4*5=20 by rfl] at q
    omega
  have paths (a : Color) (x) (hx : x ∈ B a) (y) (hy : y ∈ B a) (ne : x ≠ y) :
      route c a (B a) x y (if s a x = s a y then 9 else 10) := by
    apply (supply a).paths x hx y hy ne <;> split <;> simp_all
  have shr (a : Color) := Erdos556.OddLowRound.shore (k:=5) (by decide) rfl avoid
    (supply a).bip (paths a)
  obtain ⟨_,payPair⟩ := Erdos556.OddMidLowRound.together ij ig jg (k:=5) (by decide)
    rfl avoid (supply i).bip (supply j).bip (supply g).bip
    (shr i) (shr j) (shr g) (upper i) (upper j) (upper g)
  have a := upper i
  have ar := arithmetic _ _ _ (by omega : #(B i)-20 ≤ 10)
    (Nat.sub_le_sub_right h₁ _) (Nat.sub_le_sub_right h₂ _)
  have aa := left i
  have bb := left j
  have zz := left g
  simp only [show 4*5=20 by rfl] at payPair
  omega

private theorem emptyCap (avoid : ¬HasMonoCycle c 11) (g : Color)
    (bip : SmallCap (c.colourGraph g) 5 univ) :
    edges (c.colourGraph g) univ ≤ 5*41+64 := by
  let G := c.colourGraph g
  have small : #(univ : Finset (Vertex 41)) = 41 := by simp
  have no : ¬Occurs G univ 11 := by
    rintro ⟨f,fi,_,e⟩
    exact avoid ⟨f,g,fun _ _ h => fi h,fun i => (e i).2⟩
  have a := fullOfBase G univ small.le no (by
    intro T ts free
    exact cutBound le_rfl (by decide) ((card_le_card ts).trans small.le) free (bip.mono ts))
  rwa [small] at a

private theorem supplyFive (avoid : ¬HasMonoCycle c 11)
    (st : strict (c.colourGraph g) 5 B) (b : Bip (c.colourGraph g) B s)
    (sz : #B ≤ 33)
    (seed : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → #B ≤ 30 →
      (∀ w, #(B.filter fun z => s z=w) ≤ 16) →
      (∃ Q : List (Vertex 41), PathOn (c.colourGraph g) B x y Q ∧ 4 ≤ Q.length) →
      ∃ P : List (Vertex 41), PathOn (c.colourGraph g) B x y P ∧
        4 ≤ P.length ∧ P.length ≤ 6) :
    Supply c g B s 5 5 := by
  obtain ⟨size,h⟩ := Erdos556.OddEarly.bipartitePaths (k:=5) (c:=c) (g:=g) (S:=B) (by decide) (by decide) rfl avoid st b (Or.inr sz)
  have shr := Erdos556.OddLowRound.shore (k:=5) (by decide) rfl avoid b h
  refine ⟨b,?_⟩
  intro x hx y hy ne n lo hi isOdd
  obtain ⟨T,t,z⟩ := h _ hx _ hy ne
  obtain ⟨P,p,l,u⟩ := seed x hx y hy ne size shr ⟨T,t,by split at z <;> omega⟩
  exact Erdos556.OddEarly.fromSeed (by decide) (by decide) b st
    (fun w => (shr w).trans (by decide)) hi isOdd p l (by omega) (Or.inr (Or.inl size))

private theorem conclusion
    (paths : ∀ (c : Coloring 41) (g : Color) (B : Finset (Vertex 41)) (s : Vertex 41 → Bool),
      ¬HasMonoCycle c 11 → strict (c.colourGraph g) 5 B → Bip (c.colourGraph g) B s →
      21 ≤ #B → #B ≤ 33 → Supply c g B s 5 5) : RamseyCycle 11 41 := by
  intro c
  by_contra avoid
  apply finish avoid
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,sz,best⟩ := bestShort G 5
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd G free
  by_cases empty : B = ∅
  · subst B
    have zero : edges G ∅ = 0 := by simp [edges]
    have a := emptyCap avoid g (by
      intro T _ size h
      have r := best T size h
      rw [zero,card_empty,Nat.mul_zero] at r
      simpa using r)
    refine ⟨∅,s,⟨col,by simp⟩,by simp,Or.inl rfl,?_⟩
    unfold G at zero
    simpa [zero,budget] using a
  have pos : 21 ≤ #B := order.resolve_left empty
  have p := paths c g B s avoid st col pos sz
  exact ⟨B,s,p,p.cap (by decide) (by decide) rfl avoid,order,growth avoid pos p best⟩


theorem ramsey_eleven : RamseyCycle 11 41 := by
  apply conclusion
  intro c g B s avoid st b pos sz
  apply supplyFive avoid st b sz
  intro x hx y hy ne size lim start
  exact Erdos556.OddEarly.shortSeed5 b st pos size lim hx hy ne start

#print axioms Erdos556.OddEarly.Five.ramsey_eleven
end Erdos556.OddEarly.Five
