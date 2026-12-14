import Erdos556.OddLowRound

/-! Rounding at k = 8, 9 using the complete adaptive residual price.
The ambient set is the whole graph; consequently the exterior size
is fixed exactly by the optimum and its first growth layer. No
separate extremal estimate on sets of size up to 4k is needed. -/
namespace Erdos556.OddEarlyRound
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddLower OddBlock
open private Erdos556.OddTeenGrowth.step Erdos556.OddTeenGrowth.outside from Erdos556.OddTeenGrowth
variable {m k : ℕ} {c : Coloring m} {g : Color}

/-- The maximum over all permissible sizes of the first growth layer. -/
private def peak (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => max (f (n+1)) (peak f n)

private theorem peak_le (f : ℕ → ℕ) {n z : ℕ} (le : z ≤ n) : f z ≤ peak f n := by
  induction n with
  | zero => simp [show z=0 by omega,peak]
  | succ n ih =>
    rw [peak]
    by_cases eq : z = n+1
    · rw [eq];exact le_max_left ..
    exact (ih (by omega)).trans (le_max_right ..)

private def price (k t a : ℕ) : ℕ :=
  let u := 2*k+1+t-a
  pairs (2*k) + peelCost u + a*(t-a) - (peelCost (2*k) + (k-1)*u)

def budget (k s : ℕ) : ℕ :=
  if s=0 then (if k=8 then 158 else 201) else peak (price k (6*k-s)) (6*k-s)

private def score (k x : ℕ) :=
  x*x + 4*k*x + 4*budget k (if x=0 then 0 else 4*k+x)

private def check (k : ℕ) : Bool :=
  (List.range (2*k+1)).all fun x => (List.range (x+1)).all fun y =>
    decide (score k x + score k y + peak (score k) (min y (4*k+10-(x+y))) <
      4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem checked : check 8 = true ∧ check 9 = true := by decide +kernel

private theorem arithmetic (hk : 8 ≤ k) (up : k ≤ 9)
    (x y z : ℕ) (a : x ≤ 2*k) (b : y ≤ x) (d : z ≤ y) (sz : x+y+z ≤ 4*k+10) :
    score k x + score k y + score k z <
      4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))) := by
  have h : check k = true := by
    rcases show k=8 ∨ k=9 by omega with rfl|rfl
    · exact checked.1
    exact checked.2
  unfold check at h
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have q := of_decide_eq_true (List.all_eq_true.mp p y (List.mem_range.mpr (by omega)))
  have v : score k z ≤ peak (score k) (min y (4*k+10-(x+y))) := peak_le _ (by omega)
  omega

/-- The residue of adaptive peeling cannot reach the target order:
a path prescribed between adjacent vertices would close the target. -/
theorem adaptivePrice (hk : 2 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1))
    (U : Finset (Vertex m)) :
    edges (c.colourGraph g) U + peelCost (2*k) ≤ pairs (2*k) + peelCost #U := by
  let G := c.colourGraph g
  obtain ⟨D,_,dense,pay⟩ := adaptive G U
  have cap : #D ≤ 2*k := by
    by_contra! big
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #D by omega)
    have pos : 0 < #(N G D x) := by
      have a := dense x hx
      change 0 < d G D x
      omega
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨ym,adj⟩ := mem_filter.mp hy
    obtain ⟨f,fi,_,fst,lst,con⟩ := OddPaths.williamson G dense hx ym adj.ne
      (show 3 ≤ 2*k+1 by omega) big
    apply avoid
    refine ⟨f,g,fun _ _ h => fi h,fun i => ?_⟩
    by_cases hi : i.val + 1 < 2*k+1
    · exact (con i (next i) (Nat.mod_eq_of_lt hi).symm).2
    · have e : i = ⟨2*k+1-1,by omega⟩ := Fin.ext (by simp;omega)
      have a : next i = ⟨0,by omega⟩ := by
        apply Fin.ext
        simp [next,show i.val+1=2*k+1 by omega]
      rw [a,e,lst,fst]
      exact adj.symm.2
  have h := price_mono cap (by omega)
  unfold G at pay
  omega

private theorem growth (hk : 4 ≤ k) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    {B : Finset (Vertex m)} {s : Vertex m → Bool}
    (pos : B.Nonempty) (p : Low.Supply c g B s k (2*k-5))
    (best : ∀ T, ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + k*#B ≤ edges (c.colourGraph g) B + k*#T) :
    edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
      k * #(univ \ B) + budget k #B := by
  let G := c.colourGraph g
  let A := Low.raise G B
  let C := Low.raise G A
  have ba : B ⊆ A := subset_union_left
  have ac : A ⊆ C := subset_union_left
  obtain ⟨_,r⟩ := p.grow (by omega) avoid
  obtain ⟨_,v⟩ := r.grow (by omega) avoid
  have bound : #C ≤ 6*k := v.cap hk (by omega) eq avoid
  have first : ∀ x ∈ univ \ A, d G B x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show B ⊆ B from Subset.rfl)
  have second : ∀ x ∈ univ \ C, d G A x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show A ⊆ A from Subset.rfl)
  have cut := Erdos556.OddTeenGrowth.step G ba ac (subset_univ _) first second
  have bestA : edges G A + k*#B ≤ edges G B + k*#A := best A r.bip.noOdd
  have one := card_sdiff_add_card_eq_card ba
  have two := card_sdiff_add_card_eq_card ac
  have u := card_sdiff_add_card_eq_card (subset_univ A)
  have w := card_sdiff_add_card_eq_card (subset_univ B)
  let U := univ \ A
  let a := #(A \ B)
  let t := 6*k-#B
  have exactU : #U = 2*k+1+t-a := by
    have size : #(univ : Finset (Vertex m)) = m := by simp
    unfold U t a
    omega
  have pay : edges G U + peelCost (2*k) ≤ pairs (2*k) + peelCost #U :=
    adaptivePrice (g:=g) (by omega) avoid U
  have hi : a ≤ t := by unfold a t;omega
  have loss := peak_le (price k t) hi
  change pairs (2*k) + peelCost (2*k+1+t-a) + a*(t-a) -
    (peelCost (2*k) + (k-1)*(2*k+1+t-a)) ≤ peak (price k t) t at loss
  simp only [←exactU] at loss
  have cs := Nat.mul_le_mul_left a (show #(C \ A) ≤ t-a by unfold a t;omega)
  have e : (k-1)*#U + #U = k*#U := by
    rw [←Nat.succ_mul,show (k-1).succ = k by omega]
  have y := congrArg (fun n => k*n) u
  have z := congrArg (fun n => k*n) w
  rw [Nat.mul_add] at y z
  rw [budget,if_neg (card_pos.mpr pos).ne']
  unfold U t a G at *
  omega

/-- Given the short path window in strict bipartite cores, the only
remaining input is the global empty-optimum case. -/
theorem ofEmpty (hk : 8 ≤ k) (up : k ≤ 9) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (paths : ∀ g : Color, ∀ B : Finset (Vertex m), ∀ s : Vertex m → Bool,
      strict (c.colourGraph g) k B → Low.Bip (c.colourGraph g) B s →
      ∃ t, Low.Supply c g B t k (2*k-5))
    (base : ∀ g : Color,
      (∀ B : Finset (Vertex m), ¬OddIn (c.colourGraph g) B → edges (c.colourGraph g) B ≤ k*#B) →
      edges (c.colourGraph g) univ ≤ k*m + (if k=8 then 158 else 201)) : False := by
  apply OddLowRound.finish (by omega) eq avoid (budget k) (arithmetic hk up)
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,best⟩ := OddSmallRound.bestBip G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd G free
  obtain ⟨t,r⟩ := paths g B s st col
  have cap := r.cap (by omega) (by omega) eq avoid
  refine ⟨B,t,r.bip,cap,order,?_,?_⟩
  · intro x hx y hy ne
    apply r.paths x hx y hy ne
    · split <;> omega
    · split <;> omega
    rcases show k=8 ∨ k=9 by omega with rfl|rfl <;> split <;> simp_all
  by_cases empty : B = ∅
  · subst B
    have zero : edges G ∅ = 0 := by simp [edges]
    have a := base g (by
      intro T h
      have p := best T h
      rw [zero,card_empty,Nat.mul_zero] at p
      simpa using p)
    unfold G at zero
    rw [zero,zero_add,sdiff_empty,card_empty,budget,if_pos rfl]
    simpa using a
  exact growth (by omega) eq avoid (nonempty_iff_ne_empty.mpr empty) r best

#print axioms Erdos556.OddEarlyRound.adaptivePrice
#print axioms Erdos556.OddEarlyRound.ofEmpty
end Erdos556.OddEarlyRound
