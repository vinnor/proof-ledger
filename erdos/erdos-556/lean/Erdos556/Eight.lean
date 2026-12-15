import Erdos556.EvenCore

/-! Strengthening the residual C8 levels: a vertex seeing three points
of a C6 cannot share an outside neighbour with another heavy vertex. -/
namespace Erdos556.Eight
open Finset SimpleGraph Six Levels

private def clearTwo (a b : Fin 6) : Prop :=
  a+2 ≠ b ∧ b+2 ≠ a
private instance (a b : Fin 6) : Decidable (clearTwo a b) :=
  inferInstanceAs (Decidable (a+2 ≠ b ∧ b+2 ≠ a))
private def unpaired (a b i j : Fin 6) : Prop :=
  ¬ (a+1 = i ∧ b+1 = j) ∧ ¬ (a+1 = j ∧ b+1 = i)
private instance (a b i j : Fin 6) : Decidable (unpaired a b i j) :=
  inferInstanceAs (Decidable (¬ (a+1 = i ∧ b+1 = j) ∧ ¬ (a+1 = j ∧ b+1 = i)))

set_option maxHeartbeats 4000000 in
private theorem pattern : ∀ a b c i j : Fin 6,
    i ≠ j → a ≠ b → a ≠ c → b ≠ c →
    clearTwo a i → clearTwo a j → clearTwo b i → clearTwo b j →
    clearTwo c i → clearTwo c j →
    unpaired a b i j → unpaired a c i j → unpaired b c i j → False := by
  decide +kernel

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C : Finset V}

omit [DecidableRel G.Adj] in
private theorem no_shift (sub : C ⊆ S) (avoid : ¬ Occurs G S 8)
    {f : Fin 6 → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) {x y : V}
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y)
    {i j : Fin 6} (ij : i < j) (xi : G.Adj x (f i)) (xj : G.Adj x (f j))
    (yi : G.Adj y (f (i+1))) (yj : G.Adj y (f (j+1))) : False := by
  let v := fun t : ℕ => f (Fin.ofNat 6 t)
  have e (u : Fin 6) : v u.val = f u := by simp [v]
  have s (u : Fin 6) : v (u.val+1) = f (u+1) := by
    unfold v; rw [EvenCore.ofSucc (by decide : 2 ≤ 6)]; simp
  apply avoid
  refine splice G (l:=6) (i:=i.val) (j:=j.val) (v:=v) sub hx hy xy
    (fun _ _ => fm _) ?_ ?_ (by simp [v]) ij j.isLt ?_ ?_ ?_ ?_
  · intro a b ha hb eq
    have h := congrArg Fin.val (fi eq)
    change a%6 = b%6 at h
    simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using h
  · intro t _
    simp only [v,EvenCore.ofSucc (by decide : 2 ≤ 6)]
    simpa only [next_eq_add_one (by decide : 2 ≤ 6)] using fe (Fin.ofNat 6 t)
  · rwa [e]
  · rwa [e]
  · rwa [s]
  · rwa [s]

omit [DecidableRel G.Adj] in
private theorem no_two (sub : C ⊆ S) (avoid : ¬ Occurs G S 8)
    {f : Fin 6 → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) {x y z : V}
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (xz : G.Adj x z) (yz : G.Adj y z)
    {a : Fin 6} (xa : G.Adj x (f a)) (ya : G.Adj y (f (a+2))) : False := by
  let v := fun i : ℕ => if i = 0 then x else if i = 1 then z else y
  have xn := xz.ne
  have yn := yz.ne
  apply avoid
  apply EvenCore.detour G (by decide : 2 ≤ 6) sub fi fm fe (x:=v) (q:=2)
    (by decide) (by decide) _ _ _ xa ya
  · intro i _
    unfold v; split_ifs <;> assumption
  · intro i j hi hj he
    unfold v at he
    split_ifs at he <;> grind
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact xz
    · exact yz.symm

theorem heavy_sep (hc : #C = 6) (sub : C ⊆ S) (cyc : Occurs G C 6)
    (avoid : ¬ Occurs G S 8) {x y z : V}
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (xz : G.Adj x z) (yz : G.Adj y z)
    (dx : 3 ≤ d G C x) (dy : 2 ≤ d G C y) : False := by
  obtain ⟨f,fi,fm,fe⟩ := cyc
  have counts (t : V) :
      d G C t = #(univ.filter fun i => G.Adj t (f i)) := by
    rw [EvenCore.row G hc fi fm t 0,card_filter]
    simp
  rw [counts] at dx dy
  obtain ⟨a,ha,b,hb,c,hc',ab,ac,bc⟩ := two_lt_card.mp dx
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp dy
  simp only [mem_filter,mem_univ,true_and] at ha hb hc' hi hj
  have cl (u w : Fin 6) (xu : G.Adj x (f u)) (yw : G.Adj y (f w)) :
      clearTwo u w := by
    constructor
    · rintro rfl
      exact no_two G sub avoid fi fm fe hx hy hz xy xz yz xu yw
    · rintro rfl
      exact no_two G sub avoid fi fm fe hy hx hz xy.symm yz xz yw xu
  have shift (u w : Fin 6) (ne : u ≠ w) (xu : G.Adj x (f u)) (xw : G.Adj x (f w))
      (yu : G.Adj y (f (u+1))) (yw : G.Adj y (f (w+1))) : False := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact no_shift G sub avoid fi fm fe hx hy xy h xu xw yu yw
    · exact no_shift G sub avoid fi fm fe hx hy xy h xw xu yw yu
  have up (u w : Fin 6) (ne : u ≠ w) (xu : G.Adj x (f u)) (xw : G.Adj x (f w)) :
      unpaired u w i j := by
    constructor
    · rintro ⟨h1,h2⟩
      exact shift u w ne xu xw (h1.symm ▸ hi) (h2.symm ▸ hj)
    · rintro ⟨h1,h2⟩
      exact shift u w ne xu xw (h1.symm ▸ hj) (h2.symm ▸ hi)
  exact pattern a b c i j ij ab ac bc
    (cl _ _ ha hi) (cl _ _ ha hj) (cl _ _ hb hi) (cl _ _ hb hj)
    (cl _ _ hc' hi) (cl _ _ hc' hj) (up _ _ ab ha hb) (up _ _ ac ha hc')
    (up _ _ bc hb hc')

theorem triple_bound (hc : #C = 6) (sub : C ⊆ S) (cyc : Occurs G C 6)
    (avoid : ¬ Occurs G S 8) :
    let U := S \ C
    let T := level U (d G C) 2
    edges G U ≤ edges G (U \ T) + #U := by
  let U := S \ C
  let T := level U (d G C) 2
  have ts : T ⊆ U := filter_subset _ _
  have one (z : V) (hz : z ∈ U) : d G T z ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xt,zx⟩ := mem_filter.mp hx
    obtain ⟨yt,zy⟩ := mem_filter.mp hy
    have xd : 2 < d G C x := (mem_filter.mp xt).2
    have yd : 2 < d G C y := (mem_filter.mp yt).2
    by_contra xy
    exact heavy_sep G hc sub cyc avoid (ts xt) (ts yt) hz xy zx.symm zy.symm xd (by omega)
  have cap : (∑ x ∈ T, d G U x) ≤ #U := by
    have eq : (∑ x ∈ T, d G U x) = ∑ z ∈ U, d G T z := by
      simpa only [d, sum_const_nat,Nat.mul_one] using sum_cross_weighted G T U (fun _ => 1)
    rw [eq]
    exact le_trans (sum_le_sum one) (by simp)
  have h := split_edges G ts
  have eq := sum_congr (s₁:=T) (s₂:=T) rfl (fun x _ => split_d G ts x)
  rw [eq,sum_add_distrib,hand] at cap
  change edges G U ≤ edges G (U \ T) + #U
  omega

#print axioms Erdos556.Eight.heavy_sep
#print axioms Erdos556.Eight.triple_bound
end Erdos556.Eight
