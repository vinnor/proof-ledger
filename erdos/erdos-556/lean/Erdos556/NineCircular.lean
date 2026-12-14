import Erdos556.NineEmpty
import Erdos556.EvenCore

/-! A direct level profile for the thin-cycle case of Supplement H.
No price grid is needed: contacts above half the cycle already have
disjoint neighbourhoods by the length-three shift window. -/
namespace Erdos556.Nine.Gap

open Finset Six Levels Detour

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S C U : Finset V} {ℓ : Nat} {p : Nat → Nat}

structure Rim (S C : Finset V) (ℓ : Nat) : Prop where
  size : 2 ≤ ℓ
  card : #C = ℓ
  sub : C ⊆ S
  cycle : Occurs G C ℓ
  no : ¬ Occurs G S (ℓ+2)

variable {G}

namespace Rim

theorem pack (s : Rim G S C ℓ) (P : List V)
    (walk : Walk (S \ C) (wt G (d G C)) P) : (P.map (d G C)).sum ≤ ℓ := by
  have pos := s.size
  let _ : NeZero ℓ := ⟨by omega⟩
  by_cases hp : P = []
  · simp [hp]
  let v := fun i : Nat => P[i]?.getD (P.head hp)
  have vi (i : Nat) (h : i < P.length) : v i = P[i] := by
    simp [v,List.getElem?_eq_getElem h]
  have step (i : Nat) (hi : i+1 < P.length) : kept G (d G C) (v i) (v (i+1)) := by
    rw [vi _ (by omega),vi _ hi]
    exact (wt_pos G _ _ _).mp (walk.chain.getElem i hi)
  have window (t r : Nat) (len : r ≤ ℓ+1) (lim : t+r ≤ P.length) :
      (∑ i ∈ range r, d G C (v (t+i))) ≤ ℓ := by
    refine EvenCore.window G s.size s.card s.sub s.cycle s.no
      (x:=fun i => v (t+i)) len ?_ ?_ (fun i _ => (step (t+i) (by omega)).1)
    · intro i hi
      rw [vi _ (by omega)]
      exact walk.sub _ (List.getElem_mem _)
    · intro i j hi hj eq
      rw [vi _ (by omega),vi _ (by omega)] at eq
      exact Nat.add_left_cancel ((List.getElem_inj walk.nd).mp eq)
  have len : P.length ≤ ℓ+1 := by
    by_contra h
    have z (t : Nat) (ht : t ≤ 1) : d G C (v (t+0)) = 0 :=
      EvenCore.zero_first (fun i => d G C (v (t+i))) (window t (ℓ+1) le_rfl (by omega))
        (fun i _ => (step (t+i) (by omega)).2)
    have e := (step 0 (by omega)).2
    have x : d G C (v 0) = 0 := z 0 (by decide)
    have y : d G C (v (0+1)) = 0 := z 1 (by decide)
    omega
  rw [EvenCore.sum_list P _ v vi]
  simpa using window 0 _ len (by omega)

theorem budget (s : Rim G S C ℓ) : Budget G (S \ C) (d G C) ℓ := price G s.pack

theorem privateHigh (s : Rim G S C ℓ) (z : V) (hz : z ∈ S \ C) :
    d G (level (S \ C) (d G C) (ℓ/2)) z ≤ 1 := by
  let _ : NeZero ℓ := ⟨by have := s.size; omega⟩
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨mx,zx⟩ := mem_filter.mp hx
  obtain ⟨my,zy⟩ := mem_filter.mp hy
  obtain ⟨ux,ax⟩ := mem_filter.mp mx
  obtain ⟨uy,ay⟩ := mem_filter.mp my
  by_contra xy
  have walk : Walk (S \ C) (wt G (d G C)) [x,z,y] := by
    have := s.size
    refine ⟨by simpa only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] using And.intro ux (And.intro hz uy),by simp [zx.ne.symm,zy.ne,xy],?_⟩
    simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,wt_pos]
    exact ⟨⟨zx.symm,by omega⟩,⟨zy,by omega⟩⟩
  have e := s.pack _ walk
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at e
  omega

end Rim

/-- The seven contact levels are indexed starting at zero.
The profile records necessary conditions only, not realizability. -/
structure Layers (p H L : Nat → Nat) (ℓ m E A : Nat) : Prop where
  top : H 0 ≤ m
  mono : ∀ i, H (i+1) ≤ H i
  ceil : ∀ i, ℓ ≤ i → H i = 0
  pair : ∀ i j, 2 ≤ H i → 1 ≤ H j → i+j < ℓ
  area : A = H 0 + prefixSum H 6
  cost : A + (L 0 + prefixSum L 6) ≤ ℓ*m
  exterior : E ≤ p m
  scarce : E ≤ m + p (m-H (ℓ/2))
  low : E ≤ L 0 + (p (m-H 0) + (m-H 0)*(H 0-H 1))
  high : ∀ i, 1 ≤ i → E ≤ L i + p (m-H i)

namespace Rim

theorem scarce (s : Rim G S C ℓ) (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T) :
    edges G (S \ C) ≤ #(S \ C) +
      p (#(S \ C) - #(level (S \ C) (d G C) (ℓ/2))) := by
  let U := S \ C
  let Q := level U (d G C) (ℓ/2)
  have sub : Q ⊆ U := filter_subset ..
  have e := ih (U \ Q) sdiff_subset
  change edges G (U \ Q) ≤ p #(U \ Q) at e
  rw [card_sdiff_of_subset sub] at e
  have cross : (∑ x ∈ Q, d G U x) = ∑ z ∈ U, d G Q z := by
    simpa [d] using sum_cross_weighted G Q U (fun _ => 1)
  have cost : (∑ z ∈ U, d G Q z) ≤ #U := by
    simpa using (sum_le_sum (s:=U) (f:=fun z => d G Q z) (g:=fun _ => 1) s.privateHigh)
  have eq : (∑ x ∈ Q, d G U x) = 2*edges G Q + ∑ x ∈ Q, d G (U \ Q) x := by
    simp only [split_d G sub,sum_add_distrib,hand]
  change edges G U ≤ #U + p (#U-#Q)
  rw [split_edges G sub]
  omega

omit [DecidableEq V] in
theorem cap (s : Rim G S C ℓ) (x : V) : d G C x ≤ ℓ :=
  (card_le_card (show N G C x ⊆ C from filter_subset ..)).trans s.card.le

theorem layers (s : Rim G S C ℓ) (small : ℓ ≤ 7)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T) :
    Layers p (fun i => #(level (S \ C) (d G C) i)) (charge G (S \ C) (d G C))
      ℓ #(S \ C) (edges G (S \ C)) (∑ x ∈ S \ C, d G C x) := by
  let U := S \ C
  let a := d G C
  have bd : ∀ x ∈ U, a x ≤ 7 := fun x _ => (s.cap x).trans small
  refine ⟨card_le_card (filter_subset ..),fun _ => card_le_card (levelSub (Nat.le_succ _)),
    ?_,?_,level_area (by decide : 1 ≤ 7) bd,?_,ih _ (Subset.refl _),s.scarce ih,?_,
    high_charge G ih⟩
  · intro i hi
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro x hx
    exact not_lt_of_ge ((s.cap x).trans hi) (mem_filter.mp hx).2
  · intro i j hi hj
    obtain ⟨x,hx⟩ := card_pos.mp hj
    obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < #(level U a i) from hi) x
    obtain ⟨ux,ax⟩ := mem_filter.mp hx
    obtain ⟨uy,ay⟩ := mem_filter.mp hy
    have b := pair_cap G s.size s.card s.sub s.cycle s.no _ ux _ uy ne.symm
    unfold a at ay
    omega
  · have e := s.budget
    unfold Budget at e
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at e
    rw [Nat.add_comm] at e
    rw [level_measure (fun x => d (retained G a) U x) (by decide : 1 ≤ 7) bd] at e
    exact e
  · have b := (low_charge G ih a).1
    have h := card_le_card (show level U a 0 ⊆ U from filter_subset ..)
    rw [show #U-(#U-#(level U a 0)) = #(level U a 0) by omega] at b
    exact b

end Rim

/-- Turning the numerical level test into a genuine edge count in S. -/
theorem Rim.reduce (s : Rim G S C ℓ) (small : ℓ ≤ 7)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T)
    {t : Nat} (arith : ∀ H L E A, Layers p H L ℓ #(S \ C) E A → E+A ≤ t) :
    edges G S ≤ edges G C + t := by
  have h := arith _ _ _ _ (s.layers small ih)
  have sub : S \ C ⊆ S := sdiff_subset
  rw [split_edges G sub,Finset.sdiff_sdiff_eq_self s.sub]
  omega

#print axioms Erdos556.Nine.Gap.Rim.reduce
end Erdos556.Nine.Gap
