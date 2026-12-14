import Erdos556.LevelsClosure
import Erdos556.OddGeneral
import Erdos556.OddPaths

/-! The equality case at eleven vertices, and adaptive peeling stopped
at exactly eleven. In the high-minimum-degree case closure applies to
the entire set. For smaller minimum degree it applies to ten vertices,
using the omitted vertex as the middle of a protected three-vertex path. -/
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral
variable {V : Type} [DecidableEq V]

theorem ex11 (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V}
    (n : #U=11) (no : ¬ Occurs G U 11) :
    edges G U ≤ 46 ∧ (edges G U = 46 → ∃ x ∈ U, d G U x = 1 ∧
      ∀ a ∈ U.erase x, ∀ b ∈ U.erase x, a ≠ b → G.Adj a b) := by
  by_cases high : 46 ≤ edges G U
  case neg => omega
  obtain ⟨x,hx,least⟩ := exists_min_image U (d G U) (card_pos.mp (by omega))
  have low : d G U x ≤ 5 := by
    by_contra! big
    have ore : Ore G U U := by
      intro a ha b hb _ _
      have := least a ha
      have := least b hb
      exact Or.inl (by omega)
    apply no
    apply close_loose G n Subset.rfl ore (by decide)
    apply loose_of_prefix G [x] (by simp) (by simp) (by simp) hx hx _ n
    simp [hx]
  let C := U.erase x
  have sz : #C=10 := by unfold C;rw [card_erase_of_mem hx,n]
  have drop : edges G U ≤ edges G C + d G U x := edge_remove G hx
  have small : edges G C ≤ 45 := (bound_edges G C).trans (by rw [sz];decide)
  have endpt : d G U x ≤ 1 := by
    by_contra! large
    have ore : Ore G C U := by
      intro a ha b hb ab _
      have h := core_sum G (by decide : 6 ≤ 10) sz
        (show pairs 10-(10-4) < edges G C by unfold pairs;omega) a ha b hb ab
      exact Or.inl (by omega)
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(N G U x) by change 0 < d G U x;omega)
    obtain ⟨b,hb,ba⟩ := exists_mem_ne (s:=N G U x) large a
    obtain ⟨au,xa⟩ := mem_filter.mp ha
    obtain ⟨bu,xb⟩ := mem_filter.mp hb
    have ac : a ∈ C := mem_erase.mpr ⟨xa.ne.symm,au⟩
    have bc : b ∈ C := mem_erase.mpr ⟨xb.ne.symm,bu⟩
    apply no
    apply close_loose G n (erase_subset ..) ore (by decide)
    apply loose_of_prefix G [a,x,b] (by simp [xa.ne.symm,ba.symm,xb.ne]) (by simp)
      (by simp [joins,xa.symm,xb]) ac bc _ n
    ext z
    simp [C]
    grind
  refine ⟨by omega,fun _ => ⟨x,hx,by omega,?_⟩⟩
  intro a ha b hb ab
  change a ∈ C at ha
  change b ∈ C at hb
  have all : N G C a = C.erase a := by
    have s : N G C a ⊆ C.erase a := by
      intro z hz
      obtain ⟨m,e⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨e.ne.symm,m⟩
    have one := edge_remove G ha
    have t := bound_edges G (C.erase a)
    rw [card_erase_of_mem ha,sz] at t
    change edges G (C.erase a) ≤ 36 at t
    apply eq_of_subset_of_card_le s
    rw [card_erase_of_mem ha,sz]
    change 10-1 ≤ d G C a
    omega
  have h : b ∈ N G C a := by rw [all];exact mem_erase.mpr ⟨ab.symm,hb⟩
  exact (mem_filter.mp h).2

/-- As in OddEarlyRound.adaptivePrice, Williamson supplies the
cycle in the dense case. Erasing stops at the sharper terminal cap. -/
theorem adaptive11 {c : Coloring 41} (avoid : ¬ HasMonoCycle c 11)
    (g : Color) (U : Finset (Vertex 41)) (lo : 11 ≤ #U) :
    edges (c.colourGraph g) U + peelCost 11 ≤ 46 + peelCost #U := by
  let G := c.colourGraph g
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases size : #U = 11
    · have no : ¬ Occurs G U 11 := by
        rintro ⟨f,fi,_,fe⟩
        exact avoid ⟨f,g,fun _ _ h => fi h,fun i => (fe i).2⟩
      rw [size]
      exact Nat.add_le_add_right (ex11 G size no).1 _
    by_cases dense : ∀ z ∈ U, #U+2 ≤ 2*d G U z
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #U by omega)
      have pos : 0 < #(N G U x) := by
        have a := dense x hx
        change 0 < d G U x
        omega
      obtain ⟨y,hy⟩ := card_pos.mp pos
      obtain ⟨ym,adj⟩ := mem_filter.mp hy
      obtain ⟨f,fi,_,fst,lst,con⟩ := OddPaths.williamson G dense hx ym adj.ne
        (show 3 ≤ 11 by decide) lo
      exfalso
      apply avoid
      refine ⟨f,g,fun _ _ h => fi h,fun i => ?_⟩
      by_cases hi : i.val+1 < 11
      · exact (con i (next i) (Nat.mod_eq_of_lt hi).symm).2
      have e : i = ⟨11-1,by decide⟩ := Fin.ext (by simp;omega)
      have a : next i = ⟨0,by decide⟩ := Fin.ext (next_val_of_last (by omega))
      rw [a,e,lst,fst]
      exact adj.symm.2
    push Not at dense
    obtain ⟨x,hx,cheap⟩ := dense
    have card := card_erase_add_one hx
    have b := ih _ (erase_ssubset hx) (by omega)
    have e := edge_remove G hx
    rw [←card,show peelCost (#(U.erase x)+1) = peelCost #(U.erase x) + (#(U.erase x)+2)/2 from rfl]
    unfold G at e cheap
    omega

#print axioms Erdos556.OddEarly.ex11
#print axioms Erdos556.OddEarly.adaptive11
end Erdos556.OddEarly
