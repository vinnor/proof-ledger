import Erdos556.ColourCount
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The four-cycle case

An edge-rich colour has at least 26 edges. In the absence of a square,
counting ordered two-step walks forces equality in the common-neighbour
bound for every distinct pair. Each edge then lies in a unique triangle,
impossible because 26 is not divisible by three.
-/

namespace Erdos556.Four

open Finset SimpleGraph

private abbrev V := Vertex 13

private theorem square {c : Coloring 13} {k : Color} {x y a b : V}
    (hxy : x ≠ y) (hab : a ≠ b)
    (hax : (c.colourGraph k).Adj a x) (hay : (c.colourGraph k).Adj a y)
    (hbx : (c.colourGraph k).Adj b x) (hby : (c.colourGraph k).Adj b y) :
    HasMonoCycle c 4 := by
  let f : Fin 4 → V := fun i =>
    if i = 0 then x else if i = 1 then a else if i = 2 then y else b
  refine ⟨f, k, ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    simp [f, hxy, hab, hax.ne, hay.ne, hbx.ne, hby.ne,
      Ne.symm hxy, Ne.symm hab, hax.ne.symm, hay.ne.symm, hbx.ne.symm, hby.ne.symm]
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_succ]
    exact ⟨hax.symm.2, hay.2, hby.symm.2, hbx.2, fun i => i.elim0⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def edge (x y : V) : Nat := if G.Adj x y then 1 else 0

private def common (x y : V) : Nat := ∑ a, edge G a x * edge G a y

private theorem row_sum (x : V) : ∑ y, edge G x y = G.degree x := by
  unfold edge
  rw [← card_filter, ← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp

private theorem common_le_one {c : Coloring 13} (h : ¬HasMonoCycle c 4)
    (k : Color) {x y : V} (hxy : x ≠ y) : common (c.colourGraph k) x y ≤ 1 := by
  unfold common edge
  simp_rw [ite_mul, one_mul, zero_mul, ← ite_and]
  rw [← card_filter, card_le_one]
  intro a ha b hb
  obtain ⟨hax, hay⟩ := (mem_filter.mp ha).2
  obtain ⟨hbx, hby⟩ := (mem_filter.mp hb).2
  by_contra hab
  exact h (square hxy hab hax hay hbx hby)

private theorem common_diag (x : V) : common G x x = G.degree x := by
  rw [← row_sum]
  apply sum_congr rfl
  intro a _
  simp [edge, G.adj_comm (v := a)]

private theorem total_common :
    (∑ x, ∑ y, common G x y) = ∑ a, G.degree a * G.degree a := by
  unfold common
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  simp_rw [← mul_sum, row_sum]
  rw [sum_comm]
  simp_rw [← sum_mul, row_sum]

private def cap (x y : V) : Nat := if x = y then G.degree x else 1

private theorem total_cap :
    (∑ x, ∑ y, cap G x y) = 2 * G.edgeFinset.card + 156 := by
  have row (x : V) : (∑ y, cap G x y) = G.degree x + 12 := by
    have h (y : V) : cap G x y + (if x = y then 1 else 0) =
        (if x = y then G.degree x else 0) + 1 := by
      by_cases he : x = y <;> simp [cap, he]
    have hs := sum_congr (s₁ := univ) rfl (fun y _ => h y)
    rw [sum_add_distrib, sum_add_distrib, Fintype.sum_ite_eq, Fintype.sum_ite_eq,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
    omega
  simp_rw [row]
  rw [sum_add_distrib, G.sum_degrees_eq_twice_card_edges]
  simp [V, Vertex]

private theorem tangent (d : Nat) : 8 * d ≤ d * d + 16 := by
  by_cases h : 4 ≤ d
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_mul, Nat.mul_add t]
    omega
  · have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd with rfl | rfl | rfl | rfl <;> decide

private theorem saturated (he : 25 < G.edgeFinset.card)
    (h : ∀ x y, x ≠ y → common G x y ≤ 1) :
    G.edgeFinset.card = 26 ∧ ∀ x y, x ≠ y → common G x y = 1 := by
  have hpt (x y : V) : common G x y ≤ cap G x y := by
    by_cases hxy : x = y
    · subst y
      simp [cap, common_diag]
    · simpa [cap, hxy] using h x y hxy
  have hr (x : V) (_ : x ∈ univ) : (∑ y, common G x y) ≤ ∑ y, cap G x y :=
    sum_le_sum (fun y _ => hpt x y)
  have hu := sum_le_sum hr
  have hl : (∑ x, 8 * G.degree x) ≤ ∑ x, (G.degree x * G.degree x + 16) :=
    sum_le_sum (fun x _ => tangent (G.degree x))
  rw [← mul_sum, G.sum_degrees_eq_twice_card_edges, sum_add_distrib,
    ← total_common, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hl
  have hc := total_cap G
  have ht : (∑ x, ∑ y, common G x y) = ∑ x, ∑ y, cap G x y := by omega
  refine ⟨by omega, ?_⟩
  intro x y hxy
  have hx := (sum_eq_sum_iff_of_le hr).mp ht x (mem_univ x)
  have hxy' := (sum_eq_sum_iff_of_le (fun y _ => hpt x y)).mp hx y (mem_univ y)
  simpa [cap, hxy] using hxy'

private def triangle (x y z : V) : Nat := edge G x y * (edge G z x * edge G z y)

private def rooted (x y z : V) : Nat :=
  if x < y ∧ x < z then triangle G x y z else 0

private theorem rotate (x y z : V) : triangle G y z x = triangle G x y z := by
  unfold triangle edge
  simp only [G.adj_comm (u := x) (v := z), G.adj_comm (u := y) (v := z)]
  ac_rfl

private theorem split_triangle (x y z : V) :
    triangle G x y z = rooted G x y z + rooted G y z x + rooted G z x y := by
  unfold rooted
  rw [rotate G y z x, rotate G x y z]
  by_cases hxy : x = y
  · subst y
    simp [triangle, edge]
  by_cases hyz : y = z
  · subst z
    simp [triangle, edge]
  by_cases hxz : x = z
  · subst z
    simp [triangle, edge]
  have key : (x < y ∧ x < z) ∨ (y < z ∧ y < x) ∨ (z < x ∧ z < y) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · rcases lt_or_gt_of_ne hxz with g | g
      · exact Or.inl ⟨h, g⟩
      · exact Or.inr (Or.inr ⟨g, g.trans h⟩)
    · rcases lt_or_gt_of_ne hyz with g | g
      · exact Or.inr (Or.inl ⟨g, h⟩)
      · exact Or.inr (Or.inr ⟨g.trans h, g⟩)
  rcases key with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, a.not_gt, b.not_gt]

private def total (f : V → V → V → Nat) : Nat := ∑ x, ∑ y, ∑ z, f x y z

private theorem total_rotate (f : V → V → V → Nat) :
    total (fun x y z => f y z x) = total f := by
  unfold total
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  rw [sum_comm]

private theorem count_triangles : total (triangle G) = 3 * total (rooted G) := by
  have h : total (triangle G) = total (rooted G) + total (fun x y z => rooted G y z x)
      + total (fun x y z => rooted G z x y) := by
    unfold total
    simp_rw [split_triangle, sum_add_distrib]
  have h' := total_rotate (fun x y z => rooted G y z x)
  rw [total_rotate (rooted G)] at h'
  rw [h, total_rotate (rooted G), h']
  omega

private theorem total_eq_twice_edges (h : ∀ x y, x ≠ y → common G x y = 1) :
    total (triangle G) = 2 * G.edgeFinset.card := by
  have pair (x y : V) : (∑ z, triangle G x y z) = edge G x y := by
    unfold triangle
    rw [← mul_sum]
    change edge G x y * common G x y = edge G x y
    by_cases hxy : x = y
    · subst y
      simp [edge]
    · rw [h x y hxy, mul_one]
  unfold total
  simp_rw [pair, row_sum]
  exact G.sum_degrees_eq_twice_card_edges

/-- Every three-colouring of the edges of the complete graph on 13 vertices
has a monochromatic simple four-cycle. -/
theorem ramsey_four : RamseyCycle 4 13 := by
  intro c
  obtain ⟨k, he⟩ := exists_colour_above (B := 25) c (by decide)
  by_contra h
  obtain ⟨hc, hs⟩ := saturated (c.colourGraph k) he (fun _ _ => common_le_one h k)
  have ht := count_triangles (c.colourGraph k)
  rw [total_eq_twice_edges _ hs, hc] at ht
  omega

end Erdos556.Four
