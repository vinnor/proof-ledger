import Erdos556.SixCore
import Erdos556.P5

/-!
In the second layer, even an arbitrary vertex cannot see *two* heavy
vertices, since they can be joined to distinct first-layer vertices.
Use that restriction together with a minimum degree hypothesis.
-/
namespace Erdos556.Six
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U A B T : Finset V} {v : V}

namespace Around
variable (s : Around G U A B T v)
include s

private theorem sparseB {u : V} (hu : u ∈ B) : d G (H G A B) u ≤ 1 := by
  apply card_le_one.mpr
  intro r hr q hq
  by_contra rq
  obtain ⟨hr,ur⟩ := mem_filter.mp hr
  obtain ⟨hq,uq⟩ := mem_filter.mp hq
  obtain ⟨rb,r2⟩ := mem_filter.mp hr
  obtain ⟨qb,q2⟩ := mem_filter.mp hq
  obtain ⟨x,hx,_⟩ := exists_mem_ne (s := N G A r) r2 v
  obtain ⟨y,hy,yx⟩ := exists_mem_ne (s := N G A q) q2 x
  obtain ⟨xa,rx⟩ := mem_filter.mp hx
  obtain ⟨ya,qy⟩ := mem_filter.mp hy
  obtain ⟨xu,vx⟩ := mem_filter.mp (s.near ▸ xa : x ∈ N G U v)
  obtain ⟨yu,vy⟩ := mem_filter.mp (s.near ▸ ya : y ∈ N G U v)
  have diff : ∀ z ∈ B, z ≠ v ∧ z ≠ x ∧ z ≠ y := by
    intro z hz
    have nh := (mem_sdiff.mp (s.far ▸ hz : z ∈ U \ insert v A)).2
    exact ⟨fun e => nh (mem_insert.mpr (.inl e)), fun e => nh (mem_insert.mpr (.inr (e ▸ xa))),
      fun e => nh (mem_insert.mpr (.inr (e ▸ ya)))⟩
  have sub : B ⊆ U := s.far ▸ sdiff_subset
  obtain ⟨rv,_,ry⟩ := diff r rb
  obtain ⟨qv,qx,_⟩ := diff q qb
  obtain ⟨uv,ux,uy⟩ := diff u hu
  refine s.free v s.center x xu r (sub rb) u (sub hu) q (sub qb) y yu ?_
    vx rx.symm ur.symm uq qy vy.symm
  simp [vx.ne,rv.symm,uv.symm,qv.symm,vy.ne,rx.ne.symm,ux.symm,qx.symm,yx.symm,
    ur.ne.symm,rq,ry,uq.ne,uy,qy.ne]

theorem heavy (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x) :
    k * (H G A B).card ≤ B.card + excess G A B := by
  have budget : ∑ r ∈ H G A B, d G B r ≤ B.card := by
    rw [sum_cross, ← mul_one B.card, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun _ hu => s.sparseB hu
  have h : k * (H G A B).card ≤ ∑ r ∈ H G A B, (d G B r + (d G A r - 2)) := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro r hr
    obtain ⟨ru,rn⟩ := mem_sdiff.mp (s.far ▸ (mem_filter.mp hr).1 : r ∈ U \ insert v A)
    have rv : ¬ G.Adj r v := fun e => rn (mem_insert.mpr (.inr
      (s.near.symm ▸ (mem_filter.mpr ⟨ru,e.symm⟩ : r ∈ N G U v))))
    have kk := lo r ru
    rw [← s.part.2.2.2, d_union _ _ _ _ s.part.2.2.1] at kk
    have eq : d G (insert v A) r = d G A r := by simp [d,N,filter_insert,rv]
    omega
  rw [sum_add_distrib] at h
  exact h.trans (Nat.add_le_add_right budget _)

/-- One inequality for every order, before applying a minimum degree bound. -/
theorem localBudget :
    ∑ x ∈ A, d G U x ≤ 3 * A.card + B.card + (H G A B).card + A.card ∧
    ((H G A B).card ≤ 1 ∨
      (excess G A B = 0 ∧ 2 + T.card ≤ A.card) ∨ 4 + excess G A B + T.card ≤ A.card) := by
  have le := s.cost
  have t := card_le_card s.guard.1
  rcases Nat.eq_zero_or_pos (H G A B).card with z|pos
  · have eq : excess G A B = 0 := by simp [excess,card_eq_zero.mp z]
    omega
  by_cases one : (H G A B).card = 1
  · have := s.oneCap one
    omega
  by_cases zero : excess G A B = 0
  · obtain ⟨r,hr⟩ := card_pos.mp pos
    have h : 2 ≤ (A \ T).card := (mem_filter.mp hr).2.trans (card_le_card (s.avoid hr))
    have := card_sdiff_add_card_eq_card s.guard.1
    omega
  have := s.manyCap (by omega) (by omega)
  omega

theorem balance (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x)
    (regime : (k = 2 ∧ U.card ≤ 20) ∨ (k = 3 ∧ U.card = 21)) :
    (k = 2 → 2 * (∑ x ∈ A, d G U x) + 21 * A.card ≤ 2 * (A.card * A.card) + 137) ∧
    (k = 3 → 3 * (∑ x ∈ A, d G U x) + 31 * A.card ≤ 3 * (A.card * A.card) + 200) := by
  have eq := card_sdiff_add_card_eq_card s.part.1
  rw [← s.far, card_insert_of_notMem s.part.2.1] at eq
  have h := s.heavy k lo
  have le := s.cost
  obtain ⟨basic,alt⟩ := s.localBudget
  have tan (a m : ℕ) : (2 * m + 1) * a ≤ a * a + m * (m + 1) := by
    rcases le_or_gt a m with p|p
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le p
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      rw [Nat.mul_comm b a]
      omega
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ a from p)
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      rw [Nat.mul_comm b m]
      omega
  have six := tan A.card 6
  have seven := tan A.card 7
  rcases regime with ⟨r,n⟩|⟨r,n⟩ <;> subst k <;> omega

end Around
end Erdos556.Six
