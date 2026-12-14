import Erdos556.SevenBip
import Erdos556.SevenAlt
import Erdos556.SevenExtremal
namespace Erdos556.Seven
open Finset

private def works (a b x y : ℕ) : Prop :=
  12 ≤ a + b → a + x ≤ 9 → b + y ≤ 9 →
  (a + x = 9 → b + y = 9 → x ≠ 0 ∧ y ≠ 0) →
  let k := 25 - (a + b + x + y)
  10 * (x+y) + 2 * (k + (10 - (b+y)) * x + (10 - (a+x)) * y) +
    allowance k + 2 * a * b < 200

private instance (a b x y : ℕ) : Decidable (works a b x y) := by unfold works;infer_instance

set_option maxHeartbeats 2000000 in
private theorem table : ∀ a b x y : Fin 5, works (a.val+5) (b.val+5) x.val y.val := by
  decide +kernel

theorem residual_calc {a b x y k : ℕ} (la : 5 ≤ a) (lb : 5 ≤ b) (sz : 12 ≤ a+b)
    (ua : a+x ≤ 9) (ub : b+y ≤ 9) (e : a+x = 9 → b+y = 9 → x ≠ 0 ∧ y ≠ 0)
    (total : k + (a+x) + (b+y) = 25) :
    10 * (x+y) + 2 * (k + (10 - (b+y)) * x + (10 - (a+x)) * y) +
      allowance k + 2 * a * b < 200 := by
  have h := table ⟨a-5,by omega⟩ ⟨b-5,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩
  change works (a-5+5) (b-5+5) x y at h
  rw [Nat.sub_add_cancel la,Nat.sub_add_cancel lb] at h
  rw [show k = 25 - (a+b+x+y) by omega]
  exact h sz ua ub e

#print axioms Erdos556.Seven.residual_calc
end Erdos556.Seven
namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A B T : Finset V25} {r : Color}

theorem Missing.zero (s : Missing c r T) : twice c r T = 0 := by
  apply sum_eq_zero
  intro x hx
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨h,xy⟩ := mem_filter.mp hy
  exact s _ hx _ (mem_erase.mp h).2 (mem_erase.mp h).1.symm xy

theorem cross_cap : cross c r A B ≤ #A * #B := by
  have h : (∑ x ∈ B, #(touch c r A x)) ≤ ∑ _ ∈ B, #A :=
    sum_le_sum fun _ _ => card_filter_le _ _
  rwa [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at h

theorem off_bill (ma : Missing c r A) (mb : Missing c r B) (d : Disjoint A B) :
    twice c r univ ≤ bill c r (A ∪ B) (off A B) + 2 * #A * #B := by
  have sep : Disjoint (A ∪ B) (off A B) := disjoint_sdiff
  have eq : A ∪ B ∪ off A B = univ := union_sdiff_of_subset (subset_univ _)
  rw [← eq,twice_join sep,twice_join d,ma.zero,mb.zero,bill_eq,Nat.mul_assoc]
  have := cross_cap (c:=c) (r:=r) (A:=A) (B:=B)
  omega

theorem Closed.dense_lt (s : Closed c r A B) (avoid : ¬HasMonoCycle c 7)
    (dense : 200 ≤ twice c r univ)
    (price : ∀ x ∈ off A B, #(touch c r (A ∪ B) x) ≤ 6) : #A ≤ 9 := by
  have ma := no_eleven avoid s.left
  by_contra! bad
  have hi := dense.trans (off_bill s.left s.right s.sep)
  exact (s.ten_budget avoid (by omega) price).not_ge hi

theorem BipCore.impossible (s : BipCore c r A B) (avoid : ¬HasMonoCycle c 7)
    (sz : 12 ≤ #A + #B) (dense : 200 ≤ twice c r univ)
    (charge : ∀ H ⊆ off A B, bill c r (A ∪ B) H ≤ 10 * #H)
    (caps : SmallCaps c r) : False := by
  let D := grow c r A B
  let W := grow c r B A
  let X := heavy c r A B
  let Y := heavy c r B A
  let H := X ∪ Y
  let T := off D W
  have sc : Closed c r D W := s.grow_closed avoid
  have ca : #D = #A + #X := grow_card
  have cb : #W = #B + #Y := grow_card
  have lo := s.lower
  have da : #D ≤ 9 := sc.dense_lt avoid dense (fun _ h => outside_six s avoid h)
  have wb : #W ≤ 9 := sc.swap.dense_lt avoid dense (fun _ h => outside_six s.swap avoid h)
  have total : #T + #D + #W = 25 := off_size sc.sep
  have pair : #A + #X = 9 → #B + #Y = 9 → #X ≠ 0 ∧ #Y ≠ 0 := by
    intro a b
    by_contra h
    push Not at h
    have or : #X = 0 ∨ #Y = 0 := by omega
    have fork : Separated c r D W := new_sep s avoid or
    have low := dense.trans (off_bill sc.left sc.right sc.sep)
    exact (sc.nine_budget avoid fork (by omega) (by omega)).not_ge low
  have ext : H ⊆ off A B := union_subset heavy_sub (fun _ h => off_flip (heavy_sub h))
  have eq : A ∪ B ∪ H = D ∪ W := by
    unfold H D W X Y grow
    ac_rfl
  have sub : Disjoint (A ∪ B) H :=
    disjoint_left.mpr (fun _ h ht => (mem_sdiff.mp (ext ht)).2 h)
  have dj : Disjoint H T := by
    unfold T off
    rw [← eq]
    exact disjoint_left.mpr (fun _ h ht => (mem_sdiff.mp ht).2 (mem_union_right _ h))
  have extEq : off A B = H ∪ T := by
    ext x
    constructor
    · intro hx
      by_cases m : x ∈ H
      · exact mem_union_left _ m
      apply mem_union_right
      apply mem_sdiff.mpr
      rw [← eq]
      exact ⟨mem_univ _,fun h => (mem_union.mp h).elim (mem_sdiff.mp hx).2 m⟩
    · intro hx
      exact (mem_union.mp hx).elim (fun h => ext h) (fun h => far h)
  have over := dense.trans (off_bill s.left s.right s.sep)
  rw [extEq,bill_split dj sub,eq] at over
  have ch := charge H ext
  have hc : #H = #X + #Y := card_union_of_disjoint (s.close avoid).heavy_sep
  rw [hc] at ch
  have bd : cross c r (D ∪ W) T ≤ #T + (10 - #W) * #X + (10 - #D) * #Y :=
    outside_sum s avoid
  rw [ca,cb] at bd total
  have cap := caps.upper (T:=T) (by omega) (by omega)
  have num := residual_calc lo.1 lo.2 sz (by omega) (by omega) pair total
  omega

#print axioms Erdos556.Seven.BipCore.impossible
end Erdos556.Seven

namespace Erdos556.SevenAlt.Peel
open Finset Seven
variable {c : Coloring 25} {r : Color} {U A B : Finset T}

theorem twice_eq : mass c r U = twice c r U :=
  sum_congr rfl (fun x _ => erased_count x)

private theorem bip_degree (ma : Missing c r A) (d : Disjoint A B)
    {x : T} (hx : x ∈ A) : count c r (A ∪ B) x = #(touch c r B x) := by
  rw [erased_count]
  congr 1
  ext y
  constructor
  · intro hy
    obtain ⟨h,xy⟩ := mem_filter.mp hy
    obtain ⟨ne,m⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨(mem_union.mp m).resolve_left
      (fun h => ma x hx y h ne.symm xy),xy⟩
  intro hy
  obtain ⟨m,xy⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨(fun e => disjoint_left.mp d hx (e ▸ m)),
    mem_union_right _ m⟩,xy⟩

private theorem stop12 {a b : ℕ} (sz : a+b = 12) (edge : 35 ≤ a*b) :
    b ≤ 7 ∧ b * (a-1) ≤ 30 := by
  have ar : ∀ i j : Fin 13, i.val + j.val = 12 → 35 ≤ i.val * j.val →
      j.val ≤ 7 ∧ j.val * (i.val-1) ≤ 30 := by decide
  exact ar ⟨a,by omega⟩ ⟨b,by omega⟩ sz edge

private theorem rows (avoid : ¬HasMonoCycle c 7) (d : Disjoint A B)
    (ma : Missing c r A) (mb : Missing c r B)
    (n : 10 * #(A ∪ B) ≤ mass c r (A ∪ B) + 50)
    (t : #(A ∪ B) = 12 ∨ ∀ x ∈ A ∪ B, 6 ≤ count c r (A ∪ B) x)
    (x : T) (hx : x ∈ A) :
    5 ≤ #(touch c r B x) ∧ #B + 2 ≤ 2 * #(touch c r B x) := by
  rcases t with sz|high
  · rw [sz,twice_eq,twice_join d,ma.zero,mb.zero] at n
    have lb : 35 ≤ cross c r A B := by omega
    rw [card_union_of_disjoint d] at sz
    obtain ⟨small,bound⟩ := stop12 sz (lb.trans cross_cap)
    have eq : cross c r A B = #(touch c r B x) + cross c r B (A.erase x) := by
      rw [cross_flip]
      unfold cross
      exact (add_sum_erase A _ hx).symm
    have h := cross_cap (A:=B) (B:=A.erase x) (c:=c) (r:=r)
    rw [card_erase_of_mem hx] at h
    omega
  have h := high x (mem_union_left _ hx)
  rw [bip_degree ma d hx] at h
  have := no_eleven avoid mb
  omega

theorem not_bip_of_caps (avoid : ¬HasMonoCycle c 7)
    (dense : 200 ≤ mass c r univ) (bound : Bound c r U) (m : 12 ≤ #U)
    (n : 10 * #U ≤ mass c r U + 50) (t : #U = 12 ∨ ∀ x ∈ U, 6 ≤ count c r U x)
    (caps : SmallCaps c r) : ¬Split (coreGraph c r U) := by
  intro sp
  obtain ⟨A,B,eq,sep,ma,mb⟩ := split_blocks sp
  subst U
  have ma : Missing c r A := ma
  have mb : Missing c r B := mb
  have p := rows avoid sep ma mb n t
  rw [union_comm A B] at n t
  have q := rows avoid sep.symm mb ma n t
  rw [card_union_of_disjoint sep] at m
  have s : BipCore c r A B :=
    ⟨ma,mb,sep,fun x h => (p x h).1,fun x h => (q x h).1,
      fun x h => (p x h).2,fun x h => (q x h).2,
      card_pos.mp (by have := no_eleven avoid mb;omega)⟩
  rw [twice_eq] at dense
  exact s.impossible avoid m dense (fun H sub => subset_budget bound H sub) caps

#print axioms Erdos556.SevenAlt.Peel.not_bip_of_caps
end Erdos556.SevenAlt.Peel
namespace Erdos556.Seven
theorem small_caps {c : Coloring 25} {r : Color} (avoid : ¬HasMonoCycle c 7) :
    SmallCaps c r :=
  ⟨fun T => (SevenExtremal.colourCap (r:=r) avoid T).1,
    fun T h => ((SevenExtremal.colourCap (r:=r) avoid T).2.1 h).trans (by decide),
    fun T h => ((SevenExtremal.colourCap (r:=r) avoid T).2.2.1 h).trans (by decide),
    fun T => (SevenExtremal.colourCap (r:=r) avoid T).2.2.2⟩
#print axioms small_caps
end Erdos556.Seven
namespace Erdos556.SevenAlt.Peel
open Finset Seven

/-- The terminal bipartite alternative of the exact K25 problem is impossible,
including the possible stop at edge count 35 on twelve vertices. -/
theorem not_bip {c : Coloring 25} {r : Color} {U : Finset T}
    (avoid : ¬HasMonoCycle c 7)
    (dense : 200 ≤ mass c r univ) (bound : Bound c r U) (m : 12 ≤ #U)
    (n : 10 * #U ≤ mass c r U + 50) (t : #U = 12 ∨ ∀ x ∈ U, 6 ≤ count c r U x) :
    ¬Split (coreGraph c r U) :=
  not_bip_of_caps avoid dense bound m n t (small_caps avoid)

#print axioms Erdos556.SevenAlt.Peel.not_bip
end Erdos556.SevenAlt.Peel
