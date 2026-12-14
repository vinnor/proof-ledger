import Erdos556.OddAggregate

/-! Exact three-core rounding. Significant cube edges carry more than
k/3 vertices, and any two distinct significant edges are disjoint.
Three such edges already determine the needed obstruction. -/
namespace Erdos556.OddAggregate
open Finset

def blocks (e f : Slot) : Bool := e != f && overlaps (label e) (label f)

theorem twoLoss : ∀ e f : Slot, blocks e f → loss (label e) (label f) = 2 ∧
    loss (label f) (label e) = 2 := by decide +kernel

def barred (a b c e : Slot) := blocks e a || blocks e b || blocks e c

set_option maxHeartbeats 2000000 in
/-- All cases of the twelve cube edges. Either one direction is cut off,
or only the selected three edges themselves can remain. -/
theorem slotTest : ∀ a b c : Slot,
    overlaps (label a) (label b) = false →
    overlaps (label a) (label c) = false →
    overlaps (label b) (label c) = false →
    (∃ i : Color, ∀ e : Slot, e.1 = i → barred a b c e = true) ∨
    (∀ e : Slot, e = a ∨ e = b ∨ e = c ∨ barred a b c e = true) := by
  decide +kernel

namespace Pack
variable {m k : ℕ} {c : Coloring m} (T : Pack c k)

def fiber (e : Slot) := univ.filter fun x => T.w x = label e
def heavy := univ.filter fun e => k < 3 * #(T.fiber e)
def row (x : Vertex m) := ∑ y, loss (T.w x) (T.w y)
def expensive := univ.filter fun x => 2*k < 3*T.row x

theorem memFiber {e : Slot} {x : Vertex m} : x ∈ T.fiber e ↔ T.w x = label e := by
  simp [fiber]

theorem distinctFibers {a b : Slot} (ne : a ≠ b) :
    Disjoint (T.fiber a) (T.fiber b) := by
  rw [disjoint_left]
  intro x u v
  exact ne ((slots a).2.2 b ((T.memFiber.mp u).symm.trans (T.memFiber.mp v)))

theorem fiberCap (hk : 53 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1)) (a : Slot) :
    #(T.fiber a) ≤ 2*k := by
  by_contra! big
  have cl : Repair.Clique c a.1 (T.fiber a).toList := by
    intro x hx y hy ne
    let j := c.color x y
    have wx := T.memFiber.mp (mem_toList.mp hx)
    have wy := T.memFiber.mp (mem_toList.mp hy)
    by_contra bad
    have s : ¬ star (label a) j := fun h => bad (((slots a).2.1 j).mp h)
    have xb : x ∈ T.B j := by
      by_contra n; exact s (wx ▸ (T.outside j x).mpr n)
    have yb : y ∈ T.B j := by
      by_contra n; exact s (wy ▸ (T.outside j y).mpr n)
    exact T.separate j x xb y yb ⟨ne,rfl⟩ (by rw [wx,wy])
  exact avoid (Repair.cliqueCycle cl (nodup_toList _) (by omega) (by rw [length_toList]; omega))

def other := T.group 0 ∪ T.group 2 ∪ T.group 3

theorem fewOther (hk : 53 ≤ k) (eq : m = 8*k+1) : #T.other ≤ 32 := by
  obtain ⟨_,r,q,z⟩ := T.bounds hk eq
  unfold other
  exact (card_union_le ..).trans
    ((Nat.add_le_add_right (card_union_le ..) _).trans (by omega))

theorem fromSlot (x : Vertex m) (h : x ∉ T.other) : ∃ e : Slot, x ∈ T.fiber e := by
  have n := (mass (T.w x)).2.2.2
  simp [other,group] at h
  obtain ⟨e,p⟩ := oneSlot _ (by omega : nstar (T.w x) = 1)
  exact ⟨e,T.memFiber.mpr p.symm⟩

theorem substantial (hk : 53 ≤ k) (eq : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1)) : 2 < #T.heavy := by
  have cover : univ ⊆ T.other ∪ univ.biUnion T.fiber := by
    intro x _
    by_cases p : x ∈ T.other
    · exact mem_union_left _ p
    obtain ⟨e,he⟩ := T.fromSlot x p
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_univ _,he⟩)
  have le := ((card_le_card cover).trans (card_union_le ..)).trans
    (Nat.add_le_add (T.fewOther hk eq) card_biUnion_le)
  rw [card_univ,Fintype.card_fin] at le
  have pay (e : Slot) (_ : e ∈ univ) :
      3 * #(T.fiber e) ≤ k + if e ∈ T.heavy then 5*k else 0 := by
    have := T.fiberCap hk avoid e
    by_cases h : e ∈ T.heavy
    · rw [if_pos h];omega
    rw [if_neg h]
    simp [heavy] at h
    omega
  have all := sum_le_sum pay
  rw [← mul_sum,sum_add_distrib,sum_const,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,smul_eq_mul,smul_eq_mul,show #(univ : Finset Slot) = 12 by decide] at all
  by_contra! small
  have := Nat.mul_le_mul_right (5*k) small
  omega

theorem rowCost {x : Vertex m} {a b : Slot} (hx : x ∈ T.fiber a)
    (d : loss (label a) (label b) = 2) :
    #(T.fiber b)*2 ≤ T.row x := by
  have e : (∑ y ∈ T.fiber b, loss (T.w x) (T.w y)) = #(T.fiber b)*2 := by
    apply sum_const_nat
    intro y hy
    rw [T.memFiber.mp hx,T.memFiber.mp hy,d]
  rw [← e]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)


private theorem product (hk : 53 ≤ k) {u v : ℕ} (h : k < 3*u) (g : k < 3*v)
    (p : u*(v*2)+v*(u*2) ≤ 24*k+3) : False := by
  have d := Nat.mul_le_mul (show k+1 ≤ 3*u by omega) (show k+1 ≤ 3*v by omega)
  have f : 52*k+6 ≤ k*k := by
    have := Nat.mul_le_mul_right k hk
    omega
  rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc 3,
    Nat.mul_left_comm u 3] at d
  rw [← Nat.mul_assoc,← Nat.mul_assoc v,Nat.mul_comm v u] at p
  omega

theorem matching (hk : 53 ≤ k) (eq : m = 8*k+1)
    {a b : Slot} (ha : a ∈ T.heavy) (hb : b ∈ T.heavy) (ne : a ≠ b) :
    overlaps (label a) (label b) = false := by
  by_contra! h
  have meet : blocks a b = true := by simp [blocks,h,ne]
  obtain ⟨u,v⟩ := twoLoss a b meet
  have x := sum_le_sum (s:=T.fiber a) fun _ hx => T.rowCost hx u
  have y := sum_le_sum (s:=T.fiber b) fun _ hy => T.rowCost hy v
  rw [sum_const,smul_eq_mul] at x y
  have z := Nat.add_le_add x y
  rw [← sum_union (T.distinctFibers ne)] at z
  have total : (∑ s ∈ T.fiber a ∪ T.fiber b, T.row s) ≤ T.totalLoss :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  exact product hk (mem_filter.mp ha).2 (mem_filter.mp hb).2
    (z.trans (total.trans (T.bounds hk eq).1))

theorem fewExpensive (hk : 53 ≤ k) (eq : m = 8*k+1) : #T.expensive ≤ 36 := by
  have steps := sum_le_sum (s:=T.expensive) (f:=fun _ => 2*k+1) (g:=fun x => 3*T.row x)
    fun x hx => show 2*k+1 ≤ 3*T.row x from (mem_filter.mp hx).2
  rw [sum_const,smul_eq_mul,← mul_sum] at steps
  have bound : (∑ x ∈ T.expensive, T.row x) ≤ T.totalLoss :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  by_contra! bad
  have h := Nat.mul_le_mul_right (2*k+1) (show 37 ≤ #T.expensive by omega)
  have := (T.bounds hk eq).1
  omega

theorem expensiveIf {a b : Slot} {x : Vertex m} (hx : x ∈ T.fiber a)
    (hb : b ∈ T.heavy) (h : blocks a b = true) : x ∈ T.expensive := by
  have d := T.rowCost hx (twoLoss _ _ h).1
  have v : k < 3 * #(T.fiber b) := (mem_filter.mp hb).2
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

include T in
theorem impossible (hk : 53 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1)) :
    False := by
  obtain ⟨a,b,d,ha,hb,hd,ab,ad,bd⟩ := two_lt_card_iff.mp (T.substantial hk eq avoid)
  let F := T.other ∪ T.expensive
  have small : #F ≤ 68 := (card_union_le ..).trans
    (Nat.add_le_add (T.fewOther hk eq) (T.fewExpensive hk eq))
  have safe (x : Vertex m) (out : x ∉ F) :
      ∃ e : Slot, x ∈ T.fiber e ∧ barred a b d e = false := by
    have ax : x ∉ T.other := fun h => out (mem_union_left _ h)
    have bx : x ∉ T.expensive := fun h => out (mem_union_right _ h)
    obtain ⟨e,hx⟩ := T.fromSlot x ax
    have n (f : Slot) (h : f ∈ T.heavy) : blocks e f = false := by
      by_contra! pos; exact bx (T.expensiveIf hx h (by simpa using pos))
    exact ⟨e,hx,by simp [barred,n a ha,n b hb,n d hd]⟩
  rcases slotTest a b d (T.matching hk eq ha hb ab)
    (T.matching hk eq ha hd ad) (T.matching hk eq hb hd bd) with ⟨i,no⟩|only
  · have sub : univ \ T.B i ⊆ F := by
      intro x hx
      by_contra out
      obtain ⟨e,mx,safe'⟩ := safe x out
      have z := (T.outside i x).mpr (mem_sdiff.mp hx).2
      rw [T.memFiber.mp mx] at z
      exact Bool.false_ne_true (safe'.symm.trans (no _ (((slots e).2.1 _).mp z).symm))
    have := (T.floor i).trans ((card_le_card sub).trans small)
    omega
  · have sub : univ ⊆ F ∪ (T.fiber a ∪ T.fiber b ∪ T.fiber d) := by
      intro x _
      by_cases f : x ∈ F
      · exact mem_union_left _ f
      obtain ⟨e,hx,n⟩ := safe x f
      apply mem_union_right
      rcases only e with rfl|rfl|rfl|t
      · exact mem_union_left _ (mem_union_left _ hx)
      · exact mem_union_left _ (mem_union_right _ hx)
      · exact mem_union_right _ hx
      · exact False.elim (Bool.false_ne_true (n.symm.trans t))
    have z := T.fiberCap hk avoid
    have t := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add small
      ((card_union_le ..).trans (Nat.add_le_add
        ((card_union_le ..).trans (Nat.add_le_add (z a) (z b))) (z d)))))
    rw [card_univ,Fintype.card_fin] at t
    omega
end Pack


/-- The original three-colour bound for all odd n ≥ 107. -/
theorem ramsey_odd53 (n : ℕ) (hn : 107 ≤ n) (odd : n%2 = 1) :
    RamseyCycle n (4*n-3) := by
  intro c
  let k := n/2
  have hk : 53 ≤ k := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  obtain ⟨T⟩ := pack hk eq avoid
  exact T.impossible hk eq avoid

#print axioms Erdos556.OddAggregate.slotTest
#print axioms Erdos556.OddAggregate.Pack.matching
#print axioms Erdos556.OddAggregate.Pack.impossible
#print axioms Erdos556.OddAggregate.ramsey_odd53
end Erdos556.OddAggregate
