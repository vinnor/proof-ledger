import Erdos556.ColourCount
import Erdos556.TriangleNormalize
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Single-colour normalization for the finite C₅ problem on 17 vertices. -/
namespace Erdos556.FiveDense
open Finset SimpleGraph

abbrev V := Vertex 17
abbrev P := Equiv.Perm V

/-- Row i is lexicographically at least row j on deleting columns i and j. -/
def RowOrder (c : Coloring 17) (r : Color) : Prop :=
  ∀ (i j k : V), 0 < i → i < j → k ≠ i → k ≠ j →
    (∀ a : V, a < k → a ≠ i → a ≠ j → (c.color i a = r ↔ c.color j a = r)) →
    c.color j k = r → c.color i k = r

def Normal (c : Coloring 17) (r : Color) : Prop :=
  46 ≤ #((c.colourGraph r).edgeFinset) ∧
  (∀ i : V, 0 < i → i.val ≤ 6 → c.color 0 i = r) ∧ RowOrder c r

/-- Maximize a finite sequence of truth values, starting at the left. -/
private theorem maxPrefix {α : Type} (eligible : α → Prop) (start : ∃ x, eligible x)
    (f : α → Nat → Prop) (n : Nat) :
    ∃ p, eligible p ∧ ∀ k < n, ∀ q, eligible q →
      (∀ j < k, f p j ↔ f q j) → f q k → f p k := by
  classical
  induction n with
  | zero =>
    obtain ⟨p,hp⟩ := start
    exact ⟨p,hp,by simp⟩
  | succ n ih =>
    obtain ⟨p,hp,top⟩ := ih
    by_cases best : ∃ q, eligible q ∧ (∀ j < n, f p j ↔ f q j) ∧ f q n
    · obtain ⟨q,hq,eq,t⟩ := best
      refine ⟨q,hq,?_⟩
      intro k hk u hu same bit
      by_cases kn : k = n
      · exact kn.symm ▸ t
      have lt : k < n := by omega
      exact (eq k lt).mp (top k lt u hu
        (fun j hj => (eq j (by omega)).trans (same j hj)) bit)
    · refine ⟨p,hp,?_⟩
      intro k hk u hu same bit
      by_cases kn : k = n
      · subst k; exact False.elim (best ⟨u,hu,same,bit⟩)
      exact top k (by omega) u hu same bit

private def coord (x y : V) := 17*x.val + y.val

/-- Maximize the red upper triangle among permutations taking 0 to v. -/
private theorem maxMatrix (c : Coloring 17) (r : Color) (v : V) :
    ∃ p : P, p 0 = v ∧ ∀ x y : V, x < y → ∀ q : P, q 0 = v →
      (∀ i j : V, i < j → coord i j < coord x y →
        (c.color (p i) (p j) = r ↔ c.color (q i) (q j) = r)) →
      c.color (q x) (q y) = r → c.color (p x) (p y) = r := by
  let f (p : P) (k : Nat) := ∃ x y : V, x < y ∧ coord x y = k ∧ c.color (p x) (p y) = r
  obtain ⟨p,hp,top⟩ := maxPrefix (fun p : P => p 0 = v)
    ⟨Equiv.swap 0 v,Equiv.swap_apply_left _ _⟩ f 289
  refine ⟨p,hp,?_⟩
  intro x y xy q hq same red
  obtain ⟨i,j,_,eq,ij⟩ := top (coord x y) (by unfold coord; omega) q hq (by
    intro k lt
    constructor
    · rintro ⟨i,j,ij,e,bit⟩
      exact ⟨i,j,ij,e,(same i j ij (e ▸ lt)).mp bit⟩
    · rintro ⟨i,j,ij,e,bit⟩
      exact ⟨i,j,ij,e,(same i j ij (e ▸ lt)).mpr bit⟩) ⟨x,y,xy,rfl,red⟩
  unfold coord at eq
  have ix : i = x := Fin.ext (by omega)
  have jy : j = y := Fin.ext (by omega)
  rwa [ix,jy] at ij

private theorem maxRows (c : Coloring 17) (r : Color) (v : V) :
    ∃ p : P, p 0 = v ∧ RowOrder (Triangle.relabel c p (Equiv.refl _)) r := by
  obtain ⟨p,hp,top⟩ := maxMatrix c r v
  refine ⟨p,hp,?_⟩
  intro i j k hi ij ki kj pref red
  let d := Triangle.relabel c p (Equiv.refl _)
  let s := Equiv.swap i j
  let q := s.trans p
  have qs : q 0 = v := by
    change p (Equiv.swap i j 0) = v
    rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt hi) (ne_of_lt (hi.trans ij)),hp]
  have si : s i = j := Equiv.swap_apply_left _ _
  have sj : s j = i := Equiv.swap_apply_right _ _
  have fix (a : V) (ai : a ≠ i) (aj : a ≠ j) : s a = a :=
    Equiv.swap_apply_of_ne_of_ne ai aj
  have prev (a b : V) (ab : a < b)
      (earlier : coord a b < coord (min i k) (max i k)) :
      d.color a b = r ↔ d.color (s a) (s b) = r := by
    unfold coord at earlier
    have lab : a.val < b.val := ab
    have lij : i.val < j.val := ij
    have ordval : ((min i k).val = i.val ∧ (max i k).val = k.val ∧ i.val ≤ k.val) ∨
        ((min i k).val = k.val ∧ (max i k).val = i.val ∧ k.val ≤ i.val) := by
      rcases le_total i k with h|h
      · exact .inl ⟨congrArg Fin.val (min_eq_left h),congrArg Fin.val (max_eq_right h),h⟩
      · exact .inr ⟨congrArg Fin.val (min_eq_right h),congrArg Fin.val (max_eq_left h),h⟩
    by_cases ai : a = i
    · subst a
      by_cases bj : b = j
      · rw [bj,si,sj,d.symmetric]
      rw [si,fix b (ne_of_gt ab) bj]
      exact pref b (by change b.val < k.val; omega) (ne_of_gt ab) bj
    by_cases aj : a = j
    · subst a; omega
    rw [fix a ai aj]
    by_cases bi : b = i
    · subst b
      rw [si,d.symmetric a i,d.symmetric a j]
      exact pref a (by change a.val < k.val; omega) ai aj
    by_cases bj : b = j
    · subst b
      rw [sj,d.symmetric a j,d.symmetric a i]
      exact (pref a (by change a.val < k.val; omega) ai aj).symm
    rw [fix b bi bj]
  have strict : min i k < max i k := by
    rcases lt_or_gt_of_ne ki with h|h
    · rw [min_eq_right h.le,max_eq_left h.le]; exact h
    · rw [min_eq_left h.le,max_eq_right h.le]; exact h
  have go := top (min i k) (max i k) strict q qs prev
  change d.color (s (min i k)) (s (max i k)) = r →
    d.color (min i k) (max i k) = r at go
  change d.color i k = r
  by_cases lt : i < k
  · rw [min_eq_left lt.le,max_eq_right lt.le,si,fix k ki kj] at go
    exact go red
  · have le := le_of_not_gt lt
    rw [min_eq_right le,max_eq_left le,si,fix k ki kj,d.symmetric k j,d.symmetric k i] at go
    exact go red


private theorem relabel_edges (c : Coloring 17) (r : Color) (p : P) :
    #(((Triangle.relabel c p (Equiv.refl _)).colourGraph r).edgeFinset) =
    #((c.colourGraph r).edgeFinset) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [two_mul_card_edgeFinset,two_mul_card_edgeFinset]
  apply card_equiv (p.prodCongr p)
  rintro ⟨x,y⟩
  simp only [mem_filter,mem_univ,true_and]
  change (x ≠ y ∧ c.color (p x) (p y) = r) ↔ (p x ≠ p y ∧ c.color (p x) (p y) = r)
  simp

private theorem relabel_degree (c : Coloring 17) (r : Color) (p : P) :
    ((Triangle.relabel c p (Equiv.refl _)).colourGraph r).degree 0 =
      (c.colourGraph r).degree (p 0) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  apply card_equiv p
  intro x
  rw [mem_neighborFinset,mem_neighborFinset]
  change (0 ≠ x ∧ c.color (p 0) (p x) = r) ↔ (p 0 ≠ p x ∧ c.color (p 0) (p x) = r)
  simp

/-- Normalize a densest colour without strengthening the original problem. -/
theorem normalize (c : Coloring 17) :
    ∃ (p : P) (r : Color), Normal (Triangle.relabel c p (Equiv.refl _)) r := by
  obtain ⟨r,high⟩ := exists_colour_above c (B := 45) (by decide)
  have pick : ∃ v, 6 ≤ (c.colourGraph r).degree v := by
    by_contra! none
    have le : (∑ x, (c.colourGraph r).degree x) ≤ ∑ _ : V, 5 :=
      sum_le_sum fun x _ => Nat.le_of_lt_succ (none x)
    rw [sum_degrees_eq_twice_card_edges, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at le
    omega
  obtain ⟨v,hv⟩ := pick
  obtain ⟨p,hp,rows⟩ := maxRows c r v
  let d := Triangle.relabel c p (Equiv.refl _)
  have h0 : 6 ≤ (d.colourGraph r).degree 0 := by rw [relabel_degree,hp]; exact hv
  refine ⟨p,r,?_,?_,rows⟩
  · rw [relabel_edges]; exact high
  intro i pos le
  change d.color 0 i = r
  by_contra no
  have sub : (d.colourGraph r).neighborFinset 0 ⊆
      (univ : Finset V).filter (fun j => 0 < j ∧ j.val < 6) := by
    intro j hj
    have adj : (0 : V) ≠ j ∧ d.color 0 j = r :=
      ((d.colourGraph r).mem_neighborFinset 0 j).mp hj
    have pj : 0 < j := lt_of_le_of_ne (Fin.zero_le _) adj.1
    have small : j < i := by
      rcases lt_trichotomy j i with lt|eq|gt
      · exact lt
      · subst j; exact (no adj.2).elim
      · apply False.elim
        apply no
        rw [d.symmetric]
        exact rows i j 0 pos gt (ne_of_lt pos) (ne_of_lt pj)
          (fun a ha => ((not_lt_of_ge (Fin.zero_le a)) ha).elim) ((d.symmetric _ _).trans adj.2)
    exact mem_filter.mpr ⟨mem_univ _,pj,Nat.lt_of_lt_of_le small le⟩
  have bound := card_le_card sub
  rw [card_neighborFinset_eq_degree] at bound
  have five : #((univ : Finset V).filter (fun j => 0 < j ∧ j.val < 6)) = 5 := by decide
  exact (show ¬ 6 ≤ 5 by decide) (h0.trans (bound.trans five.le))

theorem suffice_normal (h : ∀ c : Coloring 17, ∀ r : Color, Normal c r → HasMonoCycle c 5) :
    RamseyCycle 5 17 := by
  intro c
  obtain ⟨p,r,hp⟩ := normalize c
  exact (Triangle.relabel_cycle_iff c p (Equiv.refl _)).mp (h _ r hp)

#print axioms normalize
#print axioms suffice_normal
end Erdos556.FiveDense
