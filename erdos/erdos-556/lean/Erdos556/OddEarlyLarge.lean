import Erdos556.OddBlock

/-! Truncated optimization for early odd orders.

Rather than require long paths in a strict core with fewer than eight
outsiders, maximize over bipartite sets with at least eight outsiders.
The global consequence of a zero maximum is an averaged edge bound.
There is no assertion that any larger set has nonpositive surplus. -/
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral OddBlock

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} {k : ℕ}

def SmallCap (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) (S : Finset V) :=
  ∀ T ⊆ S, #T ≤ 8*k-7 → ¬OddIn G T → edges G T ≤ k*#T

omit [DecidableEq V] in
theorem SmallCap.mono (cap : SmallCap G k S) (sub : T ⊆ S) : SmallCap G k T :=
  fun U h => cap U (h.trans sub)

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem keeps (h : ¬OddIn G S) (sub : T ⊆ S) : ¬OddIn G T := by
  rintro ⟨n,hn,odd,f,fi,fm,fe⟩
  exact h ⟨n,hn,odd,f,fi,fun i => sub (fm i),fe⟩

theorem bestShort (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype V] (k : ℕ) :
    ∃ B, ¬OddIn G B ∧ strict G k B ∧ (B = ∅ ∨ 4*k < #B) ∧ #B ≤ 8*k-7 ∧
      ∀ R : Finset V, #R ≤ 8*k-7 → ¬OddIn G R →
        edges G R + k * #B ≤ edges G B + k * #R := by
  classical
  let F := univ.filter fun T : Finset V => #T ≤ 8*k-7 ∧ ¬OddIn G T
  let f := fun T => (edges G T : ℤ) - ↑(k * #T)
  have nil : (∅ : Finset V) ∈ F :=
    mem_filter.mpr ⟨mem_univ _,by simp,fun h => by have := odd_size G h; simp at this⟩
  obtain ⟨A,ha,max⟩ := exists_max_image F f ⟨_,nil⟩
  obtain ⟨B,bs,st,ge⟩ := optimize G A k
  have free := keeps (mem_filter.mp ha).2.2 bs
  have small := (card_le_card bs).trans (mem_filter.mp ha).2.1
  have best (R : Finset V) (sz : #R ≤ 8*k-7) (h : ¬OddIn G R) :
      edges G R + k * #B ≤ edges G B + k * #R := by
    have q := max R (mem_filter.mpr ⟨mem_univ _,sz,h⟩)
    unfold f at q;omega
  refine ⟨B,free,st,?_,small,best⟩
  by_cases z : B = ∅
  · exact Or.inl z
  right
  have p := st ∅ (empty_ssubset.mpr (nonempty_iff_ne_empty.mpr z))
  rw [card_empty,Nat.mul_zero] at p
  have t := mantel G free
  by_contra! low
  have u := Nat.mul_le_mul_right (#B) low
  rw [Nat.mul_assoc] at u
  omega

private theorem eraseAverage (pos : 0 < #S) (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ z ∈ S, (#S-2)*edges G S ≤ #S*edges G (S.erase z) := by
  obtain ⟨z,hz,low⟩ := exists_min_image S (d G S) (card_pos.mp pos)
  have lim : ∑ _ ∈ S, d G S z ≤ ∑ x ∈ S, d G S x := sum_le_sum low
  rw [sum_const,smul_eq_mul,hand] at lim
  have e := split_edges G (singleton_subset_iff.mpr hz)
  have one : edges G {z}=0 := by simpa [pairs] using bound_edges G {z}
  rw [sdiff_singleton_eq_erase,one,sum_singleton,OddPaths.own_drop,Nat.add_zero] at e
  have c := congrArg (fun n => #S*n) e
  rw [Nat.mul_add] at c
  refine ⟨z,hz,?_⟩
  rw [Nat.sub_mul]
  omega

private theorem ratio (lo : 5 ≤ k) (size : 8*k-7 ≤ #S)
    (cap : SmallCap G k S) (b : ¬OddIn G S) :
    edges G S * (8*k-8) ≤ k*#S*(#S-1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : #S ≤ 8*k-7
    · rw [show 8*k-8 = #S-1 by omega]
      exact Nat.mul_le_mul_right _ (cap _ Subset.rfl small b)
    obtain ⟨z,hz,best⟩ := eraseAverage (S:=S) (by omega) G
    have s := erase_subset z S
    have r := ih _ (erase_ssubset hz) (by rw [card_erase_of_mem hz];omega)
      (cap.mono s) (keeps b s)
    rw [card_erase_of_mem hz,Nat.sub_sub] at r
    have a := Nat.mul_le_mul_right (8*k-8) best
    rw [Nat.mul_assoc,Nat.mul_assoc] at a
    have h := a.trans (Nat.mul_le_mul_left #S r)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < #S-2 by omega)
    refine h.trans_eq ?_
    ac_rfl

theorem average (lo : 5 ≤ k) (_hi : k ≤ 7) (_size : #S ≤ 8*k+1)
    (big : 8*k-7 < #S) (cap : SmallCap G k S) (b : ¬OddIn G S) :
    edges G S ≤ k*#S*(#S-1)/(8*k-8) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (ratio lo big.le cap b)

#print axioms Erdos556.OddEarly.bestShort
#print axioms Erdos556.OddEarly.average
end Erdos556.OddEarly
