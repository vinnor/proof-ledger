import Erdos556.LevelsClosure

/-! Prescribed-end paths on a dense core. This proves the range needed from
Williamson, Panconnected graphs II, condition (1), without invoking a
literature theorem. The two removed endpoints each see strictly more
than half of the circular ordering of the remaining vertices. -/
namespace Erdos556.OddPaths

open SimpleGraph Finset Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {D : Finset V} {x y : V} {q : Nat}

theorem circular (hn : 2 ≤ #D) (hd : ∀ u ∈ D, #D ≤ 2 * d G D u) :
    Occurs G D #D := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < #D by omega)
  have loose : Loose G D D #D := by
    refine loose_of_prefix G [u] (by simp) (by simp) (by simp) hu hu ?_ rfl
    ext z; simp; grind
  by_cases long : 3 ≤ #D
  · refine close_loose G rfl (Subset.refl _) ?_ long loose
    intro a ha b hb _ _
    have h := hd a ha
    have h' := hd b hb
    exact Or.inl (by omega)
  obtain ⟨f,fi,fm,_⟩ := loose
  refine ⟨f,fi,fm,?_⟩
  intro i
  have h := hd (f i) (fm i)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(N G D (f i)) by change 0 < d G D (f i); omega)
  obtain ⟨vm,av⟩ := mem_filter.mp hv
  have ne : f i ≠ f (next i) := fun e => next_ne_self hn i (fi e).symm
  have eq : D = {f i,f (next i)} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (fm i) (singleton_subset_iff.mpr (fm _))) ?_
    rw [card_pair ne]
    omega
  rw [eq] at vm
  have := (mem_insert.mp vm).resolve_left av.ne.symm
  rw [← mem_singleton.mp this]
  exact av

omit [DecidableEq V] in
theorem hit [NeZero q] (hc : #D = q)
    {f : Fin q → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ D)
    (high : q < d G D x + d G D y) (r : Nat) :
    ∃ i, G.Adj x (f i) ∧ G.Adj y (f (i + Fin.ofNat q r)) := by
  by_contra no
  have h : (∑ i : Fin q, ((if G.Adj x (f (i + Fin.ofNat q 0)) then 1 else 0) +
      (if G.Adj y (f (i + Fin.ofNat q r)) then 1 else 0))) ≤ ∑ _ : Fin q, 1 := by
    refine sum_le_sum fun i _ => ?_
    have nn : ¬(G.Adj x (f i) ∧ G.Adj y (f (i + Fin.ofNat q r))) := fun e => no ⟨i,e⟩
    simp only [Fin.ofNat_zero,add_zero]
    split_ifs <;> first | decide | exact False.elim (nn (by constructor <;> assumption))
  rw [sum_add_distrib,← EvenCore.row G hc fi fm x 0,← EvenCore.row G hc fi fm y r] at h
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  omega

theorem drop_degree (x : V) (z : V) :
    d G D x ≤ d G (D.erase z) x + 1 := by
  have sub : N G D x ⊆ insert z (N G (D.erase z) x) := by
    intro w hw
    obtain ⟨wd,xw⟩ := mem_filter.mp hw
    by_cases e : w = z
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨e,wd⟩,xw⟩))
  exact (card_le_card sub).trans (card_insert_le ..)

theorem own_drop (x : V) : d G (D.erase x) x = d G D x := by
  unfold d
  congr 1
  ext w
  simp only [N,mem_filter,mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩

theorem williamson (δ : ∀ u ∈ D, #D + 2 ≤ 2 * d G D u) (hx : x ∈ D) (hy : y ∈ D)
    (ne : x ≠ y) (lo : 3 ≤ q) (hi : q ≤ #D) :
    ∃ f : Fin q → V, Function.Injective f ∧ (∀ i, f i ∈ D) ∧
      f ⟨0,by omega⟩ = x ∧ f ⟨q-1,by omega⟩ = y ∧
      ∀ i j : Fin q, i.val + 1 = j.val → G.Adj (f i) (f j) := by
  let C := (D.erase x).erase y
  have cx : x ∉ C := by simp [C]
  have cy : y ∉ C := by simp [C]
  have cd : C ⊆ D := (erase_subset ..).trans (erase_subset ..)
  have sy : y ∈ D.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  have cs : #C + 2 = #D := by
    unfold C;rw [card_erase_of_mem sy,card_erase_of_mem hx];omega
  have low : 2 ≤ #C := by
    have h := δ x hx
    have u : d G D x ≤ #(D.erase x) := by rw [← own_drop G x]; exact card_le_card (filter_subset ..)
    rw [card_erase_of_mem hx] at u
    omega
  have hd : ∀ u ∈ C, #C ≤ 2 * d G C u := by
    intro u hu
    have a := δ u (cd hu)
    have b := drop_degree G (D:=D) u x
    have e := drop_degree G (D:=D.erase x) u y
    unfold C at cs ⊢; omega
  have many : #C < d G C x + d G C y := by
    have a := δ x hx
    have b := δ y hy
    have e := drop_degree G (D:=D.erase x) x y
    rw [own_drop G x] at e
    have f := drop_degree G (D:=D) y x
    unfold C at cs ⊢; rw [own_drop G y]
    omega
  have : NeZero #C := ⟨by omega⟩
  obtain ⟨v,vi,vm,va⟩ := circular G low hd
  obtain ⟨i,ix,iy⟩ := hit G rfl vi vm many (q-3)
  let r := fun j : Nat => v (i + Fin.ofNat #C j)
  let w := fun j : Nat => if j = 0 then x else if j = q-1 then y else r (j-1)
  have outx (j) : r j ≠ x := fun h => cx (h ▸ (show r j ∈ C from vm _))
  have outy (j) : r j ≠ y := fun h => cy (h ▸ (show r j ∈ C from vm _))
  refine ⟨fun j => w j.val,?_,?_,by simp [w],by simp [w,show q-1≠0 by omega],?_⟩
  · intro j k e
    change w j.val = w k.val at e
    apply Fin.ext
    unfold w at e
    split_ifs at e
    · omega
    · exact False.elim (ne e)
    · exact False.elim (outx _ e.symm)
    · exact False.elim (ne e.symm)
    · omega
    · exact False.elim (outy _ e.symm)
    · exact False.elim (outx _ e)
    · exact False.elim (outy _ e)
    have h := congrArg Fin.val (add_left_cancel (vi e))
    change (j.val-1)%#C = (k.val-1)%#C at h
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
    omega
  · intro j
    change w j.val ∈ D
    unfold w
    split_ifs <;> first | exact hx | exact hy | exact cd (vm _)
  · intro j k e
    change G.Adj (w j.val) (w k.val)
    by_cases h : j.val = 0
    · have k1 : k.val = 1 := by omega
      simpa [w,r,h,k1,show 1 ≠ q-1 by omega] using ix
    by_cases h' : k.val = q-1
    · have hj : j.val-1 = q-3 := by omega
      simpa [w,r,h,show j.val ≠ q-1 by omega,show k.val ≠ 0 by omega,h',hj,
        show q-1 ≠ 0 by omega] using iy.symm
    have a := va (i + Fin.ofNat #C (j.val-1))
    rw [next_eq_add_one low,add_assoc,← EvenCore.ofSucc low,show j.val-1+1=k.val-1 by omega] at a
    simpa [w,r,h,h',show j.val ≠ q-1 by omega,show k.val ≠ 0 by omega] using a

end Erdos556.OddPaths
#print axioms Erdos556.OddPaths.circular
#print axioms Erdos556.OddPaths.williamson
