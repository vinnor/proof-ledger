import Erdos556.OddMid
namespace Erdos556.OddPan
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar OddLower OddMid
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}

/- Two chords with equal span p−12 and starts two steps apart
would shorten the ear by exactly two vertices. -/
omit [DecidableRel G.Adj] in
theorem crossed (e : Least G S D r p v) (hp : 31 ≤ p) (hr : r ≤ 16)
    {i : ℕ} (a : 6 ≤ i) (b : i ≤ 7) (left : G.Adj (v i) (v (p+i-12)))
    (right : G.Adj (v (i+2)) (v (p+(i+2)-12))) : False := by
  let f := fun t : ℕ => if t ≤ i then t
    else if t ≤ p+i-13 then p+2*i-11-t else t+2
  apply e.least (p-2) (by omega) (by omega) (v ∘ f)
  refine ⟨by simpa [f] using e.start,?_,?_,?_,?_⟩
  · have eq : f (p-2+1) = p+1 := by unfold f; split_ifs <;> omega
    simpa only [Function.comp_apply,eq] using e.stop
  · intro t lo hi
    exact e.internal _ (by unfold f;split_ifs <;> omega)
      (by unfold f;split_ifs <;> omega)
  · intro x y a1 a2 eq
    have b1 (u : ℕ) (hu : u ≤ p-2+1) : f u ≤ p+1 := by unfold f;split_ifs <;> omega
    have := e.inj _ _ (b1 x a1) (b1 y a2) eq
    unfold f at this
    split_ifs at this <;> omega
  intro t ht
  change G.Adj (v (f t)) (v (f (t+1)))
  by_cases l : t = i
  · rw [show f t = i by unfold f;split_ifs <;>omega,
        show f (t+1) = p+i-12 by unfold f;split_ifs <;>omega]
    exact left
  by_cases z : t = p+i-13
  · rw [show f t = i+2 by unfold f;split_ifs <;>omega,
        show f (t+1) = p+(i+2)-12 by unfold f;split_ifs <;>omega]
    exact right
  have h : f (t+1) = f t + 1 ∨ f t = f (t+1)+1 := by unfold f;split_ifs <;> omega
  rcases h with h|h
  · rw [h]; exact e.edge _ (by unfold f;split_ifs <;> omega)
  rw [h]; exact (e.edge _ (by unfold f at h ⊢;split_ifs at * <;> omega)).symm

def toll (b i : ℕ) := 2 + (if 14 ≤ i ∧ i ≤ 18 ∧ b = 14 then 0 else 1)
  + (i-19) + (b-1-i)

theorem position (e : Least G S D r p v) (hp : 31 ≤ p)
    {b : ℕ} (b14 : b = 14 ∨ b = 16) (hr : r ≤ b) (len : b+17 ≤ p)
    {i : ℕ} (lo : 6 ≤ i) (hi : i ≤ 25)
    {a c : ℕ} (ha : a = 6 ∨ a = 8) (hc : c = 7 ∨ c = 9)
    (ga : ¬ G.Adj (v a) (v (p+a-12))) (gc : ¬ G.Adj (v c) (v (p+c-12))) :
    d G D (v i) + d G ((Icc 1 p).image v) (v i)
      + (if i = a then 1 else 0) + (if i = c then 1 else 0) ≤ toll b i := by
  have core : d G D (v i) ≤ if 14 ≤ i ∧ i ≤ 18 ∧ b = 14 then 0 else 1 := by
    split
    · rename_i h
      apply Nat.le_zero.mpr
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨xd,adj⟩ := mem_filter.mp hx
      have l := firstContact e (by omega) (by omega) xd adj
      have g := lastContact e (by omega) (by omega) xd adj
      have := e.inj 0 (p+1) (by omega) le_rfl (l.symm.trans g)
      omega
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xd,a⟩ := mem_filter.mp hx
    obtain ⟨yd,b⟩ := mem_filter.mp hy
    by_cases h : r ≤ i
    · exact (firstContact e h (by omega) xd a).trans (firstContact e h (by omega) yd b).symm
    exact (lastContact e (by omega) (by omega) xd a).trans
      (lastContact e (by omega) (by omega) yd b).symm
  let J := ({i-1,i+1} : Finset ℕ) ∪ (Icc 1 (i-19) ∪ Icc (p+i+2-b) p)
  have span : N G ((Icc 1 p).image v) (v i) ⊆ J.image v := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    obtain ⟨jl,ju⟩ := mem_Icc.mp hj
    have ne : i ≠ j := fun h => b.ne (congrArg v h)
    have f : i+2 ≤ j → r ≤ p-j+i+1 → False := by
      intro ij le
      exact e.bypass (b:=0) (by omega) ju ij (by decide) (by omega) (v 0) (fun _ => b) (by simp)
    have g : j+2 ≤ i → r ≤ p-i+j+1 → False := by
      intro ji le
      exact e.bypass (b:=0) jl (by omega) ji (by decide) (by omega) (v 0) (fun _ => b.symm) (by simp)
    apply mem_image_of_mem
    simp only [J,mem_union,mem_insert,mem_singleton,mem_Icc]
    by_contra! bad
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact f (by omega) (by omega)
    exact g (by omega) (by omega)
  have sz : #J ≤ 2+(i-19)+(b-1-i) := by
    have nb : #({i-1,i+1} : Finset ℕ) ≤ 2 := by
      simp [show i-1 ≠ i+1 by omega]
    have z := (card_union_le ({i-1,i+1} : Finset ℕ) (Icc 1 (i-19) ∪ Icc (p+i+2-b) p)).trans
      (Nat.add_le_add nb (card_union_le ..))
    rw [Nat.card_Icc,Nat.card_Icc] at z
    unfold J;omega
  have le := (card_le_card span).trans (card_image_le (f:=v))
  have gain (u : i = a ∨ i = c) : #(N G ((Icc 1 p).image v) (v i)) < #J := by
    have key : p+i-12 ∈ J := by
      simp only [J,mem_union,mem_insert,mem_singleton,mem_Icc]
      omega
    have notadj : ¬ G.Adj (v i) (v (p+i-12)) := by rcases u with rfl|rfl;exact ga;exact gc
    have strict : N G ((Icc 1 p).image v) (v i) ⊂ J.image v :=
      ⟨span,fun t => notadj (mem_filter.mp (t (mem_image_of_mem _ key))).2⟩
    exact (card_lt_card strict).trans_le card_image_le
  unfold toll d at *
  split_ifs at core ⊢ <;> omega

theorem total14 : ∑ i ∈ Icc 6 25, toll 14 i = 104 := by decide +kernel
theorem total16 : ∑ i ∈ Icc 6 25, toll 16 i = 126 := by decide +kernel
theorem short14 (e : Least G S D r p v) (hk : 16 ≤ k) (hr : r ≤ 14 ∨ 20 ≤ k ∧ r ≤ 16)
    (sd : D ⊆ S) (count : #D+r = 2*k+1)
    (size : #S ≤ 8*k+1) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (full : 4*k+2 < #S → #(S.filter fun x => d G S x ≤ k) = 0) :
    p ≤ 2*k-2 := by
  by_contra! bad
  have hp : 31 ≤ p := by omega
  let I := Finset.Icc 6 25
  let T := I.image v
  have tiv : Set.InjOn v I := by
    intro i hi j hj eq
    obtain ⟨_,a⟩ := mem_Icc.mp hi
    obtain ⟨_,b⟩ := mem_Icc.mp hj
    exact e.inj _ _ (by omega) (by omega) eq
  have c : #T = 20 := by
    unfold T
    rw [card_image_of_injOn tiv]
    decide
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact (mem_sdiff.mp (e.internal i (by omega) (by omega))).1
  let Q := (Icc 1 p).image v
  let X := (S \ D) \ Q
  have qs : Q ⊆ S \ D := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact e.internal _ (mem_Icc.mp h).1 (mem_Icc.mp h).2
  have cq : #Q = p := by
    have inj : Set.InjOn v (Icc 1 p) := by
      intro i hi j hj eq
      exact e.inj _ _ ((mem_Icc.mp hi).2.trans (by omega))
        ((mem_Icc.mp hj).2.trans (by omega)) eq
    unfold Q;rw [card_image_of_injOn inj,Nat.card_Icc];omega
  have cx : #X+p+#D = #S := by
    have a := card_sdiff_add_card_eq_card sd
    have b := card_sdiff_add_card_eq_card qs
    unfold X;omega
  have near (x : V) (hx : x ∈ X) : d G T x ≤ 3 := by
    obtain ⟨xu,xq⟩ := mem_sdiff.mp hx
    have fresh (t : ℕ) (ht : t ≤ p+1) : x ≠ v t := by
      intro eq
      have out := (mem_sdiff.mp xu).2
      by_cases z : t = 0
      · subst t; exact out (eq.symm ▸ e.start)
      by_cases u : t = p+1
      · subst t; exact out (eq.symm ▸ e.stop)
      exact xq (mem_image.mpr ⟨t,mem_Icc.mpr ⟨by omega,by omega⟩,eq.symm⟩)
    let J := I.filter fun i => G.Adj x (v i)
    have eq : d G T x = #J := by
      unfold d N T
      rw [filter_image, card_image_of_injOn (tiv.mono (filter_subset ..))]
    rw [eq]
    by_cases ne : J.Nonempty
    · obtain ⟨i,hi,m⟩ := exists_min_image J id ne
      obtain ⟨ui,a⟩ := mem_filter.mp hi
      have wi := (mem_Icc.mp ui).1
      have span : J ⊆ {i,i+1,i+2} := by
        intro j hj
        have le : i ≤ j := m j hj
        obtain ⟨uj,b⟩ := mem_filter.mp hj
        have wj := (mem_Icc.mp uj).2
        have n : ¬ i+3 ≤ j := fun g => e.bypass (b:=1) (i:=i) (j:=j) (by omega) (by omega)
          g (by decide) (by omega) x (by simp) (fun _ => ⟨xu,fresh,a.symm,b⟩)
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card span).trans (by simp)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have outer := sum_le_sum near
  rw [sum_const,smul_eq_mul] at outer
  have eq : (∑ x ∈ T, d G X x) = ∑ x ∈ X, d G T x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G T X (fun _ => 1)
  have miss (i : ℕ) (lo : 6 ≤ i) (up : i ≤ 7) :
      ∃ u, (u = i ∨ u = i+2) ∧ ¬ G.Adj (v u) (v (p+u-12)) := by
    by_cases a : G.Adj (v i) (v (p+i-12))
    · exact ⟨i+2,Or.inr rfl,crossed e hp (by omega) lo up a⟩
    exact ⟨i,Or.inl rfl,a⟩
  obtain ⟨a,ha,ga⟩ := miss 6 (by decide) (by decide)
  obtain ⟨z,hz,gz⟩ := miss 7 (by decide) (by decide)
  let b := if r ≤ 14 then 14 else 16
  have hb : b = 14 ∨ b = 16 := by unfold b;split <;>omega
  have top : (∑ x ∈ T, d G S x) + 2 ≤ (∑ i ∈ I, toll b i) + ∑ x ∈ T, d G X x := by
    have point (i : ℕ) (hi : i ∈ I) :
        d G S (v i) + (if i=a then 1 else 0) + (if i=z then 1 else 0) ≤
          toll b i + d G X (v i) := by
      have v1 := position e hp hb (by unfold b;split <;>omega) (by unfold b;split <;>omega)
        (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 ha hz ga gz
      change d G D (v i) + d G Q (v i) + _ + _ ≤ toll b i at v1
      rw [split_d G sd,split_d G qs]
      unfold X;omega
    have s := sum_le_sum point
    simp only [sum_add_distrib,sum_ite_eq',show a ∈ I by rw [mem_Icc];omega,
      show z ∈ I by rw [mem_Icc];omega,if_true] at s
    unfold T
    rw [sum_image tiv,sum_image tiv]
    omega
  let R := T.filter fun x => k < d G S x
  have sizeR : 19 ≤ #R := by
    have le := (card_le_card (filter_subset_filter (fun x => d G S x ≤ k) sub)).trans weak
    have split := card_filter_add_card_filter_not (s:=T) (fun x => d G S x ≤ k)
    simp only [not_le] at split
    unfold R
    omega
  have lower : #R*(k+1) ≤ ∑ x ∈ T, d G S x := by
    calc
      _ = ∑ _ ∈ R, (k+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ R, d G S x := sum_le_sum (fun x hx => show k+1 ≤ d G S x from (mem_filter.mp hx).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
  have low := Nat.mul_le_mul_right (k+1) sizeR
  have fee : (∑ i ∈ I, toll b i) = 104 ∧ r ≤ 14 ∨
      (∑ i ∈ I, toll b i) = 126 ∧ 20 ≤ k ∧ r ≤ 16 := by
    unfold b
    split
    · exact Or.inl ⟨total14,by omega⟩
    exact Or.inr ⟨total16,by omega⟩
  by_cases big : 4*k+2 < #S
  · have rn : 20 ≤ #R := by
      have le := (card_le_card (filter_subset_filter (fun x => d G S x ≤ k) sub)).trans (full big).le
      have split := card_filter_add_card_filter_not (s:=T) (fun x => d G S x ≤ k)
      simp only [not_le] at split
      unfold R;omega
    have := Nat.mul_le_mul_right (k+1) rn
    omega
  omega

#print axioms Erdos556.OddPan.short14
end Erdos556.OddPan
