import Erdos556.OddGeneral

/-! Finite-order odd supports. We work with actual cycles on an arbitrary
induced vertex set S, and never infer a long odd cycle merely from an odd
walk. -/
namespace Erdos556.OddFinite
open Finset SimpleGraph Six Levels EvenCore OddGeneral
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S C : Finset V} {l s k t : ℕ}

section Ring
variable [NeZero l] {f : Fin l → V}

private def posns (f : Fin l → V) (x : V) (a : Fin l) :=
  (range l).filter fun i => G.Adj x (f (a + Fin.ofNat l i))

private theorem pos_count (hC : #C = l)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (x : V) (a : Fin l) : #(posns G f x a) = d G C x := by
  let v := fun i => f (a + Fin.ofNat l i)
  have inj : Set.InjOn v (range l) := by
    intro i hi j hj e
    have h := congrArg Fin.val (add_left_cancel (fi e))
    change i%l = j%l at h
    simpa only [Nat.mod_eq_of_lt (mem_range.mp hi), Nat.mod_eq_of_lt (mem_range.mp hj)] using h
  have eq : C = (range l).image v := by
    symm
    apply eq_of_subset_of_card_le
    · intro y hy; obtain ⟨i,_,rfl⟩ := mem_image.mp hy; exact fm _
    · rw [card_image_of_injOn inj,card_range,hC]
  unfold d N
  rw [eq,filter_image,card_image_of_injOn (inj.mono (filter_subset _ _))]
  rfl

omit [DecidableRel G.Adj] [DecidableEq V] in
private theorem flow (hl : 2 ≤ l)
    (fe : ∀ i, G.Adj (f i) (f (next i))) (a : Fin l) (j : ℕ) :
    G.Adj (f (a + Fin.ofNat l j)) (f (a + Fin.ofNat l (j+1))) := by
  rw [ofSucc hl,← add_assoc,← next_eq_add_one hl]
  exact fe _

omit [DecidableRel G.Adj] [DecidableEq V] in
private theorem chord (hl : 2 ≤ l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) {a : Fin l} {j : ℕ} (hj : j < l)
    (e : G.Adj (f a) (f (a + Fin.ofNat l j))) : Occurs G S (j+1) := by
  refine occurs_nat G (w:=fun i => f (a + Fin.ofNat l i))
    (fun _ _ => sub (fm _)) ?_ (fun i _ => flow G hl fe a i) ?_
  · intro i q hi hq eq
    have h := congrArg Fin.val (add_left_cancel (fi eq))
    change i%l = q%l at h
    simpa only [Nat.mod_eq_of_lt (show i < l by omega), Nat.mod_eq_of_lt (show q < l by omega)] using h
  · simpa using e.symm

omit [DecidableRel G.Adj] in
private theorem through (hl : 2 ≤ l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) {a : Fin l} {j : ℕ} (hj : j < l)
    {x : V} (hx : x ∈ S \ C) (e : G.Adj x (f a))
    (z : G.Adj x (f (a + Fin.ofNat l j))) : Occurs G S (j+2) := by
  let w := fun i : ℕ => if i = j+1 then x else f (a + Fin.ofNat l i)
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i hi
    unfold w; split
    · exact (mem_sdiff.mp hx).1
    · exact sub (fm _)
  · intro i q hi hq eq
    have sep (t : Fin l) : x ≠ f t := fun h => (mem_sdiff.mp hx).2 (h.symm ▸ fm _)
    unfold w at eq
    split_ifs at eq
    · omega
    · exact False.elim (sep _ eq)
    · exact False.elim (sep _ eq.symm)
    · have h := congrArg Fin.val (add_left_cancel (fi eq))
      change i%l = q%l at h
      simpa only [Nat.mod_eq_of_lt (show i < l by omega), Nat.mod_eq_of_lt (show q < l by omega)] using h
  · intro i hi
    by_cases h : i = j
    · subst i; simpa [w] using z.symm
    · simpa [w,h,show i ≠ j+1 by omega] using flow G hl fe a i
  · simp [w,e]

omit [DecidableRel G.Adj] [DecidableEq V] in
private theorem wrap (a : Fin l) {i : ℕ} (h : i ≤ l) :
    a + Fin.ofNat l i + Fin.ofNat l (l-i) = a := by
  rw [add_assoc,← ofAdd,Nat.add_sub_of_le h]
  simp

/-- In a shortest odd cycle of length at least s, each chord cuts off
a short even arc, while the two cycle neighbours cost two more. -/
theorem chordBound (hs : 5 ≤ s) (so : s%2 = 1) (hl : s ≤ l) (lo : l%2 = 1)
    (hC : #C = l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ j, s ≤ j → j < l → j%2 = 1 → ¬ Occurs G S j)
    (a : Fin l) : d G C (f a) ≤ s-1 := by
  let L := (range ((s-1)/2)).image fun j => if j = 0 then l-1 else 2*j
  let R := L.image fun j => l-j
  have lc : #L ≤ (s-1)/2 := card_image_le.trans (by rw [card_range])
  have rc : #R ≤ #L := card_image_le
  have cap (b : Fin l) (j : ℕ) (hj : j < l) (even : j%2 = 0)
      (e : G.Adj (f b) (f (b + Fin.ofNat l j))) : j ∈ L := by
    by_cases edge : j = l-1
    · exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp [edge]⟩
    have small : j+1 < s := by
      by_contra! bad
      exact minimal (j+1) bad (by omega) (by omega) (chord G (by omega) sub fi fm fe hj e)
    have pos : j ≠ 0 := by intro eq; subst j; simp at e
    exact mem_image.mpr ⟨j/2,mem_range.mpr (by omega),by split <;> omega⟩
  rw [← pos_count G hC fi fm _ a]
  have le : posns G f (f a) a ⊆ L ∪ R := by
    intro j hj
    obtain ⟨h,e⟩ := mem_filter.mp hj
    have small := mem_range.mp h
    have pos : j ≠ 0 := by intro eq; subst j; simp at e
    by_cases ev : j%2 = 0
    · exact mem_union_left _ (cap a j small ev e)
    · apply mem_union_right
      refine mem_image.mpr ⟨l-j,cap (a + Fin.ofNat l j) _ (by omega) (by omega) ?_,by omega⟩
      rw [wrap a small.le]
      exact e.symm
  exact (card_le_card le).trans ((card_union_le L R).trans (by omega))

/-- Any two contacts through one exterior vertex rule out both directed
even differences from 4 through l+2-s. -/
theorem spacing (hs : 5 ≤ s) (hl : s ≤ l) (lo : l%2 = 1)
    (sub : C ⊆ S) (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ j, s ≤ j → j < l → j%2 = 1 → ¬ Occurs G S j)
    {x : V} (hx : x ∈ S \ C) {a : Fin l} {i j : ℕ}
    (hi : i ∈ posns G f x a) (hj : j ∈ posns G f x a) (lt : i < j) :
    ((j-i)%2 = 0 → j-i < 4 ∨ l+2-s < j-i) ∧
    ((l-(j-i))%2 = 0 → l-(j-i) < 4 ∨ l+2-s < l-(j-i)) := by
  obtain ⟨pi,ei⟩ := mem_filter.mp hi
  obtain ⟨pj,ej⟩ := mem_filter.mp hj
  have lim := mem_range.mp pj
  have sum : a + Fin.ofNat l i + Fin.ofNat l (j-i) = a + Fin.ofNat l j := by
    rw [add_assoc,← ofAdd, Nat.add_sub_of_le lt.le]
  constructor
  · intro ev
    by_contra! bad
    apply minimal (l-(j-i)+2) (by omega) (by omega) (by omega)
    apply through G (by omega) sub fi fm fe (by omega) hx ej
    rw [← sum,wrap _ (by omega)]
    exact ei
  · intro ev
    by_contra! bad
    apply minimal (j-i+2) (by omega) (by omega) (by omega)
    apply through G (by omega) sub fi fm fe (by omega) hx ei
    rw [sum]
    exact ej

/-- Recenter on an arbitrary contact. All contacts lie within s-4
steps on either side, and each parity class contains at most two. -/
theorem outsideFour (hs : 9 ≤ s) (so : s%2 = 1) (hl : 3*s ≤ l+10) (lo : l%2 = 1)
    (hC : #C = l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (minimal : ∀ j, s ≤ j → j < l → j%2 = 1 → ¬ Occurs G S j)
    {x : V} (hx : x ∈ S \ C) : d G C x ≤ 4 := by
  by_cases h : ∃ i, G.Adj x (f i)
  case neg =>
    rw [← pos_count G hC fi fm x 0]
    have e : posns G f x 0 = ∅ := eq_empty_of_forall_notMem
      fun _ hm => h ⟨_,(mem_filter.mp hm).2⟩
    simp [e]
  obtain ⟨i,e⟩ := h
  let a := i - Fin.ofNat l (s-4)
  let P := posns G f x a
  have center : s-4 ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [a] using e⟩
  have gap {p q : ℕ} := spacing G (by omega) (by omega) lo sub fi fm fe minimal hx (a:=a) (i:=p) (j:=q)
  have window (j : ℕ) (hj : j ∈ P) : j ≤ 2*(s-4) := by
    have jl := mem_range.mp (mem_filter.mp hj).1
    by_contra! bad
    have ci : s-4 < j := by omega
    obtain ⟨p,q⟩ := gap center hj ci
    have a1 : s-3 ≤ j-(s-4) := by omega
    have a2 : s-3 ≤ l-(j-(s-4)) := by omega
    by_cases ev : (j-(s-4))%2 = 0
    · have := p ev; omega
    have := q (by omega)
    omega
  have parity (r : ℕ) : #(P.filter fun j => j%2 = r) ≤ 2 := by
    let Q := P.filter fun j => j%2 = r
    by_cases q : Q.Nonempty
    · obtain ⟨v,hv,low⟩ := exists_min_image Q id q
      obtain ⟨vp,vr⟩ := mem_filter.mp hv
      have subq : Q ⊆ {v,v+2} := by
        intro j hj
        have vj : v ≤ j := low j hj
        obtain ⟨jp,jr⟩ := mem_filter.mp hj
        by_cases eq : v = j
        · simp [eq]
        have bound := window j jp
        have := gap vp jp (by omega)
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card subq).trans (by simp)
    · change #Q ≤ 2; simp [not_nonempty_iff_eq_empty.mp q]
  rw [← pos_count G hC fi fm x a]
  have split : P ⊆ (P.filter fun j => j%2 = 0) ∪ (P.filter fun j => j%2 = 1) := by
    intro j hj
    simp [hj]; omega
  exact (card_le_card split).trans ((card_union_le _ _).trans (by
    have := parity 0
    have := parity 1
    omega))
end Ring

/-- Exact short-odd-seed implication before specializing parameters.
The assumed long cycle is genuine; it is not replaced by a nonbipartite
walk. If the first odd cycle has order above target, it must pass the
integer budget below. -/
theorem seedBudget (hs : 9 ≤ s) (so : s%2 = 1) (hl : 3*s ≤ l+10)
    (lo : l%2 = 1) (ht : t < l) (block : blockStrict G k t S)
    (cycle : Occurs G S l)
    (minimal : ∀ j, s ≤ j → j < l → j%2 = 1 → ¬ Occurs G S j) :
    2*(k*l) < l*(s-1) + 8*(#S-l) + 2*(k*t) := by
  let _ : NeZero l := ⟨by omega⟩
  obtain ⟨f,fi,fm,fe⟩ := cycle
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have inn (i : Fin l) : f i ∈ C := mem_image_of_mem _ (mem_univ _)
  have e : 2 * edges G C ≤ l * (s-1) := by
    rw [← hand]
    calc
      _ ≤ ∑ _ ∈ C, (s-1) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact chordBound G (by omega) so (by omega) lo hC sub fi inn fe minimal i
      _ = _ := by rw [sum_const,hC,smul_eq_mul]
  have a : OddGeneral.contacts G C (S \ C) ≤ (#S-l)*4 := by
    unfold OddGeneral.contacts
    calc
      _ ≤ ∑ _ ∈ S \ C, 4 := sum_le_sum fun _ hx =>
        outsideFour G hs so hl lo hC sub fi inn fe minimal hx
      _ = _ := by rw [sum_const,card_sdiff_of_subset sub,hC,smul_eq_mul]
  have h := (demands G block sub (by omega)).1
  rw [hC] at h
  omega

/-- The PAN and PAN20 seed at every k≥20, even with one attachment.
No short-order extremal result is hidden in the hypotheses. -/
theorem seed17 (hk : 20 ≤ k) (sz : #S ≤ 8*k+1) (ht : t ≤ 1)
    (block : blockStrict G k t S)
    (long : ∃ j, 17 ≤ j ∧ j%2 = 1 ∧ Occurs G S j)
    (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, 17 ≤ l ∧ l+2 ≤ 2*k+1 ∧ l%2 = 1 ∧ Occurs G S l ∧ ¬ Occurs G S (l+2) := by
  classical
  let P := fun j => 17 ≤ j ∧ j%2 = 1 ∧ Occurs G S j
  let l := Nat.find (show ∃ j, P j from long)
  have p : P l := Nat.find_spec long
  obtain ⟨large,odd,cycle⟩ := p
  have lt : l < 2*k+1 := by
    by_contra! ge
    have ne : l ≠ 2*k+1 := by intro e; rw [e] at cycle; contradiction
    have len : 2*k+3 ≤ l := by omega
    have minimal (j : ℕ) (hj : 17 ≤ j) (small : j < l) (o : j%2 = 1) (cy : Occurs G S j) :
        False := (Nat.find_min long small) ⟨hj,o,cy⟩
    have bad := seedBudget G (s:=17) (by decide) (by decide) (by omega) odd
      (by omega) block cycle minimal
    have ex := Nat.mul_le_mul_left k ht
    have prod := Nat.mul_le_mul_right (l-43) hk
    have back := congrArg (fun x => k*x) (Nat.sub_add_cancel (by omega : 43 ≤ l))
    rw [Nat.mul_add] at back
    omega
  obtain ⟨j,a,b,c,d,e⟩ := two_step_gap (Occurs G S) lt (by omega) cycle avoid
  exact ⟨j,by omega,b,by omega,d,e⟩

/-- Exact singleton allowance, retaining the saving of k² compared
with charging every exterior vertex at the price k. -/
private theorem singleton {z a m : ℕ} (hm : 2*k ≤ m) (ha : z+a ≤ m) :
    a * min k z + k*k ≤ k*m := by
  have ha' : a + min k z ≤ m := by omega
  have h := Nat.mul_le_mul_left (min k z) ha'
  have h' := Nat.mul_le_mul_right (m-(k+min k z)) (show min k z ≤ k by omega)
  have h1 := congrArg (fun t => min k z * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  have h2 := congrArg (fun t => k * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  simp only [Nat.mul_add] at h h1 h2
  rw [Nat.mul_comm a]
  rw [Nat.mul_comm k (min k z)] at h2
  omega

private theorem norm {m t : ℕ} (hm : m + l + k*t ≤ 8*k+1)
    (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hk : 53 ≤ k) :
    l*m + k*m + k*(l-(k+1)) + (k+1)*(k*t) + (k+1)*19 ≤
      k*k + (k+1)*(18*k) ∧
    l*m + k*m + k*(l-(k+1)) + (k+1)*(k*t) ≤
      k*k + (k+1)*(7*k+8*l) := by
  have H := Nat.mul_le_mul_left (l+k) hm
  have I := Nat.mul_le_mul_right (k*t) (show k+1 ≤ l+k by omega)
  have K := Nat.mul_le_mul_left k (show l-(k+1) ≤ k-2 by omega)
  have B := congrArg (fun t => k*t) (Nat.sub_add_cancel (show 2 ≤ k by omega))
  have P : 7*k*l + l + k + 2 ≤ l*l + 10*k*k := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hu
    have x := Nat.mul_le_mul_left a (show l ≤ 5*k+2 by omega)
    have y := congrArg (fun t => t*l) ha
    have z := congrArg (fun t => t*k) ha
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul,Nat.mul_comm l k] at y z x ⊢
    rw [Nat.mul_comm a l] at y
    rw [Nat.mul_comm a k] at z
    rw [Nat.mul_comm a l,Nat.mul_left_comm a 5 k,Nat.mul_comm a k] at x
    omega
  have Q := Nat.mul_le_mul_left k (show l-(k+1) ≤ l by omega)
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one,Nat.one_mul,
    Nat.mul_left_comm l 8,Nat.mul_left_comm k 8,Nat.mul_left_comm k 18,
    Nat.mul_left_comm k 7,Nat.mul_comm l k] at H I P B ⊢
  omega

/-- The full retained bound implies a deficit strictly less than
18k-19. We also retain a second bound to exclude short orders. -/
theorem deficit53 (hk : 53 ≤ k) (ht : t ≤ 1)
    (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    k*l+19 < edges G C + 18*k ∧ k*l < edges G C + 7*k + 8*l ∧
    (#(S \ C) ≤ 2*k → k*l < edges G C + 8*k) := by
  let U := S \ C
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have m := (demands G h sub (by omega)).1
  rw [hC] at m
  have demand := Nat.mul_lt_mul_of_pos_left m (show 0 < k+1 by omega)
  have a := retainedSupport G (by omega) hC sub cycle avoid k
  have c := exceptionCost G (by omega) hC sub cycle avoid (by omega : l ≤ 2*k+1)
    (b:=l) (fun x _ => (card_le_card (filter_subset ..)).trans hC.le)
  have exc := Nat.mul_le_mul_left k c
  have counts_le : counts G C U 0 + counts G C U 1 ≤ #U := by
    unfold counts
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
    · rw [Finset.disjoint_left]
      intro x p q
      have v := (mem_filter.mp p).2
      have w := (mem_filter.mp q).2
      omega
  let M := max #U (2*k)
  have w := Nat.mul_le_mul_left k ht
  have um : #U ≤ M := le_max_left _ _
  have j := singleton (k:=k) (show 2*k ≤ M from le_max_right _ _) (counts_le.trans um)
  have ml := Nat.mul_le_mul_left l um
  have bound : M+l+k*t ≤ 8*k+1 := by unfold M; omega
  obtain ⟨e,f⟩ := norm (m:=M) (t:=t) bound hl hu hk
  refine ⟨?_,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=k+1)
    simp only [Nat.mul_add] at demand ⊢
    unfold U at *
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a:=k+1)
    rw [Nat.mul_add (k+1) (edges G C + 7*k),Nat.mul_add (k+1) (edges G C)]
    rw [Nat.mul_add (k+1) (7*k)] at f
    rw [Nat.mul_add (k+1) (k*l),Nat.mul_add (k+1) (_ + _) (k*t),
      Nat.mul_add (k+1) (edges G C)] at demand
    unfold U at *
    omega
  · intro su
    have len : M = 2*k := max_eq_right su
    rw [len] at ml j
    have ll := Nat.mul_le_mul_right (2*k) hu
    have ex := Nat.mul_le_mul_left k (show l-(k+1) ≤ k by omega)
    have paid := Nat.mul_le_mul_left (k+1) w
    apply Nat.lt_of_mul_lt_mul_left (a:=k+1)
    rw [Nat.mul_add (k+1) (edges G C)]
    rw [Nat.mul_add (k+1) (k*l),Nat.mul_add (k+1) (_ + _) (k*t),
      Nat.mul_add (k+1) (edges G C)] at demand
    rw [Nat.mul_one] at paid
    rw [Nat.add_mul k 1 k,Nat.one_mul] at paid
    rw [Nat.add_mul k 1 (8*k),Nat.one_mul,Nat.mul_left_comm k 8]
    simp only [Nat.add_mul, Nat.mul_assoc,Nat.one_mul,Nat.mul_left_comm k 2,
      Nat.mul_left_comm l 2] at ll ml j
    unfold U at *
    omega

private theorem shortNumeric {e : ℕ} (hk : 53 ≤ k) (hl : 17 ≤ l)
    (half : 2*e + l ≤ l*l) (a : k*l+19 < e + 18*k)
    (b : k*l < e + 7*k + 8*l) : 2*k ≤ l+20 := by
  by_contra! bad
  by_cases h : l ≤ k
  · have x := Nat.mul_le_mul_left (l-17) h
    have p := congrArg (fun z => z*l) (Nat.sub_add_cancel hl)
    have q := congrArg (fun z => z*k) (Nat.sub_add_cancel hl)
    have w := Nat.mul_le_mul_right (l-17) hk
    rw [Nat.add_mul] at p q
    rw [Nat.mul_comm l k] at q
    rw [Nat.mul_comm k] at w
    omega
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show l+21 ≤ 2*k by omega)
    have gap := Nat.mul_le_mul_right r (show 22 ≤ l by omega)
    have eq := congrArg (fun z => z*l) hr
    rw [Nat.mul_comm l r] at gap
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2] at eq
    omega

private theorem edgePair (C : Finset V) : 2*edges G C + #C ≤ #C * #C := by
  have bd := bound_edges G C
  unfold pairs at bd
  rw [Nat.mul_sub,Nat.mul_one] at bd
  by_cases p : 0 < #C
  · have := Nat.mul_le_mul_left #C p
    rw [Nat.mul_one] at this
    omega
  · simp [show #C = 0 by omega] at bd ⊢
    exact bd

/-- Peeling to a genuine high-minimum-degree subset, with order
at least 2k-20, does not rely on a closure oracle. -/
theorem dense53 (hk : 53 ≤ k) (ht : t ≤ 1)
    (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    ∃ D ⊆ C, 2*k ≤ #D+20 ∧ (∀ x ∈ D, k < d G D x) := by
  obtain ⟨a,b,g⟩ := deficit53 G hk ht cap h hl hu hC sub cycle avoid
  have p := edgePair G C
  rw [hC] at p
  have len := shortNumeric hk hl p a b
  suffices ∀ W : Finset V, 2*k ≤ #W+20 → k * #W + 19 < edges G W + 18*k →
      ∃ D ⊆ W, 2*k ≤ #D+20 ∧ (∀ x ∈ D, k < d G D x) from
    this C (by omega) (by rw [hC]; exact a)
  intro W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro w e
    by_cases good : ∀ x ∈ W, k < d G W x
    · exact ⟨W,Subset.rfl,w,good⟩
    push Not at good
    obtain ⟨x,hx,low⟩ := good
    have pe := EvenCore.peel G (singleton_subset_iff.mpr hx)
    rw [sdiff_singleton_eq_erase,sum_singleton] at pe
    have card := card_erase_add_one hx
    rw [← card, Nat.mul_add, Nat.mul_one] at e
    have len' : 2*k ≤ #(W.erase x)+20 := by
      by_contra! bad
      have eq : #(W.erase x)+21 = 2*k := by omega
      have q := congrArg (fun z => z * #(W.erase x)) eq
      rw [Nat.add_mul,Nat.mul_assoc 2] at q
      have d := edgePair G (W.erase x)
      omega
    obtain ⟨D,s,r,t⟩ := ih _ (erase_ssubset hx) len' (by omega)
    exact ⟨D,s.trans (erase_subset ..),r,t⟩
/-- Peeling to a genuine high-minimum-degree subset, with order
at least 2k-7 for a small exterior, does not rely on a closure oracle. -/
theorem denseSmall53 (small : #(S \ C) ≤ 2*k) (hk : 53 ≤ k) (ht : t ≤ 1)
    (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    ∃ D ⊆ C, 2*k ≤ #D+7 ∧ (∀ x ∈ D, k < d G D x) := by
  obtain ⟨a,b,g⟩ := deficit53 G hk ht cap h hl hu hC sub cycle avoid
  have p := edgePair G C
  rw [hC] at p
  have len : 2*k ≤ l+7 := by
    by_contra! bad
    have sp := g small
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show l+8 ≤ 2*k by omega)
    have gap := Nat.mul_le_mul_right r (show 9 ≤ l by omega)
    have eq := congrArg (fun z => z*l) hr
    rw [Nat.mul_comm l r] at gap
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2] at eq
    omega
  suffices ∀ W : Finset V, 2*k ≤ #W+7 → k * #W + 0 < edges G W + 8*k →
      ∃ D ⊆ W, 2*k ≤ #D+7 ∧ (∀ x ∈ D, k < d G D x) from
    this C (by omega) (by rw [hC]; exact g small)
  intro W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro w e
    by_cases good : ∀ x ∈ W, k < d G W x
    · exact ⟨W,Subset.rfl,w,good⟩
    push Not at good
    obtain ⟨x,hx,low⟩ := good
    have pe := EvenCore.peel G (singleton_subset_iff.mpr hx)
    rw [sdiff_singleton_eq_erase,sum_singleton] at pe
    have card := card_erase_add_one hx
    rw [← card, Nat.mul_add, Nat.mul_one] at e
    have len' : 2*k ≤ #(W.erase x)+7 := by
      by_contra! bad
      have eq : #(W.erase x)+8 = 2*k := by omega
      have q := congrArg (fun z => z * #(W.erase x)) eq
      rw [Nat.add_mul,Nat.mul_assoc 2] at q
      have d := edgePair G (W.erase x)
      omega
    obtain ⟨D,s,r,t⟩ := ih _ (erase_ssubset hx) len' (by omega)
    exact ⟨D,s.trans (erase_subset ..),r,t⟩

/-- Charge low ordinary contacts at scale (k+5)/3. At k=53 the
resulting factor is at most 11/2; for all larger k we deliberately
allow the factor (min k 54-42)/2. -/
private theorem lowPay {a b r : ℕ} (hk : 53 ≤ k) (hu : l+1 ≤ 2*k)
    (small : a ≤ (l+2)/3) (ret : 2 ≤ a → b = r) :
    (k+5)*a ≤ (k+5)*(1 + if a+b ≤ k then k else 0) + 3*(a*(r+1)) := by
  by_cases weak : a+b ≤ k
  · rw [if_pos weak]
    have := Nat.mul_le_mul_left (k+5) (show a ≤ 1+k by omega)
    omega
  rw [if_neg weak,add_zero,mul_one]
  by_cases light : a ≤ 1
  · have := Nat.mul_le_mul_left (k+5) light
    omega
  have le := Nat.mul_le_mul_right a (show k+5 ≤ 3*(r+1) by have := ret (by omega); omega)
  rw [Nat.mul_assoc, Nat.mul_comm (r+1)] at le
  omega

theorem lows53 (hk : 53 ≤ k) (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    {L : Finset V} (ls : L ⊆ S \ C) (low : ∀ x ∈ L, d G C x ≤ (l+2)/3) :
    2 * OddGeneral.contacts G C L ≤ 2*(#L + k) + (min k 54-42)*#(S \ C) := by
  let U := S \ C
  let R := retained G (d G C)
  have law (x : V) (hx : x ∈ L) :
      (k+5)*d G C x ≤ (k+5)*(1 + if d G S x ≤ k then k else 0) +
        3*(d G C x*(d R U x + 1)) := by
    rw [split_d G sub x]
    apply lowPay hk hu (low x hx)
    intro h
    change #(U.filter (G.Adj x)) = #(U.filter (R.Adj x))
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have a := sum_le_sum law
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const, smul_eq_mul,mul_one] at a
  have wt : #(L.filter fun x => d G S x ≤ k) ≤ 1 :=
    (card_le_card (filter_subset_filter _ (ls.trans sdiff_subset))).trans weak
  have wx := Nat.mul_le_mul_right k wt
  have raw : (∑ x ∈ L, d G C x * (d R U x + 1)) ≤ l * #U :=
    (sum_le_sum_of_subset_of_nonneg ls (fun _ _ _ => Nat.zero_le _)).trans
      (chargeAll G (by omega) hC sub cycle avoid)
  have factor : 6*l ≤ (k+5)*(min k 54-42) := by
    by_cases e : k ≤ 54
    · rw [min_eq_left e]
      have h := Nat.mul_le_mul_left (k-42) (show 58 ≤ k+5 by omega)
      rw [Nat.mul_comm (k-42) (k+5)] at h
      omega
    · rw [min_eq_right (by omega),show 54-42 = (12 : ℕ) by decide]
      omega
  have fac := Nat.mul_le_mul_right #U factor
  rw [Nat.mul_assoc,Nat.mul_assoc] at fac
  have cash := Nat.mul_le_mul_left (k+5)
    (Nat.add_le_add_left (show #(L.filter fun x => d G S x ≤ k) * k ≤ k by omega) #L)
  apply Nat.le_of_mul_le_mul_left (c:=k+5) _ (by omega)
  rw [Nat.mul_add, Nat.mul_left_comm (k+5) 2, Nat.mul_left_comm (k+5) 2]
  unfold OddGeneral.contacts
  change 2 * ((k+5) * ∑ x ∈ L, d G C x) ≤
    2 * ((k+5)*(#L+k)) + (k+5)*((min k 54-42)*#U)
  omega

theorem highs53 (hl : 17 ≤ l) (odd : l%2 = 1)
    (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    {H : Finset V} (hs : H ⊆ S \ C) (high : ∀ x ∈ H, (l+2)/3 < d G C x) :
    2 * #H ≤ #(S \ C) + 4 ∧ OddGeneral.contacts G C H ≤ k * #H + k ∧
    edges G (S \ C) ≤ edges G ((S \ C) \ H) + #(S \ C) := by
  let X := H.filter fun x => k < d G C x
  let Y := S.filter fun x => d G S x ≤ k
  let Q := H \ (X ∪ Y)
  have small : #X ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨p,a⟩ := mem_filter.mp hx
    obtain ⟨q,b⟩ := mem_filter.mp hy
    by_contra ne
    have := pair_cap G (by omega) hC sub cycle avoid x (hs p) y (hs q) ne
    omega
  have qs : Q ⊆ S \ C := sdiff_subset.trans hs
  have bound (x : V) (hx : x ∈ Q) : d G C x ≤ k ∧ k < d G S x := by
    obtain ⟨p,a⟩ := mem_sdiff.mp hx
    have s := (mem_sdiff.mp (hs p)).1
    simp [X,Y,p,s] at a
    exact a
  have half := halfCount G (by omega) odd hu hC sub cycle avoid qs
    (fun x hx => high x (mem_sdiff.mp hx).1) (fun x hx => (bound x hx).1)
    (fun x hx => (bound x hx).2)
  have cover : H ⊆ Q ∪ (X ∪ Y) := by
    intro x hx; by_cases m : x ∈ X ∪ Y
    · exact mem_union_right _ m
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,m⟩)
  have z := (card_le_card cover).trans (card_union_le _ _)
  have u := card_union_le X Y
  change #Y ≤ 1 at weak
  have total : OddGeneral.contacts G C H ≤ k * #H + k := by
    have pay (x : V) (_ : x ∈ H) : d G C x ≤ k + if k < d G C x then k else 0 := by
      have le : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
      split <;> omega
    have val := sum_le_sum pay
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      Nat.mul_comm #H k] at val
    have m := Nat.mul_le_mul_right k small
    change OddGeneral.contacts G C H ≤ k * #H + #X*k at val
    omega
  exact ⟨by omega,total,(EvenCore.peel G hs).trans
    (Nat.add_le_add_left (highDegreeSum G (by omega) hC sub cycle avoid hs high) _)⟩

/-- For a small exterior, keep the pair cap rather than paying for an
unpaired exceptional contact. -/
theorem sumPair {U : Finset V} (um : 2 ≤ #U)
    (cap : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → d G C x + d G C y ≤ 2*k) :
    OddGeneral.contacts G C U ≤ k * #U := by
  by_cases h : ∃ x ∈ U, k < d G C x
  · obtain ⟨x,hx,big⟩ := h
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(U.erase x) by rw [card_erase_of_mem hx]; omega)
    obtain ⟨yx,yu⟩ := mem_erase.mp hy
    have both := cap x hx y yu yx.symm
    have p : (∑ z ∈ (U.erase x).erase y, d G C z) ≤ k * #((U.erase x).erase y) := by
      calc
        _ ≤ ∑ _ ∈ (U.erase x).erase y, k := by
          apply sum_le_sum
          intro z hz
          obtain ⟨ne,zu⟩ := mem_erase.mp (mem_of_mem_erase hz)
          have := cap x hx z zu ne.symm
          omega
        _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
    unfold OddGeneral.contacts
    rw [← add_sum_erase _ _ hx,← add_sum_erase _ _ hy,
      ← card_erase_add_one hx,← card_erase_add_one hy,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
  push Not at h
  exact (sum_le_sum h).trans (by rw [sum_const,smul_eq_mul,Nat.mul_comm])

private theorem cycleDeficit (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l) :
    edges G C + 2*k ≤ k*l+1 := by
  have h := edgePair G C
  rw [hC] at h
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hu
  have gap := Nat.mul_le_mul_right r (show 2 ≤ l by omega)
  have eq := congrArg (fun z => z*l) hr
  rw [Nat.mul_comm l r] at gap
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2] at eq
  omega

theorem minExterior53 (hk : 53 ≤ k) (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (h : blockStrict G k t S)
    (hl : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) : 10 ≤ #(S \ C) := by
  by_contra! bad
  let U := S \ C
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have all := (demands G h sub (by omega)).2
  have le : OddGeneral.contacts G C U ≤ k * #U := by
    refine sumPair G (by omega) ?_
    intro x hx y hy ne
    exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
  have ec := cycleDeficit G hl hu hC
  have eu := edgePair G U
  have sq := Nat.mul_le_mul (show #U ≤ 9 by exact Nat.le_of_lt_succ bad) (show #U ≤ 9 by exact Nat.le_of_lt_succ bad)
  have wt := Nat.mul_le_mul_left k ht
  rw [← card, Nat.mul_add] at all
  unfold U at *
  omega

private theorem margin {m a h q : ℕ} (hk : 53 ≤ k) (split : a+h = m)
    (ma : 10 ≤ m) (half : 2*h ≤ m+4)
    (choice : q = 11 ∨ (q = 37 ∧ 2*k ≤ m)) :
    (min k 54-42)*m + 2*(a+k) + 2*(k*h+k) + 2*(q*a+m) ≤ 2*(k*m) + 2*k - 2 := by
  have eq := congrArg (fun x => k*x) split
  rw [Nat.mul_add] at eq
  by_cases lo : k = 53
  · subst k
    rw [show min 53 54-42 = (11 : ℕ) by decide]
    rcases choice with rfl|⟨rfl,_⟩ <;> omega
  have big := Nat.mul_le_mul_left (a-1) (show 54 ≤ k by omega)
  rw [Nat.mul_comm (a-1) k,Nat.mul_sub,Nat.mul_one] at big
  rw [min_eq_right (by omega),show 54-42 = (12 : ℕ) by decide]
  have ma' := Nat.mul_le_mul_left k (show 1 ≤ a by omega)
  rw [Nat.mul_one] at ma'
  rcases choice with rfl|⟨rfl,_⟩ <;> omega

/-- An exterior subgraph of high minimum degree is forced. Unlike the
two-root contraction estimate, this uses no graph linkage theorem. -/
theorem exterior53 (hk : 53 ≤ k) (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (h : blockStrict G k t S)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (hl : 17 ≤ l) (odd : l%2 = 1) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {q : ℕ} (choice : q = 11 ∨ (q = 37 ∧ 2*k ≤ #(S \ C))) :
    ∃ L ⊆ S \ C, q * #L < edges G L := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have parts : #L + #H = #U := card_sdiff_add_card_eq_card hs
  have m : 10 ≤ #U := minExterior53 G hk ht size h hl hu hC sub cycle avoid
  obtain ⟨a,b,c⟩ := highs53 G hl odd hu hC sub cycle avoid weak hs
    (fun x hx => (mem_filter.mp hx).2)
  have d := lows53 G hk hl hu hC sub cycle avoid weak ls (by
    intro x hx
    obtain ⟨p,o⟩ := mem_sdiff.mp hx
    exact Nat.le_of_not_gt (fun e => o (mem_filter.mpr ⟨p,e⟩)))
  have num := margin hk parts m a choice
  have e : OddGeneral.contacts G C L + OddGeneral.contacts G C H =
      OddGeneral.contacts G C U := sum_sdiff hs
  have ec := cycleDeficit G hl hu hC
  have all := (demands G h sub (by omega)).2
  have wt := Nat.mul_le_mul_left k ht
  rw [← card,Nat.mul_add] at all
  refine ⟨L,ls,?_⟩
  by_contra! low
  change edges G U ≤ edges G L + #U at c
  unfold U at *
  omega

private theorem maximalPath {L : Finset V} {q : ℕ}
    (degree : ∀ y ∈ L, q < d G L y)
    (x : V) (xs : List V) (inside : ∀ y ∈ x::xs, y ∈ L)
    (nd : (x::xs).Nodup) (chain : (x::xs).IsChain G.Adj) :
    ∃ n, q+2 ≤ n ∧ Occurs G L n := by
  obtain ⟨y,hy,out⟩ := exists_mem_notMem_of_card_lt_card
    (s:=(xs.take q).toFinset) (t:=N G L x) (by
      rw [List.toFinset_card_of_nodup (show (xs.take q).Nodup from (List.nodup_cons.mp nd).2.take),List.length_take]
      exact lt_of_le_of_lt (min_le_left _ _) (degree x (inside _ (by simp))))
  obtain ⟨yl,adj⟩ := mem_filter.mp hy
  by_cases p : y ∈ xs
  · obtain ⟨i,hi,yi⟩ := List.getElem_of_mem p
    have le : q ≤ i := by
      by_contra! small
      have ex : i < (xs.take q).length := by rw [List.length_take]; omega
      apply out
      rw [List.mem_toFinset,← yi,← List.getElem_take (h:=ex)]
      exact List.getElem_mem _
    let w := fun i : ℕ => (x::xs)[i]?.getD x
    have get (j : ℕ) (hj : j < (x::xs).length) : w j = (x::xs)[j] := by
      simp [w,List.getElem?_eq_getElem hj]
    have len : (x::xs).length = xs.length+1 := rfl
    refine ⟨i+2,by omega,occurs_nat G (w:=w) ?_ ?_ ?_ ?_⟩
    · intro j hj
      rw [get _ (by omega)]
      exact inside _ (List.getElem_mem _)
    · intro j t hj ht eq
      rw [get _ (by omega),get _ (by omega)] at eq
      exact nd.getElem_inj_iff.mp eq
    · intro j hj
      rw [get _ (by omega),get _ (by omega)]
      exact chain.getElem j (by omega)
    · rw [show i+2-1 = i+1 by omega,get _ (by omega),get _ (by omega)]
      simpa [yi] using adj.symm
  have dist : y ∉ x::xs := by simp [p,adj.ne.symm]
  have sub : (y::x::xs).toFinset ⊆ L := by
    intro v hv
    rcases List.mem_cons.mp (List.mem_toFinset.mp hv) with rfl|m
    · exact yl
    exact inside v m
  have nd' := List.nodup_cons.mpr ⟨dist,nd⟩
  exact maximalPath degree y (x::xs) (fun v hv => sub (List.mem_toFinset.mpr hv))
    nd' (List.isChain_cons_cons.mpr ⟨adj.symm,chain⟩)
termination_by #L - (x::xs).length
decreasing_by
  have m := card_le_card sub
  rw [List.toFinset_card_of_nodup nd',List.length_cons] at m
  rw [List.length_cons]; omega

theorem cycleFromDensity {L : Finset V} {q : ℕ} (h : q * #L < edges G L) :
    ∃ n, q+2 ≤ n ∧ Occurs G L n := by
  obtain ⟨T,s,t,e⟩ := optimize G L q
  have ne : T.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no] at e
    simp [edges] at e
    unfold edges at h
    omega
  obtain ⟨x,hx⟩ := ne
  obtain ⟨n,lo,f,fi,fm,fe⟩ := maximalPath G (strict_degree G t)
    x [] (by simpa) (by simp) (by simp)
  exact ⟨n,lo,f,fi,fun i => s (fm i),fe⟩

/-- Uniform graph output before two-linkage: D is dense, with deficit
r ≤ 21. An actual disjoint cycle has at least 2r-3 vertices. The smaller
ambient orders need only M ≥ 2k+2, not a short-order extremal theorem. -/
theorem denseAndCycle53 (hk : 53 ≤ k) (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (long : ∃ j, 17 ≤ j ∧ j%2 = 1 ∧ Occurs G S j)
    (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ D ⊆ S, ∃ r, #D+r = 2*k+1 ∧ 2 ≤ r ∧ r ≤ 21 ∧
      (∀ x ∈ D, k < d G D x) ∧ ∃ n, 13 ≤ n ∧ 2*r ≤ n+3 ∧ Occurs G (S \ D) n := by
  obtain ⟨l,hl,hi,odd,c,missing⟩ := seed17 G (by omega) (by omega) ht h long avoid
  obtain ⟨f,fi,fm,fe⟩ := c
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  have hu : l+1 ≤ 2*k := by omega
  have split : ∃ q : ℕ, (q = 11 ∨ q = 37 ∧ 2*k ≤ #(S \ C)) ∧
      ∃ D ⊆ C, 2*k ≤ #D+20 ∧ 2*(2*k+1) ≤ 2*#D+q+5 ∧ (∀ x ∈ D, k < d G D x) := by
    by_cases small : #(S \ C) ≤ 2*k
    · obtain ⟨D,s,m,a⟩ := denseSmall53 G small hk ht cap h hl hu hC sub cycle missing
      exact ⟨11,.inl rfl,D,s,by omega,by omega,a⟩
    obtain ⟨D,s,m,a⟩ := dense53 G hk ht cap h hl hu hC sub cycle missing
    exact ⟨37,.inr ⟨rfl,by omega⟩,D,s,m,by omega,a⟩
  obtain ⟨q,choice,D,s,m,b,a⟩ := split
  obtain ⟨L,ls,d⟩ := exterior53 G hk ht size h weak hl odd hu hC sub cycle missing choice
  obtain ⟨n,lo,g,gi,gm,ge⟩ := cycleFromDensity G d
  have small := card_le_card s
  refine ⟨D,s.trans sub,2*k+1-#D,by omega,by omega,by omega,a,n,by omega,by omega,g,gi,?_,ge⟩
  intro i
  obtain ⟨is,ic⟩ := mem_sdiff.mp (ls (gm i))
  exact mem_sdiff.mpr ⟨is,fun e => ic (s e)⟩

#print axioms Erdos556.OddFinite.deficit53
#print axioms Erdos556.OddFinite.dense53
#print axioms Erdos556.OddFinite.exterior53
#print axioms Erdos556.OddFinite.cycleFromDensity
#print axioms Erdos556.OddFinite.denseAndCycle53

#print axioms Erdos556.OddFinite.chordBound
#print axioms Erdos556.OddFinite.outsideFour
#print axioms Erdos556.OddFinite.seedBudget
#print axioms Erdos556.OddFinite.seed17
end Erdos556.OddFinite
