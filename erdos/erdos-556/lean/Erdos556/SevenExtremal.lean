import Erdos556.LevelsClosure

/-! Small extremal bounds for C7. Along an oriented Hamiltonian cycle
we pair endpoint contacts so that a double hit makes a seven-cycle.
The small initial exception uses a protected single vertex in closure. -/
namespace Erdos556.SevenExtremal
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : Nat} {S : Finset V} {p : Nat → V}

section Chords
omit [DecidableEq V] [DecidableRel G.Adj]

theorem outer (lo : 7 ≤ n)
    (mem : ∀ t, t < n → p t ∈ S)
    (inj : ∀ i j, i < n → j < n → p i = p j → i = j)
    (path : ∀ t, t+1 < n → G.Adj (p t) (p (t+1)))
    {i j : Nat} (hi : i ≤ 5) (hj : j = n-6+i)
    (a : G.Adj (p 0) (p j)) (b : G.Adj (p (n-1)) (p i)) :
    Occurs G S 7 := by
  let f := fun t : Nat => if t ≤ i then t else n+i-t
  have bound (t : Nat) (lt : t < 7) : f t < n := by unfold f;split <;> omega
  refine occurs_nat G (w:=fun t => p (f t)) (fun t ht => mem _ (bound t ht)) ?_ ?_ ?_
  · intro r s hr hs e
    have h := inj _ _ (bound r hr) (bound s hs) e
    unfold f at h;split_ifs at h <;> omega
  · intro t ht
    rcases lt_trichotomy t i with h|h|h
    · simp only [f,if_pos h.le,if_pos (by omega : t+1 ≤ i)]
      exact path _ (by omega)
    · subst t
      rw [show f i=i from if_pos le_rfl,show f (i+1)=n-1 by unfold f;split <;> omega]
      exact b.symm
    · rw [show f t=f (t+1)+1 by unfold f;split_ifs <;> omega]
      exact (path _ (by unfold f;split <;> omega)).symm
  · change G.Adj (p (f 6)) (p (f 0))
    rw [show f 6=j by unfold f;split <;> omega,show f 0=0 from if_pos (Nat.zero_le _)]
    exact a.symm

theorem inner (lo : 7 ≤ n)
    (mem : ∀ t, t < n → p t ∈ S)
    (inj : ∀ i j, i < n → j < n → p i = p j → i = j)
    (path : ∀ t, t+1 < n → G.Adj (p t) (p (t+1)))
    (close : G.Adj (p (n-1)) (p 0)) {j : Nat} (pos : 1 ≤ j) (hj : j < n-6)
    (a : G.Adj (p 0) (p j)) (b : G.Adj (p (n-1)) (p (j+4))) :
    Occurs G S 7 := by
  let f := fun t : Nat => if t = 0 then 0 else if t=6 then n-1 else j+t-1
  have bound (t) (lt : t < 7) : f t < n := by unfold f;split_ifs <;> omega
  refine occurs_nat G (w:=fun t => p (f t)) (fun t ht => mem _ (bound t ht)) ?_ ?_ ?_
  · intro r s hr hs e
    have h := inj _ _ (bound r hr) (bound s hs) e
    unfold f at h;split_ifs at h <;> omega
  · intro t ht
    by_cases z : t=0
    · subst t
      simpa [f] using a
    by_cases h : t=5
    · subst t
      simpa [f] using b.symm
    rw [show f (t+1)=f t+1 by unfold f;split_ifs <;> omega]
    exact path _ (by unfold f;split_ifs <;> omega)
  · exact close
end Chords

theorem endSum (lo : 7 ≤ n) (size : #S=n)
    (mem : ∀ t, t < n → p t ∈ S)
    (inj : ∀ i j, i < n → j < n → p i = p j → i = j)
    (path : ∀ t, t+1 < n → G.Adj (p t) (p (t+1)))
    (close : G.Adj (p (n-1)) (p 0)) (avoid : ¬ Occurs G S 7) :
    d G S (p 0) + d G S (p (n-1)) ≤ n := by
  let I := range n
  have pi : Set.InjOn p I := fun i hi j hj => inj i j (mem_range.mp hi) (mem_range.mp hj)
  have eq : I.image p = S := eq_of_subset_of_card_le
    (fun _ hx => by obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; exact mem i (mem_range.mp hi))
    (by rw [card_image_of_injOn pi,card_range,size])
  let A := I.filter fun j => G.Adj (p 0) (p j)
  let B := I.filter fun i => G.Adj (p (n-1)) (p i)
  have card (x : V) : d G S x = #(I.filter fun i => G.Adj x (p i)) := by
    unfold d N
    rw [← eq,filter_image,card_image_of_injOn (pi.mono (filter_subset ..))]
  rw [card,card]
  change #A + #B ≤ n
  let f := fun j : Nat => if n-6 ≤ j then j-(n-6) else j+4
  have ends (j) (hj : j ∈ A.erase 1) : 2 ≤ j ∧ j < n := by
    obtain ⟨ne,h⟩ := mem_erase.mp hj
    obtain ⟨m,a⟩ := mem_filter.mp h
    have z : j ≠ 0 := by rintro rfl;exact a.ne rfl
    exact ⟨by omega,mem_range.mp m⟩
  have fi : Set.InjOn f (A.erase 1) := by
    intro i hi j hj e
    have := ends i hi
    have := ends j hj
    unfold f at e;split_ifs at e <;> omega
  have dis : Disjoint ((A.erase 1).image f) B := by
    rw [Finset.disjoint_left]
    intro i hi bi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨l,u⟩ := ends j hj
    have a := (mem_filter.mp (mem_erase.mp hj).2).2
    have b := (mem_filter.mp bi).2
    unfold f at b
    split at b
    · exact avoid (outer G lo mem inj path (by omega) (by omega) a b)
    · exact avoid (inner G lo mem inj path close (by omega) (by omega) a b)
  have sub : (A.erase 1).image f ∪ B ⊆ range (n-1) := by
    intro r hr
    apply mem_range.mpr
    rcases mem_union.mp hr with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have := ends j hj
      unfold f;split <;> omega
    · obtain ⟨m,a⟩ := mem_filter.mp h
      have := mem_range.mp m
      have ne : r ≠ n-1 := fun e => a.ne (congrArg p e.symm)
      omega
  have total := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injOn fi,card_range] at total
  by_cases one : 1 ∈ A
  · have := card_erase_add_one one;omega
  · rw [erase_eq_of_notMem one] at total;omega

theorem hamBound (lo : 7 ≤ n) (size : #S=n)
    (cycle : Occurs G S n) (avoid : ¬ Occurs G S 7) :
    4 * edges G S ≤ n*n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨v,vi,vm,va⟩ := cycle
  let a := Fin.ofNat n (n-1)
  have cap (i : Fin n) : d G S (v i) + d G S (v (i+a)) ≤ n := by
    let p := fun j => v (i+Fin.ofNat n j)
    have path (t : Nat) : G.Adj (p t) (p (t+1)) := by
      have e := va (i+Fin.ofNat n t)
      rw [next_eq_add_one (by omega),add_assoc,← EvenCore.ofSucc (by omega)] at e
      exact e
    have end' := path (n-1)
    rw [show n-1+1=n by omega,show p n=p 0 by simp [p]] at end'
    have inj (r s) (hr : r < n) (hs : s < n) (e : p r=p s) : r=s := by
      have eq := congrArg Fin.val (add_left_cancel (vi e))
      simpa [Fin.val_ofNat,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] using eq
    have w := endSum G lo size (p:=p) (fun _ _ => vm _) inj (fun t _ => path t) end' avoid
    rwa [show p 0=v i by simp [p]] at w
  have eq : univ.image v = S := eq_of_subset_of_card_le
    (fun _ hx => by obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact vm _)
    (by rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin,size])
  have deg : (∑ i, d G S (v i)) = 2 * edges G S := by
    rw [← sum_image (f:=d G S) vi.injOn,eq,hand]
  have shift : (∑ i, d G S (v (i+a))) = 2 * edges G S :=
    (Equiv.sum_comp (Equiv.addRight a) (fun i => d G S (v i))).trans deg
  have total := sum_le_sum (s:=univ) fun i _ => cap i
  rw [sum_add_distrib,shift,deg,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at total
  omega

theorem ham (lo : 3 ≤ n) (size : #S=n)
    (sum : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y → n ≤ d G S x + d G S y) :
    Occurs G S n := by
  let v := (equivFinOfCardEq size).symm
  exact close_loose G size (Subset.refl _) (fun _ hx _ hy e a =>
    Or.inl (size.trans_le (sum _ hx _ hy e a))) lo
    ⟨fun i => v i,fun _ _ h => v.injective (Subtype.ext h),
      fun i => (v i).property,fun _ => Or.inr ⟨(v _).property,(v _).property⟩⟩

theorem residual (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (xy : x ≠ y) :
    edges G S ≤ pairs (#S-1-1) + d G S x + d G S y := by
  have h1 := edge_remove G hx
  have hy' : y ∈ S.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
  have h2 := edge_remove G hy'
  have hi : d G (S.erase x) y ≤ d G S y :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  have b := bound_edges G ((S.erase x).erase y)
  rw [card_erase_of_mem hy',card_erase_of_mem hx] at b
  omega

theorem seven (size : #S=7) (avoid : ¬ Occurs G S 7) :
    edges G S ≤ 16 ∧ (16 ≤ edges G S → ∃ x ∈ S, d G S x ≤ 1) := by
  have cut : ∃ x ∈ S, ∃ y ∈ S, x≠y ∧ d G S x + d G S y < 7 := by
    by_contra! h
    exact avoid (ham G (by decide) size (fun _ hx _ hy e _ => h _ hx _ hy e))
  obtain ⟨x,hx,y,hy,xy,b⟩ := cut
  have r := residual G x hx y hy xy
  rw [size,show pairs (7-1-1)=10 by decide] at r
  refine ⟨by omega,fun lower => ?_⟩
  obtain ⟨z,hz,dz⟩ : ∃ z ∈ S, d G S z ≤ 3 := by
    by_cases a : d G S x ≤ 3
    · exact ⟨x,hx,a⟩
    exact ⟨y,hy,by omega⟩
  refine ⟨z,hz,?_⟩
  by_contra! bad
  let C := S.erase z
  have cc : #C=6 := by rw [card_erase_of_mem hz,size]
  have e := edge_remove G hz
  have ore : Ore G C S := by
    intro u hu w hw uw _
    have q := residual G u hu w hw uw
    rw [cc,show pairs (6-1-1)=6 by decide] at q
    left
    change edges G S ≤ edges G C + _ at e
    omega
  obtain ⟨a,ha,c,hc,ne⟩ := one_lt_card.mp (show 1 < #(N G S z) from bad)
  obtain ⟨sa,za⟩ := mem_filter.mp ha
  obtain ⟨sc,zc⟩ := mem_filter.mp hc
  have ca : a ∈ C := mem_erase.mpr ⟨za.ne.symm,sa⟩
  have c' : c ∈ C := mem_erase.mpr ⟨zc.ne.symm,sc⟩
  have path : [a,z,c].IsChain (joins G C) := by
    exact List.IsChain.cons_cons (Or.inl za.symm) (List.IsChain.cons_cons (Or.inl zc) (by simp))
  have support : C ∪ [a,z,c].toFinset = S := by
    ext w
    simp only [C,mem_union,mem_erase,List.mem_toFinset,List.mem_cons,List.not_mem_nil]
    grind
  exact avoid (close_loose G size (erase_subset ..) ore (by decide)
    (loose_of_prefix G _ (by simp [za.ne.symm,zc.ne,ne]) (by simp) path ca c' support size))

theorem dropVertex (lo : 7 ≤ n) (size : #S=n) (avoid : ¬ Occurs G S 7)
    (dense : n*n < 4 * edges G S) :
    ∃ x ∈ S, 2*d G S x < n ∧ ¬ Occurs G (S.erase x) 7 := by
  have low : ∃ x ∈ S, 2*d G S x < n := by
    by_contra! full
    apply Nat.not_le_of_gt dense
    apply hamBound G lo size _ avoid
    apply ham G (by omega) size
    intro x hx y hy _ _
    have := full x hx
    have := full y hy
    omega
  obtain ⟨x,hx,h⟩ := low
  refine ⟨x,hx,h,?_⟩
  rintro ⟨v,vi,vm,va⟩
  exact avoid ⟨v,vi,fun i => (mem_erase.mp (vm i)).2,va⟩

theorem eight (size : #S=8) (avoid : ¬ Occurs G S 7) : edges G S ≤ 18 := by
  by_contra! dense
  obtain ⟨x,hx,dx,no⟩ := dropVertex G (by decide) size avoid (by omega)
  have h := edge_remove G hx
  obtain ⟨y,hy,dy⟩ := (seven G (by rw [card_erase_of_mem hx,size]) no).2 (by omega)
  have e := split_d G (singleton_subset_iff.mpr hx) y
  rw [sdiff_singleton_eq_erase] at e
  have a : d G {x} y ≤ 1 := (card_le_card (filter_subset ..)).trans (card_singleton _).le
  have ys := (mem_erase.mp hy).2
  have ex := edge_remove G ys
  have no' : ¬ Occurs G (S.erase y) 7 := by
    rintro ⟨v,vi,vm,va⟩
    exact avoid ⟨v,vi,fun i => (mem_erase.mp (vm i)).2,va⟩
  have := (seven G (by rw [card_erase_of_mem ys,size]) no').1
  omega

theorem nine (size : #S=9) (avoid : ¬ Occurs G S 7) : edges G S ≤ 22 := by
  by_contra! dense
  obtain ⟨x,hx,dx,no⟩ := dropVertex G (by decide) size avoid (by omega)
  have h := edge_remove G hx
  have := eight G (by rw [card_erase_of_mem hx,size]) no
  omega

theorem ten (size : #S=10) (avoid : ¬ Occurs G S 7) : edges G S ≤ 26 := by
  by_contra! dense
  obtain ⟨x,hx,dx,no⟩ := dropVertex G (by decide) size avoid (by omega)
  have h := edge_remove G hx
  have := nine G (by rw [card_erase_of_mem hx,size]) no
  omega

theorem cap (avoid : ¬ Occurs G S 7) :
    (#S=7 → edges G S ≤ 16) ∧ (#S=8 → edges G S ≤ 18) ∧
    (#S=9 → edges G S ≤ 22) ∧ (#S=10 → edges G S ≤ 26) :=
  ⟨fun sz => (seven G sz avoid).1,fun sz => eight G sz avoid,
    fun sz => nine G sz avoid,fun sz => ten G sz avoid⟩

theorem colourCap {c : Coloring 25} {r : Color} (avoid : ¬HasMonoCycle c 7)
    (T : Finset (Vertex 25)) :
    let w := ∑ x ∈ T, #((T.erase x).filter fun y => c.color x y = r)
    (#T=7 → w≤32) ∧ (#T=8 → w≤36) ∧ (#T=9 → w≤44) ∧ (#T=10 → w≤52) := by
  have no : ¬ Occurs (c.colourGraph r) T 7 := by
    rintro ⟨v,vi,_,va⟩
    exact avoid ⟨v,r,fun _ _ h => vi h,fun i => (va i).2⟩
  have eq (x : Vertex 25) :
      #((T.erase x).filter fun y => c.color x y = r) = d (c.colourGraph r) T x := by
    unfold d N
    congr 1
    ext y
    rw [mem_filter,mem_erase,mem_filter]
    change _ ↔ y ∈ T ∧ x ≠ y ∧ c.color x y = r
    grind
  dsimp only
  simp_rw [eq,hand]
  obtain ⟨a,b,e,f⟩ := cap _ no
  exact ⟨fun h => by have := a h;omega,fun h => by have := b h;omega,
    fun h => by have := e h;omega,fun h => by have := f h;omega⟩
end Erdos556.SevenExtremal
#print axioms Erdos556.SevenExtremal.cap
#print axioms Erdos556.SevenExtremal.colourCap
