import Erdos556.SevenExtremal

/-! Almost Hamiltonian odd orders. An extra universal point supplies a
spanning path. Its two end neighbourhoods either close this path, bypass
a single vertex, or give a separation into equal parts at its midpoint. -/
namespace Erdos556.SevenExtremal
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n k : Nat} {S : Finset V}

def cone : SimpleGraph (Option V) where
  Adj u v := match u,v with
    | some x,some y => G.Adj x y
    | none,none => False
    | _,_ => True
  symm := ⟨by intro u v;cases u <;> cases v <;> simp [SimpleGraph.adj_comm]⟩
  loopless := ⟨by intro x;cases x <;> simp⟩

structure Span (S : Finset V) (n : Nat) (p : Nat → V) : Prop where
  mem : ∀ t, t < n → p t ∈ S
  inj : ∀ i j, i < n → j < n → p i = p j → i = j
  path : ∀ t, t+1 < n → G.Adj (p t) (p (t+1))

theorem spanning (big : 2 ≤ k) (size : #S=2*k+1)
    (deg : ∀ x ∈ S, k ≤ d G S x) : ∃ p, Span G S (2*k+1) p := by
  classical
  let T := insert (none : Option V) (S.image some)
  have si : Function.Injective (@some V) := fun _ _ e => Option.some.inj e
  have card : #T=2*k+2 := by
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ si,size]
  have low (u) (hu : u ∈ T) : k+1 ≤ d (cone G) T u := by
    cases u with
    | none =>
      have sub : S.image some ⊆ N (cone G) T none := by
        intro x hx
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
        exact mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem some hv),trivial⟩
      have c := card_le_card sub
      rw [card_image_of_injective _ si,size] at c
      exact le_trans (by omega) c
    | some x =>
      have hx : x ∈ S := by simpa [T] using hu
      have sub : insert (none : Option V) ((N G S x).image some) ⊆ N (cone G) T (some x) := by
        intro y hy
        rcases mem_insert.mp hy with rfl|h
        · exact mem_filter.mpr ⟨mem_insert_self ..,trivial⟩
        obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        obtain ⟨m,a⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem some m),a⟩
      have c := card_le_card sub
      rw [card_insert_of_notMem (by simp),card_image_of_injective _ si] at c
      exact (Nat.add_le_add_right (deg _ hx) 1).trans c
  obtain ⟨v,vi,vm,va⟩ := ham (cone G) (by omega) card (by
    intro u hu w hw _ _
    have := low _ hu
    have := low _ hw
    omega)
  have eq : univ.image v = T := eq_of_subset_of_card_le
    (fun _ hx => by obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact vm _)
    (by rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin,card])
  obtain ⟨a,_,ha⟩ := mem_image.mp (show none ∈ univ.image v by rw [eq];exact mem_insert_self ..)
  let m := 2*k+2
  have : NeZero m := ⟨by unfold m;omega⟩
  let t := fun i => a+Fin.ofNat m (i+1)
  have non (i) (hi : i < 2*k+1) : v (t i) ≠ none := by
    intro h
    have e := vi (h.trans ha.symm)
    have z : Fin.ofNat m (i+1)=0 := add_left_cancel (e.trans (add_zero a).symm)
    have := congrArg Fin.val z
    rw [Fin.val_ofNat,Nat.mod_eq_of_lt (by unfold m;omega),Fin.val_zero] at this
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #S by omega)
  let p := fun i => (v (t i)).getD x
  have val (i) (hi : i < 2*k+1) : v (t i) = some (p i) := by
    obtain ⟨y,h⟩ := Option.ne_none_iff_exists.mp (non _ hi)
    simp [p,← h]
  refine ⟨p,?_,?_,?_⟩
  · intro i hi
    have h := vm (t i)
    rwa [val i hi,show some (p i) ∈ T ↔ p i ∈ S by simp [T]] at h
  · intro i j hi hj e
    have h := vi ((val i hi).trans ((congrArg some e).trans (val j hj).symm))
    have eq' := congrArg Fin.val (add_left_cancel h)
    rw [Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at eq'
    omega
  · intro i hi
    have h := va (t i)
    have e : next (t i) = t (i+1) := by
      unfold t
      rw [next_eq_add_one (by omega),add_assoc,EvenCore.ofSucc (by unfold m;omega) (i+1)]
    rw [e,val i (by omega),val _ hi] at h
    exact h

section Route
omit [DecidableEq V] [DecidableRel G.Adj]
variable {p : Nat → V}
theorem bypass (h : Span G S n p) {i r : Nat} (ri : i+1+r < n)
    (a : G.Adj (p 0) (p (i+1+r))) (b : G.Adj (p (n-1)) (p i)) :
    Occurs G S (n-r) := by
  let q := fun t : Nat => if t ≤ i then t else n+i-t
  have bound (t) (ht : t<n-r) : q t<n := by unfold q;split <;> omega
  refine occurs_nat G (w:=fun t => p (q t)) (fun t ht => h.mem _ (bound _ ht)) ?_ ?_ ?_
  · intro u w hu hw e
    have z := h.inj _ _ (bound _ hu) (bound _ hw) e
    unfold q at z;split_ifs at z <;> omega
  · intro t ht
    rcases lt_trichotomy t i with l|l|l
    · simp only [q,if_pos l.le,if_pos (by omega : t+1 ≤ i)]
      exact h.path _ (by omega)
    · subst t
      rw [show q i=i from if_pos le_rfl,show q (i+1)=n-1 by unfold q;split <;> omega]
      exact b.symm
    · rw [show q t=q (t+1)+1 by unfold q;split_ifs <;> omega]
      exact (h.path _ (by unfold q;split <;> omega)).symm
  · rw [show q (n-r-1)=i+1+r by unfold q;split <;> omega,show q 0=0 from if_pos (Nat.zero_le _)]
    exact a.symm

theorem bridge (h : Span G S n p) {i j : Nat} (gap : i+1 < j) (end' : j<n)
    (a : G.Adj (p 0) (p (i+1))) (b : G.Adj (p (n-1)) (p (j-1)))
    (e : G.Adj (p i) (p j)) : Occurs G S n := by
  let q := fun t : Nat => if t ≤ i then i-t else if t<j then t else j+n-1-t
  have bound (t) (ht : t<n) : q t<n := by unfold q;split_ifs <;> omega
  refine occurs_nat G (w:=fun t => p (q t)) (fun t ht => h.mem _ (bound _ ht)) ?_ ?_ ?_
  · intro u w hu hw eq
    have z := h.inj _ _ (bound _ hu) (bound _ hw) eq
    unfold q at z;split_ifs at z <;> omega
  · intro t ht
    rcases lt_trichotomy t i with l|l|l
    · rw [show q t=q (t+1)+1 by unfold q;split_ifs <;> omega]
      exact (h.path _ (by unfold q;split_ifs <;> omega)).symm
    · subst t
      rw [show q i=0 by unfold q;split_ifs <;> omega,
        show q (i+1)=i+1 by unfold q;split_ifs <;> omega]
      exact a
    rcases lt_trichotomy (t+1) j with u|u|u
    · rw [show q (t+1)=q t+1 by unfold q;split_ifs <;> omega]
      exact h.path _ (by unfold q;split_ifs <;> omega)
    · rw [show q t=j-1 by unfold q;split_ifs <;> omega,
        show q (t+1)=n-1 by unfold q;split_ifs <;> omega]
      exact b.symm
    · rw [show q t=q (t+1)+1 by unfold q;split_ifs <;> omega]
      exact (h.path _ (by unfold q;split_ifs <;> omega)).symm
  · rw [show q (n-1)=j by unfold q;split_ifs <;> omega,
      show q 0=i by unfold q;split_ifs <;> omega]
    exact e.symm
end Route

theorem nearHam (big : 2 ≤ k) (size : #S=2*k+1)
    (deg : ∀ x ∈ S, k ≤ d G S x) (no : ¬ Occurs G S (2*k+1))
    (no' : ¬ Occurs G S (2*k)) :
    ∃ z ∈ S, ∃ A B : Finset V, #A=k ∧ #B=k ∧ Disjoint A B ∧
      A ∪ B = S.erase z ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
  obtain ⟨p,h⟩ := spanning G big size deg
  let m := 2*k
  have im : (range (m+1)).image p = S := eq_of_subset_of_card_le
    (by intro x hx;obtain ⟨i,hi,rfl⟩ := mem_image.mp hx;exact h.mem _ (mem_range.mp hi))
    (by rw [card_image_of_injOn (show Set.InjOn p (range (m+1)) from fun i hi j hj =>
      h.inj i j (mem_range.mp hi) (mem_range.mp hj)),card_range,size])
  let A := (range m).filter fun i => G.Adj (p 0) (p (i+1))
  let B := (range m).filter fun i => G.Adj (p m) (p i)
  have ca : k ≤ #A := by
    have sub : N G S (p 0) ⊆ A.image (fun i => p (i+1)) := by
      intro x hx
      obtain ⟨xs,a⟩ := mem_filter.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (im.symm ▸ xs)
      cases i with
      | zero => exact False.elim (a.ne rfl)
      | succ j => exact mem_image.mpr ⟨j,mem_filter.mpr
          ⟨mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp hi)),a⟩,rfl⟩
    exact (deg _ (h.mem 0 (by omega))).trans ((card_le_card sub).trans card_image_le)
  have cb : k ≤ #B := by
    have sub : N G S (p m) ⊆ B.image p := by
      intro x hx
      obtain ⟨xs,a⟩ := mem_filter.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (im.symm ▸ xs)
      have lt := mem_range.mp hi
      have ne : m≠i := fun e => a.ne (congrArg p e)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩,rfl⟩
    exact (deg _ (h.mem m (Nat.lt_succ_self _))).trans ((card_le_card sub).trans card_image_le)
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨r,a⟩ := mem_filter.mp hi
    have l : i < 2*k := mem_range.mp r
    exact no (bypass G h (r:=0) (by omega) a (mem_filter.mp hj).2)
  have eq : A ∪ B = range m := eq_of_subset_of_card_le
    (union_subset (filter_subset ..) (filter_subset ..))
    (by rw [card_range,card_union_of_disjoint dis];unfold m;omega)
  have prop (i j) (ib : i ∈ B) (le : i ≤ j) (jm : j < m) : j ∈ B := by
    induction j,le using Nat.le_induction with
    | base => exact ib
    | succ j _ ih =>
      have b := (mem_filter.mp (ih (by omega))).2
      have u : j+1 ∈ A ∪ B := eq.symm ▸ mem_range.mpr jm
      apply (mem_union.mp u).resolve_left
      intro a
      have l : j+1 < 2*k := jm
      have r := bypass G h (i:=j) (r:=1) (by omega) (mem_filter.mp a).2 b
      rw [Nat.add_sub_cancel] at r
      exact no' r
  have left (i) (hi : i<k) : i ∈ A := by
    have u : i ∈ A ∪ B := by rw [eq,mem_range];unfold m;omega
    apply (mem_union.mp u).resolve_right
    intro ib
    have sub : A ⊆ range i := by
      intro j jh
      by_contra! bad
      have lt : i ≤ j := by rw [mem_range] at bad;omega
      exact Finset.disjoint_left.mp dis jh (prop i j ib lt (mem_range.mp (mem_filter.mp jh).1))
    have c := card_le_card sub
    rw [card_range] at c;omega
  have right (i) (hi : k ≤ i) (it : i<m) : i ∈ B := by
    have u : i ∈ A ∪ B := by rw [eq];exact mem_range.mpr it
    apply (mem_union.mp u).resolve_left
    intro a
    have sub : B ⊆ range m \ range (i+1) := by
      intro j jh
      refine mem_sdiff.mpr ⟨(mem_filter.mp jh).1,?_⟩
      intro ji
      exact Finset.disjoint_left.mp dis a (prop j i jh (Nat.le_of_lt_succ (mem_range.mp ji)) it)
    have c := card_le_card sub
    rw [card_sdiff_of_subset (range_mono (by omega)),card_range,card_range] at c
    unfold m at *;omega
  let L := (range k).image p
  let R := (range k).image fun j => p (k+1+j)
  have cl : #L=k := by
    apply Eq.trans (card_image_of_injOn _)
    · exact card_range _
    intro i hi j hj
    have := mem_range.mp hi
    have := mem_range.mp hj
    exact h.inj i j (by omega) (by omega)
  have cr : #R=k := by
    apply Eq.trans (card_image_of_injOn _)
    · exact card_range _
    intro i hi j hj e
    have := mem_range.mp hi
    have := mem_range.mp hj
    exact Nat.add_left_cancel (h.inj _ _ (by omega) (by omega) e)
  have sep : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := mem_image.mp hy
    have := mem_range.mp hi
    have := mem_range.mp hj
    have := h.inj _ _ (by omega) (by omega) e
    omega
  have ks := h.mem k (by omega)
  refine ⟨p k,ks,L,R,cl,cr,sep,eq_of_subset_of_card_le ?_ ?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have := mem_range.mp hi
      exact mem_erase.mpr ⟨fun e => by have := h.inj i k (by omega) (by omega) e;omega,
        h.mem i (by omega)⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hj
    exact mem_erase.mpr ⟨fun e => by have := h.inj (k+1+j) k (by omega) (by omega) e;omega,
      h.mem _ (by omega)⟩
  · rw [card_erase_of_mem ks,size,card_union_of_disjoint sep,cl,cr];omega
  · intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have := mem_range.mp hi
    have := mem_range.mp hj
    exact no (bridge G h (by omega) (by omega) (mem_filter.mp (left i (by omega))).2
      (mem_filter.mp (right (k+1+j-1) (by omega) (by unfold m;omega))).2 e)

omit [DecidableRel G.Adj] in
theorem oneOff (size : #S=n+1) (cycle : Occurs G S n) :
    ∃ x ∈ S, Occurs G (S.erase x) n := by
  obtain ⟨v,vi,vm,va⟩ := cycle
  obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card
    (show #(univ.image v) < #S by rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin,size];omega)
  exact ⟨x,hx,v,vi,fun i => mem_erase.mpr
    ⟨fun e => nx (e ▸ mem_image_of_mem v (mem_univ i)),vm i⟩,va⟩

theorem ringContact (big : 3 ≤ k) (size : #S=2*k+1) {x : V} (xs : x ∈ S)
    (cycle : Occurs G (S.erase x) (2*k)) (no : ¬ Occurs G S (2*k+1)) :
    d G S x ≤ k := by
  have : NeZero (2*k) := ⟨by omega⟩
  obtain ⟨v,vi,vm,va⟩ := cycle
  have eq : univ.image v = S.erase x := eq_of_subset_of_card_le
    (fun _ hx => by obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact vm _)
    (by rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin,card_erase_of_mem xs,size];omega)
  let A := univ.filter fun i => G.Adj x (v i)
  have count : d G S x = #A := by
    have ne : N G S x = N G (S.erase x) x := by
      ext y
      simp only [N,mem_filter,mem_erase]
      exact ⟨fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    unfold d;rw [ne,← eq]
    unfold N
    rw [filter_image,card_image_of_injective _ vi]
  have dis : Disjoint A (A.image fun i => i+1) := by
    rw [Finset.disjoint_left]
    intro j hj hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have ai := (mem_filter.mp hi).2
    have aj := (mem_filter.mp hj).2
    let f := fun t => v (i+Fin.ofNat (2*k) t)
    have step (t) : G.Adj (f t) (f (t+1)) := by
      have e := va (i+Fin.ofNat (2*k) t)
      rw [next_eq_add_one (by omega),add_assoc,← EvenCore.ofSucc (by omega)] at e
      exact e
    let w := fun t : Nat => if t=0 then x else f t
    apply no
    refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
    · intro t _
      unfold w;split
      · exact xs
      exact (mem_erase.mp (vm _)).2
    · intro r s hr hs e
      have ne (t) : f t≠x := (mem_erase.mp (vm _)).1
      unfold w at e
      split_ifs at e
      · omega
      · exact False.elim (ne _ e.symm)
      · exact False.elim (ne _ e)
      have a := congrArg Fin.val (add_left_cancel (vi e))
      rw [Fin.val_ofNat,Fin.val_ofNat] at a
      by_cases ru : r=2*k
      · rw [ru,Nat.mod_self] at a
        by_cases su : s=2*k
        · omega
        rw [Nat.mod_eq_of_lt (by omega)] at a;omega
      by_cases su : s=2*k
      · rw [su,Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at a;omega
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at a;omega
    · intro t _
      by_cases z : t=0
      · subst t
        rw [show w 0=x by simp [w],show w (0+1)=v (i+1) from rfl]; exact aj
      simpa [w,z] using step t
    · rw [Nat.add_sub_cancel,show w (2*k) = v i by simp [w,f,show 2*k ≠ 0 by omega]]
      exact ai.symm
  have h := card_le_univ (A ∪ A.image fun i => i+1)
  rw [card_union_of_disjoint dis,card_image_of_injective _ (fun _ _ e => add_right_cancel e),
    Fintype.card_fin] at h
  omega

theorem oddBound (big : 4 ≤ k) (size : #S=2*k+1)
    (deg : ∀ x ∈ S, k ≤ d G S x) (avoid : ¬ Occurs G S 7) :
    edges G S ≤ k*(k+1) := by
  by_contra! bad
  have no : ¬ Occurs G S (2*k+1) := by
    intro ring
    have h := hamBound G (by omega) size ring avoid
    rw [show (2*k+1)*(2*k+1) = 4*(k*(k+1))+1 by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.mul_mul_mul_comm 2 k 2 k,
        Nat.mul_add k k 1,Nat.mul_one,Nat.mul_add 4];omega] at h
    omega
  have no' : ¬ Occurs G S (2*k) := by
    intro ring
    obtain ⟨x,xs,c⟩ := oneOff G size ring
    have d := ringContact G (by omega) size xs c no
    have r := edge_remove G xs
    have l := hamBound G (by omega) (by rw [card_erase_of_mem xs,size];omega) c (by
      rintro ⟨v,vi,vm,va⟩
      exact avoid ⟨v,vi,fun i => (mem_erase.mp (vm i)).2,va⟩)
    rw [show 2*k*(2*k)=4*(k*k) by rw [Nat.mul_mul_mul_comm 2 k 2 k]] at l
    rw [Nat.mul_add,Nat.mul_one] at bad
    omega
  obtain ⟨z,zs,A,B,ca,cb,sep,eq,cross⟩ := nearHam G (by omega) size deg no no'
  have bound (U W : Finset V) (cu : #U=k) (eq : U ∪ W = S.erase z)
      (e : ∀ x ∈ U, ∀ y ∈ W, ¬ G.Adj x y) : (∑ x ∈ U, d G S x) ≤ k*k := by
    have hi : (∑ x ∈ U, d G S x) ≤ ∑ _ ∈ U, k := by
      refine sum_le_sum fun x hx => ?_
      have sub : N G S x ⊆ insert z (U.erase x) := by
        intro y hy
        obtain ⟨ys,a⟩ := mem_filter.mp hy
        by_cases h : y=z
        · exact mem_insert.mpr (.inl h)
        have uw : y ∈ U ∪ W := eq.symm ▸ mem_erase.mpr ⟨h,ys⟩
        exact mem_insert_of_mem (mem_erase.mpr ⟨a.ne.symm,
          (mem_union.mp uw).resolve_right (fun hy => e x hx y hy a)⟩)
      have s := card_insert_le z (U.erase x)
      rw [card_erase_of_mem hx,cu] at s
      exact (card_le_card sub).trans (by omega)
    simpa [cu] using hi
  have a := bound A B ca eq cross
  have b := bound B A cb ((union_comm _ _).trans eq) (fun _ hw _ hu e => cross _ hu _ hw e.symm)
  have sum := hand G S
  have v := sum_erase_add _ (d G S) zs
  rw [← eq,sum_union sep] at v
  have d : d G S z ≤ 2*k := by
    have sub : N G S z ⊆ S.erase z := fun _ h => mem_erase.mpr
      ⟨(mem_filter.mp h).2.ne.symm,(mem_filter.mp h).1⟩
    exact (card_le_card sub).trans (by rw [card_erase_of_mem zs,size];omega)
  rw [Nat.mul_add,Nat.mul_one] at bad
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem noSub {T : Finset V} (avoid : ¬ Occurs G S 7) (sub : T ⊆ S) : ¬ Occurs G T 7 := by
  rintro ⟨v,vi,vm,va⟩
  exact avoid ⟨v,vi,fun i => sub (vm i),va⟩

theorem nineSharp (size : #S=9) (avoid : ¬ Occurs G S 7) : edges G S ≤ 21 := by
  by_contra! bad
  have deg (x) (hx : x ∈ S) : 4 ≤ d G S x := by
    have e := edge_remove G hx
    have := eight G (by rw [card_erase_of_mem hx,size]) (noSub G avoid (erase_subset x S))
    omega
  have := oddBound G (k:=4) (by decide) size deg avoid
  omega

theorem tenSharp (size : #S=10) (avoid : ¬ Occurs G S 7) : edges G S ≤ 25 := by
  by_contra! dense
  obtain ⟨x,hx,dx,no⟩ := dropVertex G (by decide) size avoid (by omega)
  have h := edge_remove G hx
  have := nineSharp G (by rw [card_erase_of_mem hx,size]) no
  omega

theorem elevenDeg (size : #S=11) (avoid : ¬ Occurs G S 7) (dense : 30 ≤ edges G S) :
    ∀ x ∈ S, 5 ≤ d G S x := by
  intro x hx
  have e := edge_remove G hx
  have := tenSharp G (by rw [card_erase_of_mem hx,size]) (noSub G avoid (erase_subset x S))
  omega

theorem eleven (size : #S=11) (avoid : ¬ Occurs G S 7) : edges G S ≤ 30 := by
  by_contra! bad
  have := oddBound G (k:=5) (by decide) size (elevenDeg G size avoid (by omega)) avoid
  omega
end Erdos556.SevenExtremal
#print axioms Erdos556.SevenExtremal.eleven
