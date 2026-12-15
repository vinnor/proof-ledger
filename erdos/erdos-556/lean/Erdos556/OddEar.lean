import Erdos556.OddFinite
import Erdos556.OddLinkage

/-! A shortest eligible D-ear on the 53-and-up branch. All lengths
p in the ear API count internal vertices, not edges. -/
namespace Erdos556.OddEar
open Finset SimpleGraph Six Levels OddGeneral OddFinite
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D : Finset V} {v : ℕ → V} {p k r : ℕ}

structure Ear (G : SimpleGraph V) (S D : Finset V) (p : ℕ) (v : ℕ → V) : Prop where
  start : v 0 ∈ D
  stop : v (p+1) ∈ D
  internal : ∀ i, 1 ≤ i → i ≤ p → v i ∈ S \ D
  inj : ∀ i j, i ≤ p+1 → j ≤ p+1 → v i = v j → i = j
  edge : ∀ i, i ≤ p → G.Adj (v i) (v (i+1))

structure Least (G : SimpleGraph V) (S D : Finset V) (r p : ℕ) (v : ℕ → V) : Prop
    extends Ear G S D p v where
  eligible : r ≤ p
  least : ∀ n, r ≤ n → n < p → ∀ w, ¬ Ear G S D n w

omit [DecidableRel G.Adj] in
theorem minimize (h : ∃ n, r ≤ n ∧ ∃ w, Ear G S D n w) :
    ∃ p v, Least G S D r p v := by
  classical
  obtain ⟨le,w,hw⟩ := Nat.find_spec h
  exact ⟨Nat.find h,w,hw,le,fun n hn lt u hu => Nat.find_min h lt ⟨hn,u,hu⟩⟩

namespace Least

omit [DecidableRel G.Adj] in
theorem noCore (e : Least G S D r p v) (hp : 105 ≤ p) (hr : r ≤ 21)
    {i : ℕ} (lo : 21 ≤ i) (hi : i ≤ 52) {x : V} (hx : x ∈ D) (a : G.Adj (v i) x) :
    False := by
  by_cases eq : x = v 0
  · subst x
    let w := fun t : ℕ => if t = 0 then v 0 else v (i+t-1)
    apply e.least (p+1-i) (by omega) (by omega) w
    refine ⟨e.start,?_,?_,?_,?_⟩
    · rw [show w (p+1-i+1) = v (p+1) by unfold w; split; omega; congr 1; omega]
      exact e.stop
    · intro j a b
      unfold w
      rw [if_neg (by omega)]
      exact e.internal _ (by omega) (by omega)
    · intro j t hj ht h
      unfold w at h
      split_ifs at h
      · omega
      · have := e.inj _ _ (by omega) (by omega) h; omega
      · have := e.inj _ _ (by omega) (by omega) h; omega
      · have := e.inj _ _ (by omega) (by omega) h; omega
    · intro j hj
      by_cases h : j = 0
      · simpa [w,h] using a.symm
      unfold w
      rw [if_neg h,if_neg (by omega),show i+(j+1)-1 = i+j-1+1 by omega]
      exact e.edge _ (by omega)
  let w := fun t : ℕ => if t = i+1 then x else v t
  apply e.least i (by omega) (by omega) w
  refine ⟨by simpa [w] using e.start, by simpa [w] using hx,?_,?_,?_⟩
  · intro t a b
    simpa [w,show t ≠ i+1 by omega] using e.internal t a (by omega)
  · have no (t : ℕ) (ht : t ≤ i) : x ≠ v t := by
      by_cases h : t = 0
      · simpa [h] using eq
      exact fun q => (mem_sdiff.mp (e.internal _ (by omega) (by omega))).2 (q ▸ hx)
    intro a b ha hb h
    unfold w at h
    split_ifs at h
    · omega
    · exact False.elim (no b (by omega) h)
    · exact False.elim (no a (by omega) h.symm)
    exact e.inj _ _ (by omega) (by omega) h
  · intro t ht
    by_cases h : t = i
    · simpa [w,h] using a
    simpa [w,h,show t ≠ i+1 by omega] using e.edge t (by omega)

omit [DecidableRel G.Adj] in
theorem bypass (e : Least G S D r p v)
    {i j b : ℕ} (lo : 1 ≤ i) (hi : j ≤ p) (skip : i+b+2 ≤ j) (bit : b ≤ 1)
    (left : r ≤ p-j+i+b+1) (x : V)
    (direct : b = 0 → G.Adj (v i) (v j))
    (via : b = 1 → x ∈ S \ D ∧ (∀ t, t ≤ p+1 → x ≠ v t) ∧
      G.Adj (v i) x ∧ G.Adj x (v j)) : False := by
  let q := p-j+i+b+1
  let idx := fun t : ℕ => if t ≤ i then t else t+(j-(i+b+1))
  let w := fun t => if b = 1 ∧ t = i+1 then x else v (idx t)
  have endpos : idx (q+1) = p+1 := by unfold q idx; split <;> omega
  have up (t : ℕ) (ht : t ≤ q+1) : idx t ≤ p+1 := by
    unfold q at ht; unfold idx; split <;> omega
  apply e.least q left (by unfold q;omega) w
  refine ⟨by simpa [w,idx] using e.start, ?_, ?_, ?_, ?_⟩
  · unfold w
    rw [if_neg (by unfold q;omega),endpos]
    exact e.stop
  · intro t ht le
    unfold w
    split
    · exact (via (by omega)).1
    · apply e.internal
      · unfold idx; split <;> omega
      · unfold idx; unfold q at le; split <;> omega
  · intro a c ha hc eq
    unfold w at eq
    split_ifs at eq
    · omega
    · exact False.elim ((via (by omega)).2.1 (idx c) (up c hc) eq)
    · exact False.elim ((via (by omega)).2.1 (idx a) (up a ha) eq.symm)
    · have z := e.inj _ _ (up _ ha) (up _ hc) eq
      unfold idx at z
      split_ifs at z <;> omega
  · intro t ht
    have end1 : idx (i+b+1) = j := by unfold idx; split <;> omega
    by_cases a : t = i
    · subst t
      unfold w
      rw [if_neg (by omega), show idx i = i by simp [idx]]
      rcases show b = 0 ∨ b = 1 by omega with e0|e1
      · rw [if_neg (by omega),show i+1 = i+b+1 by omega,end1]
        exact direct e0
      rw [if_pos (by omega)]
      exact (via e1).2.2.1
    by_cases c : b = 1 ∧ t = i+1
    · unfold w
      rw [if_pos c,if_neg (by omega),show t+1 = i+b+1 by omega,end1]
      exact (via c.1).2.2.2
    have adj : idx (t+1) = idx t + 1 := by unfold idx; split_ifs <;> omega
    unfold w
    rw [if_neg c,if_neg (by omega),adj]
    exact e.edge _ (by have := up (t+1) (by omega); omega)

omit [DecidableRel G.Adj] in
theorem width (e : Least G S D r p v) (hp : 105 ≤ p) (hr : r ≤ 21)
    {i j : ℕ} (lo : 21 ≤ i) (hi : j ≤ 52) (gap : i+3 ≤ j)
    {x : V} (hx : x ∈ S) (a : G.Adj x (v i)) (b : G.Adj x (v j)) :
    False := by
  have out : x ∉ D := fun xd => e.noCore hp hr lo (by omega) xd a.symm
  have fresh (t : ℕ) (ht : t ≤ p+1) : x ≠ v t := by
    rintro rfl
    have n : t ≠ 0 := by intro e0; rw [e0] at out; exact out e.start
    have m : t ≠ p+1 := by intro e1; rw [e1] at out; exact out e.stop
    by_cases near : i+2 ≤ t
    · exact e.bypass (i:=i) (j:=t) (b:=0) (by omega) (by omega) near
        (by decide) (by omega) (v 0) (fun _ => a.symm) (by simp)
    · exact e.bypass (i:=t) (j:=j) (b:=0) (by omega) (by omega) (by omega)
        (by decide) (by omega) (v 0) (fun _ => b) (by simp)
  exact e.bypass (i:=i) (j:=j) (b:=1) (by omega) (by omega) (by omega)
    (by decide) (by omega) x (by simp) (fun _ => ⟨mem_sdiff.mpr ⟨hx,out⟩,fresh,a.symm,b⟩)

/-- Only 32 central vertices are needed: each ambient vertex sees at
most three of them, including vertices of the ear itself. -/
theorem short (e : Least G S D r p v) (hk : 53 ≤ k) (hr : r ≤ 21)
    (size : #S ≤ 8*k+1) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1) :
    p ≤ 2*k-2 := by
  by_contra! bad
  have hp : 105 ≤ p := by omega
  let I := Finset.Icc 21 52
  let T := I.image v
  have tiv : Set.InjOn v I := by
    intro i hi j hj eq
    obtain ⟨_,a⟩ := mem_Icc.mp hi
    obtain ⟨_,b⟩ := mem_Icc.mp hj
    exact e.inj _ _ (by omega) (by omega) eq
  have c : #T = 32 := by
    unfold T
    rw [card_image_of_injOn tiv]
    decide
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact (mem_sdiff.mp (e.internal i (by omega) (by omega))).1
  have upper (x : V) (hx : x ∈ S) : d G T x ≤ 3 := by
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
        have n : ¬ i+3 ≤ j := fun g => e.width hp hr wi wj g hx a b
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card span).trans (by simp)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have upper' := sum_le_sum upper
  rw [sum_const,smul_eq_mul] at upper'
  have eq : (∑ x ∈ T, d G S x) = ∑ x ∈ S, d G T x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G T S (fun _ => 1)
  let R := T.filter fun x => k < d G S x
  have sizeR : 31 ≤ #R := by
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
  have := Nat.mul_le_mul_right (k+1) sizeR
  omega
end Least

/-- Close an ear with exactly the missing number of vertices, using
Williamson's prescribed-endpoint conclusion within D. -/
theorem close (e : Ear G S D p v) (sd : D ⊆ S) (hp : 1 ≤ p)
    (hδ : ∀ x ∈ D, #D+2 ≤ 2*d G D x)
    {q : ℕ} (lo : 3 ≤ q) (hi : q ≤ #D) : Occurs G S (q+p) := by
  have ne : v (p+1) ≠ v 0 := by
    intro eq
    have := e.inj _ _ le_rfl (by omega) eq
    omega
  obtain ⟨f,fi,fm,f0,fL,fe⟩ := OddPaths.williamson G hδ e.stop e.start ne lo hi
  let g := fun i : ℕ => if h : i < q then f ⟨i,h⟩ else v 0
  let w := fun i : ℕ => if i < q then g i else v (i-q+1)
  have inz (i : ℕ) (h : i < q) : w i = f ⟨i,h⟩ := by simp [w,g,h]
  have out (i : ℕ) (h : q ≤ i) : w i = v (i-q+1) := by simp [w,not_lt.mpr h]
  have outside (i : ℕ) (h : q ≤ i) (len : i < q+p) : w i ∈ S \ D := by
    rw [out i h]
    exact e.internal _ (by omega) (by omega)
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i h
    by_cases a : i < q
    · rw [inz i a]; exact sd (fm _)
    exact (mem_sdiff.mp (outside i (by omega) h)).1
  · intro i j li lj eq
    by_cases a : i < q
    · by_cases b : j < q
      · rw [inz _ a,inz _ b] at eq
        exact congrArg Fin.val (fi eq)
      rw [inz _ a] at eq
      exact False.elim ((mem_sdiff.mp (outside j (by omega) lj)).2 (eq ▸ fm _))
    by_cases b : j < q
    · rw [inz _ b] at eq
      exact False.elim ((mem_sdiff.mp (outside i (by omega) li)).2 (eq.symm ▸ fm _))
    rw [out _ (by omega),out _ (by omega)] at eq
    have := e.inj _ _ (by omega) (by omega) eq
    omega
  · intro i hi'
    by_cases a : i+1 < q
    · rw [inz _ (by omega),inz _ a]
      exact fe _ _ rfl
    by_cases b : i < q
    · rw [show i = q-1 by omega,inz _ (by omega),fL,out _ (by omega),
        show q-1+1-q+1 = 1 by omega]
      exact e.edge 0 (by omega)
    rw [out _ (by omega),out _ (by omega),
      show i+1-q+1 = i-q+1+1 by omega]
    exact e.edge _ (by omega)
  · rw [out _ (by omega),inz _ (by omega),f0,show q+p-1-q+1 = p by omega]
    exact e.edge _ le_rfl

theorem closeLeast (hk : 53 ≤ k) (size : #S ≤ 8*k+1)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (sd : D ⊆ S) (count : #D+r = 2*k+1) (lo : 2 ≤ r) (hi : r ≤ 21)
    (δ : ∀ x ∈ D, k < d G D x)
    (existsEar : ∃ n, r ≤ n ∧ ∃ w, Ear G S D n w) :
    Occurs G S (2*k+1) := by
  obtain ⟨p,v,e⟩ := minimize existsEar
  have ep := e.eligible
  have short := e.short hk hi size weak
  have len : 2*k+1-p+p = 2*k+1 := by omega
  have hδ (x : V) (hx : x ∈ D) : #D+2 ≤ 2*d G D x := by
    have := δ x hx
    omega
  rw [← len]
  exact close e.toEar sd (by omega) hδ (by omega) (by omega)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem trim {x : V} {Q : Finset V} {L : List V}
    (e : OddLinkage.Exit G S D x L) (hx : x ∈ Q) :
    ∃ y ∈ Q, ∃ a : List V, OddLinkage.Exit G S D y (y::a) ∧
      (∀ z ∈ a, z ∉ Q) ∧ (y::a) ⊆ L := by
  classical
  have h : ∃ y ∈ L, y ∈ Q := ⟨x,List.mem_of_mem_head? e.head,hx⟩
  clear hx
  induction L generalizing x with
  | nil => simp at h
  | cons u L ih =>
    by_cases rest : ∃ y ∈ L, y ∈ Q
    · have ne : L ≠ [] := by intro a; simp [a] at rest
      have last : (u::L).getLast? = L.getLast? := by cases L <;> simp_all
      let z := L.head ne
      have tail : OddLinkage.Exit G S D z L := by
        refine ⟨List.head?_eq_some_head ne,(List.nodup_cons.mp e.nd).2,e.chain.tail,
          fun v hv => e.inside _ (List.mem_cons_of_mem _ hv),?_,?_⟩
        · rw [← last]; exact e.stop
        · intro v hv vd
          rw [← last]
          exact e.interior v (List.mem_cons_of_mem _ hv) vd
      obtain ⟨y,yq,a,m,n,sub⟩ := ih tail rest
      exact ⟨y,yq,a,m,n,fun _ hv => List.mem_cons_of_mem _ (sub hv)⟩
    have eq := e.head
    simp only [List.head?_cons,Option.some.injEq] at eq
    subst x
    push Not at rest
    obtain ⟨y,hy,hq⟩ := h
    have q : u ∈ Q := by
      rcases List.mem_cons.mp hy with rfl|m
      · exact hq
      exact False.elim (rest y m hq)
    exact ⟨u,q,L,e,rest,fun _ hv => hv⟩

omit [DecidableRel G.Adj] in
private theorem longerArc {n : ℕ} (hn : 2 ≤ n) (len : 2*r ≤ n+3)
    {f : Fin n → V} (fi : Function.Injective f)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (i j : Fin n) (ne : i ≠ j) :
    ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧
      (∀ x ∈ L, x ∈ univ.image f) ∧ r ≤ L.length ∧
      L.head? = some (f i) ∧ L.getLast? = some (f j) := by
  let _ : NeZero n := ⟨by omega⟩
  have gen (a b : Fin n) (d : ℕ) (lt : d < n) (eq : a + Fin.ofNat n d = b) :
      ∃ L : List V, L.Nodup ∧ L.IsChain G.Adj ∧
        (∀ x ∈ L, x ∈ univ.image f) ∧ L.length = d+1 ∧
        L.head? = some (f a) ∧ L.getLast? = some (f b) := by
    let g := fun s : Fin (d+1) => f (a + Fin.ofNat n s.val)
    let L := List.ofFn g
    have gl : L.length = d+1 := List.length_ofFn
    have get (t : ℕ) (ht : t < L.length) : L[t] = f (a + Fin.ofNat n t) :=
      List.getElem_ofFn ht
    refine ⟨L,List.nodup_ofFn.mpr ?_,List.isChain_iff_getElem.mpr ?_,?_,gl,?_,?_⟩
    · intro s t e
      have v := congrArg Fin.val (add_left_cancel (fi e))
      change s.val%n = t.val%n at v
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at v
      exact Fin.ext v
    · intro s h
      rw [get,get,EvenCore.ofSucc hn,← add_assoc,← next_eq_add_one hn]
      exact fe _
    · intro x hx
      obtain ⟨t,ht,eqt⟩ := List.getElem_of_mem hx
      rw [← eqt,get]
      exact mem_image_of_mem _ (mem_univ _)
    · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),get]
      simp
    · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),get,gl,
        show d+1-1=d by omega,eq]
  let d := (j-i).val
  have lt : d < n := (j-i).isLt
  have eq : i + Fin.ofNat n d = j := by simp [d]
  by_cases h : r ≤ d+1
  · obtain ⟨L,a,b,c,m,u,v⟩ := gen i j d lt eq
    exact ⟨L,a,b,c,by omega,u,v⟩
  have pos : d ≠ 0 := by intro t; rw [t] at eq; simp [ne] at eq
  have rev : j + Fin.ofNat n (n-d) = i := by
    rw [← eq,add_assoc,← EvenCore.ofAdd,Nat.add_sub_of_le lt.le]
    simp
  obtain ⟨L,a,b,c,m,u,v⟩ := gen j i (n-d) (by omega) rev
  exact ⟨L.reverse,List.nodup_reverse.mpr a,
    List.isChain_reverse.mpr (b.imp (fun _ _ e => e.symm)),
    fun x hx => c _ (List.mem_reverse.mp hx),by rw [List.length_reverse];omega,
    by rw [List.head?_reverse,v],by rw [List.getLast?_reverse,u]⟩

omit [DecidableRel G.Adj] in
private theorem ofList {L : List V} (nd : L.Nodup) (ch : L.IsChain G.Adj)
    (inside : ∀ x ∈ L, x ∈ S) (start : ∀ x ∈ L.head?, x ∈ D)
    (stop : ∀ x ∈ L.getLast?, x ∈ D)
    (only : ∀ x ∈ L, x ∈ D → L.head? = some x ∨ L.getLast? = some x)
    (len : r+2 ≤ L.length) : ∃ p, r ≤ p ∧ ∃ v, Ear G S D p v := by
  have ne : L ≠ [] := by intro e; rw [e] at len; simp at len
  let v := fun i : ℕ => L[i]?.getD (L.head ne)
  let p := L.length-2
  have size : L.length = p+2 := by unfold p; omega
  have get (i : ℕ) (hi : i < L.length) : v i = L[i] := by simp [v,List.getElem?_eq_getElem hi]
  have fst : L.head? = some (v 0) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),get]
  have lst : L.getLast? = some (v (p+1)) := by
    rw [List.getLast?_eq_getElem?,show L.length-1=p+1 by omega,
      List.getElem?_eq_getElem (by omega),get]
  have inj (i j : ℕ) (hi : i ≤ p+1) (hj : j ≤ p+1) (eq : v i = v j) : i = j := by
    rw [get _ (by omega),get _ (by omega)] at eq
    exact nd.getElem_inj_iff.mp eq
  refine ⟨p,by omega,v,start _ fst,stop _ lst,?_,inj,?_⟩
  · intro i lo hi
    have mem : v i ∈ L := by rw [get _ (by omega)]; exact List.getElem_mem _
    apply mem_sdiff.mpr
    refine ⟨inside _ mem,fun d => ?_⟩
    rcases only _ mem d with a|b
    · have := inj _ _ (by omega) (by omega) (Option.some.inj (fst.symm.trans a))
      omega
    have := inj _ _ (by omega) (by omega) (Option.some.inj (lst.symm.trans b))
    omega
  · intro i hi
    rw [get _ (by omega),get _ (by omega)]
    exact ch.getElem _ (by omega)

omit [DecidableRel G.Adj] in
private theorem combine {Q : Finset V} (qs : Q ⊆ S \ D)
    {x y : V} {a b L : List V} (xq : x ∈ Q) (yq : y ∈ Q)
    (u : OddLinkage.Exit G S D x (x::a)) (v : OddLinkage.Exit G S D y (y::b))
    (na : ∀ z ∈ a, z ∉ Q) (nb : ∀ z ∈ b, z ∉ Q)
    (sep : a.Disjoint b)
    (nd : L.Nodup) (chain : L.IsChain G.Adj)
    (inside : ∀ z ∈ L, z ∈ Q) (len : r ≤ L.length)
    (hL : L.head? = some x) (tL : L.getLast? = some y) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  have nea : a ≠ [] := by
    intro h
    subst a
    exact (mem_sdiff.mp (qs xq)).2 (u.stop x (by simp))
  have neb : b ≠ [] := by
    intro h
    subst b
    exact (mem_sdiff.mp (qs yq)).2 (v.stop y (by simp))
  have ua : (x::a).getLast? = a.getLast? := by cases a <;> simp_all
  have vb : (y::b).getLast? = b.getLast? := by cases b <;> simp_all
  let P := a.reverse ++ L ++ b
  have start : P.head? = (x::a).getLast? := by
    unfold P
    rw [List.append_assoc,List.head?_append_of_ne_nil a.reverse (by simpa using nea),List.head?_reverse,ua]
  have stop : P.getLast? = (y::b).getLast? := by
    unfold P
    rw [List.getLast?_append_of_ne_nil _ neb,vb]
  have first : (a.reverse ++ L).Nodup := by
    refine List.nodup_append.mpr
      ⟨List.nodup_reverse.mpr (List.nodup_cons.mp u.nd).2,nd,?_⟩
    intro s hs t ht eq
    exact na s (List.mem_reverse.mp hs) (eq.symm ▸ inside t ht)
  have path : (a.reverse ++ L).IsChain G.Adj := by
    apply (List.isChain_reverse.mpr
      ((List.isChain_cons.mp u.chain).2.imp (fun _ _ e => e.symm))).append chain
    rw [List.getLast?_reverse,hL]
    intro s hs t ht
    have eq : x = t := Option.some.inj ht
    rw [← eq]
    exact ((List.isChain_cons.mp u.chain).1 _ hs).symm
  apply ofList (L:=P) _ _ _ (by rw [start];exact u.stop) (by rw [stop];exact v.stop)
  · intro z hz dz
    rw [start,stop]
    simp only [P,List.mem_append,List.mem_reverse] at hz
    rcases hz with (a1|l)|b1
    · exact .inl (u.interior _ (List.mem_cons_of_mem _ a1) dz)
    · exact False.elim ((mem_sdiff.mp (qs (inside _ l))).2 dz)
    exact .inr (v.interior _ (List.mem_cons_of_mem _ b1) dz)
  · have ap := List.length_pos_iff.mpr nea
    have bp := List.length_pos_iff.mpr neb
    simp only [P,List.length_append,List.length_reverse];omega
  · refine List.nodup_append.mpr ⟨first,(List.nodup_cons.mp v.nd).2,?_⟩
    intro s hs t ht eq
    subst t
    rcases List.mem_append.mp hs with a1|l
    · exact List.disjoint_left.mp sep (List.mem_reverse.mp a1) ht
    exact nb s ht (inside _ l)
  · apply path.append (List.isChain_cons.mp v.chain).2
    have ne : L ≠ [] := by intro e; simp [e] at hL
    rw [List.getLast?_append_of_ne_nil _ ne,tL]
    intro s hs t ht
    have eq : y = s := Option.some.inj hs
    rw [← eq]
    exact (List.isChain_cons.mp v.chain).1 t ht
  · intro z hz
    simp only [P,List.mem_append,List.mem_reverse] at hz
    rcases hz with (a1|l)|b1
    · exact u.inside _ (List.mem_cons_of_mem _ a1)
    · exact (mem_sdiff.mp (qs (inside _ l))).1
    exact v.inside _ (List.mem_cons_of_mem _ b1)

omit [DecidableRel G.Adj] in
/-- Link to the dense set, trim both paths at their final cycle hits,
and put the longer cycle arc between them. -/
theorem linkedEar (nc : OddBlock.NoCut G S) (sd : D ⊆ S) (size : 2 ≤ #D)
    {n : ℕ} (hn : 2 ≤ n) (len : 2*r ≤ n+3) (cycle : Occurs G (S \ D) n) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  obtain ⟨f,fi,fm,fe⟩ := cycle
  let Q := univ.image f
  have qs : Q ⊆ S \ D := by
    intro x h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact fm _
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : f i ≠ f j := fi.ne (by simp [i,j])
  obtain ⟨a,b,u,v,dis⟩ := OddLinkage.two G nc sd size (f i) (f j)
    (mem_sdiff.mp (fm i)).1 (mem_sdiff.mp (fm j)).1 ne
  obtain ⟨x,hx,L,ex,lq,la⟩ := trim u (show f i ∈ Q from mem_image_of_mem _ (mem_univ _))
  obtain ⟨y,hy,R,ey,rq,rb⟩ := trim v (show f j ∈ Q from mem_image_of_mem _ (mem_univ _))
  have sep : L.Disjoint R := List.disjoint_left.mpr fun z zl zr =>
    List.disjoint_left.mp dis (la (List.mem_cons_of_mem _ zl)) (rb (List.mem_cons_of_mem _ zr))
  have xy := List.disjoint_iff_ne.mp dis x (la (by simp)) y (rb (by simp))
  obtain ⟨s,_,rfl⟩ := mem_image.mp hx
  obtain ⟨t,_,rfl⟩ := mem_image.mp hy
  obtain ⟨P,a1,a2,a3,a4,a5,a6⟩ := longerArc hn len fi fe s t (fun e => xy (congrArg f e))
  exact combine qs (mem_image_of_mem _ (mem_univ s)) (mem_image_of_mem _ (mem_univ t))
    ex ey lq rq sep a1 a2 a3 a4 a5 a6

/-- End of the uniform one-block argument. No disjoint-path or
prescribed-length theorem remains as an external assumption. -/
theorem force53 (hk : 53 ≤ k) {t : ℕ} (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S + k*t ≤ 8*k+1)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : OddBlock.NoCut G S)
    (long : ∃ j, 17 ≤ j ∧ j%2 = 1 ∧ Occurs G S j) :
    Occurs G S (2*k+1) := by
  by_contra no
  obtain ⟨D,sd,r,count,lo,hi,δ,n,hn,len,cy⟩ :=
    denseAndCycle53 G hk ht size cap h weak long no
  have ear := linkedEar nc sd (by omega) (by omega) len cy
  exact no (closeLeast hk (by omega) weak sd count lo hi δ ear)

#print axioms Erdos556.OddEar.linkedEar
#print axioms Erdos556.OddEar.Least.short
#print axioms Erdos556.OddEar.closeLeast
#print axioms Erdos556.OddEar.force53
end Erdos556.OddEar
