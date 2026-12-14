import Erdos556.OddSmallLow

/-! Odd-length path pricing for the small-k strict cores.
For odd spine length only, charge separately each positive endpoint
on the starting side.  The two terminal charges are already paid by
the one-sided displacement count and integer rounding. -/
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour
open OddSmall.Low (Bip Stuck Outside)
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {P Q : List V} {s : V → Bool}

omit [DecidableRel G.Adj] in
theorem splice (s : Stuck G S x y P) (q : Outside G S P Q)
    {i j : Fin Q.length} {a b : Fin P.length} (lt : i.val < j.val)
    (eq : b.val + i.val = a.val + j.val)
    (u : G.Adj (Q.get i) (P.get a)) (v : G.Adj (Q.get j) (P.get b)) : False := by
  obtain ⟨np,ins,ch,start,stop⟩ := s.path
  have ab : a.val < b.val := by omega
  let A := P.take (a.val+1)
  let M := (Q.take (j.val+1)).drop i.val
  let D := P.drop b.val
  have ma : A ⊆ P := fun _ t => List.mem_of_mem_take t
  have mm : M ⊆ Q := fun _ t => List.mem_of_mem_take (List.mem_of_mem_drop t)
  have md : D ⊆ P := fun _ t => List.mem_of_mem_drop t
  have sep : ∀ z ∈ M, z ∉ P := fun z m n =>
    (mem_sdiff.mp (q.sub z (mm m))).2 (List.mem_toFinset.mpr n)
  have dis : A.Disjoint D := by
    intro z h k
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    obtain ⟨j,hj,f⟩ := List.mem_iff_getElem.mp k
    unfold A at hi e
    unfold D at hj f
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at f
    have t := (List.getElem_inj np).mp (e.trans f.symm)
    rw [List.length_take] at hi
    omega
  have na : A.Nodup := np.sublist (List.take_sublist _ _)
  have nd : D.Nodup := np.sublist (List.drop_sublist _ _)
  have nm : M.Nodup := (q.nd.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)
  have la : A.getLast? = some (P.get a) := by simp [A,List.getLast?_take]
  have fm : M.head? = some (Q.get i) := by
    simp [M,List.head?_drop,show i.val < j.val+1 by omega]
  have lm : M.getLast? = some (Q.get j) := by
    simp [M,List.getLast?_drop,List.getLast?_take,show ¬j.val+1 ≤ i.val by omega]
  have fd : D.head? = some (P.get b) := by simp [D,List.head?_drop]
  have join : (A ++ M).IsChain G.Adj :=
    List.isChain_append.mpr ⟨ch.take _,(q.chain.take _).drop _,
      by simpa [la,fm] using u.symm⟩
  apply s.block
  refine ⟨(A ++ M) ++ D,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · apply (na.append nm (fun _ a m => sep _ m (ma a))).append nd
    intro z h k
    rcases List.mem_append.mp h with t|t
    · exact dis t k
    · exact sep _ t (md k)
  · intro z h
    rcases List.mem_append.mp h with t|t
    · rcases List.mem_append.mp t with m|m
      · exact ins _ (ma m)
      · exact (mem_sdiff.mp (q.sub z (mm m))).1
    · exact ins _ (md t)
  · exact List.isChain_append.mpr ⟨join,ch.drop _,
      by simpa [List.getLast?_append,lm,fd] using v⟩
  · simp [List.head?_append,A,List.head?_take,start]
  · simp [List.getLast?_append,D,List.getLast?_drop,stop,show ¬P.length ≤ b.val by omega]
  · simp only [A,M,D,List.length_append,List.length_take,List.length_drop]
    omega


omit [DecidableEq V] [DecidableRel G.Adj] in
theorem parity (b : Bip G S s) (sub : ∀ z ∈ P, z ∈ S) (ch : P.IsChain G.Adj)
    {v : V} (hd : P.head? = some v) (i : Fin P.length) :
    s (P.get i) = s v ↔ i.val%2 = 0 := by
  obtain ⟨i,hi⟩ := i
  rw [List.get_eq_getElem]
  change s P[i] = s v ↔ i%2 = 0
  induction i with
  | zero =>
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at hd
    rw [Option.some.inj hd]
    simp
  | succ i ih =>
    have e := b _ (sub _ (List.getElem_mem _)) _ (sub _ (List.getElem_mem _)) (ch.getElem i hi)
    specialize ih (by omega)
    revert e ih
    cases s P[i] <;> cases s P[i+1] <;> cases s v <;> simp <;> omega

private def disp {p r : ℕ} (i : Fin r) (j : Fin p) : ℕ := j.val + (r-1-i.val)

private theorem shifted (p : Stuck G S x y P) (b : Bip G S s) (q : Outside G S P Q)
    {z : V} (hd : Q.head? = some z) :
    2*(Q.map (d G P.toFinset)).sum +
      (if s x = s z then Q.length % 2 else (Q.length+1) % 2) ≤ P.length + Q.length := by
  let t := if s x = s z then Q.length % 2 else (Q.length+1) % 2
  let J := fun i : Fin Q.length =>
    univ.filter fun j : Fin P.length => G.Adj (Q.get i) (P.get j)
  let C := univ.sigma J
  have cnt (i : Fin Q.length) : #(J i) = d G P.toFinset (Q.get i) := by
    apply card_bij (fun j _ => P.get j)
    · intro j h
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (P.get_mem j),(mem_filter.mp h).2⟩
    · intro j _ k _ e
      exact List.nodup_iff_injective_get.mp p.path.1 e
    · intro w hw
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (mem_filter.mp hw).1)
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩,rfl⟩
  have size : #C = (Q.map (d G P.toFinset)).sum := by
    rw [show C = univ.sigma J from rfl,card_sigma,←List.sum_toFinset _ q.nd]
    apply sum_bij (fun i _ => Q.get i)
    · exact fun i _ => List.mem_toFinset.mpr (Q.get_mem i)
    · exact fun _ _ _ _ h => List.nodup_iff_injective_get.mp q.nd h
    · intro w hw
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hw)
      exact ⟨i,mem_univ _,rfl⟩
    · exact fun i _ => cnt i
  have even {i : Fin Q.length} {j : Fin P.length} (a : j ∈ J i) : disp i j % 2 = t := by
    obtain ⟨_,sub,ch,h,_⟩ := p.path
    have u := parity b sub ch h j
    have v := parity b (fun w hw => (mem_sdiff.mp (q.sub w hw)).1) q.chain hd i
    have e := b _ (mem_sdiff.mp (q.sub _ (Q.get_mem i))).1 _
      (sub _ (P.get_mem j)) (mem_filter.mp a).2
    unfold t disp
    revert u v e
    cases s (Q.get i) <;> cases s (P.get j) <;> cases s x <;> cases s z <;> simp <;> omega
  let r := (P.length + Q.length - t) / 2
  have lim : #C ≤ r := by
    rw [←card_range r]
    apply card_le_card_of_injOn (fun z => disp z.1 z.2 / 2)
    · rintro ⟨i,j⟩ m
      have h := even (i:=i) (j:=j) (mem_sigma.mp m).2
      apply mem_range.mpr
      change disp i j / 2 < r
      unfold r disp at *
      omega
    rintro ⟨i,j⟩ m ⟨k,l⟩ n eq
    have a : j ∈ J i := (mem_sigma.mp m).2
    have d : l ∈ J k := (mem_sigma.mp n).2
    have f := even a
    have g := even d
    change disp i j / 2 = disp k l / 2 at eq
    unfold disp at *
    rcases Nat.lt_trichotomy i.val k.val with lt|same|gt
    · exact False.elim (splice p q lt (by omega) (mem_filter.mp a).2 (mem_filter.mp d).2)
    · have h : j = l := Fin.ext (by omega)
      have i' : i = k := Fin.ext same
      subst i j
      rfl
    · exact False.elim (splice p q gt (by omega) (mem_filter.mp d).2 (mem_filter.mp a).2)
  have nz : 0 < Q.length := by cases Q <;> simp_all
  rw [size] at lim
  unfold r t at *
  split_ifs at * <;> omega


private def bonus (a : V → ℕ) (s : V → Bool) (x : V) (L : ℕ) (z : V) : ℕ :=
  if 0 < a z ∧ s z = s x then L%2 else 0

private theorem extra (p : Stuck G S x y P) (b : Bip G S s) (q : Outside G S P Q)
    {u v : V} (h : Q.head? = some u) (l : Q.getLast? = some v) :
    let a := d G P.toFinset
    2*(Q.map a).sum + 1 + bonus a s x P.length u + bonus a s x P.length v ≤
      P.length + P.length%2 + Q.length := by
  have base := p.budget b q
  dsimp only [bonus]
  by_cases even : P.length%2 = 0
  · simp only [even,ite_self] at *
    omega
  have nz : 0 < Q.length := by cases Q <;> simp_all
  have ends : s v = s u ↔ (Q.length-1)%2 = 0 := by
    have d := parity b (fun w hw => (mem_sdiff.mp (q.sub w hw)).1) q.chain h
      ⟨Q.length-1,by omega⟩
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),Option.some.injEq] at l
    simpa only [List.get_eq_getElem,l] using d
  have e := shifted p b q h
  by_cases same : s x = s u
  · rw [if_pos same] at e
    by_cases a : s v = s x
    · have := ends.mp (a.trans same)
      split_ifs <;> omega
    simp only [a,and_false,ite_false]
    split_ifs <;> omega
  rw [if_neg same] at e
  simp only [Ne.symm same,and_false,ite_false]
  by_cases a : s v = s x
  · have := mt ends.mpr (fun t => same (a.symm.trans t))
    split_ifs <;> omega
  simp only [a,and_false,ite_false]
  omega


section Price
open PPDC.Dual

private def rate (a z : V → ℕ) : Price V where
  b x := (↑(a x - 1 : ℕ) : ℤ) + z x
  e x y := (a x : ℤ) + a y - 1
  symm _ _ := by omega

omit [DecidableEq V] in
private theorem trim (a z : V → ℕ) (hx : a x = 0) (zx : z x = 0) (Q : List V) :
    value (rate a z) (x :: Q) ≤ value (rate a z) Q := by
  cases Q with
  | nil => simp [value,rate,hx,zx,term,links]
  | cons y Q =>
    unfold value
    rw [links,List.getLast?_cons_cons]
    simp only [term,List.head?_cons,Option.elim_some,rate,hx,zx]
    omega

omit [DecidableEq V] in
private theorem turn (a z : V → ℕ) (Q : List V) :
    value (rate a z) Q.reverse = value (rate a z) Q := by
  unfold value
  rw [List.head?_reverse,List.getLast?_reverse,links_reverse]
  omega

omit [DecidableEq V] in
private theorem linksCost (a z : V → ℕ) (Q : List V) :
    links (rate a z).e Q + (↑(Q.length-1 : ℕ) : ℤ) = links (pricing a).e Q := by
  induction Q with
  | nil => simp [links]
  | cons x Q ih =>
    cases Q with
    | nil => simp [links,term]
    | cons y Q =>
      rw [links,links.eq_2 (pricing a).e x (y :: Q)]
      simp only [List.length_cons,List.head?_cons,term,Option.elim_some] at *
      simp only [rate,pricing] at *
      omega

omit [DecidableEq V] in
private theorem endpointCost (a z : V → ℕ) (Q : List V) (h : Q.head? = some x)
    (l : Q.getLast? = some y) (hx : 0 < a x) (hy : 0 < a y) :
    value (rate a z) Q + Q.length + 1 = 2 * ((Q.map a).sum : ℤ) + z x + z y := by
  have pos : 0 < Q.length := by cases Q <;> simp_all
  rw [←value_pricing]
  unfold value
  rw [h,l]
  have e := linksCost a z Q
  simp only [term,Option.elim_some]
  simp only [rate,pricing] at *
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem priced (a z : V → ℕ) (L : ℕ) (minL : 2 ≤ L)
    (zeroBonus : ∀ x, a x = 0 → z x = 0)
    (bound : ∀ Q, List.Nodup Q → List.IsChain G.Adj Q →
      ∀ u v, Q.head? = some u → Q.getLast? = some v →
      2*(Q.map a).sum+1 + z u + z v ≤ L+L%2+Q.length) :
    capped (rate a z) G (L + (L%2 : ℕ) - 2) := by
  intro Q
  induction nn : Q.length using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    intro nd ch
    have peel {R : List V} (num : R.length = n) (nr : R.Nodup) (cr : R.IsChain G.Adj)
        {u : V} (start : R.head? = some u) (zero : a u = 0) :
        value (rate a z) R ≤ L + (L%2 : ℕ) - 2 := by
      obtain ⟨R,rfl⟩ := List.head?_eq_some_iff.mp start
      exact (trim a z zero (zeroBonus u zero) R).trans (ih R.length (by simp at num; omega) R rfl
        (List.nodup_cons.mp nr).2 (List.isChain_cons.mp cr).2)
    by_cases ne : Q = []
    · simp [ne,value,links,term]; omega
    let u := Q.head ne
    let v := Q.getLast ne
    have f : Q.head? = some u := List.head?_eq_some_head ne
    have l : Q.getLast? = some v := List.getLast?_eq_some_getLast ne
    by_cases left : a u = 0
    · exact peel nn nd ch f left
    by_cases right : a v = 0
    · rw [←turn]
      exact peel (R:=Q.reverse) (by simpa using nn) (by simpa) (by simpa [List.isChain_reverse,adj_comm] using ch)
        (by simpa using l) right
    have c := endpointCost a z Q f l (by omega) (by omega)
    have d := bound Q nd ch u v f l
    omega


omit [DecidableEq V] in
/-- The signed edge prices can be compared exactly to ordinary
nonnegative vertex pricing: the residual is one on positive pairs. -/
private theorem score_eq [Fintype V] (a z : V → ℕ)
    (good : ∀ x y, G.Adj x y → 2 ≤ a x + a y) :
    score (rate a z) G =
      2 * ((∑ x, (a x - 1) * (G.degree x + 1) : ℕ) : ℤ) +
      ((∑ x, ∑ y, if G.Adj x y ∧ 0 < a x ∧ 0 < a y then 1 else 0 : ℕ) : ℤ) +
      2 * ((∑ x, z x : ℕ) : ℤ) := by
  let w := fun x => a x - 1
  have step (x y : V) :
      (if G.Adj x y then (rate a z).e x y else 0) =
      (if G.Adj x y then (pricing w).e x y else 0) +
        ((if G.Adj x y ∧ 0 < a x ∧ 0 < a y then 1 else 0 : ℕ) : ℤ) := by
    by_cases h : G.Adj x y
    · have := good x y h
      simp only [h,true_and,ite_true,pricing,w,rate]
      split <;> omega
    simp [h]
  have eq := score_pricing G w
  unfold score at eq ⊢
  simp only [step,sum_add_distrib,←Nat.cast_sum]
  have v : (∑ x, 2 * (rate a z).b x) =
      (∑ x, 2 * (pricing w).b x) + 2 * ((∑ x, z x : ℕ) : ℤ) := by
    simp only [rate,pricing,w,mul_add,sum_add_distrib,←mul_sum,←Nat.cast_sum]
  rw [v]
  unfold w at *
  omega

end Price

section Charge
open PPDC.Dual

private theorem priceBound {U : Finset V} (a z : V → ℕ) {L : ℕ} (lo : 2 ≤ L)
    (zero : ∀ u, a u = 0 → z u = 0)
    (bound : ∀ Q : List V, (∀ z ∈ Q, z ∈ U) → Q.Nodup → Q.IsChain G.Adj →
      ∀ u v, Q.head? = some u → Q.getLast? = some v →
      2*(Q.map a).sum + 1 + z u + z v ≤ L + L%2 + Q.length) :
    (∑ x ∈ U, (a x-1)*(d G U x+1)) + edges G (U.filter fun x => 0 < a x) +
      (∑ u ∈ U, z u) ≤
      ((L-1)/2) * #U := by
  let H := (retained G a).induce (U : Set V)
  let w := fun x : ↥U => a x.val
  have good : ∀ x y, H.Adj x y → 2 ≤ w x + w y := fun _ _ h => h.2
  let r := fun u : ↥U => z u.val
  have cap := priced (G:=H) w r L lo (fun u => zero u.val) (by
    intro Q nd ch u v hd tl
    have h := bound (Q.map Subtype.val)
      (by intro z hz; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz; exact u.property)
      (nd.map Subtype.val_injective)
      ((List.isChain_map _).mpr (ch.imp (fun {_ _} e => e.1)))
      u.val v.val (by rw [List.head?_map,hd]; rfl) (by rw [List.getLast?_map,tl]; rfl)
    simpa [w,r,Function.comp_def] using h)
  have charge := dual_bound (rate w r) H _ cap
  rw [score_eq w r good,Fintype.card_coe] at charge
  let W := U.filter fun z => 0 < a z
  have row (x : ↥U) :
      (∑ y, if H.Adj x y ∧ 0 < w x ∧ 0 < w y then 1 else 0 : ℕ) =
      if 0 < a x.val then d G W x.val else 0 := by
    have aux : (∑ y, if H.Adj x y ∧ 0 < w x ∧ 0 < w y then 1 else 0 : ℕ) =
        ∑ y ∈ U, if (G.Adj x.val y ∧ 0 < a x.val ∧ 0 < a y) then 1 else 0 := by
      rw [←sum_coe_sort U]
      refine sum_congr rfl (fun y _ => ?_)
      apply if_congr _ rfl rfl
      change ((G.Adj x.val y.val ∧ 2 ≤ a x.val + a y.val) ∧ 0 < a x.val ∧ 0 < a y.val) ↔ _
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,by omega⟩,t.2⟩⟩
    rw [aux]
    by_cases h : 0 < a x.val
    · simp only [h,true_and,ite_true]
      unfold W d N
      rw [filter_filter,card_filter]
      simp only [and_comm]
    simp [h]
  have row2 (x : ↥U) :
      (w x-1)*(H.degree x+1) = (a x.val-1)*(d G U x.val+1) := by
    by_cases large : 2 ≤ a x.val
    · have e : d (retained G a) U x.val = d G U x.val := by
        unfold d
        congr 1
        ext y
        simp only [N,mem_filter]
        exact ⟨fun t => ⟨t.1,t.2.1⟩,fun t => ⟨t.1,t.2,by omega⟩⟩
      unfold w H
      rw [EvenCore.degree_in,e]
    simp [w,show a x.val - 1 = 0 by omega]
  erw [sum_congr (s₁:=univ) rfl (fun x _ => row x)] at charge
  simp only [row2] at charge
  rw [sum_coe_sort U (fun x => (a x-1)*(d G U x+1)),
    sum_coe_sort U (fun x => if 0 < a x then d G W x else 0),←sum_filter,hand] at charge
  have rs : ∑ u, r u = ∑ u ∈ U, z u := sum_coe_sort U z
  rw [rs] at charge
  have ar : (L : ℤ) + ↑(L%2) - 2 = 2 * (↑((L-1)/2 : ℕ) : ℤ) := by omega
  rw [ar,mul_assoc,←Nat.cast_mul] at charge
  omega

end Charge

/-- Augmented parity charge for a prescribed-end path which cannot be
lengthened by two vertices. The last term counts the positive exterior
vertices in the starting part when the path has odd order. -/
theorem price (p : Stuck G S x y P) (b : Bip G S s) (lo : 4 ≤ P.length) :
    let U := S \ P.toFinset
    let a := d G P.toFinset
    let W := U.filter fun z => 0 < a z
    (∑ z ∈ U, (a z-1)*(d G U z+1)) + edges G W +
      P.length%2 * #(W.filter fun z => s z = s x) ≤ ((P.length-1)/2) * #U := by
  let U := S \ P.toFinset
  let a := d G P.toFinset
  let z := bonus a s x P.length
  have pay := priceBound (G:=G) (U:=U) a z (L:=P.length) (by omega)
    (fun u h => by simp [z,bonus,h])
    (fun Q sub nd ch _ _ h l => extra p b ⟨sub,nd,ch⟩ h l)
  have credits : ∑ u ∈ U, z u = P.length%2 * #((U.filter fun u => 0 < a u).filter fun u =>
      s u = s x) := by
    unfold z bonus
    rw [filter_filter,← sum_filter,sum_const,smul_eq_mul,mul_comm]
  rw [credits] at pay
  exact pay

#print axioms Erdos556.OddEarly.splice
#print axioms Erdos556.OddEarly.parity
#print axioms Erdos556.OddEarly.price
end Erdos556.OddEarly
