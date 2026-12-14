import Erdos556.OddBipParity
import Erdos556.OddSmallCaps
import Erdos556.OddLower
import Erdos556.OddParity

/-! Prescribed paths in a strict bipartite optimum.
The two copies of each exterior contact use *opposite* parity classes.
For a spine with an odd number of vertices we pad one copy by one. -/
namespace Erdos556.OddSmall.Low
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {P Q : List V} {s : V → Bool}


structure Stuck (G : SimpleGraph V) (S : Finset V) (x y : V)
    (P : List V) : Prop where
  path : PathOn G S x y P
  block : ¬ ∃ R : List V, PathOn G S x y R ∧ R.length = P.length+2

structure Outside (G : SimpleGraph V) (S : Finset V) (P Q : List V) : Prop where
  sub : ∀ u ∈ Q, u ∈ S \ P.toFinset
  nd : Q.Nodup
  chain : Q.IsChain G.Adj

namespace Stuck
omit [DecidableRel G.Adj] in
private theorem splice (s : Stuck G S x y P) (q : Outside G S P Q)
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
theorem reverse (p : Stuck G S x y P) : Stuck G S y x P.reverse := by
  obtain ⟨nd,sub,ch,h,l⟩ := p.path
  refine ⟨⟨by simpa,by simpa,by simpa [List.isChain_reverse,adj_comm] using ch,
    by simpa,by simpa⟩,?_⟩
  rintro ⟨R,⟨nd,sub,ch,h,l⟩,len⟩
  exact p.block ⟨R.reverse,⟨by simpa,by simpa,by simpa [List.isChain_reverse,adj_comm] using ch,
    by simpa,by simpa⟩,by simpa using len⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem parity (b : Bip G S s) (sub : ∀ z ∈ P, z ∈ S) (ch : P.IsChain G.Adj)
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
    · exact False.elim (p.splice q lt (by omega) (mem_filter.mp a).2 (mem_filter.mp d).2)
    · have h : j = l := Fin.ext (by omega)
      have i' : i = k := Fin.ext same
      subst i j
      rfl
    · exact False.elim (p.splice q gt (by omega) (mem_filter.mp d).2 (mem_filter.mp a).2)
  have nz : 0 < Q.length := by cases Q <;> simp_all
  rw [size] at lim
  unfold r t at *
  split_ifs at * <;> omega

theorem budget (p : Stuck G S x y P) (b : Bip G S s) (q : Outside G S P Q) :
    2*(Q.map (d G P.toFinset)).sum + 1 ≤ P.length + P.length % 2 + Q.length := by
  obtain ⟨nd,sub,ch,f,l⟩ := p.path
  have pn : 0 < P.length := by cases P <;> simp_all
  by_cases h : Q = []
  · simp [h]; omega
  let z := Q.head h
  have hd : Q.head? = some z := List.head?_eq_some_head h
  have a := p.shifted b q hd
  have rev : Outside G S P.reverse Q := ⟨by simpa using q.sub,q.nd,q.chain⟩
  have u := p.reverse.shifted b rev hd
  simp only [List.length_reverse,List.toFinset_reverse] at u
  have le := parity b sub ch f ⟨P.length-1,by omega⟩
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),Option.some.injEq] at l
  simp only [List.get_eq_getElem,l] at le
  by_cases same : s x = s y
  · have one := le.mp same.symm
    split_ifs at a <;> omega
  have two := mt le.mpr (Ne.symm same)
  have sw : s x = s z ↔ s y ≠ s z := by revert same; cases s x <;> cases s y <;> cases s z <;> simp
  split_ifs at * <;> first | omega | tauto

end Stuck

section Price
open PPDC.Dual

def rate (a : V → ℕ) : Price V where
  b x := (↑(a x - 1 : ℕ) : ℤ)
  e x y := (a x : ℤ) + a y - 1
  symm _ _ := by omega

omit [DecidableEq V] in
private theorem trim (a : V → ℕ) (hx : a x = 0) (Q : List V) :
    value (rate a) (x :: Q) ≤ value (rate a) Q := by
  cases Q with
  | nil => simp [value,rate,hx,term,links]
  | cons y Q =>
    unfold value
    rw [links,List.getLast?_cons_cons]
    simp only [term,List.head?_cons,Option.elim_some,rate,hx]
    omega

omit [DecidableEq V] in
private theorem turn (a : V → ℕ) (Q : List V) :
    value (rate a) Q.reverse = value (rate a) Q := by
  unfold value
  rw [List.head?_reverse,List.getLast?_reverse,links_reverse]
  omega

omit [DecidableEq V] in
private theorem linksCost (a : V → ℕ) (Q : List V) :
    links (rate a).e Q + (↑(Q.length-1 : ℕ) : ℤ) = links (pricing a).e Q := by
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
private theorem endpointCost (a : V → ℕ) (Q : List V) (h : Q.head? = some x)
    (l : Q.getLast? = some y) (hx : 0 < a x) (hy : 0 < a y) :
    value (rate a) Q + Q.length + 1 = 2 * ((Q.map a).sum : ℤ) := by
  have pos : 0 < Q.length := by cases Q <;> simp_all
  rw [←value_pricing]
  unfold value
  rw [h,l]
  have e := linksCost a Q
  simp only [term,Option.elim_some]
  simp only [rate,pricing] at *
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem priced (a : V → ℕ) (L : ℕ) (minL : 2 ≤ L)
    (bound : ∀ Q, List.Nodup Q → List.IsChain G.Adj Q →
      2*(Q.map a).sum+1 ≤ L+L%2+Q.length) :
    capped (rate a) G (L + (L%2 : ℕ) - 2) := by
  intro Q
  induction nn : Q.length using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    intro nd ch
    have peel {R : List V} (num : R.length = n) (nr : R.Nodup) (cr : R.IsChain G.Adj)
        {z : V} (start : R.head? = some z) (zero : a z = 0) :
        value (rate a) R ≤ L + (L%2 : ℕ) - 2 := by
      obtain ⟨R,rfl⟩ := List.head?_eq_some_iff.mp start
      exact (trim a zero R).trans (ih R.length (by simp at num; omega) R rfl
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
    have c := endpointCost a Q f l (by omega) (by omega)
    have d := bound Q nd ch
    omega

omit [DecidableEq V] in
/-- The signed edge prices can be compared exactly to ordinary
nonnegative vertex pricing: the residual is one on positive pairs. -/
private theorem score_eq [Fintype V] (a : V → ℕ)
    (good : ∀ x y, G.Adj x y → 2 ≤ a x + a y) :
    score (rate a) G =
      2 * ((∑ x, (a x - 1) * (G.degree x + 1) : ℕ) : ℤ) +
      ((∑ x, ∑ y, if G.Adj x y ∧ 0 < a x ∧ 0 < a y then 1 else 0 : ℕ) : ℤ) := by
  let w := fun x => a x - 1
  have step (x y : V) :
      (if G.Adj x y then (rate a).e x y else 0) =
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
  rw [← add_assoc]
  exact congrArg (· + _) eq

end Price

section Charge
open PPDC.Dual

private theorem priceBound {U : Finset V} (a : V → ℕ) {L : ℕ} (lo : 2 ≤ L)
    (bound : ∀ Q : List V, (∀ z ∈ Q, z ∈ U) → Q.Nodup → Q.IsChain G.Adj →
      2*(Q.map a).sum + 1 ≤ L + L%2 + Q.length) :
    (∑ x ∈ U, (a x-1)*(d G U x+1)) + edges G (U.filter fun x => 0 < a x) ≤
      ((L-1)/2) * #U := by
  let H := (retained G a).induce (U : Set V)
  let w := fun x : ↥U => a x.val
  have good : ∀ x y, H.Adj x y → 2 ≤ w x + w y := fun _ _ h => h.2
  have cap := priced (G:=H) w L lo (by
    intro Q nd ch
    have h := bound (Q.map Subtype.val)
      (by intro z hz; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz; exact u.property)
      (nd.map Subtype.val_injective)
      ((List.isChain_map _).mpr (ch.imp (fun {_ _} e => e.1)))
    simpa [w,Function.comp_def] using h)
  have charge := dual_bound (rate w) H _ cap
  rw [score_eq w good,Fintype.card_coe] at charge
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
  have ar : (L : ℤ) + ↑(L%2) - 2 = 2 * (↑((L-1)/2 : ℕ) : ℤ) := by omega
  rw [ar,mul_assoc,←Nat.cast_mul] at charge
  omega

end Charge

variable {k : ℕ}

private theorem excess (a d k : ℕ) (cap : a ≤ k+1) :
    (k+1)*a ≤ (a-1)*(d+1) + k*(k-d) + (if 0 < a then k+1 else 0) := by
  by_cases h : a = 0
  · simp [h]
  rw [if_pos (show 0 < a by omega)]
  have e := Nat.mul_le_mul_left (a-1) (show k+1 ≤ d+1+(k-d) by omega)
  have u := Nat.mul_le_mul_right (k-d) (show a-1 ≤ k by omega)
  rw [Nat.mul_add (a-1) (d+1), Nat.mul_comm (a-1) (k+1), Nat.mul_sub, Nat.mul_one] at e
  omega

omit [DecidableEq V] in
private theorem positive_bound {U : Finset V} (a : V → ℕ)
    (small : ∀ x ∈ U, a x ≤ k+1) :
    (k+1)*(∑ x ∈ U, a x) ≤
      (∑ x ∈ U, (a x-1)*(d G U x+1)) + k*shortfall G k U +
        (k+1)*#(U.filter fun x => 0 < a x) := by
  have t := sum_le_sum (s:=U) (fun x hx => excess (a x) (d G U x) k (small x hx))
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,sum_const,smul_eq_mul,
    Nat.mul_comm _ (k+1)] at t
  exact t

private theorem lost_edges {U : Finset V} (W : Finset V) (sub : W ⊆ U)
    {D : ℕ} (cap : ∀ x ∈ U, d G U x ≤ D) :
    edges G U ≤ edges G W + D*(#U-#W) := by
  have h := EvenCore.peel G (show U \ W ⊆ U from sdiff_subset)
  have eq : U \ (U \ W) = W := by
    ext x
    simp only [mem_sdiff]
    have f : x ∈ W → x ∈ U := fun u => sub u
    tauto
  rw [eq] at h
  apply h.trans
  have h' := sum_le_sum (s:=U \ W) fun x hx => cap x (mem_sdiff.mp hx).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,Nat.mul_comm] at h'
  exact Nat.add_le_add_left h' _

private theorem balance {T A D m H E R F J w : ℕ}
    (dk : k+1 ≤ D) (wm : w ≤ m)
    (pay : R+E ≤ H*m)
    (positive : (k+1)*A ≤ R+k*F+(k+1)*w)
    (cost : J ≤ E+D*(m-w))
    (lower : T+F ≤ A) (all : k*m+T ≤ A+J) :
    D*(k+1)*T + (k+1)*k*m ≤ D*(H+k+1)*m := by
  have nz : 1 ≤ D := by omega
  have de : k*D ≤ (D-1)*(k+1) := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm k D]
    omega
  have c1 := Nat.mul_le_mul_left D pay
  have c2 := Nat.mul_le_mul_left D positive
  have c3 := Nat.mul_le_mul_left (k+1) cost
  have c4 := Nat.mul_le_mul_left ((D-1)*(k+1)) lower
  have c5 := Nat.mul_le_mul_left (k+1) all
  have c6 := Nat.mul_le_mul_right F de
  have c7 := Nat.mul_le_mul_right E dk
  have c8 := congrArg (fun z => (k+1)*D*z) (Nat.sub_add_cancel wm)
  have c9 := congrArg (fun z => z*(k+1)*T) (Nat.sub_add_cancel nz)
  have ca := congrArg (fun z => z*(k+1)*A) (Nat.sub_add_cancel nz)
  grind

omit [DecidableRel G.Adj] in
private theorem parityCap (b : Bip G S s) (nd : P.Nodup)
    (sub : ∀ z ∈ P, z ∈ S) (ch : P.IsChain G.Adj) (f : P.head? = some x) :
    ∀ w : Bool, P.length/2 ≤ #(P.toFinset.filter fun z => s z = w) := by
  intro w
  let t := if s x = w then 0 else 1
  have t1 : t ≤ 1 := by unfold t; split <;> omega
  let i := fun j : ℕ => if h : 2*j+t < P.length then P[2*j+t] else x
  have gi (j : ℕ) (hj : j ∈ range (P.length/2)) : 2*j+t < P.length := by
    rw [mem_range] at hj; omega
  rw [←card_range (P.length/2)]
  apply card_le_card_of_injOn i
  · intro j hj
    have h := Stuck.parity b sub ch f ⟨2*j+t,gi j hj⟩
    unfold i
    rw [dif_pos (gi j hj)]
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),?_⟩
    simp only [List.get_eq_getElem] at h
    by_cases he : s x = w
    · rw [←he]
      exact h.mpr (by simp [t,he])
    have n := mt h.mp (by simp [t,he])
    revert n he
    cases s x <;> cases w <;> simp
  intro u hu v hv e
  unfold i at e
  rw [dif_pos (gi u hu),dif_pos (gi v hv)] at e
  have := nd.getElem_inj_iff.mp e
  omega


private theorem quarter (b : Bip G S s) {C : Finset V} (cs : C ⊆ S) :
    edges G C ≤ #C * #C / 4 := by
  have cap : 4 * edges G C ≤ #C * #C := by
    exact OddBlock.mantel G (noOdd b cs)
  omega

def viable (k L N : ℕ) : Prop :=
  let D := 4*k-L/2
  let T := k*L+1-L*L/4
  D*((L-1)/2+k+1)*(N-L) < D*(k+1)*T + (k+1)*k*(N-L)

instance (k L N : ℕ) : Decidable (viable k L N) := by unfold viable; infer_instance

theorem extend (b : Bip G S s) (st : strict G k S)
    (limit : ∀ w, #(S.filter fun z => s z = w) ≤ 4*k)
    (path : PathOn G S x y P) (lo : 2 ≤ P.length) (hi : P.length ≤ 2*k)
    (yes : viable k P.length (#S)) :
    ∃ R : List V, PathOn G S x y R ∧ R.length = P.length+2 := by
  by_contra no
  have p : Stuck G S x y P := ⟨path,no⟩
  let L := P.length
  let D := 4*k-L/2
  let C := P.toFinset
  let U := S \ C
  let W := U.filter fun z => 0 < d G C z
  let T := k*L+1-L*L/4
  obtain ⟨nd,sub,ch,h,_⟩ := path
  have pc : C ⊆ S := fun _ hm => sub _ (List.mem_toFinset.mp hm)
  have size : #C = L := List.toFinset_card_of_nodup nd
  have sum : #U + L = #S := (congrArg (#U + ·) size.symm).trans (card_sdiff_add_card_eq_card pc)
  have small (z : V) (hz : z ∈ U) : d G C z ≤ k+1 := by
    have le := p.budget b (Q:=[z]) ⟨by simpa [U,C] using hz,by simp,by simp⟩
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
      List.length_nil] at le
    change d G P.toFinset z ≤ k+1
    omega
  have cap (z : V) (hz : z ∈ U) : d G U z ≤ D := by
    let R := C.filter fun u => s u = !(s z)
    have u : N G U z ∪ R ⊆ S.filter fun v => s v = !(s z) := by
      intro v hv
      rcases mem_union.mp hv with n|r
      · obtain ⟨q,e⟩ := mem_filter.mp n
        have vs := (mem_sdiff.mp q).1
        have a := b _ (mem_sdiff.mp hz).1 v vs e
        apply mem_filter.mpr
        refine ⟨vs,?_⟩
        revert a
        cases s z <;> cases s v <;> simp
      exact mem_filter.mpr ⟨pc (mem_filter.mp r).1,(mem_filter.mp r).2⟩
    have sep : Disjoint (N G U z) R := disjoint_left.mpr fun _ hv r =>
      (mem_sdiff.mp (mem_filter.mp hv).1).2 (mem_filter.mp r).1
    have e := (card_le_card u).trans (limit _)
    rw [card_union_of_disjoint sep] at e
    have a : L/2 ≤ #R := parityCap b nd sub ch h _
    unfold D d
    omega
  have charge := priceBound (G:=G) (U:=U) (d G C) lo
    (fun Q mem nq chain => p.budget b ⟨mem,nq,chain⟩)
  have paid := positive_bound (G:=G) _ small
  have cost := lost_edges W (filter_subset ..) cap
  have area := quarter b pc
  have demand := demands G (strict_block G st) pc (by omega)
  rw [size] at demand area
  simp only [Nat.mul_zero,Nat.add_zero] at demand
  change k*L + shortfall G k U < edges G C + OddGeneral.contacts G C U ∧
    k*(#S) < edges G C + OddGeneral.contacts G C U + edges G U at demand
  have large : L*L/4 ≤ k*L := by
    have e := Nat.mul_le_mul_right L (show L ≤ 4*k by omega)
    rw [Nat.mul_assoc] at e
    omega
  have lb : T + shortfall G k U ≤ OddGeneral.contacts G C U := by unfold T; omega
  have whole : k*#U + T ≤ OddGeneral.contacts G C U + edges G U := by
    rw [←sum,Nat.mul_add] at demand
    unfold T
    omega
  have pay := balance (D:=D) (w:=#W) (by unfold D L; omega)
    (card_filter_le ..) charge paid cost lb whole
  rw [show #U = #S-L by omega] at pay
  exact Nat.not_le_of_gt yes pay

private theorem tested :
    ∀ i : Fin 6, ∀ j : Fin 19,
      let k := 10+i.val
      let L := 10+j.val
      L ≤ 2*k-2 → viable k L (8*k) := by
  decide +kernel

private theorem shrink {L N M : ℕ} (h : viable k L M) (lt : N ≤ M)
    (big : k+1 ≤ 4*k-L/2) : viable k L N := by
  let D := 4*k-L/2
  let H := (L-1)/2
  let T := k*L+1-L*L/4
  have le : (k+1)*k ≤ D*(H+k+1) := Nat.mul_le_mul big (by omega)
  have sh := Nat.mul_le_mul_right (M-L-(N-L)) le
  have w := Nat.sub_add_cancel (show N-L ≤ M-L by omega)
  have p := congrArg (fun u => (k+1)*k*u) w
  have q := congrArg (fun u => D*(H+k+1)*u) w
  simp only [Nat.mul_add _ (M-L-(N-L))] at p q
  change D*(H+k+1)*(M-L) < D*(k+1)*T + (k+1)*k*(M-L) at h
  change D*(H+k+1)*(N-L) < D*(k+1)*T + (k+1)*k*(N-L)
  omega

/-- Every prescribed path on at least ten vertices extends by two
(up to the indicated range). The proof allows the entire order 8k. -/
theorem extend10 (hk : 10 ≤ k) (up : k ≤ 15)
    (b : Bip G S s) (st : strict G k S)
    (limit : ∀ w, #(S.filter fun z => s z = w) ≤ 4*k)
    (path : PathOn G S x y P) (lo : 10 ≤ P.length) (hi : P.length ≤ 2*k-2) :
    ∃ R : List V, PathOn G S x y R ∧ R.length = P.length+2 := by
  have size : #S ≤ 8*k := by
    have a := card_filter_add_card_filter_not (s:=S) (fun z => s z = true)
    have h : (fun z => ¬ s z = true) = (fun z => s z = false) := by ext; simp
    have t : #(S.filter fun z => ¬s z = true) ≤ 4*k := by
      simpa using limit false
    have l := limit true
    omega
  apply extend b st limit path (by omega) (by omega)
  apply shrink _ size (by omega)
  have h := tested ⟨k-10,by omega⟩ ⟨P.length-10,by omega⟩
  simpa only [Nat.add_sub_of_le hk,Nat.add_sub_of_le lo] using h (by simp;omega)

#print axioms Erdos556.OddSmall.Low.extend10

structure Initial (G : SimpleGraph V) (S : Finset V) (x y : V) (P : List V) : Prop where
  path : PathOn G S x y P
  long : 10 ≤ P.length
  least : ∀ R : List V, PathOn G S x y R → 10 ≤ R.length → P.length ≤ R.length

namespace Initial

omit [DecidableRel G.Adj] [DecidableEq V] in
theorem cut (p : Initial G S x y P) {i j : Fin P.length} (lt : i.val < j.val)
    {R : List V} (nd : R.Nodup) (sub : ∀ z ∈ R, z ∈ S)
    (out : ∀ z ∈ R, z ∉ P) (ch : R.IsChain G.Adj)
    (a : ∀ z ∈ R.head?, G.Adj (P.get i) z) (b : ∀ z ∈ R.getLast?, G.Adj z (P.get j))
    (direct : R = [] → G.Adj (P.get i) (P.get j)) :
    j.val ≤ i.val+1+R.length ∨ P.length+R.length ≤ j.val-i.val+8 := by
  obtain ⟨np,ins,path,head,last⟩ := p.path
  let A := P.take (i.val+1)
  let B := P.drop j.val
  have ma : A ⊆ P := fun _ t => List.mem_of_mem_take t
  have mb : B ⊆ P := fun _ t => List.mem_of_mem_drop t
  have dis : A.Disjoint B := by
    intro z h k
    obtain ⟨u,hu,e⟩ := List.mem_iff_getElem.mp h
    obtain ⟨v,hv,f⟩ := List.mem_iff_getElem.mp k
    unfold A at hu e
    unfold B at hv f
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at f
    have t := (List.getElem_inj np).mp (e.trans f.symm)
    rw [List.length_take] at hu
    omega
  have na : A.Nodup := np.sublist (List.take_sublist _ _)
  have nb : B.Nodup := np.sublist (List.drop_sublist _ _)
  have la : A.getLast? = some (P.get i) := by simp [A,List.getLast?_take]
  have fb : B.head? = some (P.get j) := by simp [B,List.head?_drop]
  have link : (A ++ R).IsChain G.Adj :=
    List.isChain_append.mpr ⟨path.take _,ch,by simpa [la] using a⟩
  have way : PathOn G S x y (A ++ R ++ B) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · apply (na.append nd (fun _ h k => out _ k (ma h))).append nb
      intro z h k
      rcases List.mem_append.mp h with t|t
      · exact dis t k
      · exact out _ t (mb k)
    · intro z hz
      rcases List.mem_append.mp hz with t|t
      · rcases List.mem_append.mp t with h|h
        · exact ins _ (ma h)
        · exact sub _ h
      · exact ins _ (mb t)
    · refine List.isChain_append.mpr ⟨link,path.drop _,?_⟩
      by_cases h : R = []
      · simpa [h,la,fb] using direct h
      simpa [List.getLast?_append_of_ne_nil _ h,fb] using b
    · simp [List.head?_append,A,List.head?_take,head]
    · simp [List.getLast?_append,B,List.getLast?_drop,last,show ¬P.length ≤ j.val by omega]
  have l := p.least _ way
  simp only [A,B,List.length_append,List.length_take,List.length_drop] at l
  omega

private def slots (b : ℕ) :=
  ((range 8) ×ˢ (range 8)).filter fun z => z.1 + z.2 ≤ 7 ∧ (z.1 + z.2) % 2 = b

private theorem slotsBound (b : ℕ) (h : b ≤ 1) : #(slots b) ≤ 20 := by
  have r : b = 0 ∨ b = 1 := by omega
  rcases r with rfl|rfl <;> decide +kernel

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem odd (p : Initial G S x y P) (b : Bip G S s)
    {i j : Fin P.length} (e : G.Adj (P.get i) (P.get j)) : i.val%2 ≠ j.val%2 := by
  obtain ⟨_,sub,ch,f,_⟩ := p.path
  have u := Stuck.parity b sub ch f i
  have v := Stuck.parity b sub ch f j
  have h := b _ (sub _ (P.get_mem _)) _ (sub _ (P.get_mem _)) e
  revert h u v
  cases s (P.get i) <;> cases s (P.get j) <;> cases s x <;> simp <;> omega

theorem internal (p : Initial G S x y P) (b : Bip G S s) :
    edges G P.toFinset ≤ P.length+20 := by
  let f := fun i : ℕ => P[i]?.getD x
  have fv (i : Fin P.length) : f i.val = P.get i := by simp [f]
  let A := (range P.length).image fun i => (f i, f (i+1))
  let B := (slots (P.length%2)).image fun z => (f z.1,f (P.length-1-z.2))
  let D := A ∪ B
  have front {i j : Fin P.length} (lt : i.val < j.val) (e : G.Adj (P.get i) (P.get j)) :
      (P.get i,P.get j) ∈ D := by
    have cap := p.cut lt (R:=[]) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (fun _ => e)
    simp only [List.length_nil,Nat.add_zero] at cap
    rcases cap with le|far
    · apply mem_union_left
      exact mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,by simp only [show i.val+1=j.val by omega,fv]⟩
    have o := p.odd b e
    apply mem_union_right
    refine mem_image.mpr ⟨(i.val,P.length-1-j.val),?_,?_⟩
    · simp only [slots,mem_filter,mem_product,mem_range]
      omega
    · simp only [show P.length-1-(P.length-1-j.val) = j.val by omega,fv]
  let C := P.toFinset
  let E := (C ×ˢ C).filter fun z => G.Adj z.1 z.2
  have count : #E = 2*edges G C := by
    rw [←hand]
    unfold E
    rw [card_filter,sum_product]
    simp only [d,N,card_filter]
  have sub : E ⊆ D ∪ D.image Prod.swap := by
    rintro ⟨u,v⟩ h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨l,r⟩ := mem_product.mp m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp l)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp r)
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · exact mem_union_left _ (front lt e)
    · have := Fin.ext eq
      subst i
      exact absurd rfl e.ne
    exact mem_union_right _ (mem_image.mpr ⟨_,front gt e.symm,rfl⟩)
  have ac : #A ≤ P.length := card_image_le.trans (card_range _).le
  have bc : #B ≤ 20 := card_image_le.trans (slotsBound _ (by omega))
  have dc : #D ≤ #A + #B := card_union_le ..
  have ec := (card_le_card sub).trans (card_union_le ..)
  have ic : #(D.image Prod.swap) ≤ #D := card_image_le
  change edges G C ≤ _
  omega

theorem window (p : Initial G S x y P) (b : Bip G S s) (long : 21 ≤ P.length)
    {z : V} (hz : z ∈ S \ P.toFinset) :
    d G (P.take (P.length-5)).toFinset z ≤ 2 := by
  let T := P.take (P.length-5)
  let C := N G T.toFinset z
  have pos (v : V) (hv : v ∈ C) : ∃ i : Fin P.length, i.val < P.length-5 ∧ P.get i = v := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (mem_filter.mp hv).1)
    unfold T at hi e
    rw [List.length_take] at hi
    rw [List.getElem_take] at e
    exact ⟨⟨i,by omega⟩,by simp;omega,e⟩
  have space {i j : Fin P.length} (a : P.get i ∈ C) (d : P.get j ∈ C) (lt : i.val < j.val) :
      j.val = i.val+2 ∨ P.length ≤ j.val-i.val+7 := by
    obtain ⟨zs,out⟩ := mem_sdiff.mp hz
    have nz : z ∉ P := fun h => out (List.mem_toFinset.mpr h)
    have za : G.Adj z (P.get i) := (mem_filter.mp a).2
    have zd : G.Adj z (P.get j) := (mem_filter.mp d).2
    have cap := p.cut lt (R:=[z]) (by simp) (by simp [zs]) (by simp [nz]) (by simp)
      (by simpa using za.symm) (by simpa using zd) (by simp)
    have adj : j.val ≠ i.val+1 := by
      intro eq
      obtain ⟨_,sub,ch,_,_⟩ := p.path
      have ed : G.Adj (P.get i) (P.get j) := by
        simpa only [List.get_eq_getElem,←eq] using ch.getElem i.val (by omega)
      have mi := sub _ (P.get_mem i)
      have mj := sub _ (P.get_mem j)
      have u := b _ zs _ mi za
      have v := b _ zs _ mj zd
      have w := b _ mi _ mj ed
      revert u v w
      cases s z <;> cases s (P.get i) <;> cases s (P.get j) <;> simp
    simp only [List.length_cons,List.length_nil] at cap
    omega
  change #C ≤ 2
  by_cases h : C.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  let J := univ.filter fun i : Fin P.length => P.get i ∈ C ∧ i.val < P.length-5
  have hj : J.Nonempty := by
    obtain ⟨u,m⟩ := h
    obtain ⟨i,hi,rfl⟩ := pos _ m
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,m,hi⟩⟩
  obtain ⟨i,mi,min⟩ := exists_min_image J Fin.val hj
  have ci := (mem_filter.mp mi).2.1
  have rest : #(C.erase (P.get i)) ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨vj,vp⟩ := mem_erase.mp hv
    obtain ⟨wj,wp⟩ := mem_erase.mp hw
    obtain ⟨j,jb,rfl⟩ := pos _ vp
    obtain ⟨k,kb,rfl⟩ := pos _ wp
    have ij : i.val < j.val := lt_of_le_of_ne (min j (mem_filter.mpr ⟨mem_univ _,vp,jb⟩))
      (fun e => vj (congrArg P.get (Fin.ext e.symm)))
    have ik : i.val < k.val := lt_of_le_of_ne (min k (mem_filter.mpr ⟨mem_univ _,wp,kb⟩))
      (fun e => wj (congrArg P.get (Fin.ext e.symm)))
    have a := space ci vp ij
    have d := space ci wp ik
    rcases Nat.lt_trichotomy j.val k.val with lt|e|gt
    · have := space vp wp lt; omega
    · exact congrArg P.get (Fin.ext e)
    · have := space wp vp gt; omega
  have := card_erase_add_one ci
  omega

private theorem cost {C W : Finset V} (st : strict G k S)
    (sub : C ⊆ S) (ws : W ⊆ C) (nz : 0 < #W) :
    k * #W < edges G C + ∑ z ∈ S \ C, d G W z := by
  have inside := ws.trans sub
  have low := st (S \ W) (Finset.ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset,fun e => by have := card_sdiff_add_card_eq_card inside; rw [e] at this;omega⟩)
  have sub' : C \ W ⊆ S \ W := sdiff_subset_sdiff sub (Subset.refl _)
  have eq : (S \ W) \ (C \ W) = S \ C := by
    ext z
    simp only [mem_sdiff]
    have := fun h : z ∈ W => ws h
    tauto
  let U := S \ C
  have shift (A : Finset V) : (∑ x ∈ A, d G U x) = ∑ x ∈ U, d G A x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G A U (fun _ => 1)
  have split : (∑ x ∈ U, d G C x) = (∑ x ∈ U, d G W x) + ∑ x ∈ U, d G (C \ W) x := by
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun x _ => split_d G ws x)
  rw [split_edges G sub',eq,split_edges G sub,shift,shift,split,
    ←card_sdiff_add_card_eq_card inside,Nat.mul_add] at low
  change k*#W < edges G C + ∑ x ∈ U, d G W x
  omega

theorem short (p : Initial G S x y P) (b : Bip G S s) (st : strict G k S)
    (cap : #S ≤ 8*k) (hk : 10 ≤ k) : P.length ≤ 2*k := by
  by_contra! bad
  have big : 21 ≤ P.length := by omega
  let C := P.toFinset
  let W := (P.take (P.length-5)).toFinset
  have cs : C ⊆ S := fun z hz => p.path.2.1 _ (List.mem_toFinset.mp hz)
  have wc : W ⊆ C := fun z hz =>
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hz))
  have ws : #W = P.length-5 := by
    unfold W
    rw [List.toFinset_card_of_nodup (p.path.1.sublist (List.take_sublist _ _)),List.length_take]
    omega
  have ext : (∑ z ∈ S \ C, d G W z) ≤ 2*(#S-P.length) := by
    have h := sum_le_sum (s:=S \ C) fun z hz => p.window b big hz
    have eq : #C = P.length := List.toFinset_card_of_nodup p.path.1
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset cs,eq,Nat.mul_comm] at h
    exact h
  have a := cost st cs wc (by omega)
  have e : edges G C ≤ P.length+20 := p.internal b
  have le : P.length ≤ #S := (List.toFinset_card_of_nodup p.path.1).symm.le.trans (card_le_card cs)
  have t := Nat.mul_le_mul_right (#W) hk
  omega

end Initial

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem initial (h : ∃ Q : List V, PathOn G S x y Q ∧ 10 ≤ Q.length) :
    ∃ P, Initial G S x y P := by
  classical
  let good := fun n => ∃ P, PathOn G S x y P ∧ 10 ≤ P.length ∧ P.length = n
  have ex : ∃ n, good n := by obtain ⟨Q,q,l⟩ := h; exact ⟨_,Q,q,l,rfl⟩
  obtain ⟨P,pp,len,e⟩ := Nat.find_spec ex
  refine ⟨P,pp,len,?_⟩
  intro R path large
  rw [e]
  exact Nat.find_min' ex ⟨R,path,large,rfl⟩

theorem exact_path (hk : 10 ≤ k) (up : k ≤ 15)
    (b : Bip G S s) (st : strict G k S)
    (limit : ∀ w, #(S.filter fun z => s z = w) ≤ 4*k)
    (start : ∃ Q : List V, PathOn G S x y Q ∧ 10 ≤ Q.length) :
    ∃ Q : List V, PathOn G S x y Q ∧ Q.length = if s x = s y then 2*k-1 else 2*k := by
  have size : #S ≤ 8*k := by
    have a := card_filter_add_card_filter_not (s:=S) (fun z => s z = true)
    have t : #(S.filter fun z => ¬s z = true) ≤ 4*k := by simpa using limit false
    have l := limit true
    omega
  obtain ⟨P,p⟩ := initial start
  have key (Q : List V) (q : PathOn G S x y Q) (l : 10 ≤ Q.length) (u : Q.length ≤ 2*k) :
      ∃ R, PathOn G S x y R ∧ R.length = if s x = s y then 2*k-1 else 2*k := by
    induction n : 2*k-Q.length using Nat.strong_induction_on generalizing Q with
    | h i ih =>
      by_cases short : Q.length ≤ 2*k-2
      · obtain ⟨R,r,e⟩ := extend10 hk up b st limit q l short
        exact ih (2*k-R.length) (by omega) R r (by omega) (by omega) rfl
      obtain ⟨nd,sub,ch,f,last⟩ := q
      have pr := Stuck.parity b sub ch f ⟨Q.length-1,by omega⟩
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at last
      simp only [List.get_eq_getElem,last] at pr
      refine ⟨Q,⟨nd,sub,ch,f,?_⟩,?_⟩
      · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),last]
      split
      · rename_i e; have := pr.mp e.symm; omega
      · rename_i e; have := mt pr.mpr (Ne.symm e); omega
  exact key P p.path p.long (p.short b st size hk)

#print axioms Erdos556.OddSmall.Low.exact_path

section Leaf
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour OddBlock OddLower
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T A B : Finset V} {x y z : V} {s : V → Bool} {k : ℕ}

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem rev {L : List V} (h : Route G S x y L) :
    Route G S y x L.reverse := by
  refine ⟨by simpa using h.stop,by simpa using h.head,
    fun _ hx => h.inside _ (List.mem_reverse.mp hx),by simpa using h.nd,?_⟩
  exact List.isChain_reverse.mpr (h.chain.imp fun _ _ e => e.symm)

omit [DecidableRel G.Adj] in
private theorem ends {n : ℕ} {w : ℕ → V} (sub : ({x,y} : Finset V) ⊆ S)
    (p : OddEar.Ear G S {x,y} n w) :
    ∃ L : List V, Route G S x y L ∧ L.length = n+2 := by
  let f := fun i : Fin (n+2) => w i.val
  let L := List.ofFn f
  have size : L.length = n+2 := by simp [L]
  have rt : Route G S (w 0) (w (n+1)) L := by
    constructor
    · simp [L,f]
    · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
      simp only [L,List.getElem_ofFn,List.length_ofFn,f,show n+2-1=n+1 by omega]
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_ofFn.mp ha
      change w i.val ∈ S
      by_cases a : i.val = 0
      · rw [a]; exact sub p.start
      by_cases b : i.val = n+1
      · rw [b]; exact sub p.stop
      exact (mem_sdiff.mp (p.internal _ (by omega) (by omega))).1
    · apply List.nodup_iff_injective_get.mpr
      intro i j eq
      simp only [L,List.get_ofFn,f,Fin.val_cast] at eq
      exact Fin.ext (p.inj _ _ (by omega) (by omega) eq)
    · apply List.isChain_iff_getElem.mpr
      intro i hi
      simpa only [L,List.getElem_ofFn,f] using p.edge i (by omega)
  have h := p.start
  have t := p.stop
  have ne : w 0 ≠ w (n+1) := fun e => by have := p.inj _ _ (by omega) le_rfl e;omega
  simp only [mem_insert,mem_singleton] at h t
  rcases h with h|h <;> rcases t with t|t <;> rw [h,t] at rt ne
  · exact absurd rfl ne
  · exact ⟨L,rt,size⟩
  · exact ⟨_,rev rt,by simpa using size⟩
  · exact absurd rfl ne

/-- A terminal block has enough internal density to supply a long path
even if its articulation vertex has very small degree in the block. -/
private theorem inPiece (hk : 10 ≤ k) (st : strict G k S)
    (pc : Piece G S T z) (nc : NoCut G T)
    (xt : x ∈ T) (yt : y ∈ T) (ne : x ≠ y) :
    ∃ L : List V, Route G T x y L ∧ 10 ≤ L.length := by
  let D : Finset V := {x,y}
  have sub : D ⊆ T := by
    intro a ha
    simp only [D,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> assumption
  have size : #D = 2 := by simp [D,ne]
  have lo := card_le_card sub
  have e := transfer G st pc ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one] at e
  have lost := EvenCore.peel G sub
  have cost : (∑ x ∈ D, d G T x) ≤ #T * #D := cross_bound G D T
  rw [size] at cost
  have cap := Nat.mul_le_mul_right (#T-1) hk
  have dense : 6*(#(T \ D)-1) < edges G (T \ D) := by
    rw [card_sdiff_of_subset sub,size]
    rw [Nat.mul_sub k,Nat.mul_one] at cap
    omega
  obtain ⟨n,le,w,p⟩ := earOfDensity nc sub (by omega) (Subset.refl _) (by decide)
    (show 8 ≤ 6+2 by decide) dense
  obtain ⟨L,rt,len⟩ := ends sub p
  exact ⟨L,rt,by omega⟩

private theorem closed_big (st : strict G k S) (b : Bip G S s) (sub : A ⊆ S)
    (nz : A.Nonempty) (closed : ∀ a ∈ A, ∀ y ∈ S, G.Adj a y → y ∈ A) :
    4*k < #A := by
  have c := card_sdiff_add_card_eq_card sub
  have pos := card_pos.mpr nz
  have small : S \ A ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset,fun h => by rw [h] at c;omega⟩
  have zero : ∑ x ∈ A, d G (S \ A) x = 0 := by
    refine sum_eq_zero (fun x hx => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_))
    intro y hy
    obtain ⟨p,e⟩ := mem_filter.mp hy
    obtain ⟨v,w⟩ := mem_sdiff.mp p
    exact w (closed x hx y v e)
  have l := st _ small
  rw [split_edges G sub,zero,←c,Nat.mul_add] at l
  have e := Nat.mul_lt_mul_of_pos_left (show k*#A < edges G A by omega) (by decide : 0 < 4)
  rw [←Nat.mul_assoc] at e
  exact Nat.lt_of_mul_lt_mul_right (e.trans_le (mantel G (noOdd b sub)))

private theorem reach (st : strict G k S) (b : Bip G S s) (size : #S ≤ 8*k)
    (pc : Piece G S T z) (ys : y ∈ S) (out : y ∉ T) :
    ∃ L, Route G (S \ T.erase z) z y L := by
  classical
  let Q := S \ T.erase z
  let U := restricted G Q
  have zq : z ∈ Q := mem_sdiff.mpr ⟨pc.1 pc.2.1,by simp⟩
  have yq : y ∈ Q := mem_sdiff.mpr ⟨ys,fun h => out (mem_of_mem_erase h)⟩
  suffices h : U.Reachable z y by
    obtain ⟨L,d,i,e,f,l⟩ := connectedPath (R:=G) zq h
    exact ⟨L,f,l,i,d,e⟩
  by_contra no
  let A := Q.filter fun x => U.Reachable x y
  have ya : y ∈ A := mem_filter.mpr ⟨yq,Reachable.rfl⟩
  have za : z ∉ A := fun hz => no (mem_filter.mp hz).2
  have asub : A ⊆ S := (filter_subset ..).trans sdiff_subset
  have closed (x) (hx : x ∈ A) (v) (hv : v ∈ S) (e : G.Adj x v) : v ∈ A := by
    obtain ⟨xq,xy⟩ := mem_filter.mp hx
    have vq : v ∈ Q := by
      refine mem_sdiff.mpr ⟨hv,fun h => ?_⟩
      obtain ⟨ne,m⟩ := mem_erase.mp h
      have xt := pc.2.2 _ m ne _ (asub hx) e.symm
      have xz : x ≠ z := fun eq => za (eq ▸ hx)
      exact (mem_sdiff.mp xq).2 (mem_erase.mpr ⟨xz,xt⟩)
    have adj : U.Adj v x := ⟨e.symm,vq,xq⟩
    exact mem_filter.mpr ⟨vq,adj.reachable.trans xy⟩
  have a := closed_big st b asub ⟨_,ya⟩ closed
  have r := closed_big (A:=S \ A) st b sdiff_subset
    ⟨z,mem_sdiff.mpr ⟨pc.1 pc.2.1,za⟩⟩ (by
      intro u hu v hv e
      have h := mem_sdiff.mp hu
      exact mem_sdiff.mpr ⟨hv,fun va => h.2 (closed v va u h.1 e.symm)⟩)
  have := card_sdiff_add_card_eq_card asub
  omega

private theorem fromLeaf (hk : 10 ≤ k) (st : strict G k S) (b : Bip G S s)
    (size : #S ≤ 8*k) (pc : Piece G S T z) (nc : NoCut G T)
    (xt : x ∈ T) (xz : x ≠ z) (ys : y ∈ S) (ne : x ≠ y) :
    ∃ Q : List V, PathOn G S x y Q ∧ 10 ≤ Q.length := by
  by_cases yt : y ∈ T
  · obtain ⟨L,u,h⟩ := inPiece hk st pc nc xt yt ne
    exact ⟨L,⟨u.nd,fun a ha => pc.1 (u.inside a ha),u.chain,u.head,u.stop⟩,h⟩
  obtain ⟨L,u,h⟩ := inPiece hk st pc nc xt pc.2.1 xz
  obtain ⟨R,r⟩ := reach st b size pc ys yt
  let A := (T.erase z).erase x
  have asub : A ⊆ S := (erase_subset ..).trans ((erase_subset ..).trans pc.1)
  have e : insert x (insert z A) = T := by
    ext a
    simp only [A,mem_insert,mem_erase]
    have hx : a = x → a ∈ T := fun eq => eq.symm ▸ xt
    have hz : a = z → a ∈ T := fun eq => eq.symm ▸ pc.2.1
    tauto
  have eq : S.erase x \ A = S \ T.erase z := by
    ext a
    simp only [A,mem_sdiff,mem_erase]
    have hx : a = x → a ∈ T ∧ a ≠ z := by rintro rfl;exact ⟨xt,xz⟩
    tauto
  obtain ⟨Q,q,l⟩ := routeJoin (x:=x) (y:=y) (z:=z) (L:=L) (R:=R) asub
    (pc.1 xt) (pc.1 pc.2.1) (by rw [e];exact u) (by rw [eq];exact r)
  exact ⟨Q,⟨q.nd,q.inside,q.chain,q.head,q.stop⟩,h.trans l⟩

omit [DecidableRel G.Adj] in
private theorem leaf (pc : Piece G S T z) (non : 2 ≤ #T) :
    ∃ U w, Piece G S U w ∧ NoCut G U ∧ 2 ≤ #U ∧ U.erase w ⊆ T.erase z := by
  induction T using Finset.strongInductionOn generalizing z with
  | _ T ih =>
    by_cases nc : NoCut G T
    · exact ⟨_,_,pc,nc,non,Subset.rfl⟩
    unfold NoCut at nc
    push Not at nc
    obtain ⟨w,wt,A,B,na,nb,dis,cover,no⟩ := nc
    have lift (I J : Finset V) (ni : I.Nonempty) (nj : J.Nonempty) (d : Disjoint I J)
        (e : I ∪ J = T.erase w) (block : ∀ i ∈ I, ∀ j ∈ J, ¬ G.Adj i j) (zi : z ∉ I) :
        ∃ U w, Piece G S U w ∧ NoCut G U ∧ 2 ≤ #U ∧ U.erase w ⊆ T.erase z := by
      have it : I ⊆ T.erase w := by rw [←e]; exact subset_union_left
      have wi : w ∉ I := fun h => (mem_erase.mp (it h)).1 rfl
      have inn := card_pos.mpr ni
      have jnn := card_pos.mpr nj
      have eq := congrArg Finset.card e
      rw [card_union_of_disjoint d,card_erase_of_mem wt] at eq
      have sz := card_insert_of_notMem wi
      have sub : insert w I ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨insert_subset wt (it.trans (erase_subset ..)),fun h => ?_⟩
        rw [h] at sz;omega
      have u := subpiece G pc wt e block (.inl zi)
      obtain ⟨U,v,h,n,r,t⟩ := ih _ sub u (by omega)
      refine ⟨U,v,h,n,r,fun a ha => ?_⟩
      have ht := mem_erase.mp (t ha)
      have ia := (mem_insert.mp ht.2).resolve_left ht.1
      exact mem_erase.mpr ⟨fun hz => zi (hz ▸ ia),(mem_erase.mp (it ia)).2⟩
    by_cases q : z ∈ A
    · exact lift B A nb na dis.symm ((union_comm B A).trans cover)
        (fun b hb a ha e => no a ha b hb e.symm) (disjoint_left.mp dis q)
    exact lift A B na nb dis cover no q

def Good (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  ∀ y ∈ S, x ≠ y → ∃ Q : List V, PathOn G S x y Q ∧ 10 ≤ Q.length

theorem many (hk : 10 ≤ k) (st : strict G k S) (b : Bip G S s)
    (size : #S ≤ 8*k) :
    (∀ x ∈ S, Good G S x) ∨
    (8*k ≤ #S+1 ∧ ∃ W ⊆ S, #(S \ W) ≤ 2 ∧ ∀ x ∈ W, Good G S x) := by
  by_cases nc : NoCut G S
  · left
    intro x hx y hy ne
    have pc : Piece G S S x := ⟨Subset.rfl,hx,fun _ _ _ _ h _ => h⟩
    obtain ⟨L,l,h⟩ := inPiece hk st pc nc hx hy ne
    exact ⟨L,⟨l.nd,l.inside,l.chain,l.head,l.stop⟩,h⟩
  right
  unfold NoCut at nc
  push Not at nc
  obtain ⟨z,hz,A,B,na,nb,dis,cover,no⟩ := nc
  have shrink (I J : Finset V) (ni : I.Nonempty) (e : I ∪ J = S.erase z)
      (block : ∀ i ∈ I, ∀ j ∈ J, ¬ G.Adj i j) :
      4*k ≤ #I+1 ∧ ∃ W ⊆ I, 4*k ≤ #W+1 ∧ ∀ x ∈ W, Good G S x := by
    have t : Piece G S S z := ⟨Subset.rfl,hz,fun _ _ _ _ h _ => h⟩
    have pc := subpiece G t hz e block (Or.inr rfl)
    have iz : z ∉ I := by intro h;have := mem_union_left J h;rw [e] at this;simp at this
    have l := card_insert_of_notMem iz
    have non := card_pos.mpr ni
    obtain ⟨U,w,u,nc,big,sub⟩ := leaf pc (by omega)
    have le := large_or_odd G st u big (noOdd b u.1)
    rw [erase_insert iz] at sub
    have a := card_le_card sub
    rw [card_erase_of_mem u.2.1] at a
    refine ⟨by omega,U.erase w,sub,by rw [card_erase_of_mem u.2.1];omega,?_⟩
    intro x hx y hy ne
    obtain ⟨xw,xu⟩ := mem_erase.mp hx
    exact fromLeaf hk st b size u nc xu xw hy ne
  obtain ⟨a,L,la,ll,lg⟩ := shrink A B na cover no
  obtain ⟨d,R,rb,rr,rg⟩ := shrink B A nb ((union_comm B A).trans cover)
    (fun i hi j hj e => no j hj i hi e.symm)
  have eq := congrArg Finset.card cover
  rw [card_union_of_disjoint dis,card_erase_of_mem hz] at eq
  have bound : L ∪ R ⊆ S :=
    (union_subset_union la rb).trans (by rw [cover]; exact erase_subset ..)
  refine ⟨by omega,L ∪ R,bound,?_,fun x hx => ?_⟩
  · rw [card_sdiff_of_subset bound,card_union_of_disjoint (dis.mono la rb)]
    omega
  exact (mem_union.mp hx).elim (lg x) (rg x)

#print axioms Erdos556.OddSmall.Low.many

end Leaf

section Core
variable {m k : ℕ} {c : Coloring m} {g : Color} {S : Finset (Vertex m)}
  {s : Vertex m → Bool}

/-- Any strict bipartite induced set in an avoiding colouring has all
prescribed paths at the two required lengths. In particular it has
at most 6k vertices. No assumption of bipartiteness of an unrestricted
optimum enters this statement. -/
theorem bipartitePaths (hk : 10 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    #S ≤ 6*k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      route c g S x y (if s x = s y then 2*k-1 else 2*k) := by
  let G := c.colourGraph g
  let L := S.filter fun x => s x = false
  let R := S.filter fun x => s x = true
  let X := univ \ S
  have blank (w : Bool) : Blank c g (S.filter fun x => s x = w) := by
    intro x hx y hy ne e
    obtain ⟨a,u⟩ := mem_filter.mp hx
    obtain ⟨d,v⟩ := mem_filter.mp hy
    exact b x a y d ⟨ne,e⟩ (u.trans v.symm)
  have lim (w : Bool) : #(S.filter fun x => s x = w) ≤ 4*k :=
    (blank w).bound (by omega) avoid
  have ls : L ⊆ S := filter_subset ..
  have rs : R ⊆ S := filter_subset ..
  have dis : Disjoint L R := disjoint_left.mpr (by
    intro x hx hy
    have eq := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    contradiction)
  have uni : L ∪ R = S := by
    ext x
    simp only [L,R,mem_union,mem_filter]
    cases s x <;> simp
  have size : #L + #R = #S := by rw [←card_union_of_disjoint dis,uni]
  have a : #L ≤ 4*k := lim false
  have d : #R ≤ 4*k := lim true
  have cap : #S ≤ 8*k := by omega
  have u : #X + #S = m := (card_sdiff_add_card_eq_card (subset_univ S)).trans (by simp)
  have cross (x) (hx : x ∈ L) (y) (hy : y ∈ R) (ok : Good G S x) :
      route c g S x y (2*k) := by
    have dif : s x ≠ s y := by rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2];decide
    have ne : x ≠ y := fun e => dif (congrArg s e)
    obtain ⟨Q,p,e⟩ := exact_path hk up b st lim (ok _ (rs hy) ne)
    exact ⟨Q,p,by simpa [dif] using e⟩
  have all : ∀ x ∈ S, Good G S x := by
    rcases many hk st b cap with h|⟨large,W,ws,loss,good⟩
    · exact h
    let Y := X.filter fun z => #(hits c g L z) ≤ 2
    let Z := X \ Y
    have ys : Y ⊆ X := filter_subset ..
    have zs : Z ⊆ X := sdiff_subset
    have few (z) (hz : z ∈ Z) : #(hits c g R z) ≤ 2 := by
      obtain ⟨out,notY⟩ := mem_sdiff.mp hz
      have h : #(S \ W) < #(hits c g L z) := by
        by_contra! l
        exact notY (mem_filter.mpr ⟨out,l.trans loss⟩)
      obtain ⟨x,hm,n⟩ := exists_mem_notMem_of_card_lt_card h
      obtain ⟨hx,e⟩ := mem_filter.mp hm
      have inW : x ∈ W := by by_contra no; exact n (mem_sdiff.mpr ⟨ls hx,no⟩)
      by_contra! hi
      obtain ⟨y,mem⟩ := card_pos.mp (show 0 < #(hits c g R z) by omega)
      obtain ⟨hy,f⟩ := mem_filter.mp mem
      exact avoid ((cross _ hx _ hy (good _ inW)).one (mem_sdiff.mp out).2 e f)
    have lsep : Disjoint Y L :=
      disjoint_left.mpr fun _ hz hx => (mem_sdiff.mp (ys hz)).2 (ls hx)
    have rsep : Disjoint Z R :=
      disjoint_left.mpr fun _ hz hx => (mem_sdiff.mp (zs hz)).2 (rs hx)
    have lc : #Y + #L ≤ 4*k := (blank false).capacity (by omega) avoid
      (by change _ ≤ #L;omega) lsep (fun _ hz => (mem_filter.mp hz).2)
    have rc : #Z + #R ≤ 4*k := (blank true).capacity (by omega) avoid
      (by change _ ≤ #R;omega) rsep few
    have cover : #Z + #Y = #X := card_sdiff_add_card_eq_card ys
    omega
  have paths (x) (hx : x ∈ S) (y) (hy : y ∈ S) (ne : x ≠ y) :
      route c g S x y (if s x = s y then 2*k-1 else 2*k) :=
    exact_path hk up b st lim (all _ hx _ hy ne)
  refine ⟨?_,paths⟩
  have floor := pathFloor (by omega : 4 ≤ k) ord avoid (blank false) (blank true) dis
    (by
      intro x hx y hy
      rw [uni]
      exact cross _ hx _ hy (all _ (ls hx)))
    (by
      intro x hx y hy ne
      rw [uni]
      have h := paths _ (ls hx) _ (ls hy) ne
      simpa [(mem_filter.mp hx).2,(mem_filter.mp hy).2] using h)
    (by
      intro x hx y hy ne
      rw [uni]
      have h := paths _ (rs hx) _ (rs hy) ne
      simpa [(mem_filter.mp hx).2,(mem_filter.mp hy).2] using h)
  rw [uni] at floor
  change 2*k+1 ≤ #X at floor
  omega

#print axioms Erdos556.OddSmall.Low.bipartitePaths

end Core
end Erdos556.OddSmall.Low
