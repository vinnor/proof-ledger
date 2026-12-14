import Erdos556.NineAnchored

/-! A weighted rotation inequality for the H gap argument.
Prune a cheap vertex, or delete an entire closed component.
This avoids invoking a perfect path double cover theorem. -/
namespace Erdos556.Nine.Gap

open Finset Detour

variable {V : Type} [DecidableEq V] {S U : Finset V} {a : V → Nat}
  {w : V → V → Nat} {ℓ : Nat} {P M : List V} {x y : V}

structure Short (U : Finset V) (w : V → V → Nat) (a : V → Nat) (ℓ : Nat) : Prop where
  sym : ∀ x y, w x y = w y x
  loop : ∀ x, w x x = 0
  weight : ∀ x y, 0 < w x y → w x y ≤ a x + a y
  pack : ∀ P, Walk U w P → (P.map a).sum ≤ ℓ

namespace Short

private theorem endSum (s : Short U w a ℓ) (p : Walk S w P)
    (maximal : ∀ Q, Walk S w Q → Q.length ≤ P.length) (hd : P.head? = some x) :
    ∑ z ∈ S, w x z = (P.map (w x)).sum := by
  rw [←List.sum_toFinset _ p.nd]
  symm
  apply Finset.sum_subset (fun _ m => p.sub _ (List.mem_toFinset.mp m))
  intro z mz out
  by_contra! bad
  have ext : Walk S w (z::P) := by
    refine ⟨?_,List.nodup_cons.mpr ⟨fun m => out (List.mem_toFinset.mpr m),p.nd⟩,
      List.isChain_cons.mpr ⟨?_,p.chain⟩⟩
    · intro y m
      rcases List.mem_cons.mp m with rfl|t
      · exact mz
      · exact p.sub _ t
    · rw [hd]
      simpa [s.sym z x] using Nat.pos_of_ne_zero bad
  have := maximal _ ext
  simp at this

private theorem closedSum (s : Short U w a ℓ) (p : Walk S w P)
    (maximal : ∀ Q, Walk S w Q → Q.length ≤ P.length)
    (hd : P.head? = some x) (tl : P.getLast? = some y) (e : 0 < w y x)
    (z : V) (m : z ∈ P) : ∑ t ∈ S, w z t = (P.map (w z)).sum := by
  obtain ⟨A,D,rfl⟩ := List.mem_iff_append.mp m
  by_cases empty : A = []
  · subst A; exact s.endSum p maximal rfl
  have h : A.head? = some x := by rwa [List.head?_append_of_ne_nil _ empty] at hd
  have t : (z :: D).getLast? = some y := by
    rwa [List.getLast?_append_of_ne_nil _ (by simp)] at tl
  have perm : (A ++ z::D).Perm (z::D ++ A) := List.perm_append_comm
  have path : Walk S w (z::D ++ A) := by
    obtain ⟨l,r,_⟩ := List.isChain_append.mp p.chain
    exact ⟨fun i n => p.sub _ (perm.mem_iff.mpr n),perm.nodup p.nd,
      List.isChain_append.mpr ⟨r,l,by simpa [h,t] using e⟩⟩
  rw [(perm.map _).sum_eq]
  exact s.endSum path (fun _ q => (maximal _ q).trans perm.length_eq.le) rfl


private def Best (S : Finset V) (w : V → V → Nat) (a : V → Nat)
    (P : List V) (x y : V) : Prop :=
  Walk S w P ∧ P.head? = some x ∧ P.getLast? = some y ∧
    (∀ Q, Walk S w Q → Q.length ≤ P.length) ∧
    ∀ Q i j, Walk S w Q → Q.head? = some i → Q.getLast? = some j →
      Q.length = P.length → a x + a y ≤ a i + a j

private theorem existsBest (S : Finset V) (w : V → V → Nat) (a : V → Nat)
    (ne : S.Nonempty) : ∃ P x y, Best S w a P x y := by
  classical
  let F := fun n => ∃ P, Walk S w P ∧ P.length = n
  obtain ⟨z,m⟩ := ne
  have one : F 1 := ⟨[z],⟨by simpa,by simp,by simp⟩,rfl⟩
  have bd := card_pos.mpr (show S.Nonempty from ⟨z,m⟩)
  let k := Nat.findGreatest F S.card
  obtain ⟨P,p,e⟩ := Nat.findGreatest_spec bd one
  have pos : 1 ≤ k := Nat.le_findGreatest bd one
  have np : P ≠ [] := by rintro rfl; exact Nat.ne_of_lt pos e
  let good := fun n => ∃ Q x y, Walk S w Q ∧ Q.head? = some x ∧ Q.getLast? = some y ∧
    Q.length = k ∧ a x + a y = n
  have ex : ∃ n, good n := ⟨_,P,_,_,p,List.head?_eq_some_head np,List.getLast?_eq_some_getLast np,e,rfl⟩
  obtain ⟨Q,x,y,q,hd,tl,len,val⟩ := Nat.find_spec ex
  refine ⟨Q,x,y,q,hd,tl,?_,?_⟩
  · intro R r
    rw [len]
    exact Nat.le_findGreatest r.bound ⟨R,r,rfl⟩
  · intro R i j r l t h
    rw [val]
    exact Nat.find_min' ex ⟨R,i,j,r,l,t,h.trans len,rfl⟩

omit [DecidableEq V] in
private theorem flip (s : Short U w a ℓ) (p : Best S w a P x y) :
    Best S w a P.reverse y x := by
  obtain ⟨p,l,t,m,e⟩ := p
  refine ⟨p.reverse s.sym,by simpa using t,by simpa using l,by simpa,?_⟩
  intro Q i j q h k n
  rw [Nat.add_comm]
  exact e _ _ _ q h k (by simpa using n)

omit [DecidableEq V] in
private theorem rotate (s : Short U w a ℓ) (best : Best S w a P x y)
    {A D : List V} {u v : V} (eq : P = (A ++ [u]) ++ (v::D))
    (link : 0 < w x v) : a x ≤ a u ∧
      ∃ Q, Walk S w Q ∧ Q.head? = some u ∧ Q.getLast? = some y ∧ Q.length = P.length := by
  subst P
  obtain ⟨p,hd,tl,_,min⟩ := best
  let H := A ++ [u]
  have nh : H ≠ [] := by simp [H]
  have h : H.head? = some x := by rw [List.head?_append_of_ne_nil _ nh] at hd; exact hd
  have t : (v :: D).getLast? = some y := by
    rwa [List.getLast?_append_of_ne_nil _ (by simp)] at tl
  have perm : (H.reverse ++ v::D).Perm (H ++ v::D) :=
    List.Perm.append_right _ (List.reverse_perm _)
  have q : Walk S w (H.reverse ++ v::D) := by
    obtain ⟨l,r,_⟩ := List.isChain_append.mp p.chain
    have ch : H.reverse.IsChain (fun i j => 0 < w i j) :=
      List.isChain_reverse.mpr (l.imp fun i j z => by rw [s.sym]; exact z)
    exact ⟨fun _ m => p.sub _ (perm.mem_iff.mp m),perm.symm.nodup p.nd,
      List.isChain_append.mpr ⟨ch,r,by simpa [h] using link⟩⟩
  have l : (H.reverse ++ v::D).head? = some u := by simp [H]
  have r : (H.reverse ++ v::D).getLast? = some y := by
    rw [List.getLast?_append_of_ne_nil _ (by simp),t]
  exact ⟨Nat.le_of_add_le_add_right (min _ _ _ q l r perm.length_eq),
    _,q,l,r,perm.length_eq⟩


omit [DecidableEq V] in
private theorem telescope {x y z t : V} (P : List V)
    (hd : P.head? = some z) (tl : P.getLast? = some t)
    (charge : ∀ (A D : List V) i j, P = (A ++ [i]) ++ (j::D) →
      w x j + w y i ≤ a i + a j) :
    (P.map (w x)).sum + (P.map (w y)).sum + a z + a t ≤
      2*(P.map a).sum + w x z + w y t := by
  obtain ⟨Q,rfl⟩ := List.head?_eq_some_iff.mp hd
  induction Q generalizing z with
  | nil =>
    have h : z = t := Option.some.inj tl
    simp [h]
    omega
  | cons i Q ih =>
    have pair := charge [] Q z i rfl
    have k := ih (z := i) rfl (by simpa using tl) (by
      intro A D u v e
      exact charge (z::A) D u v (by rw [e];rfl))
    simp only [List.map_cons,List.sum_cons] at k ⊢
    omega

private def Ring (S : Finset V) (w : V → V → Nat) (k : Nat) :=
  ∃ P i j, Walk S w P ∧ P.head? = some i ∧ P.getLast? = some j ∧
    P.length = k ∧ 0 < w j i

private theorem cheap (s : Short U w a ℓ) (sub : S ⊆ U) (p : Best S w a P x y)
    (open' : ¬ Ring S w P.length) : ∃ z ∈ S, a z + ∑ t ∈ S, w z t ≤ ℓ := by
  have charge : ∀ (A D : List V) i j, P = (A ++ [i]) ++ (j::D) →
      w x j + w y i ≤ a i + a j := by
    intro A D i j e
    by_cases first : 0 < w x j
    · obtain ⟨le,Q,q,h,t,len⟩ := s.rotate p e first
      have no : ¬0 < w y i := fun k => open' ⟨Q,i,y,q,h,t,len,k⟩
      have b := s.weight _ _ first
      omega
    by_cases last : 0 < w y i
    · have eq : P.reverse = (D.reverse ++ [j]) ++ (i::A.reverse) := by simp [e]
      have le := (s.rotate (s.flip p) eq last).1
      have b := s.weight _ _ last
      omega
    omega
  obtain ⟨path,hd,tl,max,_⟩ := p
  have c := telescope P hd tl charge
  rw [s.loop,s.loop] at c
  have start := s.endSum path max hd
  have stop := s.endSum (path.reverse s.sym) (by simpa) (x := y) (by simpa using tl)
  rw [List.map_reverse,List.sum_reverse] at stop
  have cost := s.pack _ (path.mono sub)
  by_cases low : a x + ∑ t ∈ S, w x t ≤ ℓ
  · exact ⟨x,path.sub _ (List.mem_of_mem_head? hd),low⟩
  · exact ⟨y,path.sub _ (List.mem_of_mem_getLast? tl),by omega⟩


def weightSum (w : V → V → Nat) (S T : Finset V) := ∑ x ∈ S, ∑ y ∈ T, w x y
def score (a : V → Nat) (w : V → V → Nat) (S : Finset V) :=
  2*(∑ x ∈ S, a x) + weightSum w S S

omit [DecidableEq V] in
theorem symSum (s : Short U w a ℓ) (S T : Finset V) :
    weightSum w S T = weightSum w T S := by
  unfold weightSum
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => s.sym _ _))

theorem merge (s : Short U w a ℓ) {T : Finset V} (dis : Disjoint S T) :
    score a w (S ∪ T) = score a w S + score a w T + 2*weightSum w S T := by
  have sum (X : Finset V) : weightSum w (S ∪ T) X = weightSum w S X + weightSum w T X :=
    Finset.sum_union dis
  unfold score
  rw [Finset.sum_union dis,sum,s.symSum S (S ∪ T),s.symSum T (S ∪ T),sum,sum,s.symSum T S]
  omega

theorem scoreBound (s : Short U w a ℓ) (S : Finset V) :
    score a w S ≤ 2*S.card*(∑ z ∈ S, a z) := by
  have pt : ∀ z ∈ S, 2*a z + ∑ t ∈ S, w z t ≤ S.card * a z + ∑ t ∈ S, a t := by
    intro z m
    rw [←smul_eq_mul S.card (a z),←sum_const,←sum_add_distrib]
    rw [←add_sum_erase _ (w z) m,←add_sum_erase _ (fun t => a z + a t) m,
      s.loop,Nat.zero_add,two_mul]
    apply Nat.add_le_add_left
    apply sum_le_sum
    intro t _
    by_cases pos : 0 < w z t
    · exact s.weight _ _ pos
    · omega
  have b := Finset.sum_le_sum pt
  simp only [sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at b
  unfold score weightSum
  rw [Nat.mul_assoc,two_mul (S.card * _)]
  exact b

/-- All simple paths have contact sum at most ℓ. Then vertex weights
plus the weights of unordered edges have sum at most ℓ times the order.
In the statement each edge is counted in both directions. -/
theorem weighted (s : Short U w a ℓ) (sub : S ⊆ U) : score a w S ≤ 2*ℓ*S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨P,x,y,p⟩ := existsBest S w a ne
      by_cases closed : Ring S w P.length
      · obtain ⟨Q,i,j,q,hd,tl,n,e⟩ := closed
        let T := Q.toFinset
        have ts : T ⊆ S := fun _ m => q.sub _ (List.mem_toFinset.mp m)
        have tn : T.Nonempty := ⟨i,List.mem_toFinset.mpr (List.mem_of_mem_head? hd)⟩
        have dis : Disjoint T (S \ T) := Finset.disjoint_sdiff
        have eq : T ∪ (S \ T) = S := Finset.union_sdiff_of_subset ts
        have cs := Finset.card_union_of_disjoint dis
        rw [eq] at cs
        have max : ∀ R, Walk S w R → R.length ≤ Q.length := fun R r =>
          (p.2.2.2.1 _ r).trans n.ge
        have vanish : weightSum w T (S \ T) = 0 := by
          apply Finset.sum_eq_zero
          intro z m
          have b := s.closedSum q max hd tl e z (List.mem_toFinset.mp m)
          rw [←List.sum_toFinset _ q.nd] at b
          change (∑ t ∈ S, w z t) = ∑ t ∈ T, w z t at b
          have l := Finset.sum_union (f := w z) dis
          rw [eq,b] at l
          omega
        have sum := s.merge dis
        rw [eq,vanish] at sum
        have cap : (∑ z ∈ T, a z) ≤ ℓ := by
          rw [List.sum_toFinset _ q.nd]
          exact s.pack _ (q.mono sub)
        have b := (s.scoreBound T).trans (Nat.mul_le_mul_left _ cap)
        have pos := Finset.card_pos.mpr tn
        have smaller := ih (S \ T) (Finset.ssubset_iff_subset_ne.mpr
          ⟨sdiff_subset,fun eq => by rw [eq] at cs; omega⟩) (sdiff_subset.trans sub)
        rw [cs,Nat.mul_add,Nat.mul_right_comm 2 ℓ T.card]
        omega
      obtain ⟨z,m,b⟩ := s.cheap sub p closed
      have k := ih _ (Finset.erase_ssubset m) ((Finset.erase_subset _ _).trans sub)
      have sum := s.merge (show Disjoint ({z} : Finset V) (S.erase z) by simp)
      have same : ({z} : Finset V) ∪ (S.erase z) = S := by simp [m]
      have zero : score a w {z} = 2*a z := by simp [score,weightSum,s.loop]
      have inc : weightSum w {z} (S.erase z) = ∑ t ∈ S, w z t := by
        simp only [weightSum,sum_singleton]
        rw [←add_sum_erase _ _ m,s.loop,Nat.zero_add]
      rw [same,zero,inc] at sum
      rw [←Finset.card_erase_add_one m,Nat.mul_add,Nat.mul_one]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      simp [score,weightSum]

end Short

#print axioms Erdos556.Nine.Gap.Short.weighted


section Retained

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def kept (a : V → Nat) (x y : V) : Prop :=
  G.Adj x y ∧ 2 ≤ a x + a y

instance (a : V → Nat) (x y : V) : Decidable (kept G a x y) := by
  unfold kept
  infer_instance

def wt (a : V → Nat) (x y : V) : Nat :=
  if kept G a x y then a x + a y else 0

def keptDeg (a : V → Nat) (U : Finset V) (x : V) := (U.filter (kept G a x)).card

omit [DecidableEq V] in
theorem wt_pos (a : V → Nat) (x y : V) : 0 < wt G a x y ↔ kept G a x y := by
  unfold wt
  by_cases e : kept G a x y
  · rw [if_pos e]
    exact iff_of_true (by have := e.2; omega) e
  · simp [e]

omit [DecidableEq V] in
theorem wt_sym (a : V → Nat) (x y : V) : wt G a x y = wt G a y x := by
  simp only [wt,kept,G.adj_comm (v := x),Nat.add_comm (a x)]

/-- The contact inequality used in FOUR-GAP. It only needs a bound
on sums along simple paths in the retained graph. -/
theorem price
    (pack : ∀ P, Walk U (wt G a) P → (P.map a).sum ≤ ℓ) :
    (∑ x ∈ U, a x * (keptDeg G a U x + 1)) ≤ ℓ*U.card := by
  have h : Short U (wt G a) a ℓ := by
    refine ⟨wt_sym G _,?_,?_,pack⟩
    · intro x
      simp [wt,kept]
    · intro x y e
      rw [wt,if_pos ((wt_pos G a x y).mp e)]
  let f := fun x y => if kept G a x y then a x else 0
  have eq : ∀ x y, wt G a x y = f x y + f y x := by
    intro x y
    have k : kept G a y x ↔ kept G a x y := by
      simp only [kept,G.adj_comm (v := y),Nat.add_comm (a y)]
    simp only [wt,f,k]
    split <;> simp
  have sum : Short.weightSum (wt G a) U U = 2*(∑ x ∈ U, a x * keptDeg G a U x) := by
    unfold Short.weightSum
    simp only [eq,sum_add_distrib]
    rw [show (∑ x ∈ U, ∑ y ∈ U, f y x) = (∑ x ∈ U, ∑ y ∈ U, f x y) from sum_comm,←two_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    unfold f keptDeg
    rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  have bd := h.weighted (Subset.refl U)
  rw [Short.score,sum,Nat.mul_assoc] at bd
  simp only [Nat.mul_add,Nat.mul_one,Finset.sum_add_distrib]
  omega

end Retained

#print axioms Erdos556.Nine.Gap.price

end Erdos556.Nine.Gap
