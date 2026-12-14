import Erdos556.NineEarLoss
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Supplement H, prescribed bipartite paths. An elementary alternative
to a perfect path double cover for the three small parameter choices.
Prune low-weight vertices and test both ends of a longest retained path.
-/
namespace Erdos556.Nine.Detour

/-- The weight of all possible edges from a path endpoint, with
zero-based odd positions on the path as the opposite shore. -/
def charge (a : Nat) : List Nat → Nat
  | [] => 0
  | [b] => a+b-1
  | b::_::r => a+b-1 + charge a r

def price : List Nat → Nat
  | [] => 0
  | a::r => a-1 + charge a r

def requirement (H u : Nat) : List Nat → Nat
  | [] => 1
  | a::_ => if a = 0 then H else u

def admissible (H : Nat) (s : List Nat) : Prop :=
  (∀ a ∈ s, a ≤ H) ∧ s.IsChain (fun a b => 2 ≤ a+b)

private theorem sumLength (s : List Nat) (chain : s.IsChain (fun a b => 2 ≤ a+b)) :
    s.length ≤ s.sum + 1 := by
  induction s using List.twoStepInduction with
  | nil => simp
  | singleton a => simp
  | cons_cons a b t ih =>
    have pair := (List.isChain_cons_cons.mp chain).1
    have small := ih (List.IsChain.tail (List.isChain_cons_cons.mp chain).2)
    simp only [List.length_cons,List.sum_cons]
    omega

private theorem shortCost {H u v : Nat} (uh : u ≤ H) (vh : v ≤ H)
    (us : 2 ≤ u) (vs : 2 ≤ v) (hs : H ≤ 3)
    (s : List Nat) (valid : admissible H s)
    (pack : 2*s.sum+1 ≤ u+v+s.length)
    (trim : s.head? = some 0 → s.getLast? = some 0 → 2 ≤ s.length →
      2*s.sum+3 ≤ 2*H+s.length)
    (pair : ∀ a b, s = [a,b] → u ≠ v → a = 0 ∨ b = 0 ∨ a+b ≤ 2)
    (front : requirement H u s ≤ price s)
    (back : requirement H v s.reverse ≤ price s.reverse) : False := by
  have len : s.length ≤ 7 := by have := sumLength s valid.2; omega
  obtain _|⟨a,_|⟨b,_|⟨d,_|⟨e,_|⟨f,_|⟨i,_|⟨j,_|⟨k,t⟩⟩⟩⟩⟩⟩⟩⟩ := s
  · simp [requirement,price] at front
  · simp [admissible,requirement,price,charge] at valid front back pack
    split at front <;> omega
  · specialize pair a b rfl
    simp [admissible,requirement,price,charge] at valid front back pack
    split at front <;> split at back <;> omega
  all_goals
    simp [admissible,requirement,price,charge] at valid front back pack len trim
    first | omega | split at front <;> split at back <;> try omega


variable {V : Type} [DecidableEq V] {U S : Finset V} {w : V → V → Nat}
  {a u : V → Nat} {H : Nat} {side : V → Bool} {x y : V} {P : List V}

/-- Positive-weight paths on the retained exterior graph. -/
structure Walk (S : Finset V) (w : V → V → Nat) (P : List V) : Prop where
  sub : ∀ x ∈ P, x ∈ S
  nd : P.Nodup
  chain : P.IsChain (fun x y => 0 < w x y)

omit [DecidableEq V] in
theorem Walk.mono (p : Walk S w P) (inc : S ⊆ U) : Walk U w P :=
  ⟨fun x m => inc (p.sub x m),p.nd,p.chain⟩

theorem Walk.bound (p : Walk S w P) : P.length ≤ S.card := by
  rw [←List.toFinset_card_of_nodup p.nd]
  exact Finset.card_le_card (fun _ m => p.sub _ (List.mem_toFinset.mp m))

omit [DecidableEq V] in
theorem Walk.reverse (p : Walk S w P) (sym : ∀ x y, w x y = w y x) : Walk S w P.reverse :=
  ⟨fun x m => p.sub x (List.mem_reverse.mp m),by simpa using p.nd,
    List.isChain_reverse.mpr (p.chain.imp (fun x y t => by rw [sym]; exact t))⟩

omit [DecidableEq V] in
theorem Walk.tail (p : Walk S w P) : Walk S w P.tail :=
  ⟨fun _ m => p.sub _ (List.mem_of_mem_tail m),p.nd.tail,p.chain.tail⟩

/-- H is the maximum possible contact count on either shore.
The local threshold u is h on the first shore and h+t on the second. -/
structure Packing (U : Finset V) (w : V → V → Nat) (a u : V → Nat)
    (H : Nat) (side : V → Bool) : Prop where
  small : H ≤ 3
  bounds : ∀ x ∈ U, 2 ≤ u x ∧ u x ≤ H ∧ a x ≤ H
  sym : ∀ x y, w x y = w y x
  cross : ∀ x y, 0 < w x y → side x ≠ side y
  value : ∀ x y, 0 < w x y → w x y = a x + a y - 1
  step : ∀ x ∈ U, ∀ y ∈ U, 0 < w x y → u x ≠ u y →
    a x = 0 ∨ a y = 0 ∨ a x + a y ≤ 2
  pack : ∀ P, Walk U w P → ∀ x y, P.head? = some x → P.getLast? = some y →
    2*(P.map a).sum + 1 ≤ u x + u y + P.length

def cap (H : Nat) (u a : V → Nat) (x : V) : Nat :=
  if a x = 0 then H else u x

namespace Packing

omit [DecidableEq V] in
private theorem costTail (h : Packing U w a u H side) (x : V) (Q : List V)
    (chain : Q.IsChain (fun i j => 0 < w i j))
    (flip : ∀ y ∈ Q.head?, side x ≠ side y) :
    (Q.map (w x)).sum ≤ charge (a x) (Q.map a) := by
  have each : ∀ y, w x y ≤ a x + a y - 1 := by
    intro y
    by_cases pos : 0 < w x y
    · exact (h.value _ _ pos).le
    · omega
  induction Q using List.twoStepInduction with
  | nil => simp [charge]
  | singleton y => simpa [charge] using each y
  | cons_cons y z Q ih =>
    have xy := flip y rfl
    have yz := h.cross _ _ (List.isChain_cons_cons.mp chain).1
    have xz : side x = side z := by
      revert xy yz
      cases side x <;> cases side y <;> cases side z <;> simp
    have zero : w x z = 0 := Nat.eq_zero_of_not_pos (fun t => h.cross _ _ t xz)
    have t := (List.isChain_cons_cons.mp chain).2
    have tailCost := ih (List.isChain_cons.mp t).2 (fun j hj =>
      xz ▸ h.cross z j ((List.isChain_cons.mp t).1 j hj))
    simp only [List.map_cons,List.sum_cons,charge,zero,Nat.zero_add]
    exact Nat.add_le_add (each y) tailCost

private theorem cost (h : Packing U w a u H side) (p : Walk S w P)
    (maximal : ∀ Q, Walk S w Q → Q.length ≤ P.length)
    (hd : P.head? = some x) :
    a x - 1 + ∑ y ∈ S, w x y ≤ price (P.map a) := by
  obtain ⟨Q,rfl⟩ := List.head?_eq_some_iff.mp hd
  have eq : ∑ y ∈ S, w x y = ((x :: Q).map (w x)).sum := by
    rw [←List.sum_toFinset _ p.nd]
    symm
    apply Finset.sum_subset (fun _ m => p.sub _ (List.mem_toFinset.mp m))
    intro y hy out
    by_contra! bad
    have path : Walk S w (y::x::Q) := by
      refine ⟨?_,List.nodup_cons.mpr ⟨fun m => out (List.mem_toFinset.mpr m),p.nd⟩,
        List.isChain_cons_cons.mpr ⟨by rw [h.sym]; omega,p.chain⟩⟩
      intro z m
      rcases List.mem_cons.mp m with rfl|t
      · exact hy
      · exact p.sub _ t
    have := maximal _ path
    simp at this
  have zero : w x x = 0 := Nat.eq_zero_of_not_pos (fun t => h.cross _ _ t rfl)
  have t := List.isChain_cons.mp p.chain
  rw [eq,List.map_cons,List.sum_cons,zero,Nat.zero_add,List.map_cons,price]
  exact Nat.add_le_add_left (h.costTail _ _ t.2 (fun y m => h.cross _ _ (t.1 y m))) _


omit [DecidableEq V] in
private theorem coarse (h : Packing U w a u H side) (low : 2 ≤ H) (p : Walk U w P) :
    2*(P.map a).sum + 1 ≤ 2*H + P.length := by
  by_cases e : P = []
  · subst P
    simp
    exact Nat.zero_lt_of_lt (by omega : 1 < 2*H)
  have l := List.head?_eq_some_head e
  have r := List.getLast?_eq_some_getLast e
  have t := h.pack _ p _ _ l r
  have f := h.bounds _ (p.sub _ (List.head_mem e))
  have b := h.bounds _ (p.sub _ (List.getLast_mem e))
  omega

omit [DecidableEq V] in
private theorem trimmed (h : Packing U w a u H side) (p : Walk U w P)
    (hd : (P.map a).head? = some 0) (tl : (P.map a).getLast? = some 0)
    (big : 2 ≤ (P.map a).length) :
    2*(P.map a).sum + 3 ≤ 2*H + (P.map a).length := by
  cases P with
  | nil => simp at big
  | cons x Q =>
    have ne : Q ≠ [] := by rintro rfl; simp at big
    obtain ⟨R,e⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ne)
    generalize Q.getLast ne = y at e
    subst Q
    have mid : Walk U w R := by
      have t := ((p.tail.reverse h.sym).tail.reverse h.sym)
      simpa using t
    have pos := h.bounds _ (p.sub x (by simp))
    have b : 2*(R.map a).sum + 1 ≤ 2*H + R.length := h.coarse (by omega) mid
    simp at hd
    have last : a y = 0 := by
      rw [←List.head?_reverse] at tl
      simpa using tl
    simp [hd,last]
    omega

theorem light (h : Packing U w a u H side) (sub : S ⊆ U) (ne : S.Nonempty) :
    ∃ x ∈ S, a x - 1 + ∑ y ∈ S, w x y < cap H u a x := by
  classical
  by_contra! heavy
  let F := fun n => ∃ P, Walk S w P ∧ P.length = n
  obtain ⟨z,m⟩ := ne
  have one : F 1 := ⟨[z],⟨by simpa,by simp,by simp⟩,rfl⟩
  have bd := Finset.card_pos.mpr (show S.Nonempty from ⟨z,m⟩)
  obtain ⟨P,p,e⟩ := Nat.findGreatest_spec bd one
  have maximal : ∀ Q, Walk S w Q → Q.length ≤ P.length := by
    intro Q t
    rw [e]
    exact Nat.le_findGreatest t.bound ⟨Q,t,rfl⟩
  have neP : P ≠ [] := by
    have b := Nat.le_findGreatest bd one
    rintro rfl
    simp at e
    omega
  let x := P.head neP
  let y := P.getLast neP
  have l : P.head? = some x := List.head?_eq_some_head neP
  have r : P.getLast? = some y := List.getLast?_eq_some_getLast neP
  have mx : x ∈ S := p.sub _ (List.head_mem neP)
  have my : y ∈ S := p.sub _ (List.getLast_mem neP)
  have f := (heavy _ mx).trans (h.cost p maximal l)
  have b := (heavy _ my).trans (h.cost (p.reverse h.sym) (by simpa)
    (by simpa using r))
  have dx := h.bounds _ (sub mx)
  have dy := h.bounds _ (sub my)
  have valid : admissible H (P.map a) := by
    constructor
    · intro i hi
      obtain ⟨j,t,rfl⟩ := List.mem_map.mp hi
      exact (h.bounds _ (sub (p.sub j t))).2.2
    · apply (List.isChain_map a).mpr
      apply p.chain.imp
      intro i j t
      have v := h.value i j t
      omega
  apply shortCost dx.2.1 dy.2.1 dx.1 dy.1 h.small _ valid
    (by rw [List.length_map]; exact h.pack _ (p.mono sub) _ _ l r)
    (h.trimmed (p.mono sub))
  · intro i j eq diff
    have len : P.length = 2 := by simpa using congrArg List.length eq
    have xx : P = [x,y] := by
      obtain ⟨Q,t⟩ := List.head?_eq_some_iff.mp l
      rw [t] at len r ⊢
      obtain _|⟨q,_|⟨z,Q⟩⟩ := Q <;> simp_all only [List.length_cons,List.length_nil]
      · omega
      · simpa using r
      · omega
    have wxy : 0 < w x y := by
      have c := p.chain
      rw [xx] at c
      exact (List.isChain_cons_cons.mp c).1
    rw [xx] at eq
    simp only [List.map_cons,List.map_nil,List.cons.injEq] at eq
    rw [←eq.1,←eq.2.1]
    exact h.step _ (sub mx) _ (sub my) wxy diff
  · have t : requirement H (u x) (P.map a) = cap H u a x := by
      obtain ⟨Q,e⟩ := List.head?_eq_some_iff.mp l
      rw [e,List.map_cons,requirement,cap]
    rw [t]
    exact f
  · have t : requirement H (u y) (P.reverse.map a) = cap H u a y := by
      obtain ⟨Q,e⟩ := List.head?_eq_some_iff.mp (show P.reverse.head? = some y by simpa using r)
      rw [e,List.map_cons,requirement,cap]
    rw [←List.map_reverse,t]
    exact b


/-- Weighted pruning bound. Every edge contributes twice to the double
sum; no assumption about a perfect path double cover is required. -/
theorem weighted (h : Packing U w a u H side) (sub : S ⊆ U) :
    2*(∑ x ∈ S, (a x - 1)) + (∑ x ∈ S, ∑ y ∈ S, w x y) ≤
    2*(∑ x ∈ S, (cap H u a x - 1)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S.Nonempty
    · obtain ⟨x,m,c⟩ := h.light sub e
      let T := S.erase x
      have eq : insert x T = S := Finset.insert_erase m
      have out : x ∉ T := Finset.notMem_erase _ _
      have zero : w x x = 0 := Nat.eq_zero_of_not_pos (fun t => h.cross _ _ t rfl)
      have lower := ih T (Finset.erase_ssubset m) ((Finset.erase_subset _ _).trans sub)
      have cost : (∑ y ∈ S, w x y) = ∑ y ∈ T, w x y := by
        rw [←eq,Finset.sum_insert out,zero,Nat.zero_add]
      have inc : (∑ z ∈ S, ∑ y ∈ S, w z y) =
          2*(∑ y ∈ T, w x y) + (∑ z ∈ T, ∑ y ∈ T, w z y) := by
        rw [←eq,Finset.sum_insert out]
        simp only [Finset.sum_insert out,Finset.sum_add_distrib,zero,Nat.zero_add]
        have sym : (∑ y ∈ T, w y x) = ∑ y ∈ T, w x y :=
          Finset.sum_congr rfl (fun _ _ => h.sym _ _)
        rw [sym]
        omega
      rw [cost] at c
      rw [inc,←eq,Finset.sum_insert out,Finset.sum_insert out]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp e]
      simp

end Packing

#print axioms Erdos556.Nine.Detour.Packing.light
#print axioms Erdos556.Nine.Detour.Packing.weighted

end Erdos556.Nine.Detour
