import Erdos556.NinePaths

/-! Shift packing in Supplement H, derived directly from the
nonexistence of a path on two more vertices with the same ends. -/
namespace Erdos556.Nine.Detour

open Core Repair

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {P Q : List (Vertex 33)} {x y : Vertex 33}

/-- A short prescribed path in an actual bipartite core, blocked
from extension by exactly two vertices. -/
structure Seed (c : Coloring 33) (g : Color) (B L R : Mask 33)
    (P : List (Vertex 33)) (x y : Vertex 33) : Prop where
  core : Setup c g B L R
  first : L x = true
  nd : P.Nodup
  sub : P ⊆ verts B
  head : P.head? = some x
  last : P.getLast? = some y
  chain : P.IsChain (fun i j => c.color i j = g)
  low : 4 ≤ P.length
  high : P.length ≤ 6
  blocked : ¬PathOn c g B x y (P.length+2)

def exterior (B : Mask 33) (P : List (Vertex 33)) : Finset (Vertex 33) :=
  (verts B).toFinset \ P.toFinset

def labels (c : Coloring 33) (g : Color) (P : List (Vertex 33)) (z : Vertex 33) :=
  Finset.univ.filter (fun i : Fin P.length => c.color z (P.get i) = g)

def count (c : Coloring 33) (g : Color) (P : List (Vertex 33)) (z : Vertex 33) :=
  (labels c g P z).card

def edge (c : Coloring 33) (g : Color) (L : Mask 33) (P : List (Vertex 33)) (s t : Vertex 33) :=
  if L s ≠ L t ∧ c.color s t = g then count c g P s + count c g P t - 1 else 0

namespace Seed

private theorem splice (s : Seed c g B L R P x y)
    (q : Walk (exterior B P) (edge c g L P) Q)
    {i j : Fin Q.length} {a b : Fin P.length} (lt : i.val < j.val)
    (eq : b.val + i.val = a.val + j.val)
    (u : c.color (Q.get i) (P.get a) = g) (v : c.color (Q.get j) (P.get b) = g) :
    False := by
  have ab : a.val < b.val := by omega
  let A := P.take (a.val+1)
  let M := (Q.take (j.val+1)).drop i.val
  let D := P.drop b.val
  have ma : A ⊆ P := fun _ t => List.mem_of_mem_take t
  have mm : M ⊆ Q := fun _ t => List.mem_of_mem_take (List.mem_of_mem_drop t)
  have md : D ⊆ P := fun _ t => List.mem_of_mem_drop t
  have sep : ∀ z ∈ M, z ∉ P := by
    intro z m n
    exact (Finset.mem_sdiff.mp (q.sub z (mm m))).2 (List.mem_toFinset.mpr n)
  have dis : A.Disjoint D := by
    intro z h k
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    obtain ⟨j,hj,f⟩ := List.mem_iff_getElem.mp k
    unfold A at hi e
    unfold D at hj f
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at f
    have t := (List.getElem_inj s.nd).mp (e.trans f.symm)
    rw [List.length_take] at hi
    omega
  have na : A.Nodup := s.nd.sublist (List.take_sublist _ _)
  have nd : D.Nodup := s.nd.sublist (List.drop_sublist _ _)
  have nm : M.Nodup := (q.nd.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)
  have la : A.getLast? = some (P.get a) := by
    simp [A,List.getLast?_take]
  have fm : M.head? = some (Q.get i) := by
    simp [M,List.head?_drop,show i.val < j.val+1 by omega]
  have lm : M.getLast? = some (Q.get j) := by
    simp [M,List.getLast?_drop,List.getLast?_take,List.length_take_of_le j.isLt,
      show ¬j.val+1 ≤ i.val by omega]
  have fd : D.head? = some (P.get b) := by
    simp [D,List.head?_drop]
  have chain : Q.IsChain (fun i j => c.color i j = g) := by
    apply q.chain.imp
    intro i j e
    unfold edge at e
    split at e
    · rename_i h; exact h.2
    · omega
  have join : (A ++ M).IsChain (fun i j => c.color i j = g) :=
    List.isChain_append.mpr ⟨s.chain.take _,(chain.take _).drop _,
      by simpa [la,fm] using (c.symmetric _ _).trans u⟩
  apply s.blocked
  refine ⟨(A ++ M) ++ D,?_,?_,?_,?_,?_,?_⟩
  · apply (na.append nm (fun _ a m => sep _ m (ma a))).append nd
    intro z h k
    rcases List.mem_append.mp h with t|t
    · exact dis t k
    · exact sep _ t (md k)
  · intro z h
    rcases List.mem_append.mp h with t|t
    · rcases List.mem_append.mp t with m|m
      · exact s.sub (ma m)
      · exact List.mem_toFinset.mp (Finset.mem_sdiff.mp (q.sub z (mm m))).1
    · exact s.sub (md t)
  · simp only [A,M,D,List.length_append,List.length_take,List.length_drop]
    omega
  · simp [List.head?_append,A,List.head?_take,s.head]
  · simp [List.getLast?_append,D,List.getLast?_drop,s.last,show ¬P.length ≤ b.val by omega]
  · exact List.isChain_append.mpr ⟨join,s.chain.drop _,
      by simpa [List.getLast?_append,lm,fd] using v⟩


private theorem baseCross (s : Seed c g B L R P x y)
    {i j : Vertex 33} (mi : i ∈ verts B) (mj : j ∈ verts B)
    (ne : i ≠ j) (e : c.color i j = g) : L i ≠ L j := by
  intro same
  by_cases h : L i = true
  · exact s.core.fl _ (mem_verts.mpr h) _ (mem_verts.mpr (same.symm.trans h)) ne e
  have u := mem_verts.mp mi
  have t := mem_verts.mp mj
  rw [←s.core.union] at u t
  simp only [join,Bool.or_eq_true] at u t
  exact s.core.fr _ (mem_verts.mpr (u.resolve_left h)) _
    (mem_verts.mpr (t.resolve_left (fun l => h (same.trans l)))) ne e

private theorem parity {T : List (Vertex 33)} {z : Vertex 33}
    (hd : T.head? = some z)
    (chain : T.IsChain (fun i j => L i ≠ L j))
    (i : Fin T.length) : L (T.get i) = L z ↔ i.val%2 = 0 := by
  obtain ⟨i,hi⟩ := i
  rw [List.get_eq_getElem]
  change L T[i] = L z ↔ i%2 = 0
  induction i with
  | zero =>
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at hd
    rw [Option.some.inj hd]
    simp
  | succ i ih =>
    have e := List.isChain_iff_getElem.mp chain i hi
    specialize ih (by omega)
    revert e ih
    cases L T[i] <;> cases L T[i+1] <;> cases L z <;> simp <;> omega

private theorem spineParity (s : Seed c g B L R P x y) (i : Fin P.length) :
    L (P.get i) = true ↔ i.val%2 = 0 := by
  rw [←s.first]
  apply parity s.head
  apply List.isChain_iff_getElem.mpr
  intro i hi
  exact s.baseCross (s.sub (List.getElem_mem _)) (s.sub (List.getElem_mem _))
    (fun eq => Nat.ne_of_lt (Nat.lt_succ_self i) ((List.getElem_inj s.nd).mp eq))
    (List.isChain_iff_getElem.mp s.chain i hi)

private theorem walkCross (q : Walk (exterior B P) (edge c g L P) Q) :
    Q.IsChain (fun i j => L i ≠ L j) := by
  apply q.chain.imp
  intro i j e
  unfold edge at e
  split at e
  · rename_i t; exact t.1
  · omega

private theorem touchParity (s : Seed c g B L R P x y)
    {z : Vertex 33} (mz : z ∈ exterior B P) (j : Fin P.length)
    (m : j ∈ labels c g P z) : L z = true ↔ j.val%2 = 1 := by
  obtain ⟨t,o⟩ := Finset.mem_sdiff.mp mz
  have ne : z ≠ P.get j := fun e => o (List.mem_toFinset.mpr (e.symm ▸ P.get_mem j))
  have cross := s.baseCross (List.mem_toFinset.mp t) (s.sub (P.get_mem j)) ne
    (Finset.mem_filter.mp m).2
  have also := s.spineParity j
  revert cross also
  cases L z <;> cases L (P.get j) <;> simp

private theorem endParity (q : Walk (exterior B P) (edge c g L P) Q)
    {z t : Vertex 33} (hd : Q.head? = some z) (tl : Q.getLast? = some t) :
    L t = L z ↔ Q.length%2 = 1 := by
  have len : 0 < Q.length := by
    obtain ⟨T,e⟩ := List.head?_eq_some_iff.mp hd
    simp [e]
  have e := parity hd (walkCross q) ⟨Q.length-1,by omega⟩
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),Option.some.injEq] at tl
  simp only [List.get_eq_getElem,tl] at e
  rw [e]
  omega

private theorem arcSum (nd : Q.Nodup) (f : Vertex 33 → Nat) :
    ∑ i : Fin Q.length, f (Q.get i) = (Q.map f).sum := by
  rw [←List.sum_toFinset _ nd]
  apply Finset.sum_bij (fun i _ => Q.get i)
  · exact fun i _ => List.mem_toFinset.mpr (Q.get_mem i)
  · intro i _ j _ e
    exact Fin.ext ((List.getElem_inj nd).mp e)
  · intro x hx
    obtain ⟨i,e⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
    exact ⟨i,Finset.mem_univ _,e⟩
  · intro i _; rfl


private def shift {p r : Nat} (i : Fin r) (j : Fin p) : Nat :=
  j.val + (r-1-i.val)

private theorem shiftInj (s : Seed c g B L R P x y)
    (q : Walk (exterior B P) (edge c g L P) Q)
    {i k : Fin Q.length} {j l : Fin P.length}
    (a : j ∈ labels c g P (Q.get i)) (b : l ∈ labels c g P (Q.get k))
    (eq : shift i j = shift k l) : i = k ∧ j = l := by
  unfold shift at eq
  rcases Nat.lt_trichotomy i.val k.val with lt|same|gt
  · exact False.elim (s.splice q (a := j) (b := l) lt (by omega)
      (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2)
  · exact ⟨Fin.ext same,Fin.ext (by omega)⟩
  · exact False.elim (s.splice q (a := l) (b := j) gt (by omega)
      (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2)

private theorem shiftParity (s : Seed c g B L R P x y)
    (q : Walk (exterior B P) (edge c g L P) Q)
    {z t : Vertex 33} (hd : Q.head? = some z) (tl : Q.getLast? = some t)
    {i : Fin Q.length} {j : Fin P.length}
    (a : j ∈ labels c g P (Q.get i)) :
    shift i j % 2 = if L t then 1 else 0 := by
  have one := s.touchParity (q.sub _ (Q.get_mem i)) _ a
  have two := parity hd (walkCross q) i
  have three := endParity q hd tl
  unfold shift
  revert one two three
  cases L (Q.get i) <;> cases L z <;> cases L t <;> simp <;> omega

/-- Distinct shifts at distinct contacts force a parity-sensitive
bound even if the contacts at the two ends vanish. -/
theorem shiftSum (s : Seed c g B L R P x y)
    (q : Walk (exterior B P) (edge c g L P) Q)
    {z t : Vertex 33} (hd : Q.head? = some z) (tl : Q.getLast? = some t) :
    2*(Q.map (count c g P)).sum + (if L t then 1 else 0) ≤ P.length + Q.length := by
  let D := Finset.univ.sigma (fun i : Fin Q.length => labels c g P (Q.get i))
  let b := (P.length + Q.length - (if L t then 1 else 0))/2
  have size : D.card = (Q.map (count c g P)).sum := by
    rw [←arcSum q.nd]
    exact Finset.card_sigma _ _
  have bound : D.card ≤ b := by
    rw [←Finset.card_range b]
    apply Finset.card_le_card_of_injOn (fun a => shift a.1 a.2 / 2)
    · rintro ⟨i,j⟩ m
      have u : j ∈ labels c g P (Q.get i) := (Finset.mem_sigma.mp m).2
      have f := s.shiftParity q hd tl u
      apply Finset.mem_range.mpr
      change shift i j / 2 < b
      unfold b shift at *
      omega
    · rintro ⟨i,j⟩ m ⟨k,l⟩ n eq
      have a : j ∈ labels c g P (Q.get i) := (Finset.mem_sigma.mp m).2
      have d : l ∈ labels c g P (Q.get k) := (Finset.mem_sigma.mp n).2
      have f := s.shiftParity q hd tl a
      have g := s.shiftParity q hd tl d
      change shift i j / 2 = shift k l / 2 at eq
      obtain ⟨rfl,rfl⟩ := s.shiftInj q a d (by omega)
      rfl
  rw [size] at bound
  unfold b at bound
  have := s.low
  split_ifs at * <;> omega

theorem edgeSym (c : Coloring 33) (g : Color) (L : Mask 33) (P : List (Vertex 33))
    (i j : Vertex 33) : edge c g L P i j = edge c g L P j i := by
  unfold edge
  simp only [ne_comm (a := L i),c.symmetric i j,Nat.add_comm (count c g P i)]


def threshold (P : List (Vertex 33)) (L : Mask 33) (z : Vertex 33) :=
  if L z then P.length/2 else (P.length+1)/2

theorem countBound (s : Seed c g B L R P x y)
    {z : Vertex 33} (mz : z ∈ exterior B P) :
    count c g P z ≤ threshold P L z := by
  have q : Walk (exterior B P) (edge c g L P) [z] := ⟨by simpa,by simp,by simp⟩
  have f := s.shiftSum q (z := z) (t := z) rfl rfl
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    List.length_cons,List.length_nil] at f
  unfold threshold
  split_ifs at * <;> omega

theorem packed (s : Seed c g B L R P x y)
    (q : Walk (exterior B P) (edge c g L P) Q)
    {z t : Vertex 33} (hd : Q.head? = some z) (tl : Q.getLast? = some t) :
    2*(Q.map (count c g P)).sum + 1 ≤ threshold P L z + threshold P L t + Q.length := by
  have f := s.shiftSum q hd tl
  have b := s.shiftSum (q.reverse (edgeSym _ _ _ _)) (z := t) (t := z)
    (by simpa using tl) (by simpa using hd)
  rw [List.map_reverse,List.sum_reverse,List.length_reverse] at b
  have p := endParity q hd tl
  unfold threshold
  revert p f b
  cases L t <;> cases L z <;> simp <;> omega

private theorem noNext (s : Seed c g B L R P x y)
    {z t : Vertex 33} (mz : z ∈ exterior B P) (mt : t ∈ exterior B P)
    (e : 0 < edge c g L P z t)
    {i j : Fin P.length} (zi : i ∈ labels c g P z) (tj : j ∈ labels c g P t) :
    i.val+1 ≠ j.val := by
  have ne : z ≠ t := by
    intro eq
    subst t
    simp [edge] at e
  have q : Walk (exterior B P) (edge c g L P) [z,t] :=
    ⟨by simp [mz,mt],by simp [ne],by simp [e]⟩
  intro eq
  exact s.splice q (i := ⟨0,by simp⟩) (j := ⟨1,by simp⟩)
    (a := i) (b := j) (by simp) (by simpa using eq.symm)
    (Finset.mem_filter.mp zi).2 (Finset.mem_filter.mp tj).2

private theorem far (s : Seed c g B L R P x y) (len : P.length = 5)
    {z t : Vertex 33} (mz : z ∈ exterior B P) (mt : t ∈ exterior B P)
    (e : 0 < edge c g L P z t)
    {i j : Fin P.length} (zi : i ∈ labels c g P z) (tj : j ∈ labels c g P t) :
    i.val+3 = j.val ∨ j.val+3 = i.val := by
  have a := s.noNext mz mt e zi tj
  have b := s.noNext mt mz (by rw [edgeSym]; exact e) tj zi
  have p := s.touchParity mz _ zi
  have q := s.touchParity mt _ tj
  have ne : L z ≠ L t := by
    unfold edge at e
    split at e
    · rename_i h; exact h.1
    · omega
  revert p q ne
  cases L z <;> cases L t <;> simp <;> omega

private theorem one (s : Seed c g B L R P x y) (len : P.length = 5)
    {z t : Vertex 33} (mz : z ∈ exterior B P) (mt : t ∈ exterior B P)
    (e : 0 < edge c g L P z t) (pos : 0 < count c g P t) : count c g P z ≤ 1 := by
  obtain ⟨j,m⟩ := Finset.card_pos.mp pos
  apply Finset.card_le_one.mpr
  intro i a k b
  have u := s.far len mz mt e a m
  have v := s.far len mz mt e b m
  exact Fin.ext (by omega)

/-- The endpoint obstruction now applies to every exterior vertex,
with no assumption of a supplementary path-cover theorem. -/
theorem packing (s : Seed c g B L R P x y) :
    Packing (exterior B P) (edge c g L P) (count c g P)
      (threshold P L) ((P.length+1)/2) L := by
  have l := s.low
  have r := s.high
  refine ⟨by omega,?_,edgeSym _ _ _ _,?_,?_,?_,?_⟩
  · intro z m
    refine ⟨?_,?_,(s.countBound m).trans ?_⟩ <;> unfold threshold <;> split <;> omega
  · intro i j e
    unfold edge at e
    split at e
    · rename_i h; exact h.1
    · omega
  · intro i j e
    unfold edge at *
    split_ifs at * <;> omega
  · intro z mz t mt e ne
    have len : P.length = 5 := by unfold threshold at ne; split_ifs at ne <;> omega
    by_cases a : count c g P z = 0
    · exact .inl a
    by_cases b : count c g P t = 0
    · exact .inr (.inl b)
    have u := s.one len mz mt e (by omega)
    have v := s.one len mt mz (by rw [edgeSym]; exact e) (by omega)
    omega
  · exact fun _ q _ _ hd tl => s.packed q hd tl

theorem weighted (s : Seed c g B L R P x y) :
    let U := exterior B P
    let a := count c g P
    let u := threshold P L
    2*(∑ z ∈ U, (a z - 1)) + (∑ z ∈ U, ∑ t ∈ U, edge c g L P z t) ≤
      2*(∑ z ∈ U, (cap ((P.length+1)/2) u a z - 1)) :=
  s.packing.weighted (Finset.Subset.refl _)

end Seed

#print axioms Erdos556.Nine.Detour.Seed.shiftSum
#print axioms Erdos556.Nine.Detour.Seed.packed
#print axioms Erdos556.Nine.Detour.Seed.packing
#print axioms Erdos556.Nine.Detour.Seed.weighted

end Erdos556.Nine.Detour
