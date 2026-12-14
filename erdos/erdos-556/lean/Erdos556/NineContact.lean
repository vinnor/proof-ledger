import Erdos556.NineShift

/-! Supplement H. A shorter numerical contradiction for a short seed
without a two-vertex extension. The exterior-degree floor is two:
thus each contact beyond the first costs at least three in the weighted
bound. No perfect path double cover or enumeration of deletion deficits. -/
namespace Erdos556.Nine.Detour

namespace Price

def h (q : Nat) := q/2
def H (q : Nat) := (q+1)/2
def T (q : Nat) := 4*q+1-h q*H q
def r (q : Nat) := 5-H q
def y (q : Nat) := 5-h q
def mx (q X : Nat) := min (r q) (X-1)
def my (q Y : Nat) := min (y q) (Y-1)
def M (q : Nat) := 26-q

/-- X,Y are the counts of positive exterior vertices on the two
shores. Completing the square eliminates both exterior shore orders. -/
def screen (q X Y : Nat) : Prop :=
  r q ≤ X → y q ≤ Y → X+Y ≤ M q → T q ≤ h q*X + H q*Y →
  3*((M q-mx q X-my q Y)*(M q-mx q X-my q Y)) +
    8*min (X*(Y-y q)) (Y*(X-r q)) + 4*((H q-1)*M q) + 12*(X+Y) <
  48*M q + 12*T q + 12*((X-mx q X)*(Y-my q Y))

instance (q X Y : Nat) : Decidable (screen q X Y) := by unfold screen; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
private theorem allRows : ∀ q : Fin 3, ∀ X Y : Fin 23, screen (q.val+4) X.val Y.val := by
  decide +kernel


private theorem square (a b : Nat) : 4*(a*b) ≤ (a+b)*(a+b) := by
  rcases Nat.le_total a b with t|t
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w a]
    omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w b]
    omega

private theorem increase {m n d k : Nat} (mn : m ≤ n) (dm : d ≤ m)
    (gap : 16 ≤ (n-d)+(m-d)) :
    3*((m-d)*(m-d)) + 4*(k*m) + 48*n ≤ 3*((n-d)*(n-d)) + 4*(k*n) + 48*m := by
  have t := Nat.mul_le_mul_left (n-m) gap
  have add : n-d = (m-d)+(n-m) := by omega
  have le := Nat.mul_le_mul_left k mn
  rw [add] at t ⊢
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm (m-d) (n-m)] at t ⊢
  omega

/-- Six aggregate counts suffice. A is the total contact count, E
counts positive-positive edges, Z all remaining exterior edges.
A row in the finite test depends only on q,X,Y, not on the split
of the exterior or its order. -/
theorem impossible {q m X Y u v A E Z : Nat}
    (ql : 4 ≤ q) (qh : q ≤ 6) (lo : 17 ≤ q+m) (hi : q+m ≤ 26)
    (parts : m = X+u+Y+v)
    (left : r q ≤ X) (right : y q ≤ Y)
    (floor : T q ≤ A) (cap : A ≤ h q*X + H q*Y)
    (profit : 4*m + T q ≤ A+E+Z)
    (positive : E ≤ min (X*(Y-y q)) (Y*(X-r q)))
    (zero : Z ≤ u*v+u*(Y-my q Y)+(X-mx q X)*v)
    (contact : 3*A+E ≤ (H q-1)*m + 3*(X+Y)) : False := by
  have row : screen q X Y := by
    have t := allRows ⟨q-4,by omega⟩ ⟨X,by omega⟩ ⟨Y,by omega⟩
    change screen (q-4+4) X Y at t
    rwa [Nat.sub_add_cancel ql] at t
  have mn : m ≤ M q := by unfold M; omega
  specialize row left right (by omega) (floor.trans cap)
  let d := mx q X + my q Y
  have bd : d ≤ m ∧ 16 ≤ (M q-d)+(m-d) := by
    unfold d M mx my r y h H
    omega
  have inc := increase mn bd.1 bd.2 (k := H q-1)
  have eq : u+(X-mx q X)+(v+(Y-my q Y)) = m-d := by
    unfold d mx my
    omega
  have sq := square (u+(X-mx q X)) (v+(Y-my q Y))
  rw [eq,Nat.add_mul,Nat.mul_add u,Nat.mul_add (X-mx q X)] at sq
  have a : M q - mx q X - my q Y = M q - d := by unfold d; omega
  rw [a] at row
  omega

end Price

#print axioms Erdos556.Nine.Detour.Price.impossible


open Core Repair

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
  {P : List (Vertex 33)} {x y z : Vertex 33}

abbrev Group := Finset (Vertex 33)

/-- Count directed incidences; links between two different shores
count the corresponding undirected edges exactly once. -/
def arc (c : Coloring 33) (g : Color) (L : Mask 33) (i j : Vertex 33) :=
  if L i ≠ L j ∧ c.color i j = g then 1 else 0

def links (c : Coloring 33) (g : Color) (L : Mask 33) (U V : Group) :=
  ∑ i ∈ U, ∑ j ∈ V, arc c g L i j

def positive (c : Coloring 33) (g : Color) (P : List (Vertex 33)) (U : Group) :=
  U.filter (fun i => 0 < count c g P i)

theorem arcSym (c : Coloring 33) (g : Color) (L : Mask 33) (i j : Vertex 33) :
    arc c g L i j = arc c g L j i := by
  simp only [arc,ne_comm (a := L i),c.symmetric i j]

theorem linksSym (c : Coloring 33) (g : Color) (L : Mask 33) (U V : Group) :
    links c g L U V = links c g L V U := by
  unfold links
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => arcSym _ _ _ _ _))

theorem pathCount (c : Coloring 33) (g : Color) (z : Vertex 33) (nd : P.Nodup) :
    count c g P z = (P.toFinset.filter (fun j => c.color z j = g)).card := by
  apply Finset.card_bij (fun i _ => P.get i)
  · intro i m
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (P.get_mem i),(Finset.mem_filter.mp m).2⟩
  · intro i _ j _ h
    exact Fin.ext ((List.getElem_inj nd).mp h)
  · intro t m
    obtain ⟨v,e⟩ := Finset.mem_filter.mp m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp v)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩

namespace Seed

theorem acrossCore (s : Seed c g B L R P x y)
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

theorem degreeSplit (s : Seed c g B L R P x y)
    (mz : z ∈ verts B) :
    5 ≤ (∑ j ∈ exterior B P, arc c g L z j) +
      (∑ j ∈ P.toFinset, arc c g L z j) := by
  let U := exterior B P
  let W := (verts (dropOne B z)).filter (fun j => decide (c.color z j = g))
  have nd : W.Nodup := (distinctVerts _).filter _
  have len : 5 ≤ W.toFinset.card := by
    rw [List.toFinset_card_of_nodup nd]
    simpa only [W,contacts,List.countP_eq_length_filter] using s.core.degree _ mz
  let p := fun j => L z ≠ L j ∧ c.color z j = g
  have sub : W.toFinset ⊆ U.filter p ∪ P.toFinset.filter p := by
    intro j m
    obtain ⟨t,e⟩ := List.mem_filter.mp (List.mem_toFinset.mp m)
    simp [dropOne] at t
    have pj : p j := ⟨s.acrossCore mz (mem_verts.mpr t.1) (Ne.symm t.2)
      (of_decide_eq_true e),of_decide_eq_true e⟩
    by_cases w : j ∈ P.toFinset
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨w,pj⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr (mem_verts.mpr t.1),w⟩,pj⟩)
  have bd := len.trans ((Finset.card_le_card sub).trans (Finset.card_union_le _ _))
  simpa only [arc,Finset.sum_boole,Nat.cast_id] using bd

theorem exteriorDegree (s : Seed c g B L R P x y)
    (mz : z ∈ exterior B P) : 2 ≤ ∑ j ∈ exterior B P, arc c g L z j := by
  have bd := s.degreeSplit (List.mem_toFinset.mp (Finset.mem_sdiff.mp mz).1)
  have low : (∑ j ∈ P.toFinset, arc c g L z j) ≤ count c g P z := by
    rw [pathCount c g z s.nd]
    simp only [arc,Finset.sum_boole,Nat.cast_id]
    apply Finset.card_le_card
    intro j m
    obtain ⟨t,_,e⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨t,e⟩
  have cap := (s.packing.bounds _ mz).2.2
  have lim := s.high
  omega


private theorem weightSum (U : Group) (c : Coloring 33) (g : Color) (L : Mask 33)
    (P : List (Vertex 33)) :
    (∑ z ∈ U, ∑ t ∈ U, edge c g L P z t) =
      2*(∑ z ∈ U, (count c g P z - 1)*(∑ t ∈ U, arc c g L z t)) +
      links c g L (positive c g P U) (positive c g P U) := by
  let a := count c g P
  let w := fun z t => (a z - 1)*arc c g L z t
  let b := fun z t => if 0 < a z then if 0 < a t then arc c g L z t else 0 else 0
  have val : ∀ z t, edge c g L P z t = w z t + w t z + b z t := by
    intro z t
    unfold w b a
    rw [arcSym c g L t z]
    unfold edge arc
    split_ifs <;> simp <;> omega
  have e : (∑ z ∈ U, ∑ t ∈ U, b z t) =
      links c g L (positive c g P U) (positive c g P U) := by
    simp only [links,positive,Finset.sum_filter,b,a,Finset.sum_ite_irrel,Finset.sum_const_zero]
  have f : (∑ z ∈ U, ∑ t ∈ U, w t z) = ∑ z ∈ U, ∑ t ∈ U, w z t := Finset.sum_comm
  have k : (∑ z ∈ U, ∑ t ∈ U, w z t) =
      ∑ z ∈ U, (count c g P z - 1)*(∑ t ∈ U, arc c g L z t) := by
    simp only [w,a,Finset.mul_sum]
  simp only [val,Finset.sum_add_distrib]
  rw [e,f,k,two_mul]

/-- The simplified contact inequality, before splitting the positive
set into shores. Double counts are kept to avoid division. -/
theorem totalContact (s : Seed c g B L R P x y) :
    let U := exterior B P
    let V := positive c g P U
    6*(∑ z ∈ U, count c g P z) + links c g L V V ≤
      2*((Price.H P.length-1)*U.card) + 6*V.card := by
  intro U V
  let a := count c g P
  have id : (∑ z ∈ U, a z) = (∑ z ∈ U, (a z-1)) + V.card := by
    have val : ∀ z, a z = (a z-1) + if 0 < a z then 1 else 0 := by
      intro z; split <;> omega
    have eq := Finset.sum_congr (s₁ := U) rfl (fun z _ => val z)
    rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at eq
    exact eq
  have lower : 2*(∑ z ∈ U, (a z-1)) ≤
      ∑ z ∈ U, (a z-1)*(∑ t ∈ U, arc c g L z t) := by
    rw [Nat.mul_comm,Finset.sum_mul]
    exact Finset.sum_le_sum (fun z mz => Nat.mul_le_mul_left _ (s.exteriorDegree mz))
  have upper : (∑ z ∈ U, (cap ((P.length+1)/2) (threshold P L) a z - 1)) ≤
      (Price.H P.length-1)*U.card := by
    rw [Nat.mul_comm,←smul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro z _
    unfold cap threshold Price.H
    split_ifs <;> omega
  have w := s.weighted
  dsimp only at w
  rw [weightSum] at w
  change 2*(∑ z ∈ U, (a z-1)) +
    (2*(∑ z ∈ U, (a z-1)*(∑ t ∈ U, arc c g L z t)) + links c g L V V) ≤
    2*(∑ z ∈ U, (cap ((P.length+1)/2) (threshold P L) a z - 1)) at w
  change 6*(∑ z ∈ U, a z) + _ ≤ _
  omega

end Seed

#print axioms Erdos556.Nine.Detour.Seed.totalContact

end Erdos556.Nine.Detour
