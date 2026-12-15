import Erdos556.NineEarGeometry

/-! Turn the geometric ear restrictions into exact edge and contact
bounds. Arithmetic coding of vertices and unordered chords avoids
relying on graph enumeration. -/
namespace Erdos556.Nine.Ear

open Core Repair

variable {c : Coloring 33} {g : Color} {B H L R Z : Mask 33}
variable {n i j : Nat} {v : Nat → Vertex 33} {x a : Vertex 33}

def interiorList (n : Nat) (v : Nat → Vertex 33) : List (Vertex 33) :=
  List.ofFn (fun i : Fin (n-1) => v (i.val+1))

def region (n : Nat) (v : Nat → Vertex 33) : Mask 33 :=
  fun x => decide (x ∈ interiorList n v)

def pos (n : Nat) (v : Nat → Vertex 33) (x : Vertex 33) : Nat :=
  (interiorList n v).idxOf x + 1

theorem atPos (m : region n v x = true) :
    0 < pos n v x ∧ pos n v x < n ∧ v (pos n v x) = x := by
  have mem : x ∈ interiorList n v := of_decide_eq_true m
  have h := List.idxOf_lt_length_of_mem mem
  have e := List.getElem_idxOf h
  have len : (interiorList n v).length = n-1 := by simp [interiorList]
  refine ⟨by unfold pos; omega,by unfold pos; omega,?_⟩
  unfold interiorList at h e
  rw [List.getElem_ofFn] at e
  exact e

theorem inRegion (v : Nat → Vertex 33) (lo : 0 < i) (hi : i < n) :
    region n v (v i) = true := by
  apply decide_eq_true
  exact List.mem_ofFn.mpr ⟨⟨i-1,by omega⟩,by simp [Nat.sub_add_cancel lo]⟩

private theorem injectionBound {α : Type} {T : List α} {b : Nat} (code : α → Nat)
    (nd : T.Nodup) (bd : ∀ z ∈ T, code z < b)
    (inj : ∀ x ∈ T, ∀ y ∈ T, code x = code y → x = y) : T.length ≤ b := by
  have sub : T.map code ⊆ List.range b := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (bd z hz)
  simpa using (nd.map_on inj).length_le_of_subset sub

private theorem edgeDistinct (c : Coloring 33) (g : Color) : (edges c g).Nodup := by
  apply List.Nodup.filter
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    exact (List.nodup_finRange _).map (fun _ _ h => (Prod.mk.inj h).2)
  · apply (List.nodup_finRange _).pairwise_of_forall_ne
    intro i _ j _ ne p hi hj
    obtain ⟨x,_,eq⟩ := List.mem_map.mp hi
    obtain ⟨y,_,e⟩ := List.mem_map.mp hj
    exact ne (Prod.mk.inj (eq.trans e.symm)).1

namespace Shortest

theorem regionSize (h : Shortest c g B H L n v) : size (region n v) = n-1 := by
  let T := interiorList n v
  have eq : T = (List.range (n-1)).map (fun i => v (i+1)) := by
    apply List.ext_getElem
    · simp [T,interiorList]
    intro i hi hj
    simp [T,interiorList,List.getElem_map]
  have nd : T.Nodup := by
    rw [eq]
    apply List.nodup_range.map_on
    intro i hi j hj e
    rw [List.mem_range] at hi hj
    have t := h.inj (i+1) (j+1) (by omega) (by omega) e
    omega
  have p : (verts (region n v)).Perm T := by
    apply (List.perm_ext_iff_of_nodup (distinctVerts _) nd).mpr
    intro x
    simp [region,T]
  rw [← verts_length,p.length_eq,eq,List.length_map,List.length_range]

theorem regionApart (h : Shortest c g B H L n v) : Apart (region n v) B := by
  intro x hx
  obtain ⟨l,r,e⟩ := atPos hx
  exact e ▸ (h.inside _ l r).1

/-- Unit edges get consecutive codes beginning at zero. For a chord
encode its even span and the parity of the start. Two chords in one
bucket would contradict the double-bypass restriction. -/
private def code (n i j : Nat) : Nat :=
  if j = i+1 then i-1 else (n-2) + (j-i-2) + i%2

private theorem codeBound (h : Shortest c g B H L n v)
    (l : 0 < i) (t : i < j) (r : j < n) (e : c.color (v i) (v j) = g) :
    code n i j < 2*(n-2) ∧ (j = i+1 ∨ (j-i)%2 = 0) := by
  by_cases a : j = i+1
  · unfold code; rw [if_pos a]; omega
  have ev : (j-i)%2 = 0 := by
    by_contra ne
    exact h.noOddChord (by omega) (by omega) (by omega) e
  unfold code
  rw [if_neg a]
  omega

private theorem codeInjective (h : Shortest c g B H L n v)
    {u w : Nat} (l : 0 < i) (t : i < j) (r : j < n)
    (ll : 0 < u) (tt : u < w) (rr : w < n)
    (e : c.color (v i) (v j) = g) (f : c.color (v u) (v w) = g)
    (same : code n i j = code n u w) : i = u ∧ j = w := by
  have a := (h.codeBound l t r e).2
  have b := (h.codeBound ll tt rr f).2
  unfold code at same
  split_ifs at same <;> try omega
  by_contra bad
  have span : j-i = w-u := by omega
  have cases : i+2 ≤ u ∨ u+2 ≤ i := by omega
  rcases cases with k|k
  · exact h.noDouble (t := j-i) k (by omega) (by omega)
      (by rw [show i+(j-i) = j by omega]; exact e)
      (by rw [show u+(j-i) = w by omega]; exact f)
  · exact h.noDouble (t := j-i) k (by omega) (by omega)
      (by rw [show u+(j-i) = w by omega]; exact f)
      (by rw [show i+(j-i) = j by omega]; exact e)

theorem regionEdges (h : Shortest c g B H L n v) :
    e c g (region n v) ≤ 2*(n-2) := by
  let T := (edges c g).filter (inside (region n v))
  let l := fun q : Vertex 33 × Vertex 33 => min (pos n v q.1) (pos n v q.2)
  let r := fun q : Vertex 33 × Vertex 33 => max (pos n v q.1) (pos n v q.2)
  have data : ∀ q ∈ T, 0 < l q ∧ l q < r q ∧ r q < n ∧
      c.color (v (l q)) (v (r q)) = g ∧
      min (v (l q)) (v (r q)) = q.1 ∧ max (v (l q)) (v (r q)) = q.2 := by
    rintro ⟨x,y⟩ m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    simp only [edges,List.mem_filter,decide_eq_true_eq] at a
    simp only [inside,Bool.and_eq_true] at b
    obtain ⟨u,w,x'⟩ := atPos b.1
    obtain ⟨t,z,y'⟩ := atPos b.2
    have ne : pos n v x ≠ pos n v y :=
      fun e => a.2.1.ne (x'.symm.trans ((congrArg v e).trans y'))
    unfold l r
    by_cases q : pos n v x < pos n v y
    · simp only [min_eq_left q.le,max_eq_right q.le,x',y']
      exact ⟨u,q,z,a.2.2,min_eq_left a.2.1.le,max_eq_right a.2.1.le⟩
    · have s : pos n v y < pos n v x := by omega
      simp only [min_eq_right s.le,max_eq_left s.le,x',y']
      exact ⟨t,s,w,(c.symmetric _ _).trans a.2.2,min_eq_right a.2.1.le,max_eq_left a.2.1.le⟩
  rw [e,List.countP_eq_length_filter]
  refine injectionBound (fun q => code n (l q) (r q)) ((edgeDistinct c g).filter _) ?_ ?_
  · intro q hq
    obtain ⟨u,t,w,e,_⟩ := data _ hq
    exact (h.codeBound u t w e).1
  · intro q hq z hz eq
    obtain ⟨a,b,d,e,m,t⟩ := data _ hq
    obtain ⟨f,i,j,k,o,p⟩ := data _ hz
    obtain ⟨x,y⟩ := h.codeInjective a b d f i j e k eq
    rw [x,y] at m t
    exact Prod.ext (m.symm.trans o) (t.symm.trans p)


private theorem fromOutside (h : Shortest c g B H L n v)
    (zp : Apart Z (join (region n v) B)) (xz : x ∈ verts Z) :
    B x = false ∧ ∀ s, s ≤ n → v s ≠ x := by
  have p := zp _ (mem_verts.mp xz)
  simp [join] at p
  refine ⟨p.2,?_⟩
  rintro s hs rfl
  by_cases l : s = 0
  · subst s; exact Bool.noConfusion (p.2.symm.trans h.start)
  by_cases r : s = n
  · subst s; exact Bool.noConfusion (p.2.symm.trans h.stop)
  exact Bool.noConfusion (p.1.symm.trans (inRegion v (by omega) (by omega)))

private theorem contactsBound (h : Shortest c g B H L n v)
    (ox : B x = false) (hx : H x = true) (ext : ∀ s, s ≤ n → v s ≠ x)
    (f : Nat → Nat) (b : Nat) (T : Nat → Prop)
    (range : ∀ i, 0 < i → i < n → c.color x (v i) = g → T i)
    (bd : ∀ i, 0 < i → i < n → T i → f i < b)
    (step : ∀ i j, 0 < i → i < j → j < n → T i → T j → f i = f j →
      i+4 ≤ j ∧ (j-i)%2 = 0) : contacts c x g (verts (region n v)) ≤ b := by
  have inj : ∀ i j, 0 < i → i < n → 0 < j → j < n → c.color x (v i) = g →
      c.color x (v j) = g → f i = f j → ¬ i < j := by
    intro i j il ir jl jr a b eq lt
    have p := step i j il lt jr (range i il ir a) (range j jl jr b) eq
    exact h.noShortcut ox hx ext p.1 jr.le p.2 a b
  rw [contacts,List.countP_eq_length_filter]
  refine injectionBound (fun y => f (pos n v y)) ((distinctVerts _).filter _) ?_ ?_
  · intro y hy
    simp only [List.mem_filter,mem_verts,decide_eq_true_eq] at hy
    obtain ⟨l,r,e⟩ := atPos hy.1
    exact bd _ l r (range _ l r (by rw [e]; exact hy.2))
  · intro y hy z hz eq
    simp only [List.mem_filter,mem_verts,decide_eq_true_eq] at hy hz
    obtain ⟨l,r,e⟩ := atPos hy.1
    obtain ⟨u,w,t⟩ := atPos hz.1
    have a : c.color x (v (pos n v y)) = g := e.symm ▸ hy.2
    have b : c.color x (v (pos n v z)) = g := t.symm ▸ hz.2
    have k := inj _ _ l r u w a b eq
    have k' := inj _ _ u w l r b a eq.symm
    exact e.symm.trans ((congrArg v (show pos n v y = pos n v z by omega)).trans t)

theorem contactsFour (h : Shortest c g B H L n v)
    (hx : H x = true) (zp : Apart Z (join (region n v) B)) (xz : x ∈ verts Z) :
    contacts c x g (verts (region n v)) ≤ 4 := by
  obtain ⟨ox,ext⟩ := h.fromOutside zp xz
  apply h.contactsBound ox hx ext (fun i => i%4) 4 (fun _ => True)
  · intros; trivial
  · intros; omega
  · intros; omega

theorem contactsHigh (h : Shortest c g B H L n v)
    (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) (opp : Opposite c g B L R)
    (long : 6 ≤ n) (hx : H x = true) (zp : Apart Z (join (region n v) B))
    (xz : x ∈ verts Z) (high : 2 ≤ contacts c x g (verts B)) :
    contacts c x g (verts (region n v)) ≤ allowance (n-1) := by
  obtain ⟨ox,ext⟩ := h.fromOutside zp xz
  let U := (verts B).filter (fun a => decide (c.color x a = g))
  rw [contacts,List.countP_eq_length_filter] at high
  change 2 ≤ U.length at high
  have da : 0 < U.length := by omega
  have dd : 1 < U.length := by omega
  have nd : U.Nodup := (distinctVerts _).filter _
  have ne : U[0] ≠ U[1] := fun e => Nat.zero_ne_one ((List.Nodup.getElem_inj_iff nd).mp e)
  have ma := List.getElem_mem da
  have md := List.getElem_mem dd
  simp only [U,List.mem_filter,mem_verts,decide_eq_true_eq] at ma md
  have same : L U[0] = L U[1] := by
    rcases oneSide avoid opp ox with miss|miss
    · have a : L U[0] ≠ true := fun t => miss _ (mem_verts.mpr t) ma.2
      have d : L U[1] ≠ true := fun t => miss _ (mem_verts.mpr t) md.2
      simp [a,d]
    · have a : R U[0] ≠ true := fun t => miss _ (mem_verts.mpr t) ma.2
      have d : R U[1] ≠ true := fun t => miss _ (mem_verts.mpr t) md.2
      have ea : join L R U[0] = true := (congrFun s.union U[0]).trans ma.1
      have ed : join L R U[1] = true := (congrFun s.union U[1]).trans md.1
      simp [join,a,d] at ea ed
      exact ea.trans ed.symm
  have range : ∀ i, 0 < i → i < n → c.color x (v i) = g → i ≤ 2 ∨ n ≤ i+2 := by
    intro i _ _ xi
    by_contra! bad
    exact h.highFar ox hx ext bad.1 bad.2 xi ma.1 md.1 ne ma.2 md.2 same
  unfold allowance
  split
  · apply h.contactsBound ox hx ext (fun i => i%4) _ _ range <;> intros <;> omega
  · apply h.contactsBound ox hx ext (fun i => i%2) _ _ range <;> intros <;> omega


private theorem interiorBound (h : Shortest c g B H L n v)
    {T : List (Vertex 33 × Vertex 33)} (nd : T.Nodup)
    (data : ∀ q ∈ T, 1 < pos n v q.1 ∧ pos n v q.1+1 < n ∧
      v (pos n v q.1) = q.1 ∧ B q.2 = true ∧ c.color q.1 q.2 = g) :
    T.length ≤ (n-2)/2 := by
  let i := fun q : Vertex 33 × Vertex 33 => pos n v q.1
  have ne : v n ≠ v 0 := fun e => (Nat.ne_of_gt h.pos) (h.inj n 0 le_rfl (by omega) e)
  have info : ∀ q ∈ T, 1 < i q ∧ i q+1 < n ∧ v (i q) = q.1 ∧
      c.color (v (i q)) q.2 = g ∧
      ((q.2 = v 0 ∧ i q%2 = 0) ∨ (q.2 = v n ∧ (n-i q)%2 = 0)) := by
    intro q m
    obtain ⟨lo,hi,eq,a,e⟩ := data q m
    have edge : c.color (v (i q)) q.2 = g := by unfold i; rw [eq,e]
    exact ⟨lo,hi,eq,edge,h.interior lo hi a edge⟩
  refine injectionBound (fun q => if q.2 = v 0 then i q/2-1 else (n-i q)/2-1) nd ?_ ?_
  · intro q m
    obtain ⟨l,r,_⟩ := info q m
    split <;> omega
  · intro q mq p mp eq
    obtain ⟨u,w,t,e,a⟩ := info q mq
    obtain ⟨l,r,z,f,b⟩ := info p mp
    rcases a with ⟨a,m⟩|⟨a,m⟩ <;> rcases b with ⟨b,o⟩|⟨b,o⟩
    · rw [if_pos a,if_pos b] at eq
      exact Prod.ext (t.symm.trans ((congrArg v (show i q = i p by omega)).trans z)) (a.trans b.symm)
    · rw [a] at e; rw [b] at f
      exact False.elim (h.commonEnd u w l r e f)
    · rw [a] at e; rw [b] at f
      exact False.elim (h.commonEnd l r u w f e)
    · rw [if_neg (a ▸ ne : q.2 ≠ v 0),if_neg (b ▸ ne : p.2 ≠ v 0)] at eq
      exact Prod.ext (t.symm.trans ((congrArg v (show i q = i p by omega)).trans z)) (a.trans b.symm)

theorem regionCut (h : Shortest c g B H L n v)
    (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) (opp : Opposite c g B L R)
    (long : 6 ≤ n) : cut c g (region n v) B ≤ 8 + (n-2)/2 := by
  let P := region n v
  let f := fun q : Vertex 33 × Vertex 33 => decide (c.color q.1 q.2 = g)
  let T := (verts P ×ˢ verts B).filter f
  let p := fun q : Vertex 33 × Vertex 33 => decide (pos n v q.1 = 1 ∨ pos n v q.1 = n-1)
  have nd : T.Nodup := by
    apply List.Nodup.filter
    change ((verts P).flatMap (fun i => (verts B).map (fun j => (i,j)))).Nodup
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      exact (distinctVerts B).map (fun _ _ h => (Prod.mk.inj h).2)
    · apply (distinctVerts P).pairwise_of_forall_ne
      intro i _ j _ ne q hi hj
      obtain ⟨x,_,eq⟩ := List.mem_map.mp hi
      obtain ⟨y,_,e⟩ := List.mem_map.mp hj
      exact ne (Prod.mk.inj (eq.trans e.symm)).1
  have sub : T.filter p ⊆ ([v 1,v (n-1)] ×ˢ verts B).filter f := by
    intro q m
    obtain ⟨t,e⟩ := List.mem_filter.mp m
    obtain ⟨a,b⟩ := List.mem_filter.mp t
    rw [List.mem_product] at a
    have eq := (atPos (mem_verts.mp a.1)).2.2
    refine List.mem_filter.mpr ⟨List.mem_product.mpr ⟨?_,a.2⟩,b⟩
    rcases of_decide_eq_true e with j|j <;> rw [j] at eq <;> simp [eq]
  have lo : (T.filter p).length ≤ 8 := by
    apply ((nd.filter _).length_le_of_subset sub).trans
    have a := s.price avoid opp (h.inside 1 (by omega) (by omega)).1
    have b := s.price avoid opp (h.inside (n-1) (by omega) (by omega)).1
    rw [←List.countP_eq_length_filter]
    simp [List.product_cons,List.countP_append,List.countP_map,f,Function.comp_def]
    exact Nat.add_le_add a b
  have hi : (T.filter (fun q => !p q)).length ≤ (n-2)/2 := by
    apply h.interiorBound (nd.filter _)
    intro q m
    obtain ⟨m,t⟩ := List.mem_filter.mp m
    obtain ⟨m,e⟩ := List.mem_filter.mp m
    rw [List.mem_product] at m
    obtain ⟨u,w,z⟩ := atPos (mem_verts.mp m.1)
    simp [p] at t
    exact ⟨by omega,by omega,z,mem_verts.mp m.2,of_decide_eq_true e⟩
  rw [cutProduct c g h.regionApart,List.countP_eq_length_filter]
  change T.length ≤ _
  rw [←(List.filter_append_perm p T).length_eq,List.length_append]
  exact Nat.add_le_add lo hi


/-- Convert shortest-ear geometry to the capacities used by the
finite budget. The complementary-path deficit is separate. -/
theorem charges (h : Shortest c g B H L n v)
    (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) (opp : Opposite c g B L R)
    (long : 6 ≤ n) (zp : Apart Z (join (region n v) B))
    (sub : ∀ x ∈ verts Z, H x = true)
    (missing : e c g B + h₀ (size B) (n-1) ≤ size B * size B / 4) :
    Charges c g B (region n v) Z := by
  refine ⟨by rw [h.regionSize]; omega,by rw [h.regionSize]; exact missing,?_,?_,?_⟩
  · rw [h.regionSize,chords]
    have a := h.regionEdges
    have b := h.regionCut s avoid opp long
    omega
  · intro x m high
    rw [h.regionSize]
    exact h.contactsHigh s avoid opp long (sub _ m) zp m high
  · intro x m _
    exact h.contactsFour (sub _ m) zp m

theorem budget (h : Shortest c g B H L n v)
    (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9) (opp : Opposite c g B L R)
    (left : Same c g B L) (right : Same c g B R)
    (lo : 17 ≤ size B) (hi : size B ≤ 23)
    (long : 6 ≤ n) (zp : Apart Z (join (region n v) B))
    (sub : ∀ x ∈ verts Z, H x = true)
    (missing : e c g B + h₀ (size B) (n-1) ≤ size B * size B / 4) :
    phi c g 4 (join Z (join (region n v) B)) ≤ 42 :=
  earBudget s avoid opp left right lo hi h.regionApart zp
    (h.charges s avoid opp long zp sub missing)

#print axioms Erdos556.Nine.Ear.Shortest.regionEdges
#print axioms Erdos556.Nine.Ear.Shortest.contactsFour
#print axioms Erdos556.Nine.Ear.Shortest.contactsHigh
#print axioms Erdos556.Nine.Ear.Shortest.regionCut
#print axioms Erdos556.Nine.Ear.Shortest.charges
#print axioms Erdos556.Nine.Ear.Shortest.budget

end Shortest
end Erdos556.Nine.Ear
