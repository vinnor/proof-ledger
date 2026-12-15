import Erdos556.OddFamilies
import Erdos556.CoreMax

/-! Translate core-mask edge counts into ordinary side lists and contact
counts. No condition of unrestricted optimality is imposed. -/
namespace Erdos556.Core

variable {m k : Nat} {c : Coloring m} {g : Color} {A B : Mask m}
variable {x : Vertex m}

def verts (A : Mask m) := (List.finRange m).filter A

@[simp] theorem mem_verts : x ∈ verts A ↔ A x = true := by
  simp [verts,List.mem_finRange]

@[simp] theorem verts_length (A : Mask m) : (verts A).length = size A := by
  rw [size,List.countP_eq_length_filter,verts]

theorem distinctVerts (A : Mask m) : (verts A).Nodup :=
  (List.nodup_finRange _).filter _

theorem verts_join (ab : Apart A B) : (verts (join A B)).Perm (verts A ++ verts B) := by
  have d := List.nodup_append.mpr ⟨distinctVerts A, distinctVerts B, by
    intro i hi j hj eq
    subst j
    exact Bool.false_ne_true ((ab i (mem_verts.mp hi)).symm.trans (mem_verts.mp hj))⟩
  apply (List.perm_ext_iff_of_nodup (distinctVerts _) d).mpr
  intro i
  simp [join]

def one (x : Vertex m) : Mask m := fun i => decide (i = x)

theorem verts_one (x : Vertex m) : verts (one x) = [x] := by
  have perm : (verts (one x)).Perm [x] := by
    apply (List.perm_ext_iff_of_nodup (distinctVerts _) (by simp)).mpr
    intro i
    simp [one]
  exact List.perm_singleton.mp perm

@[simp] theorem size_one (x : Vertex m) : size (one x) = 1 := by
  rw [← verts_length,verts_one]; rfl

private theorem productTranspose (L M : List (Vertex m))
    (p : Vertex m × Vertex m → Bool) :
    (L ×ˢ M).countP p = (M ×ˢ L).countP (fun q => p q.swap) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.product_cons,List.countP_append,ih]
    clear ih
    induction M with
    | nil => simp
    | cons j M ih =>
      simp only [List.map_cons,List.product_cons,List.countP_cons,List.countP_append,
        Prod.swap_prod_mk] at ih ⊢
      omega

private theorem productRestrict (L M : List (Vertex m)) (A B : Mask m)
    (p : Vertex m × Vertex m → Bool) :
    (L ×ˢ M).countP (fun q => (p q && A q.1) && B q.2) =
      ((L.filter A) ×ˢ (M.filter B)).countP p := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.product_cons,List.countP_append,ih]
    by_cases h : A i = true
    · simp only [List.filter_cons,if_true,List.product_cons,List.countP_append,
        List.countP_map,List.countP_filter,Function.comp_def,h,Bool.and_true]
    · simp [h,List.countP_map,Function.comp_def]

private theorem countSplit {P Q R : Vertex m × Vertex m → Bool}
    (h : ∀ q, P q = (Q q || R q)) (sep : ∀ q, Q q = true → R q = false)
    (L : List (Vertex m × Vertex m)) :
    L.countP P = L.countP Q + L.countP R := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.countP_cons,List.countP_cons,List.countP_cons,h,ih]
    by_cases e : Q a = true
    · rw [sep a e,e]; simp; omega
    · simp [e]; omega

/-- A cut counts each unordered edge exactly once, irrespective of which
side contains the smaller endpoint. -/
theorem cutProduct (c : Coloring m) (g : Color) (ab : Apart A B) :
    cut c g A B = ((verts A) ×ˢ (verts B)).countP
      (fun q => decide (c.color q.1 q.2 = g)) := by
  let L := List.finRange m
  let p := fun q : Vertex m × Vertex m =>
    decide (q.1 < q.2 ∧ c.color q.1 q.2 = g)
  let d := fun q : Vertex m × Vertex m => decide (c.color q.1 q.2 = g)
  let r := fun q => p q && A q.1 && B q.2
  let s := fun q => p q && B q.1 && A q.2
  change ((L ×ˢ L).filter p).countP (across A B) = _
  rw [List.countP_filter,countSplit (Q := r) (R := s) ?_ ?_]
  · rw [productTranspose L L s]
    rw [← countSplit (P := fun q => d q && A q.1 && B q.2) ?_ ?_]
    · exact productRestrict L L A B d
    · rintro ⟨i,j⟩
      simp only [Prod.swap_prod_mk,r,s,p,d,c.symmetric j i]
      by_cases h : A i = true
      · by_cases t : B j = true
        · have ne : i ≠ j := by intro e; subst j; simp [ab i h] at t
          rcases lt_or_gt_of_ne ne with l|l
          · simp [h,t,l,not_lt.mpr l.le]
          · simp [h,t,l,not_lt.mpr l.le]
        · simp [t]
      · simp [h]
    · rintro ⟨i,j⟩ h
      simp [r,p] at h
      simp [s,p,not_lt.mpr h.1.1.1.le]
  · rintro ⟨i,j⟩
    simp only [r,s,across]
    cases p (i,j) <;> simp
  · rintro ⟨i,j⟩ h
    simp [r] at h
    simp [s,ab i h.1.2]

theorem cutBound (c : Coloring m) (g : Color) (ab : Apart A B) :
    cut c g A B ≤ size A * size B := by
  rw [cutProduct c g ab,List.countP_eq_length_filter,← verts_length,← verts_length B,
    ← List.length_product]
  exact List.length_filter_le _ _

theorem cutOne (c : Coloring m) (g : Color) (out : A x = false) :
    cut c g A (one x) = Repair.contacts c x g (verts A) := by
  have ab : Apart A (one x) := by
    intro i hi
    have ne : i ≠ x := fun e => Bool.false_ne_true (out.symm.trans (e ▸ hi))
    simp [one,ne]
  rw [cutProduct c g ab, verts_one,productTranspose]
  simp [List.product_cons,List.countP_map,Function.comp_def,Repair.contacts,
    fun z => c.symmetric z x]

theorem freeEdges (f : Repair.Free c g (verts A)) : e c g A = 0 := by
  apply List.countP_eq_zero.mpr
  rintro ⟨i,j⟩ h t
  simp only [edges,List.mem_filter,decide_eq_true_eq] at h
  simp only [inside,Bool.and_eq_true] at t
  exact f _ (mem_verts.mpr t.1) _ (mem_verts.mpr t.2) h.2.1.ne h.2.2

/-- The two shore masks are disjoint and partition the core. Their lists
are free of the core colour on all off-diagonal pairs. The interface
retains the exact edge count, not just a numerical upper bound. -/
theorem shores (bip : Bip c g B) :
    ∃ L R : Mask m, Apart L R ∧ join L R = B ∧
      Repair.Free c g (verts L) ∧ Repair.Free c g (verts R) ∧
      e c g B = cut c g L R ∧ size B = size L + size R ∧
      e c g B ≤ size L * size R := by
  obtain ⟨s,h⟩ := bip
  let side := fun t : Bool => fun i => B i && decide (s i = t)
  have ab : Apart (side false) (side true) := by
    intro i hi
    simp [side] at hi
    simp [side,hi]
  have eq : join (side false) (side true) = B := by
    funext i
    cases hs : s i <;> simp [join,side,hs]
  have free (t : Bool) : Repair.Free c g (verts (side t)) := by
    intro i hi j hj ne e
    simp [side] at hi hj
    exact h i j ne hi.1 hj.1 e (hi.2.trans hj.2.symm)
  have edge := e_join c g ab
  rw [eq,freeEdges (free false),freeEdges (free true),Nat.zero_add] at edge
  exact ⟨_,_,ab,eq,free false,free true,edge,eq ▸ size_join ab,
    edge.symm ▸ cutBound c g ab⟩

theorem addOne (out : B x = false) : Apart B (one x) := by
  intro i hi
  have ne : i ≠ x := fun e => Bool.false_ne_true (out.symm.trans (e ▸ hi))
  simp [one,ne]

/-- A price bound for an individual outsider is valid under a
restricted maximizer only when adjoining that outsider is allowed. -/
theorem outsiderPrice {P : Mask m → Prop} (opt : Optimal c g k P B)
    (out : B x = false) (ok : P (join B (one x))) :
    Repair.contacts c x g (verts B) ≤ k := by
  have cap := extension opt (addOne out) ok
  rw [size_one,Nat.mul_one,cutOne c g out] at cap
  omega

theorem bip_of_parts
    (fa : Repair.Free c g (verts A)) (fb : Repair.Free c g (verts B)) :
    Bip c g (join A B) := by
  refine ⟨A,?_⟩
  intro i j ne hi hj e eq
  simp only [join,Bool.or_eq_true] at hi hj
  by_cases h : A i = true
  · exact fa _ (mem_verts.mpr h) _ (mem_verts.mpr (eq.symm.trans h)) ne e
  · have nj : ¬ A j = true := fun d => h (eq.trans d)
    exact fb _ (mem_verts.mpr (hi.resolve_left h)) _ (mem_verts.mpr (hj.resolve_left nj)) ne e

theorem missFree (fa : Repair.Free c g (verts A))
    (miss : ∀ i ∈ verts A, c.color x i ≠ g) :
    Repair.Free c g (verts (join A (one x))) := by
  intro i hi j hj ne
  simp [join,one] at hi hj
  rcases hi with ha|rfl <;> rcases hj with hb|rfl
  · exact fa _ (mem_verts.mpr ha) _ (mem_verts.mpr hb) ne
  · rw [c.symmetric]; exact miss _ (mem_verts.mpr ha)
  · exact miss _ (mem_verts.mpr hb)
  · contradiction

/-- Price bound for a bipartite maximizer when the outsider misses
one whole shore, hence can be added to that shore without violating
the restriction. No conclusion for a mixed-contact outsider. -/
theorem missedShorePrice (opt : Optimal c g k (Bip c g) (join A B))
    (fa : Repair.Free c g (verts A)) (fb : Repair.Free c g (verts B))
    (out : join A B x = false) (miss : ∀ i ∈ verts B, c.color x i ≠ g) :
    Repair.contacts c x g (verts (join A B)) ≤ k := by
  apply outsiderPrice opt out
  have e : join (join A B) (one x) = join A (join B (one x)) := by
    funext i
    simp [join,Bool.or_assoc]
  rw [e]
  exact bip_of_parts fa (missFree fb miss)

def dropOne (B : Mask m) (x : Vertex m) : Mask m :=
  fun i => B i && decide (i ≠ x)

/-- Strict deletion gives the correct minimum degree, counted without a
loop even if the colour kernel itself happens to colour x--x green. -/
theorem insidePrice (opt : Optimal c g k (Bip c g) B) (mem : B x = true) :
    k < Repair.contacts c x g (verts (dropOne B x)) := by
  have out : dropOne B x x = false := by simp [dropOne]
  have eq : join (dropOne B x) (one x) = B := by
    funext i
    by_cases h : i = x
    · simp [join,dropOne,one,h,mem]
    · simp [join,dropOne,one,h]
  have hopt : Optimal c g k (Bip c g) (join (dropOne B x) (one x)) := eq.symm ▸ opt
  have strict := bip_deletion hopt (addOne out) (by simp)
  have no : Repair.Free c g (verts (one x)) := by
    rw [verts_one]
    intro i hi j hj ne
    exact False.elim (ne ((List.mem_singleton.mp hi).trans (List.mem_singleton.mp hj).symm))
  rw [size_one,Nat.mul_one,freeEdges no,Nat.zero_add,cutOne c g out] at strict
  exact strict

#print axioms Erdos556.Core.cutProduct
#print axioms Erdos556.Core.cutOne
#print axioms Erdos556.Core.shores
#print axioms Erdos556.Core.outsiderPrice
#print axioms Erdos556.Core.missedShorePrice
#print axioms Erdos556.Core.insidePrice
end Erdos556.Core
