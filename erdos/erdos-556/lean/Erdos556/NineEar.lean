import Erdos556.NineBudget

/-! Supplement H: arithmetic and structural ingredients of the ear bound.
For orders at most nine the residual edge bound has an elementary proof:
use four edge-disjoint Hamilton cycles on nine labels. -/
namespace Erdos556.Nine.Ear

open Core Repair

variable {c : Coloring 33} {g : Color} {B L R X Y Z P : Mask 33}
variable {x y a d : Vertex 33}

private def tour (u : Fin 4) (i : Fin 9) : Fin 9 :=
  if i.val = 0 then 8 else
    ⟨(u.val + (if i.val % 2 = 1 then i.val/2 else 8-i.val/2)) % 8,by omega⟩

private theorem tourInj : ∀ u : Fin 4, ∀ i j : Fin 9, tour u i = tour u j → i = j := by
  decide +kernel

private theorem separateTours : ∀ u v : Fin 4, u ≠ v → ∀ i j : Fin 9,
    ¬ ((tour u i = tour v j ∧ tour u (next i) = tour v (next j)) ∨
       (tour u i = tour v (next j) ∧ tour u (next i) = tour v j)) := by
  decide +kernel

private def mono (g : Color) : Coloring 33 := ⟨fun _ _ => g,fun _ _ => rfl⟩

/-- A subset of exactly nine vertices omits at least four edges in
each colour of a C9-avoiding colouring. -/
theorem nineCap (avoid : ¬ HasMonoCycle c 9) (g : Color)
    (sz : size X = 9) : e c g X ≤ 32 := by
  have len : (verts X).length = 9 := (verts_length _).trans sz
  let f := fun i : Fin 9 => (verts X)[i.val]'(by omega)
  have inj : Function.Injective f := fun _ _ h => Fin.ext ((List.getElem_inj (distinctVerts X)).mp h)
  have mem : ∀ i, X (f i) = true := fun i => mem_verts.mp (List.getElem_mem _)
  have fail : ∀ u, ∃ i, c.color (f (tour u i)) (f (tour u (next i))) ≠ g := by
    intro u
    by_contra! h
    exact avoid ⟨fun i => f (tour u i),g,fun i j e => tourInj _ i j (inj e),h⟩
  choose w bad using fail
  let s := fun u => f (tour u (w u))
  let t := fun u => f (tour u (next (w u)))
  let edge := fun u => if s u < t u then (s u,t u) else (t u,s u)
  have ne : ∀ u, s u ≠ t u :=
    fun u h => next_ne_self (by decide : 2 ≤ 9) _ (tourInj u _ _ (inj h)).symm
  have ie : Function.Injective edge := by
    intro u v eq
    by_contra h
    apply separateTours u v h (w u) (w v)
    unfold edge at eq
    split_ifs at eq <;> obtain ⟨p,q⟩ := Prod.mk.inj eq
    · exact .inl ⟨inj p,inj q⟩
    · exact .inr ⟨inj p,inj q⟩
    · exact .inr ⟨inj q,inj p⟩
    · exact .inl ⟨inj q,inj p⟩
  let U := (edges (mono g) g).filter (inside X)
  let p := fun ij : Vertex 33 × Vertex 33 => decide (c.color ij.1 ij.2 = g)
  have sub : (List.finRange 4).map edge ⊆ U.filter (fun ij => !p ij) := by
    intro ij hij
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hij
    have hu : c.color (s u) (t u) ≠ g := bad u
    have ht : c.color (t u) (s u) ≠ g := by rw [c.symmetric]; exact hu
    have ms : X (s u) = true := mem _
    have mt : X (t u) = true := mem _
    have facts (v z : Vertex 33) (le : v < z) (n : c.color v z ≠ g)
        (mv : X v = true) (mz : X z = true) :
        (v,z) ∈ U.filter (fun ij => !p ij) := by
      have m : (v,z) ∈ List.finRange 33 ×ˢ List.finRange 33 :=
        List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨m,decide_eq_true ⟨le,rfl⟩⟩,by simp [inside,mv,mz]⟩,by simp [p,n]⟩
    unfold edge
    split
    · exact facts _ _ (by assumption) hu ms mt
    · exact facts (t u) (s u) (lt_of_le_of_ne (not_lt.mp (by assumption)) (ne u).symm) ht mt ms
  have bd := ((List.nodup_finRange _).map ie).length_le_of_subset sub
  rw [List.length_map,List.length_finRange] at bd
  have count : (U.filter p).length = e c g X := by
    unfold U e edges
    rw [List.countP_eq_length_filter,List.filter_filter,List.filter_filter,List.filter_filter]
    congr 2
    funext q
    simp [p,mono,Bool.and_left_comm,Bool.and_comm]
  have all : U.length = e (mono g) g X := List.countP_eq_length_filter.symm
  have eq := (List.filter_append_perm p U).length_eq
  rw [List.length_append,count,all] at eq
  change 4 ≤ (U.filter (fun x => !p x)).length at bd
  have h := completeCap (mono g) g X
  rw [sz] at h
  omega


def f (s : Nat) := s*s/4 - 4*s
def h₀ (s p : Nat) : Nat :=
  if p = 5 then s+6 else if p = 6 then 10 else if p = 7 then 1 else 0
def chords (p : Nat) := 2*(p-1) + (p-1)/2
def allowance (p : Nat) : Nat := if p = 5 then 3 else 2
def pairs (r : Nat) := r*(r-1)/2
def charge (r l : Nat) := min (pairs r - pairs (r-l)) (4*(r-1))
def ceilingH (s : Nat) := if s = 23 then 41 else if s = 22 then 38 else
  if s = 21 then 36 else if s = 20 then 36 else if s = 19 then 37 else
  if s = 18 then 40 else 42

theorem residualRange {s p r : Nat} (lo : 17 ≤ s) (hi : s ≤ 23)
    (ear : 5 ≤ p) (order : s+p+r ≤ 33) (gap : h₀ s p < f s) : r ≤ 9 := by
  by_contra! h
  have a : s = 17 ∨ s = 18 := by omega
  have b : p = 5 ∨ p = 6 := by omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> revert gap <;> decide

/-- The residual graph has at most nine vertices, not eleven, after
applying the missing-edge cost and positive-core constraint. -/
theorem residualCap {s p : Nat} (avoid : ¬HasMonoCycle c 9) (g : Color)
    (lo : 17 ≤ s) (hi : s ≤ 23) (ear : 5 ≤ p)
    (order : s+p+size X ≤ 33) (gap : h₀ s p < f s) :
    e c g X ≤ 4*(size X - 1) := by
  have r := residualRange lo hi ear order gap
  by_cases h : size X = 9
  · simpa [h] using nineCap avoid g h
  have edge := completeCap c g X
  have t : size X = 0 ∨ size X = 1 ∨ size X = 2 ∨ size X = 3 ∨ size X = 4 ∨
      size X = 5 ∨ size X = 6 ∨ size X = 7 ∨ size X = 8 := by omega
  rcases t with t|t|t|t|t|t|t|t|t <;> rw [t] at edge ⊢ <;> omega

private def table (s : Nat) : Prop :=
  ∀ p : Fin 17, 5 ≤ p.val → h₀ s p < f s →
    ∀ r : Fin 10, s + p.val + r.val ≤ 33 →
    ∀ l : Fin 10, l.val ≤ r.val →
    f s + chords p + 8 + allowance p * (r.val - l.val) + l.val + charge r l ≤
      ceilingH s + h₀ s p + 4*p.val

private instance tableDec (s : Nat) : Decidable (table s) := by
  unfold table
  infer_instance

private theorem checked (s : Nat) (lo : 17 ≤ s) (hi : s ≤ 23) : table s := by
  have e : s = 17 ∨ s = 18 ∨ s = 19 ∨ s = 20 ∨ s = 21 ∨ s = 22 ∨ s = 23 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem arithmetic {s p r l : Nat} (lo : 17 ≤ s) (hi : s ≤ 23)
    (ear : 5 ≤ p) (order : s+p+r ≤ 33) (gap : h₀ s p < f s) (low : l ≤ r) :
    f s + chords p + 8 + allowance p*(r-l) + l + charge r l ≤
      42 + h₀ s p + 4*p := by
  have range := residualRange lo hi ear order gap
  have bound : ceilingH s ≤ 42 := by unfold ceilingH; split_ifs <;> omega
  have e := checked s lo hi ⟨p,by omega⟩ ear gap ⟨r,by omega⟩ order ⟨l,by omega⟩ low
  change f s + chords p + 8 + allowance p*(r-l) + l + charge r l ≤
    ceilingH s + h₀ s p + 4*p at e
  omega


private theorem swapCut (c : Coloring 33) (g : Color) (A D : Mask 33) :
    cut c g A D = cut c g D A := by
  apply List.countP_congr
  intro i _
  simp [across,Bool.or_comm]

private theorem swap (a : Apart X B) : Apart B X := by
  intro i hi
  by_cases t : X i = true
  · exact False.elim (Bool.false_ne_true ((a i t).symm.trans hi))
  · exact Bool.eq_false_iff.mpr t

private theorem sumCap (c : Coloring 33) (g : Color) (ap : Apart X B)
    {q : Nat} (h : ∀ i ∈ verts X, contacts c i g (verts B) ≤ q) :
    cut c g X B ≤ q*size X := by
  rw [cutSum c g ap,← verts_length]
  generalize verts X = T at *
  induction T with
  | nil => simp
  | cons i T ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem cutAdd (c : Coloring 33) (g : Color)
    (ap : Apart X Y) (sep : Apart (join X Y) B) :
    cut c g (join X Y) B = cut c g X B + cut c g Y B := by
  have xb : Apart X B := fun i hi => sep i (by simp [join,hi])
  have yb : Apart Y B := fun i hi => sep i (by simp [join,hi])
  rw [cutSum c g sep,cutSum c g xb,cutSum c g yb,
    ((verts_join ap).map _).sum_eq,List.map_append,List.sum_append]

private theorem manyFree (avoid : ¬HasMonoCycle c 9)
    (union : join L R = B) (ap : Apart L R)
    (fr : Free c g (verts R)) (left : Same c g B L)
    (sep : Apart X B) (miss : ∀ i ∈ verts X, Miss c g i R)
    (high : ∀ i ∈ verts X, 2 ≤ contacts c i g (verts B)) :
    Free c g (verts (join X R)) := by
  have sr : Apart X R := by
    intro i hi
    have h := sep i hi
    rw [←union] at h
    simp [join] at h
    exact h.2
  have fm : Free c g (verts X ++ verts R) := by
    refine freeMany avoid left (fun i hi => .inr (miss i hi)) fr
      (fun i hi => sep i (mem_verts.mp hi)) ?_
    intro i hi
    have u := high i hi
    have no : contacts c i g (verts R) = 0 :=
      List.countP_eq_zero.mpr (fun j hj t => miss _ hi _ hj (of_decide_eq_true t))
    have p : (verts B).Perm (verts L ++ verts R) := union ▸ verts_join ap
    unfold contacts at u no ⊢
    rw [p.countP_eq,List.countP_append,no,Nat.add_zero] at u
    exact u
  exact fun i hi j hj => fm i ((verts_join sr).mem_iff.mp hi)
    j ((verts_join sr).mem_iff.mp hj)

/-- All residual vertices with at least two contacts extend the core
simultaneously. This is stronger than adding one vertex at a time. -/
theorem simultaneous (h : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (opp : Opposite c g B L R) (left : Same c g B L) (right : Same c g B R)
    (sep : Apart X B) (high : ∀ i ∈ verts X, 2 ≤ contacts c i g (verts B)) :
    e c g X + cut c g X B ≤ 4*size X := by
  classical
  let D : Mask 33 := fun i => X i && decide (Miss c g i R)
  let F : Mask 33 := fun i => X i && !decide (Miss c g i R)
  have dm : ∀ i ∈ verts D, i ∈ verts X ∧ Miss c g i R := by simp [D]
  have fm : ∀ i ∈ verts F, i ∈ verts X ∧ ¬Miss c g i R := by simp [F]
  have sd : Apart D B := fun i hi =>
    sep i (mem_verts.mp (dm i (mem_verts.mpr hi)).1)
  have sf : Apart F B := fun i hi =>
    sep i (mem_verts.mp (fm i (mem_verts.mpr hi)).1)
  have freeD := manyFree avoid h.union h.ap h.fr left sd (fun i hi => (dm i hi).2)
    (fun i hi => high i (dm i hi).1)
  have rev : join R L = B := by
    rw [←h.union]
    funext i
    simp [join,Bool.or_comm]
  have freeF := manyFree avoid rev (swap h.ap) h.fl right sf
    (fun i hi => (oneSide avoid opp (sf i (mem_verts.mp hi))).resolve_right (fm i hi).2)
    (fun i hi => high i (fm i hi).1)
  have eq : join (join D R) (join F L) = join B X := by
    funext i
    rw [←h.union]
    by_cases t : Miss c g i R <;> cases l : L i <;> cases r : R i <;>
      simp [join,D,F,t,l,r]
  have bip : Bip c g (join B X) := eq ▸ bip_of_parts freeD freeF
  rw [swapCut]
  exact extension h.opt (swap sep) bip

private theorem pairArith :
    ∀ x y : Fin 10, x.val + y.val ≤ 9 →
      pairs y + x.val*y.val = pairs (x.val+y.val) - pairs x := by decide +kernel

/-- The full residual price, before charging contacts to the ear. -/
theorem residualPrice (h : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (opp : Opposite c g B L R) (left : Same c g B L) (right : Same c g B R)
    (lo : 17 ≤ size B) (hi : size B ≤ 23)
    {p : Nat} (ear : 5 ≤ p) (order : size B+p+size Z ≤ 33)
    (gap : h₀ (size B) p < f (size B)) (sep : Apart Z B)
    (ap : Apart X Y) (union : join X Y = Z)
    (high : ∀ i ∈ verts X, 2 ≤ contacts c i g (verts B))
    (low : ∀ i ∈ verts Y, contacts c i g (verts B) ≤ 1) :
    e c g Z + cut c g Z B + 3*size Y ≤ 4*size Z + charge (size Z) (size Y) := by
  have range := residualRange lo hi ear order gap
  have sz := size_join ap
  have edges := e_join c g ap
  rw [union] at sz edges
  have xb : Apart X B := fun i hi => sep i (by rw [←union]; simp [join,hi])
  have yb : Apart Y B := fun i hi => sep i (by rw [←union]; simp [join,hi])
  have s := simultaneous h avoid opp left right xb high
  have capX := sumCap c g xb (q := 4)
    (fun i m => h.price avoid opp (xb i (mem_verts.mp m)))
  have capY := sumCap c g yb low
  have cutZ := cutAdd c g ap (show Apart (join X Y) B from union.symm ▸ sep)
  rw [union] at cutZ
  have er := residualCap avoid g lo hi ear order gap
  have ey : e c g Y ≤ pairs (size Y) := by
    have bd := completeCap c g Y
    unfold pairs
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have xy := cutBound c g ap
  have num : pairs (size Y) + size X * size Y = pairs (size Z) - pairs (size Z - size Y) := by
    rw [sz,Nat.add_sub_cancel]
    exact pairArith ⟨size X,by omega⟩ ⟨size Y,by omega⟩ (by change size X + size Y ≤ 9; omega)
  unfold charge
  omega


/-- All graph-side obligations for the price of a single ear. The
interior P has p vertices; Z is the entire remaining set. No assumption
of connectedness or maximality of their union is used here. -/
structure Charges (c : Coloring 33) (g : Color) (B P Z : Mask 33) : Prop where
  lo : 5 ≤ size P
  missing : e c g B + h₀ (size B) (size P) ≤ size B * size B / 4
  ear : e c g P + cut c g P B ≤ chords (size P) + 8
  high : ∀ i ∈ verts Z, 2 ≤ contacts c i g (verts B) →
    contacts c i g (verts P) ≤ allowance (size P)
  low : ∀ i ∈ verts Z, contacts c i g (verts B) ≤ 1 →
    contacts c i g (verts P) ≤ 4

/-- Sum the actual three pieces of the induced graph, not merely
a numerical upper bound on a detached table. -/
theorem earBudget (h : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (opp : Opposite c g B L R) (left : Same c g B L) (right : Same c g B R)
    (lo : 17 ≤ size B) (hi : size B ≤ 23)
    (pb : Apart P B) (zp : Apart Z (join P B)) (price : Charges c g B P Z) :
    phi c g 4 (join Z (join P B)) ≤ 42 := by
  let X : Mask 33 := fun i => Z i && decide (2 ≤ contacts c i g (verts B))
  let Y : Mask 33 := fun i => Z i && !decide (2 ≤ contacts c i g (verts B))
  have xy : Apart X Y := by
    intro i hi
    simp [X] at hi
    simp [Y,hi]
  have un : join X Y = Z := by
    funext i
    by_cases t : 2 ≤ contacts c i g (verts B) <;> simp [join,X,Y,t]
  have xh : ∀ i ∈ verts X, i ∈ verts Z ∧ 2 ≤ contacts c i g (verts B) := by simp [X]
  have yl : ∀ i ∈ verts Y, i ∈ verts Z ∧ contacts c i g (verts B) ≤ 1 := by
    intro i t
    simp [Y] at t
    exact ⟨mem_verts.mpr t.1,by omega⟩
  have zb : Apart Z B := by
    intro i hi
    have e := zp i hi
    simp [join] at e
    exact e.2
  have zp' : Apart Z P := by
    intro i hi
    have e := zp i hi
    simp [join] at e
    exact e.1
  have len := size_join zp
  rw [size_join pb] at len
  have order : size B + size P + size Z ≤ 33 := by
    have := outside_count (join Z (join P B))
    omega
  have pos := h.strict (by omega)
  have miss := price.missing
  have gap : h₀ (size B) (size P) < f (size B) := by unfold f; omega
  have res := residualPrice h avoid opp left right lo hi price.lo order gap zb xy un
    (fun _ t => (xh _ t).2) (fun _ t => (yl _ t).2)
  have total := size_join xy
  rw [un] at total
  have ar := arithmetic lo hi price.lo order gap (l := size Y) (by omega)
  have xp : Apart X P := fun i t => zp' i (mem_verts.mp (xh i (mem_verts.mpr t)).1)
  have yp : Apart Y P := fun i t => zp' i (mem_verts.mp (yl i (mem_verts.mpr t)).1)
  have capX := sumCap c g xp (q := allowance (size P)) (fun i t =>
    price.high i (xh i t).1 (xh i t).2)
  have capY := sumCap c g yp (q := 4) (fun i t =>
    price.low i (yl i t).1 (yl i t).2)
  have split := cutAdd c g xy (show Apart (join X Y) P from un.symm ▸ zp')
  rw [un] at split
  have cross := cutAdd c g pb (swap zp)
  rw [swapCut c g (join P B) Z,swapCut c g P Z,swapCut c g B Z] at cross
  have capP := price.ear
  have bound : e c g B + h₀ (size B) (size P) ≤ 4*size B + f (size B) := by
    unfold f
    omega
  rw [show size Z - size Y = size X by omega] at ar
  unfold phi
  rw [e_join c g zp,e_join c g pb,len]
  omega

#print axioms Erdos556.Nine.Ear.nineCap
#print axioms Erdos556.Nine.Ear.residualCap
#print axioms Erdos556.Nine.Ear.arithmetic
#print axioms Erdos556.Nine.Ear.simultaneous
#print axioms Erdos556.Nine.Ear.residualPrice
#print axioms Erdos556.Nine.Ear.earBudget
end Erdos556.Nine.Ear
