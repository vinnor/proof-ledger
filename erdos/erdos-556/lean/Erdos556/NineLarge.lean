import Erdos556.NineSeed
import Erdos556.PPDCExist

/-! Supplement H, large bipartite core. A mixed exterior point is counted
as an extra label on *both* ends of the blocked path. Only the copy of the
correct parity is used at each exterior vertex. -/
namespace Erdos556.Nine.Large
open Core Repair Detour Finset
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
    {P Q : List (Vertex 33)} {x a d u v z : Vertex 33}

def Green (c : Coloring 33) (g : Color) (u v : Vertex 33) := c.color u v = g

structure Trial (c : Coloring 33) (g : Color) (B L R : Mask 33)
    (x a d : Vertex 33) (P : List (Vertex 33)) : Prop where
  seed : Seed c g B L R P a d
  len : P.length=4 ∨ P.length=6
  outside : B x=false
  first : c.color x a=g
  last : c.color d x=g
  blocked : ∀ Q : List (Vertex 33), Q.Nodup → Q ⊆ verts B → Q.length=P.length+2 →
    (x :: (Q ++ [x])).IsChain (Green c g) → False

def tip (P : List (Vertex 33)) (b : Bool) := if b then 0 else P.length+1

def extra (c : Coloring 33) (g : Color) (x z : Vertex 33) :=
  if c.color z x=g then 1 else (0 : Nat)

def hits (c : Coloring 33) (g : Color) (L : Mask 33) (P : List (Vertex 33)) (x z : Vertex 33) :=
  let A := (labels c g P z).image fun i => i.val+1
  if c.color z x=g then insert (tip P (L z)) A else A

def wt (c : Coloring 33) (g : Color) (P : List (Vertex 33)) (x z : Vertex 33) :=
  count c g P z + extra c g x z

def point (P : List (Vertex 33)) (x : Vertex 33) (i : Nat) :=
  if i=0 then x else P[i-1]?.getD x

theorem hitCard : #(hits c g L P x z) = wt c g P x z := by
  have ne : tip P (L z) ∉ (labels c g P z).image (fun i => i.val+1) := by
    intro m
    obtain ⟨i,_,e⟩ := mem_image.mp m
    unfold tip at e;split at e <;> omega
  have inj : Function.Injective (fun i : Fin P.length => i.val+1) :=
    fun _ _ e => Fin.ext (Nat.succ.inj e)
  unfold hits wt count extra
  dsimp only
  split <;> simp [card_insert_of_notMem ne,card_image_of_injective _ inj]

theorem oldHit {i : Fin P.length} (m : i ∈ labels c g P z) :
    i.val+1 ∈ hits c g L P x z := by
  unfold hits
  dsimp only
  split
  · exact mem_insert_of_mem (mem_image_of_mem _ m)
  · exact mem_image_of_mem _ m

namespace Trial
variable (t : Trial c g B L R x a d P)
include t

theorem label {i : Nat} (mz : z ∈ exterior B P) (m : i ∈ hits c g L P x z) :
    i ≤ P.length+1 ∧ (L z=true ↔ i%2=0) ∧ c.color z (point P x i)=g := by
  have l := t.len
  have old (j : Fin P.length) (hj : j ∈ labels c g P z) :
      j.val+1 ≤ P.length+1 ∧ (L z=true ↔ (j.val+1)%2=0) ∧
        c.color z (point P x (j.val+1))=g := by
    obtain ⟨b,o⟩ := mem_sdiff.mp mz
    have e := (mem_filter.mp hj).2
    have u := t.seed.acrossCore (List.mem_toFinset.mp b) (t.seed.sub (P.get_mem j))
      (fun eq => o (List.mem_toFinset.mpr (eq.symm ▸ P.get_mem j))) e
    have p := t.seed.atLabel j
    refine ⟨by omega,?_,by simpa [point,List.getElem?_eq_getElem j.isLt] using e⟩
    revert p u
    cases L z <;> cases L (P.get j) <;> simp <;> omega
  unfold hits at m
  dsimp only at m
  split at m
  · rename_i adj
    rcases mem_insert.mp m with rfl|m
    · cases s : L z <;> simp [tip,point,adj];omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp m
    exact old j hj
  obtain ⟨j,hj,rfl⟩ := mem_image.mp m
  exact old j hj

theorem splice (sub : ∀ y ∈ Q, y ∈ exterior B P)
    (nd : Q.Nodup) (chain : Q.IsChain (Green c g))
    {i j : Fin Q.length} {r s : Nat} (lt : i.val<j.val)
    (eq : s + i.val = r + j.val)
    (hr : r ∈ hits c g L P x (Q.get i)) (hs : s ∈ hits c g L P x (Q.get j)) : False := by
  obtain ⟨_,_,e⟩ := t.label (sub _ (Q.get_mem i)) hr
  obtain ⟨sl,_,f⟩ := t.label (sub _ (Q.get_mem j)) hs
  have rl : r ≤ P.length := by omega
  let A := P.take r
  let M := (Q.take (j.val+1)).drop i.val
  let D := P.drop (s-1)
  have ma : A ⊆ P := fun _ h => List.mem_of_mem_take h
  have mm : M ⊆ Q := fun _ h => List.mem_of_mem_take (List.mem_of_mem_drop h)
  have md : D ⊆ P := fun _ h => List.mem_of_mem_drop h
  have sep : ∀ y ∈ M, y ∉ P := fun y m n =>
    (mem_sdiff.mp (sub y (mm m))).2 (List.mem_toFinset.mpr n)
  have dis : A.Disjoint D := by
    intro z h k
    obtain ⟨u,hu,p⟩ := List.mem_iff_getElem.mp h
    obtain ⟨w,hw,q⟩ := List.mem_iff_getElem.mp k
    unfold A at hu p
    unfold D at hw q
    rw [List.getElem_take] at p
    rw [List.getElem_drop] at q
    have := (List.getElem_inj t.seed.nd).mp (p.trans q.symm)
    rw [List.length_take] at hu
    omega
  have na : A.Nodup := t.seed.nd.sublist (List.take_sublist _ _)
  have dn : D.Nodup := t.seed.nd.sublist (List.drop_sublist _ _)
  have nm : M.Nodup := (nd.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)
  have la : (x::A).getLast?=some (point P x r) := by
    cases r with
    | zero => rfl
    | succ r =>
      have ne : A ≠ [] := by intro h; have y := List.length_take_of_le rl; change A.length=_ at y;rw [h,List.length_nil] at y;omega
      rw [List.getLast?_cons,List.getLast?_eq_getLast_of_ne_nil ne]
      have e : A.getLast?=some (point P x (r+1)) := by
        simp [A,point,List.getLast?_take,List.getElem?_eq_getElem (show r<P.length by omega)]
      rw [List.getLast?_eq_getLast_of_ne_nil ne] at e
      exact e
  have fm : M.head?=some (Q.get i) := by
    simp [M,List.head?_drop,show i.val<j.val+1 by omega]
  have lm : M.getLast?=some (Q.get j) := by
    simp [M,List.getLast?_drop,List.getLast?_take,List.length_take_of_le j.isLt,
      show ¬j.val+1 ≤ i.val by omega]
  have fd : (D++[x]).head?=some (point P x s) := by
    by_cases p : s=P.length+1
    · simp [D,p,point]
    simp [D,List.head?_append,List.head?_drop,point,show s ≠ 0 by omega,
      List.getElem?_eq_getElem (show s-1<P.length by omega)]
  have left : (x::A).IsChain (Green c g) := by
    apply List.isChain_cons.mpr
    refine ⟨?_,t.seed.chain.take _⟩
    intro y hy
    cases r with
    | zero => simp [A] at hy
    | succ r =>
      have h : y=a := by simpa [A,List.head?_take,t.seed.head,eq_comm] using hy
      exact h.symm ▸ t.first
  have right : (D++[x]).IsChain (Green c g) := by
    have c' : (P++[x]).IsChain (Green c g) :=
      List.isChain_append.mpr ⟨t.seed.chain,by simp,by simpa [t.seed.last,Green] using t.last⟩
    simpa [D,List.drop_append_of_le_length (by omega : s-1 ≤ P.length)] using c'.drop (s-1)
  apply t.blocked ((A++M)++D)
  · apply (na.append nm (fun _ u m => sep _ m (ma u))).append dn
    intro y h k
    rcases List.mem_append.mp h with u|u
    · exact dis u k
    · exact sep _ u (md k)
  · intro y h
    rcases List.mem_append.mp h with u|u
    · rcases List.mem_append.mp u with m|m
      · exact t.seed.sub (ma m)
      · exact List.mem_toFinset.mp (mem_sdiff.mp (sub y (mm m))).1
    exact t.seed.sub (md u)
  · simp only [A,M,D,List.length_append,List.length_take,List.length_drop];omega
  · have start : ((x::A) ++ M).IsChain (Green c g) :=
      List.isChain_append.mpr ⟨left,(chain.take _).drop _,
        by simpa [Green,la,fm] using (c.symmetric _ _).trans e⟩
    have all : (((x::A) ++ M) ++ (D++[x])).IsChain (Green c g) :=
      List.isChain_append.mpr ⟨start,right,by rw [List.getLast?_append,lm,fd];simpa [Green] using f⟩
    simpa using all

omit t in
private theorem parity {T : List (Vertex 33)} (hd : T.head? = some z)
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

theorem oriented (sub : ∀ y ∈ Q, y ∈ exterior B P)
    (nd : Q.Nodup) (chain : Q.IsChain (Green c g)) (n : Q ≠ [])
    (flag : Q.length%2=0 → L (Q.head n)=true) :
    2*(Q.map (wt c g P x)).sum + 1 ≤ P.length + 2 + Q.length := by
  let i0 := Q.head n
  let D := Finset.univ.sigma fun i : Fin Q.length => hits c g L P x (Q.get i)
  have size : #D = (Q.map (wt c g P x)).sum := by
    unfold D
    rw [card_sigma]
    simp_rw [hitCard]
    rw [←List.sum_toFinset _ nd]
    apply Finset.sum_bij (fun i _ => Q.get i)
    · exact fun i _ => List.mem_toFinset.mpr (Q.get_mem i)
    · intro i _ j _ e
      exact Fin.ext ((List.getElem_inj nd).mp e)
    · intro y hy
      obtain ⟨i,e⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hy)
      exact ⟨i,mem_univ _,e⟩
    · intro i _;rfl
  have cross : Q.IsChain (fun i j => L i ≠ L j) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have core (y) (hy : y ∈ Q) := List.mem_toFinset.mp (mem_sdiff.mp (sub _ hy)).1
    exact t.seed.acrossCore (core _ (List.getElem_mem _)) (core _ (List.getElem_mem _))
      (fun eq => Nat.ne_of_lt (Nat.lt_succ_self i) ((List.getElem_inj nd).mp eq))
      (List.isChain_iff_getElem.mp chain i hi)
  let shift := fun (z : (Σ _ : Fin Q.length, Nat)) => z.2 + (Q.length-1-z.1.val)
  have same (i : Fin Q.length) (j : Nat) (h : j ∈ hits c g L P x (Q.get i)) :
      j%2=i.val%2 ↔ L i0=true := by
    have p := parity (List.head?_eq_some_head n) cross i
    have q := (t.label (sub _ (Q.get_mem i)) h).2.1
    change L (Q.get i) = L i0 ↔ _ at p
    revert p q
    cases L (Q.get i) <;> cases L i0 <;> simp <;> omega
  have ar : #D ≤ (P.length+1+Q.length)/2 := by
    rw [← card_range ((P.length+1+Q.length)/2)]
    apply card_le_card_of_injOn (fun z => shift z/2)
    · rintro ⟨i,j⟩ e
      have u := (t.label (sub _ (Q.get_mem i)) (mem_sigma.mp e).2).1
      change j ≤ _ at u
      apply mem_range.mpr
      change (j+(Q.length-1-i.val))/2 < _
      have := t.len
      by_cases ev : Q.length%2=0
      · have m := (same i j (mem_sigma.mp e).2).mpr (flag ev)
        omega
      omega
    · rintro ⟨i,j⟩ e ⟨k,l⟩ f eq
      have a : j ∈ hits c g L P x (Q.get i) := (mem_sigma.mp e).2
      have b : l ∈ hits c g L P x (Q.get k) := (mem_sigma.mp f).2
      have p := same i j a
      have q := same k l b
      change (j+(Q.length-1-i.val))/2=(l+(Q.length-1-k.val))/2 at eq
      have u : j+k.val=l+i.val := by
        by_cases r : L i0=true
        · have := p.mpr r;have := q.mpr r
          omega
        · have := mt p.mp r;have := mt q.mp r
          omega
      rcases lt_trichotomy i.val k.val with r|r|r
      · exact False.elim (t.splice sub nd chain r u.symm a b)
      · have ik : i=k := Fin.ext r
        subst k; rw [show j=l by omega]
      · exact False.elim (t.splice sub nd chain r u b a)
  rw [size] at ar;omega

theorem shifts (sub : ∀ y ∈ Q, y ∈ exterior B P)
    (nd : Q.Nodup) (chain : Q.IsChain (Green c g)) :
    2*(Q.map (wt c g P x)).sum + 1 ≤ P.length + 2 + Q.length := by
  by_cases n : Q=[]
  · simp [n]
  by_cases flag : Q.length%2=0 → L (Q.head n)=true
  · exact t.oriented sub nd chain n flag
  push Not at flag
  have cross : Q.IsChain (fun i j => L i ≠ L j) := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have core (y) (hy : y ∈ Q) := List.mem_toFinset.mp (mem_sdiff.mp (sub _ hy)).1
    exact t.seed.acrossCore (core _ (List.getElem_mem _)) (core _ (List.getElem_mem _))
      (fun eq => Nat.ne_of_lt (Nat.lt_succ_self i) ((List.getElem_inj nd).mp eq))
      (List.isChain_iff_getElem.mp chain i hi)
  have r : Q.reverse ≠ [] := by simpa using n
  have p : L (Q.reverse.head r)=true := by
    have pos := List.length_pos_of_ne_nil n
    have z := parity (List.head?_eq_some_head n) cross ⟨Q.length-1,by omega⟩
    rw [List.head_reverse,List.getLast_eq_getElem]
    have k := flag.1
    have ne : L Q[Q.length-1] ≠ L (Q.head n) := fun e => by have := z.mp e;simp at this;omega
    have e := flag.2
    revert ne e
    cases L Q[Q.length-1] <;> cases L (Q.head n) <;> simp
  have s := t.oriented (Q:=Q.reverse) (fun _ m => sub _ (List.mem_reverse.mp m))
    (List.nodup_reverse.mpr nd)
    (List.isChain_reverse.mpr (chain.imp fun i j e => (c.symmetric j i).trans e)) r (fun _ => p)
  rwa [List.map_reverse,List.sum_reverse,List.length_reverse] at s
end Trial

namespace Dual
open PPDC.Dual
variable {V : Type} [DecidableEq V] (a : V → Nat)

def tariff : PPDC.Dual.Price V where
  b x := (a x : Int)-1
  e x y := (a x : Int)+a y-1
  symm _ _ := by omega

omit [DecidableEq V] in
theorem listValue (p : List V) (ne : p ≠ []) :
    value (tariff a) p = 2 * ((p.map a).sum : Int) - p.length - 1 := by
  induction p with
  | nil => contradiction
  | cons u p ih =>
    cases p with
    | nil => simp [value,PPDC.Dual.links,term,tariff];omega
    | cons v r =>
      specialize ih (by simp)
      unfold value at ih ⊢
      rw [PPDC.Dual.links]
      simp only [List.head?_cons,List.getLast?_cons_cons,term,Option.elim_some,
        tariff,List.map_cons,List.sum_cons,Nat.cast_add,List.length_cons] at ih ⊢
      omega

def rebate : PPDC.Dual.Price V where
  b x := (↑(a x - 1) : Int)
  e := (tariff a).e
  symm := (tariff a).symm

omit [DecidableEq V] in
theorem trim (u : V) (q : List V) (zero : a u=0) :
    value (rebate a) (u::q) ≤ value (rebate a) q := by
  cases q with
  | nil => simp [value,term,rebate,tariff,PPDC.Dual.links,zero]
  | cons v q =>
    unfold value
    rw [PPDC.Dual.links]
    simp only [List.head?_cons,List.getLast?_cons_cons,term,Option.elim_some,
      rebate,tariff,zero]
    omega

omit [DecidableEq V] in
theorem capValue (G : SimpleGraph V) (l : Nat)
    (cost : ∀ p : List V, p.Nodup → p.IsChain G.Adj →
      2*(p.map a).sum+1 ≤ l+2+p.length) :
    capped (rebate a) G l := by
  intro p nd ch
  induction h : p.length using Nat.strong_induction_on generalizing p with
  | h m ih =>
    have step (r : List V) (le : r.length<p.length) (n : r.Nodup) (c : r.IsChain G.Adj) :=
      ih r.length (by omega) r n c rfl
    cases p with
    | nil => simp [value,term,PPDC.Dual.links]
    | cons u q =>
      by_cases z : a u=0
      · exact (trim a u q z).trans (step q (by simp) nd.of_cons ch.tail)
      let p := u::q
      have nz : p ≠ [] := by simp [p]
      let v := p.getLast nz
      obtain ⟨r,hr⟩ := List.head?_eq_some_iff.mp
        (show p.reverse.head?=some v by rw [List.head?_reverse,List.getLast?_eq_some_getLast nz])
      by_cases y : a v=0
      · have nc : p.reverse.IsChain G.Adj := List.isChain_reverse.mpr (ch.imp fun _ _ e => e.symm)
        have nn := List.nodup_reverse.mpr nd
        change p.reverse.Nodup at nn
        rw [hr] at nc nn
        have le := congrArg List.length hr
        simp only [List.length_reverse,List.length_cons,p] at le
        rw [← value_reverse]
        change value _ p.reverse ≤ _
        rw [hr]
        exact (trim a v r y).trans (step r (by rw [List.length_cons];omega) nn.of_cons nc.tail)
      have change' : value (rebate a) p = value (tariff a) p := by
        unfold value
        rw [List.getLast?_eq_some_getLast nz]
        change term _ (some u) + _ + term _ (some v) = term _ (some u) + _ + term _ (some v)
        simp only [term,Option.elim_some,rebate,tariff]
        omega
      change value _ p ≤ _
      rw [change',listValue a p nz]
      have := cost p nd ch
      omega
end Dual

def bill (c : Coloring 33) (g : Color) (L : Mask 33)
    (a : Vertex 33 → Nat) (u v : Vertex 33) :=
  if L u ≠ L v ∧ c.color u v=g then a u + a v - 1 else 0

def keep (c : Coloring 33) (g : Color) (L : Mask 33) (a : Vertex 33 → Nat) (U : Group) :
    SimpleGraph U where
  Adj u v := 0 < bill c g L a u v
  symm := ⟨by
    intro u v
    unfold bill
    simp only [ne_comm (a:=L u),c.symmetric u v,Nat.add_comm (a u)]
    exact id⟩
  loopless := ⟨fun _ e => by simp [bill] at e⟩

instance keepDec (c : Coloring 33) (g : Color) (L : Mask 33) (a : Vertex 33 → Nat)
    (U : Group) : DecidableRel (keep c g L a U).Adj :=
  fun u v => inferInstanceAs (Decidable (0 < bill c g L a u v))

namespace Trial
variable (t : Trial c g B L R x a d P)
include t

open PPDC.Dual in
theorem paid :
    let U := exterior B P
    let f := wt c g P x
    2*(∑ z ∈ U, (f z - 1)) + (∑ z ∈ U, ∑ y ∈ U, bill c g L f z y) ≤
      P.length * #U := by
  intro U f
  let G := keep c g L f U
  let A := fun u : U => f u
  have cap : capped (Dual.rebate A) G P.length := by
    apply Dual.capValue
    intro Q nd ch
    have sub (y) (hy : y ∈ Q.map Subtype.val) : y ∈ exterior B P := by
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact v.property
    have chain : (Q.map Subtype.val).IsChain (Green c g) := by
      rw [List.isChain_map]
      apply ch.imp
      intro i j e
      change 0 < bill c g L f i j at e
      unfold bill at e;split at e
      · exact ‹_ ∧ _›.2
      · omega
    have ss := t.shifts sub (nd.map Subtype.val_injective) chain
    rw [List.map_map,List.length_map] at ss
    exact ss
  have edge (u v : U) :
      (if G.Adj u v then (Dual.rebate A).e u v else 0) = (bill c g L f u v : Int) := by
    change (if 0 < bill c g L f u v then ((f u : Int)+f v-1) else 0) = _
    unfold bill;split_ifs <;> omega
  have d := dual_bound (Dual.rebate A) G _ cap
  unfold score at d
  simp_rw [edge] at d
  rw [Fintype.card_coe] at d
  have first : (∑ z ∈ U, (f z-1)) = ∑ z : U, (A z-1) := sum_subtype U (fun _ => Iff.rfl) _
  have second : (∑ z ∈ U, ∑ y ∈ U, bill c g L f z y) =
      ∑ z : U, ∑ y : U, bill c g L f z y := by
    rw [sum_subtype U (p:=fun z => z ∈ U) (fun _ => Iff.rfl)]
    exact sum_congr rfl fun z _ => sum_subtype U (fun _ => Iff.rfl) _
  rw [first,second]
  simp only [Dual.rebate,← mul_sum] at d
  exact_mod_cast d
end Trial

def happy (f : Vertex 33 → Nat) (U : Group) := U.filter fun y => 0 < f y

def deg (c : Coloring 33) (g : Color) (L : Mask 33) (U : Group) (i : Vertex 33) :=
  ∑ j ∈ U, arc c g L i j

def loss (c : Coloring 33) (g : Color) (L : Mask 33) (U : Group) :=
  ∑ i ∈ U, (4-deg c g L U i)

theorem billSum (U : Group) (c : Coloring 33) (g : Color) (L : Mask 33)
    (f : Vertex 33 → Nat) :
    (∑ z ∈ U, ∑ y ∈ U, bill c g L f z y) =
      2*(∑ z ∈ U, (f z - 1)*deg c g L U z) +
      links c g L (happy f U) (happy f U) := by
  let w := fun z t => (f z - 1)*arc c g L z t
  let b := fun z t => if 0 < f z then if 0 < f t then arc c g L z t else 0 else 0
  have val : ∀ z t, bill c g L f z t = w z t + w t z + b z t := by
    intro z t
    unfold w b
    rw [arcSym c g L t z]
    unfold bill arc
    split_ifs <;> simp <;> omega
  have e : (∑ z ∈ U, ∑ t ∈ U, b z t) = links c g L (happy f U) (happy f U) := by
    simp only [links,happy,Finset.sum_filter,b,Finset.sum_ite_irrel,Finset.sum_const_zero]
  have j : (∑ z ∈ U, ∑ t ∈ U, w t z) = ∑ z ∈ U, ∑ t ∈ U, w z t := Finset.sum_comm
  have k : (∑ z ∈ U, ∑ t ∈ U, w z t) =
      ∑ z ∈ U, (f z - 1)*deg c g L U z := by
    simp only [w,deg,Finset.mul_sum]
  simp only [val,Finset.sum_add_distrib]
  rw [e,j,k,two_mul]

def hot (c : Coloring 33) (g : Color) (B L : Mask 33) (x : Vertex 33)
    (P : List (Vertex 33)) (b : Bool) := shore (happy (wt c g P x) (exterior B P)) L b

def ice (c : Coloring 33) (g : Color) (B L : Mask 33) (x : Vertex 33)
    (P : List (Vertex 33)) (b : Bool) :=
  shore ((exterior B P).filter fun z => ¬0 < wt c g P x z) L b

namespace Trial
variable (t : Trial c g B L R x a d P)
include t

theorem charge :
    let U := exterior B P
    let X := hot c g B L x P true
    let Y := hot c g B L x P false
    let A := ∑ z ∈ U, count c g P z
    let J := ∑ z ∈ U, extra c g x z
    5*(A+J) + links c g L X Y ≤ P.length/2 * (#U+loss c g L U) + 5*(#X+#Y) := by
  intro U X Y A J
  let f := wt c g P x
  let V := happy f U
  let h := P.length/2
  have cap (i) (hi : i ∈ U) : f i-1 ≤ h := by
    have d := t.seed.countBound hi
    have l := t.len
    unfold f wt extra h
    unfold Seed.threshold at d
    split at d <;> split <;> omega
  have pointwise (i) (hi : i ∈ U) :
      5*(f i-1) ≤ (f i-1) + (f i-1)*deg c g L U i + h*(4-deg c g L U i) := by
    have m := Nat.mul_le_mul_right (4-deg c g L U i) (cap i hi)
    have n := Nat.mul_le_mul_left (f i-1) (show 4 ≤ deg c g L U i + (4-deg c g L U i) by omega)
    rw [Nat.mul_add] at n
    omega
  have sum := sum_le_sum pointwise
  simp only [sum_add_distrib,← mul_sum] at sum
  have ids : (∑ i ∈ U, (f i-1)) + (#X+#Y) = A+J := by
    have eq : #V = #X+#Y := by
      obtain ⟨ap,u⟩ := splitShore V L
      exact (congrArg Finset.card u.symm).trans (card_union_of_disjoint ap)
    rw [←eq]
    unfold V happy A J
    rw [card_filter,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold f wt;split <;> omega
  have paid' := t.paid
  dsimp only at paid'
  rw [billSum] at paid'
  have cuts : links c g L V V=2*links c g L X Y := acrossSum c g L V
  change 2*(∑ z ∈ U, (f z-1)) +
    (2*(∑ z ∈ U,(f z-1)*deg c g L U z) + links c g L V V) ≤ P.length * #U at paid'
  have len : P.length=2*h := by have := t.len;unfold h;omega
  rw [len,Nat.mul_assoc] at paid'
  change _ ≤ h*(#U + _) + _
  unfold loss
  rw [Nat.mul_add h]
  omega

theorem eraseBound {U : Group} (inc : U ⊆ (verts B).toFinset) (lt : #U < size B) :
    4*size B + 1 + e c g (restrict U) ≤ e c g B + 4*#U := by
  let K := (verts B).toFinset \ U
  have sep : Apart (restrict U) (restrict K) := fun _ m =>
    decide_eq_false fun h => (mem_sdiff.mp h).2 (of_decide_eq_true m)
  have eq : join (restrict U) (restrict K) = B := by
    have b := union_sdiff_of_subset inc
    funext i
    have iff := Finset.ext_iff.mp b i
    simp only [join,Detour.restrict,K]
    apply Bool.eq_iff_iff.mpr
    simp at iff ⊢;tauto
  have sz := size_join sep
  rw [eq,sizeRestrict] at sz
  have opt := t.seed.core.opt
  rw [←eq] at opt
  have bound := bip_deletion opt sep (by omega)
  have total := e_join c g sep
  rw [eq] at total
  omega

theorem totals :
    let U := exterior B P
    let A := ∑ z ∈ U, count c g P z
    let J := ∑ z ∈ U, extra c g x z
    let C := e c g (restrict P.toFinset)
    let V := links c g L (shore U L true) (shore U L false)
    P.length + #U = size B ∧ e c g B = C+A+V ∧
    4*P.length+1+loss c g L U ≤ C+A ∧
    contacts c x g (verts B) = J+contacts c x g P := by
  intro U A J C V
  let W := P.toFinset
  have sub : W ⊆ (verts B).toFinset :=
    fun _ m => List.mem_toFinset.mpr (t.seed.sub (List.mem_toFinset.mp m))
  have us : U ⊆ (verts B).toFinset := Finset.sdiff_subset
  have ap : Disjoint U W := Finset.sdiff_disjoint
  have sep : Apart (restrict U) (restrict W) := fun _ m =>
    decide_eq_false (Finset.disjoint_left.mp ap (of_decide_eq_true m))
  have eq : join (restrict U) (restrict W) = B := by
    funext i
    cases h : B i <;> by_cases m : i ∈ P
    · exact False.elim (Bool.false_ne_true (h.symm.trans (mem_verts.mp (t.seed.sub m))))
    all_goals simp [join,Detour.restrict,U,W,exterior,h,m]
  have len : size (restrict W) = P.length := (sizeRestrict _).trans
    (List.toFinset_card_of_nodup t.seed.nd)
  have sizeEq := size_join sep
  rw [eq,len,sizeRestrict] at sizeEq
  have cutEq : cut c g (restrict U) (restrict W) = A := by
    rw [t.seed.cutLinks ap us sub]
    apply Finset.sum_congr rfl
    intro i m
    rw [pathCount c g i t.seed.nd]
    simp only [arc,Finset.sum_boole,Nat.cast_id]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun p => ⟨p.1,p.2.2⟩,
      fun p => ⟨p.1,t.seed.acrossCore (List.mem_toFinset.mp (us m)) (List.mem_toFinset.mp (sub p.1))
        (fun h => Finset.disjoint_left.mp ap m (h.symm ▸ p.1)) p.2,p.2⟩⟩
  have total := e_join c g sep
  rw [eq,t.seed.induced us,cutEq] at total
  change e c g B = V+C+A at total
  refine ⟨by omega,by omega,?_,?_⟩
  · let Z := U.filter fun i => deg c g L U i < 4
    let T := U \ Z
    have zs : Z ⊆ U := filter_subset ..
    have ts : T ⊆ U := sdiff_subset
    have lengths : #T + #Z=#U := card_sdiff_add_card_eq_card zs
    have q := t.len
    have cut := t.eraseBound (ts.trans us) (by omega)
    have id : loss c g L U + links c g L Z U = 4*#Z := by
      have small : (∑ i ∈ Z, (4-deg c g L U i)) = loss c g L U := by
        apply sum_subset zs
        intro i hi hn
        exact Nat.sub_eq_zero_of_le (le_of_not_gt fun e => hn (mem_filter.mpr ⟨hi,e⟩))
      rw [← small,Nat.mul_comm 4,← Nat.nsmul_eq_mul,←sum_const]
      unfold links
      rw [←sum_add_distrib]
      exact sum_congr rfl fun i hi => Nat.sub_add_cancel (Nat.le_of_lt (mem_filter.mp hi).2)
    have dis : Disjoint Z T := disjoint_sdiff
    have un : Z ∪ T=U := union_sdiff_of_subset zs
    have whole := linksSplit c g L dis
    rw [un,acrossSum c g L U,acrossSum c g L T,←t.seed.induced (ts.trans us)] at whole
    have eqz := linksAdd c g L dis Z
    rw [un,linksSym c g L U Z,linksSym c g L T Z] at eqz
    unfold V at *
    omega
  · have cnt (D : List (Vertex 33)) (nd : D.Nodup) :
        contacts c x g D = ∑ z ∈ D.toFinset, extra c g x z := by
      unfold contacts
      rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (nd.filter _),
        List.toFinset_filter,card_filter]
      exact sum_congr rfl fun i _ => by simp [extra,c.symmetric x i]
    rw [cnt _ (distinctVerts _),cnt _ t.seed.nd,← sdiff_union_of_subset sub]
    exact sum_union ap
end Trial
end Erdos556.Nine.Large
#print axioms Erdos556.Nine.Large.Trial.shifts
#print axioms Erdos556.Nine.Large.Trial.paid
#print axioms Erdos556.Nine.Large.Trial.charge
#print axioms Erdos556.Nine.Large.Trial.totals
