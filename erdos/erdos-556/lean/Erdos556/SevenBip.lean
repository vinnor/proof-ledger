import Erdos556.SevenNoEleven
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A B : Finset (Vertex 25)} {r : Color}

/-- A bipartite induced core with at least two common neighbours per pair. -/
structure BipCore (c : Coloring 25) (r : Color) (A B : Finset (Vertex 25)) : Prop where
  left : Missing c r A
  right : Missing c r B
  sep : Disjoint A B
  da : ∀ x ∈ A, 5 ≤ #(touch c r B x)
  db : ∀ x ∈ B, 5 ≤ #(touch c r A x)
  qa : ∀ x ∈ A, #B + 2 ≤ 2 * #(touch c r B x)
  qb : ∀ x ∈ B, #A + 2 ≤ 2 * #(touch c r A x)
  nonempty : A.Nonempty

namespace BipCore
variable (s : BipCore c r A B) (avoid : ¬HasMonoCycle c 7)
include s

theorem lower : 5 ≤ #A ∧ 5 ≤ #B := by
  obtain ⟨x,hx⟩ := s.nonempty
  have b := (s.da _ hx).trans (card_le_card (filter_subset ..))
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #B by omega)
  exact ⟨(s.db _ hy).trans (card_le_card (filter_subset ..)),b⟩

theorem swap : BipCore c r B A :=
  ⟨s.right,s.left,s.sep.symm,s.db,s.da,s.qb,s.qa,card_pos.mp (by have := s.lower;omega)⟩

include avoid
theorem upper : #A ≤ 10 ∧ #B ≤ 10 :=
  ⟨no_eleven avoid s.left,no_eleven avoid s.right⟩

omit avoid in
theorem meet {x y : Vertex 25} (hx : x ∈ A) (hy : y ∈ A) :
    2 ≤ #(both c r B x y) := by
  have eq : both c r B x y = touch c r B x ∩ touch c r B y := by
    ext z;simp [touch,both];tauto
  rw [eq]
  have sub : touch c r B x ∪ touch c r B y ⊆ B := union_subset (filter_subset ..) (filter_subset ..)
  have := card_le_card sub
  have := card_union_add_card_inter (touch c r B x) (touch c r B y)
  have := s.qa _ hx
  have := s.qa _ hy
  omega

omit avoid in
theorem link {x y : Vertex 25} (hx : x ∈ A) (hy : y ∈ A) (v : Vertex 25) :
    ∃ u ∈ B, c.color x u = r ∧ c.color u y = r ∧ u ≠ v := by
  obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({v} : Finset (Vertex 25)) < #(both c r B x y) by
      rw [card_singleton]; exact s.meet hx hy)
  obtain ⟨ub,xu,yu⟩ := mem_filter.mp hu
  exact ⟨u,ub,xu,(c.symmetric _ _).trans yu,by simpa using out⟩

omit avoid in
theorem three {x y : Vertex 25} (hx : x ∈ A) (hy : y ∈ B) :
    ∃ u ∈ B, ∃ v ∈ A, u ≠ y ∧ v ≠ x ∧
      c.color x u = r ∧ c.color u v = r ∧ c.color v y = r := by
  obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({y} : Finset (Vertex 25)) < #(touch c r B x) by
      have := s.da _ hx;rw [card_singleton];omega)
  obtain ⟨ub,xu⟩ := mem_filter.mp hu
  obtain ⟨v,hv,uv,vy,vx⟩ := s.swap.link ub hy x
  exact ⟨u,ub,v,hv,by simpa using out,vx,xu,uv,vy⟩

omit avoid in
theorem four {x y : Vertex 25} (hx : x ∈ A) (hy : y ∈ A) :
    ∃ u ∈ B, ∃ v ∈ A, ∃ w ∈ B, u ≠ w ∧ v ≠ x ∧ v ≠ y ∧
      c.color x u = r ∧ c.color u v = r ∧ c.color v w = r ∧ c.color w y = r := by
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x,y} : Finset (Vertex 25)) < #A by
      have := s.lower;by_cases eq : x = y <;> simp [eq] <;> omega)
  simp at out
  obtain ⟨u,hu,xu,uv,_⟩ := s.link hx hv y
  obtain ⟨w,hw,vw,wy,wu⟩ := s.link hv hy u
  exact ⟨u,hu,v,hv,w,hw,wu.symm,out.1,out.2,xu,uv,vw,wy⟩

private theorem fork {x u y : Vertex 25} (_hx : x ∈ A) (hu : u ∈ B) (_hy : y ∈ B) :
    ∃ q ∈ B, q ≠ u ∧ q ≠ y ∧ 1 < #((both c r A u q).erase x) := by
  let P := (touch c r A u).erase x
  let Q := B \ {u,y}
  have pp : 4 ≤ #P := by
    have := s.db _ hu
    unfold P
    by_cases h : x ∈ touch c r A u
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  have qq : #Q ≤ 10 := (card_le_card sdiff_subset).trans (s.upper avoid).2
  have lower (p : Vertex 25) (hp : p ∈ P) : 3 ≤ #(touch c r Q p) := by
    have pa := (mem_filter.mp (mem_erase.mp hp).2).1
    have sub : touch c r B p ⊆ insert u (insert y (touch c r Q p)) := by
      intro z hz
      obtain ⟨zb,pz⟩ := mem_filter.mp hz
      simp [touch,Q,zb,pz];tauto
    have := card_le_card sub
    have := card_insert_le u (insert y (touch c r Q p))
    have := card_insert_le y (touch c r Q p)
    have := s.da _ pa
    omega
  have count : (∑ p ∈ P, #(touch c r Q p)) =
      ∑ q ∈ Q, #((both c r A u q).erase x) := by
    have eq (q : Vertex 25) : (both c r A u q).erase x =
        P.filter fun p => c.color p q = r := by
      ext p
      simp [P,both,touch,c.symmetric p q,and_assoc]
    simp only [eq,touch,card_filter]
    rw [sum_comm]
  by_contra! no
  have cap (q : Vertex 25) (hq : q ∈ Q) : #((both c r A u q).erase x) ≤ 1 := by
    simp [Q] at hq
    exact no q hq.1 hq.2.1 hq.2.2
  have lim := (sum_le_sum lower).trans (count.le.trans (sum_le_sum cap))
  simp at lim
  omega

theorem five {x y : Vertex 25} (hx : x ∈ A) (hy : y ∈ B) :
    ∃ u ∈ B, ∃ p ∈ A, ∃ q ∈ B, ∃ v ∈ A, u ≠ y ∧ q ≠ u ∧ q ≠ y ∧
      p ≠ x ∧ p ≠ v ∧ v ≠ x ∧ c.color x u = r ∧ c.color u p = r ∧
      c.color p q = r ∧ c.color q v = r ∧ c.color v y = r := by
  obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({y} : Finset (Vertex 25)) < #(touch c r B x) by
      have := s.da _ hx;rw [card_singleton];omega)
  obtain ⟨ub,xu⟩ := mem_filter.mp hu
  obtain ⟨q,hq,qu,qy,num⟩ := s.fork avoid hx ub hy
  obtain ⟨v,hv,qv,vy,vx⟩ := s.swap.link hq hy x
  obtain ⟨p,hp,pv⟩ := exists_mem_notMem_of_card_lt_card
    (show #({v} : Finset (Vertex 25)) < #((both c r A u q).erase x) by simpa using num)
  obtain ⟨px,hp⟩ := mem_erase.mp hp
  obtain ⟨pa,up,qp⟩ := mem_filter.mp hp
  exact ⟨u,ub,p,pa,q,hq,v,hv,by simpa using out,qu,qy,px,by simpa using pv,vx,
    xu,up,(c.symmetric _ _).trans qp,qv,vy⟩

end BipCore
end Erdos556.Seven
namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A B : Finset (Vertex 25)} {r : Color}

def off (A B : Finset (Vertex 25)) := univ \ (A ∪ B)

theorem off_size (sep : Disjoint A B) : #(off A B) + #A + #B = 25 := by
  have h := card_le_card (subset_univ (A ∪ B))
  unfold off
  rw [card_sdiff_of_subset (subset_univ _)]
  rw [card_union_of_disjoint sep,card_univ] at h ⊢
  change #A + #B ≤ 25 at h
  change 25 - (#A + #B) + #A + #B = 25
  omega

theorem off_not {x : Vertex 25} (hx : x ∈ off A B) : x ∉ A ∧ x ∉ B :=
  not_or.mp (fun h => (mem_sdiff.mp hx).2 (mem_union.mpr h))

theorem off_flip {x : Vertex 25} (hx : x ∈ off A B) : x ∈ off B A := by
  rwa [off,union_comm]

namespace BipCore
variable (s : BipCore c r A B) (avoid : ¬ HasMonoCycle c 7)
include s avoid

theorem single {x a b : Vertex 25} (hx : x ∈ off A B) (ha : a ∈ A) (hb : b ∈ B)
    (xa : c.color x a = r) : c.color x b ≠ r := by
  intro xb
  obtain ⟨u,hu,p,hp,q,hq,v,hv,uy,qu,qy,px,pv,vx,au,up,pq,qv,vb⟩ :=
    s.five avoid ha hb
  obtain ⟨nx,nb⟩ := off_not hx
  have := disjoint_left.mp s.sep ha
  have := disjoint_left.mp s.sep hp
  have := disjoint_left.mp s.sep hv
  apply avoid
  apply cycle _ xa au up pq qv vb ((c.symmetric _ _).trans xb)
  simp;grind (splits := 60)

theorem aligned {x y a d : Vertex 25} (hx : x ∈ off A B) (hy : y ∈ off A B)
    (xy : x ≠ y) (ha : a ∈ A) (hd : d ∈ A) (xa : c.color x a = r)
    (yd : c.color y d = r) (col : c.color x y = r) : a = d := by
  by_contra ad
  obtain ⟨u,hu,v,hv,w,hw,uw,va,vd,au,uv,vw,wd⟩ := s.four ha hd
  obtain ⟨nx,nb⟩ := off_not hx
  obtain ⟨ny,nyb⟩ := off_not hy
  have := disjoint_left.mp s.sep ha
  have := disjoint_left.mp s.sep hd
  have := disjoint_left.mp s.sep hv
  apply avoid
  apply cycle _ xa au uv vw wd ((c.symmetric _ _).trans yd)
    ((c.symmetric _ _).trans col)
  simp;grind (splits := 60)

theorem no_fork {x y z a b : Vertex 25} (hx : x ∈ off A B) (hy : y ∈ off A B)
    (hz : z ∈ off A B) (xz : x ≠ z) (zy : z ≠ y)
    (ha : a ∈ A) (hb : b ∈ B) (xa : c.color x a = r)
    (yb : c.color y b = r) (l : c.color x z = r) (h : c.color z y = r) : False := by
  have ne : x ≠ y := fun e => s.single avoid hx ha hb xa (e.symm ▸ yb)
  obtain ⟨u,hu,v,hv,ub,va,au,uv,vb⟩ := s.three ha hb
  obtain ⟨nx,nb⟩ := off_not hx
  obtain ⟨ny,nyb⟩ := off_not hy
  obtain ⟨nz,nzb⟩ := off_not hz
  have := disjoint_left.mp s.sep ha
  have := disjoint_left.mp s.sep hv
  apply avoid
  apply cycle _ xa au uv vb ((c.symmetric _ _).trans yb)
    ((c.symmetric _ _).trans h) ((c.symmetric _ _).trans l)
  simp;grind (splits := 60)

end BipCore

def Stable (c : Coloring 25) (r : Color) (A B : Finset (Vertex 25)) :=
  ∀ ⦃x y a d : Vertex 25⦄, x ∈ off A B → y ∈ off A B → x ≠ y →
    a ∈ A → d ∈ A → c.color x a = r → c.color y d = r → c.color x y = r → a = d

def Separated (c : Coloring 25) (r : Color) (A B : Finset (Vertex 25)) :=
  ∀ ⦃x y z a b : Vertex 25⦄, x ∈ off A B → y ∈ off A B → z ∈ off A B →
    x ≠ z → z ≠ y → a ∈ A → b ∈ B → c.color x a = r →
    c.color y b = r → c.color x z = r → c.color z y = r → False

structure Closed (c : Coloring 25) (r : Color) (A B : Finset (Vertex 25)) : Prop where
  left : Missing c r A
  right : Missing c r B
  sep : Disjoint A B
  single : ∀ ⦃x a b : Vertex 25⦄, x ∈ off A B → a ∈ A → b ∈ B →
    c.color x a = r → c.color x b ≠ r
  aligned : Stable c r A B
  reverse : Stable c r B A

namespace Closed
variable (s : Closed c r A B) (avoid : ¬HasMonoCycle c 7)
include s
theorem swap : Closed c r B A :=
  ⟨s.right,s.left,s.sep.symm,fun _ _ _ hx hb ha xb xa =>
    s.single (off_flip hx) ha hb xa xb,s.reverse,s.aligned⟩

include avoid
theorem active_ten (ten : #A = 10) {x : Vertex 25} (hx : x ∈ off A B) :
    ∃ a ∈ A, c.color x a = r := by
  by_contra! miss
  have cap := no_eleven avoid (s.left.add miss)
  rw [card_insert_of_notMem (off_not hx).1,ten] at cap
  omega

theorem full_nine (nine : #A = 9) {x y : Vertex 25} (hx : x ∈ off A B)
    (hy : y ∈ off A B) (xy : x ≠ y)
    (mx : ∀ a ∈ A, c.color x a ≠ r) (my : ∀ a ∈ A, c.color y a ≠ r) :
    c.color x y = r := by
  by_contra col
  have sub : ∀ a ∈ insert y A, c.color x a ≠ r := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact col
    · exact mx _ ha
  have cap := no_eleven avoid ((s.left.add my).add sub)
  rw [card_insert_of_notMem (show x ∉ insert y A by simp [xy,(off_not hx).1]),
      card_insert_of_notMem (off_not hy).1,nine] at cap
  omega

end Closed
end Erdos556.Seven
namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A B T U : Finset (Vertex 25)} {r : Color}
  {x y a : Vertex 25}

def cost (c : Coloring 25) (r : Color) (A B : Finset (Vertex 25)) (x : Vertex 25) :=
  2 * #(touch c r (A ∪ B) x) + #(touch c r ((off A B).erase x) x)

theorem Full.bound (avoid : ¬ HasMonoCycle c 7) (f : Full c r T) : #T ≤ 6 := by
  by_contra! h
  obtain ⟨W,sub,sz⟩ := exists_subset_card_eq (show 7 ≤ #T by omega)
  let p : Fin 7 → Vertex 25 := fun i => ((W.equivFinOfCardEq sz).symm i).val
  have pi : Function.Injective p := fun _ _ eq =>
    (W.equivFinOfCardEq sz).symm.injective (Subtype.ext eq)
  have pm (i : Fin 7) : p i ∈ T := sub ((W.equivFinOfCardEq sz).symm i).property
  exact avoid ⟨p,r,fun _ _ h => pi h,fun i => f _ (pm i) _ (pm _)
    (fun e => next_ne_self (by decide : 2 ≤ 7) i (pi e).symm)⟩

namespace Closed
variable (s : Closed c r A B) (avoid : ¬HasMonoCycle c 7)
include s avoid

theorem isolated_cap (mis : Missing c r T) (sub : T ⊆ off A B)
    (hit : ∀ x ∈ T, ∃ a ∈ A, c.color x a = r) : #B + #T ≤ 10 := by
  have mm : Missing c r (B ∪ T) := by
    apply s.right.join mis
    intro b hb x hx
    obtain ⟨a,ha,xa⟩ := hit x hx
    rw [c.symmetric]
    exact s.single (sub hx) ha hb xa
  have b := no_eleven avoid mm
  rwa [card_union_of_disjoint (disjoint_right.mpr (fun _ h => (off_not (sub h)).2))] at b

omit avoid in
theorem pin {x y : Vertex 25} (hx : x ∈ off A B) (hy : y ∈ off A B)
    (xy : x ≠ y) (ha : a ∈ A) (xa : c.color x a = r)
    (hit : ∃ b ∈ A, c.color y b = r) (col : c.color x y = r) :
    c.color y a = r ∧ touch c r (A ∪ B) x ⊆ {a} := by
  obtain ⟨b,hb,yb⟩ := hit
  have ab := s.aligned hx hy xy ha hb xa yb col
  subst b
  refine ⟨yb,?_⟩
  intro z hz
  obtain ⟨m,xz⟩ := mem_filter.mp hz
  rcases mem_union.mp m with m|m
  · exact mem_singleton.mpr (s.aligned hx hy xy m ha xz yb col)
  · exact (s.single hx ha m xa xz).elim

theorem cluster (sub : T ⊆ off A B) (sz : 2 ≤ #T) (full : Full c r T)
    (hit : ∀ x ∈ T, ∃ a ∈ A, c.color x a = r) :
    #T ≤ 5 ∧ ∀ x ∈ T, #(touch c r (A ∪ B) x) ≤ 1 := by
  have each {x : Vertex 25} (hx : x ∈ T) {a : Vertex 25} (ha : a ∈ A)
      (xa : c.color x a = r) : ∀ y ∈ T, c.color a y = r := by
    intro y hy
    rw [c.symmetric]
    by_cases ne : x = y
    · rwa [← ne]
    exact (s.pin (sub hx) (sub hy) ne ha xa (hit _ hy) (full _ hx _ hy ne)).1
  constructor
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #T by omega)
    obtain ⟨a,ha,xa⟩ := hit _ hx
    have hn : a ∉ T := fun h => (off_not (sub h)).1 ha
    have cap := (full.add (each hx ha xa)).bound avoid
    rw [card_insert_of_notMem hn] at cap
    omega
  intro x hx
  obtain ⟨a,ha,xa⟩ := hit _ hx
  obtain ⟨y,hy,yx⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x} : Finset (Vertex 25)) < #T by simp;omega)
  have ne : x ≠ y := Ne.symm (by simpa using yx)
  have h := (s.pin (sub hx) (sub hy) ne ha xa (hit _ hy) (full _ hx _ hy ne)).2
  exact (card_le_card h).trans (by simp)

theorem cluster_cost (sub : T ⊆ off A B) (sz : 2 ≤ #T) (full : Full c r T)
    (hit : ∀ x ∈ T, ∃ a ∈ A, c.color x a = r)
    (iso : ∀ x ∈ T, ∀ y ∈ off A B, c.color x y = r → y ∈ T) :
    #T ≤ 5 ∧ (∑ x ∈ T, cost c r A B x) ≤ #T * (#T + 1) := by
  obtain ⟨cap,one⟩ := s.cluster avoid sub sz full hit
  refine ⟨cap,?_⟩
  have each (x : Vertex 25) (hx : x ∈ T) : cost c r A B x ≤ #T + 1 := by
    have sub' : touch c r ((off A B).erase x) x ⊆ T.erase x := by
      intro y hy
      obtain ⟨h,xy⟩ := mem_filter.mp hy
      obtain ⟨ne,hy⟩ := mem_erase.mp h
      exact mem_erase.mpr ⟨ne,iso x hx y hy xy⟩
    have b := card_le_card sub'
    rw [card_erase_of_mem hx] at b
    have := one x hx
    unfold cost
    omega
  simpa using sum_le_sum each

theorem same_anchor (ten : #A = 10) (ha : a ∈ A)
    (hx : x ∈ off A B) (hy : y ∈ off A B) (xy : x ≠ y)
    (sx : touch c r (A ∪ B) x ⊆ {a}) (sy : touch c r (A ∪ B) y ⊆ {a}) :
    c.color x y = r := by
  by_contra col
  have m : Missing c r {x,y} := by
    have h : Missing c r {y} := by simp [Missing]
    exact h.add (by simpa using col)
  have mm : Missing c r (A.erase a ∪ {x,y}) := by
    apply (s.left.sub (erase_subset ..)).join m
    intro d hd z hz
    rw [c.symmetric]
    obtain ⟨ne,da⟩ := mem_erase.mp hd
    have sub : touch c r (A ∪ B) z ⊆ {a} := by
      simp at hz;rcases hz with rfl|rfl <;> assumption
    exact fun e => ne (mem_singleton.mp (sub (mem_filter.mpr ⟨mem_union_left _ da,e⟩)))
  have b := no_eleven avoid mm
  have sep : Disjoint (A.erase a) ({x,y} : Finset (Vertex 25)) := by
    simp [(off_not hx).1,(off_not hy).1]
  rw [card_union_of_disjoint sep,card_erase_of_mem ha,ten] at b
  simp [xy] at b

end Closed
end Erdos556.Seven
namespace Erdos556.Seven.Closed
open Finset
variable {c : Coloring 25} {A B T : Finset (Vertex 25)} {r : Color}
variable (s : Closed c r A B) (avoid : ¬HasMonoCycle c 7) (ten : #A = 10)
include s avoid ten

theorem group {x y : Vertex 25} (hx : x ∈ off A B) (hy : y ∈ off A B)
    (xy : x ≠ y) (col : c.color x y = r) :
    ∃ T ⊆ off A B, x ∈ T ∧ 2 ≤ #T ∧ Full c r T ∧
      ∀ u ∈ T, ∀ v ∈ off A B, c.color u v = r → v ∈ T := by
  obtain ⟨a,ha,xa⟩ := s.active_ten avoid ten hx
  let T := (off A B).filter (fun u => touch c r (A ∪ B) u ⊆ {a})
  obtain ⟨ya,xpin⟩ := s.pin hx hy xy ha xa (s.active_ten avoid ten hy) col
  have xt : x ∈ T := mem_filter.mpr ⟨hx,xpin⟩
  have yt : y ∈ T := mem_filter.mpr ⟨hy,(s.pin hy hx xy.symm ha ya
    ⟨a,ha,xa⟩ ((c.symmetric _ _).trans col)).2⟩
  refine ⟨T,filter_subset ..,xt,one_lt_card.mpr ⟨x,xt,y,yt,xy⟩,?_,?_⟩
  · intro u hu v hv uv
    exact s.same_anchor avoid ten ha (mem_filter.mp hu).1 (mem_filter.mp hv).1 uv
      (mem_filter.mp hu).2 (mem_filter.mp hv).2
  intro u hu v hv uv
  by_cases eq : u = v
  · rwa [← eq]
  obtain ⟨ou,sub⟩ := mem_filter.mp hu
  obtain ⟨b,hb,ub⟩ := s.active_ten avoid ten ou
  have ba := mem_singleton.mp (sub (mem_filter.mpr ⟨mem_union_left _ hb,ub⟩))
  subst b
  have va := (s.pin ou hv eq ha ub (s.active_ten avoid ten hv) uv).1
  exact mem_filter.mpr ⟨hv,(s.pin hv ou (Ne.symm eq) ha va ⟨a,ha,ub⟩
    ((c.symmetric _ _).trans uv)).2⟩

theorem six_price {x y : Vertex 25} (hx : x ∈ off A B) (hy : y ∈ off A B)
    (xy : x ≠ y) (col : c.color x y = r) : cost c r A B x ≤ 6 := by
  obtain ⟨T,sub,xt,sz,ft,iso⟩ := s.group avoid ten hx hy xy col
  obtain ⟨cap,small⟩ := s.cluster avoid sub sz ft (fun _ h => s.active_ten avoid ten (sub h))
  have hit : touch c r ((off A B).erase x) x ⊆ T.erase x := by
    intro u hu
    obtain ⟨h,xu⟩ := mem_filter.mp hu
    obtain ⟨ne,uo⟩ := mem_erase.mp h
    exact mem_erase.mpr ⟨ne,iso x xt u uo xu⟩
  have := small x xt
  have b := card_le_card hit
  rw [card_erase_of_mem xt] at b
  unfold cost
  omega

private theorem edge_exists : ∃ x ∈ off A B, ∃ y ∈ off A B, x ≠ y ∧ c.color x y = r := by
  by_contra! h
  have b := s.isolated_cap avoid h (Subset.refl _) (fun _ hx => s.active_ten avoid ten hx)
  have := off_size s.sep
  omega

theorem ten_small (low : #B ≤ 7) (price : ∀ x ∈ off A B, #(touch c r (A ∪ B) x) ≤ 6) :
    (∑ x ∈ off A B, cost c r A B x) + 2 * #A * #B < 200 := by
  let I := (off A B).filter fun x => #(touch c r ((off A B).erase x) x) = 0
  have sub : I ⊆ off A B := filter_subset ..
  have no {u v : Vertex 25} (hu : u ∈ I) (hv : v ∈ off A B) (uv : u ≠ v) :
      c.color u v ≠ r := by
    intro col
    have pos : 0 < #(touch c r ((off A B).erase u) u) := card_pos.mpr
      ⟨v,mem_filter.mpr ⟨mem_erase.mpr ⟨uv.symm,hv⟩,col⟩⟩
    rw [(mem_filter.mp hu).2] at pos
    omega
  obtain ⟨x,hx,y,hy,xy,col⟩ := s.edge_exists avoid ten
  have mi : Missing c r I := fun _ hu _ hv => no hu (sub hv)
  have ni : x ∉ I := fun h => no h hy xy col
  have m : Missing c r (insert x I) :=
    mi.add (fun u hu => by rw [c.symmetric];exact no hu hx (fun e => ni (e ▸ hu)))
  have sub' := insert_subset hx sub
  have lim := s.isolated_cap avoid m sub' (fun _ h => s.active_ten avoid ten (sub' h))
  rw [card_insert_of_notMem ni] at lim
  have tighter : #B = 7 → #I ≤ 1 := by
    intro b7
    by_contra! lower
    obtain ⟨T,ts,xt,sz,ft,iso⟩ := s.group avoid ten hx hy xy col
    have tc := (s.cluster avoid ts sz ft (fun _ h => s.active_ten avoid ten (ts h))).1
    have total := off_size s.sep
    have lt := card_union_le I T
    obtain ⟨z,hz,zout⟩ := exists_mem_notMem_of_card_lt_card (show #(I ∪ T) < #(off A B) by omega)
    simp at zout
    have add : Missing c r (insert z (insert x I)) := by
      apply m.add
      intro u hu
      rw [c.symmetric]
      rcases mem_insert.mp hu with rfl|hu
      · exact fun h => zout.2 (iso _ xt z hz h)
      · exact no hu hz (fun e => zout.1 (e ▸ hu))
    have subz := insert_subset hz sub'
    have k := s.isolated_cap avoid add subz (fun _ h => s.active_ten avoid ten (subz h))
    have zx : z ≠ x := fun e => zout.2 (e.symm ▸ xt)
    rw [card_insert_of_notMem (by simp [zx,zout.1]),card_insert_of_notMem ni] at k
    omega
  have hi (u : Vertex 25) (hu : u ∈ I) : cost c r A B u ≤ 12 := by
    have h := price u (sub hu)
    unfold cost
    rw [(mem_filter.mp hu).2]
    omega
  have ho (u : Vertex 25) (hu : u ∈ off A B \ I) : cost c r A B u ≤ 6 := by
    obtain ⟨ou,out⟩ := mem_sdiff.mp hu
    have ne : #(touch c r ((off A B).erase u) u) ≠ 0 :=
      fun e => out (mem_filter.mpr ⟨ou,e⟩)
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    obtain ⟨hv,uv⟩ := mem_filter.mp hv
    exact s.six_price avoid ten ou (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm uv
  have ei := sum_le_sum hi
  have eo := sum_le_sum ho
  simp [card_sdiff_of_subset sub] at ei eo
  rw [← sum_sdiff sub,ten]
  have := off_size s.sep
  omega

theorem ten_large (high : 8 ≤ #B) :
    (∑ x ∈ off A B, cost c r A B x) + 2 * #A * #B < 200 := by
  obtain ⟨x,hx,y,hy,xy,col⟩ := s.edge_exists avoid ten
  obtain ⟨T,sub,xt,sz,ft,iso⟩ := s.group avoid ten hx hy xy col
  obtain ⟨cap,et⟩ := s.cluster_cost avoid sub sz ft (fun _ h => s.active_ten avoid ten (sub h)) iso
  let U := off A B \ T
  have us : U ⊆ off A B := sdiff_subset
  have nu : #U = #(off A B) - #T := card_sdiff_of_subset sub
  have nt := card_le_card sub
  have total := off_size s.sep
  have add (V : Finset (Vertex 25)) (vs : V ⊆ U) (mv : Missing c r V) : #B + (#V + 1) ≤ 10 := by
    have xmiss : ∀ v ∈ V, c.color x v ≠ r :=
      fun v hv h => (mem_sdiff.mp (vs hv)).2 (iso _ xt _ (us (vs hv)) h)
    have vs' := insert_subset hx (vs.trans us)
    have b := s.isolated_cap avoid (mv.add xmiss) vs' (fun _ h => s.active_ten avoid ten (vs' h))
    rwa [card_insert_of_notMem (show x ∉ V from fun h => (mem_sdiff.mp (vs h)).2 xt)] at b
  have h0 := add ∅ (empty_subset _) (by simp [Missing])
  rw [card_empty] at h0
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < #U by omega)
  have h1 := add {u} (singleton_subset_iff.mpr hu) (by simp [Missing])
  rw [card_singleton] at h1
  have fb : Full c r U := by
    intro a ha b hb ab
    by_contra no
    have mf : Missing c r {a,b} :=
      (show Missing c r {b} by simp [Missing]).add (by simpa using no)
    have k := add {a,b} (insert_subset ha (singleton_subset_iff.mpr hb)) mf
    simp [ab] at k
    omega
  have uiso : ∀ a ∈ U, ∀ b ∈ off A B, c.color a b = r → b ∈ U := by
    intro a ha b hb ab
    exact mem_sdiff.mpr ⟨hb,fun bt => (mem_sdiff.mp ha).2
      (iso b bt a (us ha) ((c.symmetric _ _).trans ab))⟩
  obtain ⟨uc,eu⟩ := s.cluster_cost avoid us (by omega) fb
    (fun _ h => s.active_ten avoid ten (us h)) uiso
  have num : #T * (#T + 1) + #U * (#U + 1) ≤ 36 := by
    have t : #T + #U = 7 := by omega
    exact (show ∀ a b : Fin 6, a.val + b.val = 7 →
      a.val * (a.val + 1) + b.val * (b.val + 1) ≤ 36 by decide)
        ⟨#T,by omega⟩ ⟨#U,by omega⟩ t
  rw [← sum_sdiff sub,ten,show #B = 8 by omega]
  change (∑ x ∈ U, cost c r A B x) + _ + _ < _
  omega

theorem ten_budget (price : ∀ x ∈ off A B, #(touch c r (A ∪ B) x) ≤ 6) :
    (∑ x ∈ off A B, cost c r A B x) + 2 * #A * #B < 200 := by
  by_cases h : 8 ≤ #B
  · exact s.ten_large avoid ten h
  · exact s.ten_small avoid ten (by omega) price

#print axioms Erdos556.Seven.Closed.ten_budget
end Erdos556.Seven.Closed
namespace Erdos556.Seven.Closed
open Finset
variable {c : Coloring 25} {A B T : Finset (Vertex 25)} {r : Color}
variable (s : Closed c r A B) (avoid : ¬HasMonoCycle c 7)
include s avoid

theorem nine_budget (fork : Separated c r A B) (na : #A = 9) (nb : #B = 9) :
    (∑ x ∈ off A B, cost c r A B x) + 2 * #A * #B < 200 := by
  have no : #(off A B) = 7 := by have := off_size s.sep;omega
  have hit {C D : Finset (Vertex 25)} (b : Closed c r C D) (n : #C = 9)
      (size : #(off C D) = 7) : ∃ z ∈ off C D, ∃ a ∈ C, c.color z a = r := by
    by_contra! h
    have f : Full c r (off C D) := fun x hx y hy xy =>
      b.full_nine avoid n hx hy xy (h _ hx) (h _ hy)
    have := f.bound avoid;omega
  obtain ⟨x,hx,a,ha,xa⟩ := hit s na no
  obtain ⟨y,hy,b,hb,yb⟩ := hit s.swap nb (by rwa [off,union_comm])
  have mixed (z : Vertex 25) (hz : z ∈ off A B)
      (nb' : ∀ b ∈ B, c.color z b ≠ r) : ∃ a ∈ A, c.color z a = r := by
    by_contra! na'
    have xz : x ≠ z := fun e => na' _ ha (e ▸ xa)
    have zy : z ≠ y := fun e => nb' _ hb (e.symm ▸ yb)
    have f := s.swap.full_nine avoid nb (off_flip hx) (off_flip hz) xz
      (fun _ h => s.single hx ha h xa) nb'
    have g := s.full_nine avoid na hz (off_flip hy) zy na'
      (fun _ h => s.swap.single hy hb h yb)
    exact fork hx (off_flip hy) hz xz zy ha hb xa yb f g
  let T := (off A B).filter fun z => ∃ a ∈ A, c.color z a = r
  let U := off A B \ T
  have ts : T ⊆ off A B := filter_subset ..
  have us : U ⊆ off A B := sdiff_subset
  have nt := card_le_card ts
  have nu : #U = #(off A B) - #T := card_sdiff_of_subset ts
  have ht : ∀ z ∈ T, ∃ a ∈ A, c.color z a = r := fun _ h => (mem_filter.mp h).2
  have ma (z : Vertex 25) (hz : z ∈ U) : ∀ a ∈ A, c.color z a ≠ r :=
    fun a h v => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨us hz,a,h,v⟩)
  have hu : ∀ z ∈ U, ∃ b ∈ B, c.color z b = r := by
    intro z hz
    by_contra! bad
    obtain ⟨d,hd,zd⟩ := mixed z (us hz) bad
    exact ma z hz d hd zd
  have mb (z : Vertex 25) (hz : z ∈ T) : ∀ b ∈ B, c.color z b ≠ r := by
    obtain ⟨d,hd,zd⟩ := ht z hz
    exact fun _ h => s.single (ts hz) hd h zd
  have ft : Full c r T := fun i hi j hj ne => s.swap.full_nine avoid nb
    (off_flip (ts hi)) (off_flip (ts hj)) ne (mb _ hi) (mb _ hj)
  have fu : Full c r U := fun i hi j hj ne => s.full_nine avoid na
    (us hi) (us hj) ne (ma _ hi) (ma _ hj)
  have us' : U ⊆ off B A := fun _ h => off_flip (us h)
  have ct : #T ≤ 5 := by
    by_cases h : 2 ≤ #T
    · exact (s.cluster avoid ts h ft ht).1
    · omega
  have cu : #U ≤ 5 := by
    by_cases h : 2 ≤ #U
    · exact (s.swap.cluster avoid us' h fu hu).1
    · omega
  have iso (u : Vertex 25) (ut : u ∈ T) (v : Vertex 25) (vo : v ∈ off A B)
      (uv : c.color u v = r) : v ∈ T := by
    by_contra out
    obtain ⟨d,hd,vd⟩ := hu _ (mem_sdiff.mpr ⟨vo,out⟩)
    obtain ⟨z,hz,zu⟩ := exists_mem_notMem_of_card_lt_card
      (show #({u} : Finset (Vertex 25)) < #T by rw [card_singleton];omega)
    obtain ⟨p,hp,zp⟩ := ht _ hz
    have ne : z ≠ u := by simpa using zu
    exact fork (ts hz) vo (ts ut) ne (fun e => out (e ▸ ut))
      hp hd zp vd (ft _ hz _ ut ne) uv
  have iso' (u : Vertex 25) (uh : u ∈ U) (v : Vertex 25) (vo : v ∈ off B A)
      (uv : c.color u v = r) : v ∈ U :=
    mem_sdiff.mpr ⟨off_flip vo,fun vt => (mem_sdiff.mp uh).2
      (iso v vt u (us uh) ((c.symmetric _ _).trans uv))⟩
  have et := (s.cluster_cost avoid ts (by omega) ft ht iso).2
  have eu := (s.swap.cluster_cost avoid us' (by omega) fu hu iso').2
  have eq : cost c r B A = cost c r A B := by
    funext z;unfold cost off;rw [union_comm B A]
  rw [eq] at eu
  have num : #T * (#T + 1) + #U * (#U + 1) ≤ 36 := by
    have t : #T + #U = 7 := by omega
    exact (show ∀ a b : Fin 6, a.val + b.val = 7 →
      a.val * (a.val + 1) + b.val * (b.val + 1) ≤ 36 by decide)
        ⟨#T,by omega⟩ ⟨#U,by omega⟩ t
  rw [← sum_sdiff ts,na,nb]
  change (∑ x ∈ U, cost c r A B x) + _ + _ < _
  omega

#print axioms Erdos556.Seven.Closed.nine_budget
end Erdos556.Seven.Closed
namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A B : Finset (Vertex 25)} {r : Color} {x y : Vertex 25}

/-- Grow both shores simultaneously, using only the original cross degrees. -/
def heavy (c : Coloring 25) (r : Color) (A B : Finset (Vertex 25)) :=
  (off A B).filter fun x => 2 ≤ #(touch c r B x)
def grow (c : Coloring 25) (r : Color) (A B : Finset (Vertex 25)) :=
  A ∪ heavy c r A B

theorem heavy_sub : heavy c r A B ⊆ off A B := filter_subset ..

theorem grow_card : #(grow c r A B) = #A + #(heavy c r A B) :=
  card_union_of_disjoint (disjoint_right.mpr fun _ h => (off_not (heavy_sub h)).1)

theorem far (hx : x ∈ off (grow c r A B) (grow c r B A)) : x ∈ off A B :=
  mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hx).2
    ((union_subset_union subset_union_left subset_union_left) h)⟩

theorem light (hx : x ∈ off (grow c r A B) (grow c r B A)) :
    #(touch c r B x) ≤ 1 := by
  by_contra! bad
  exact (off_not hx).1 (mem_union_right _ (mem_filter.mpr ⟨far hx,bad⟩))

namespace Closed
variable (s : Closed c r A B) (avoid : ¬HasMonoCycle c 7)
include s
theorem heavy_sep : Disjoint (heavy c r A B) (heavy c r B A) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨b,hb⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (mem_filter.mp hx).2)
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (mem_filter.mp hy).2)
  exact s.single (heavy_sub hx) (mem_filter.mp ha).1 (mem_filter.mp hb).1
    (mem_filter.mp ha).2 (mem_filter.mp hb).2

theorem grow_sep : Disjoint (grow c r A B) (grow c r B A) :=
  disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨s.sep,disjoint_right.mpr
    (fun _ h => (off_not (heavy_sub h)).2)⟩,disjoint_union_right.mpr
      ⟨disjoint_left.mpr (fun _ h => (off_not (heavy_sub h)).2),s.heavy_sep⟩⟩

theorem grow_miss : Missing c r (grow c r A B) := by
  have mm : Missing c r (heavy c r A B) := by
    intro x hx y hy xy col
    obtain ⟨b,hb,d,hd,bd⟩ := one_lt_card.mp (mem_filter.mp hx).2
    obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (mem_filter.mp hy).2)
    have pin {u : Vertex 25} (hu : u ∈ touch c r B x) : u = a :=
      s.reverse (off_flip (heavy_sub hx)) (off_flip (heavy_sub hy)) xy
        (mem_filter.mp hu).1 (mem_filter.mp ha).1 (mem_filter.mp hu).2 (mem_filter.mp ha).2 col
    exact bd ((pin hb).trans (pin hd).symm)
  apply s.left.join mm
  intro a ha x hx ax
  obtain ⟨b,hb⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (mem_filter.mp hx).2)
  exact s.single (heavy_sub hx) ha (mem_filter.mp hb).1 ((c.symmetric _ _).trans ax)
    (mem_filter.mp hb).2

include avoid
theorem grow_cap : #A + #(heavy c r A B) ≤ 10 := by
  rw [← grow_card]
  exact no_eleven avoid s.grow_miss
end Closed

namespace BipCore
variable (s : BipCore c r A B) (avoid : ¬HasMonoCycle c 7)
include s avoid

theorem close : Closed c r A B :=
  ⟨s.left,s.right,s.sep,fun _ _ _ => s.single avoid,
    fun _ _ _ _ => s.aligned avoid,fun _ _ _ _ => s.swap.aligned avoid⟩

omit avoid in
theorem new_link {a : Vertex 25} (ha : a ∈ grow c r A B) (u : Vertex 25) :
    ∃ v ∈ B, c.color a v = r ∧ v ≠ u := by
  have n : 2 ≤ #(touch c r B a) := by
    rcases mem_union.mp ha with h|h
    · exact le_trans (by decide : 2 ≤ 5) (s.da _ h)
    · exact (mem_filter.mp h).2
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({u} : Finset (Vertex 25)) < #(touch c r B a) by rw [card_singleton];exact n)
  exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,by simpa using out⟩

omit avoid in
theorem new_four {a d : Vertex 25} (ha : a ∈ grow c r A B) (hd : d ∈ grow c r A B) :
    ∃ u ∈ B, ∃ v ∈ A, ∃ w ∈ B, u ≠ w ∧ v ≠ a ∧ v ≠ d ∧
      c.color a u = r ∧ c.color u v = r ∧ c.color v w = r ∧ c.color w d = r := by
  by_cases h : a ∈ A ∧ d ∈ A
  · exact s.four h.1 h.2
  obtain ⟨u,hu,au,_⟩ := s.new_link ha d
  obtain ⟨w,hw,dw,wu⟩ := s.new_link hd u
  have l : ∃ v ∈ A, v ≠ a ∧ v ≠ d ∧ c.color u v = r ∧ c.color v w = r := by
    by_cases aa : a ∈ A
    · obtain ⟨v,hv,uv,vw,va⟩ := s.swap.link hu hw a
      exact ⟨v,hv,va,fun eq => h ⟨aa,eq ▸ hv⟩,uv,vw⟩
    · obtain ⟨v,hv,uv,vw,vd⟩ := s.swap.link hu hw d
      exact ⟨v,hv,fun eq => aa (eq ▸ hv),vd,uv,vw⟩
  obtain ⟨v,hv,va,vd,uv,vw⟩ := l
  exact ⟨u,hu,v,hv,w,hw,wu.symm,va,vd,au,uv,vw,(c.symmetric _ _).trans dw⟩

theorem new_align : Stable c r (grow c r A B) (grow c r B A) := by
  intro x y a d hx hy xy ha hd xa yd col
  by_contra ad
  obtain ⟨u,hu,v,hv,w,hw,uw,va,vd,au,uv,vw,wd⟩ := s.new_four ha hd
  obtain ⟨nx,nb⟩ := off_not hx
  obtain ⟨ny,nyb⟩ := off_not hy
  have sep := (s.close avoid).grow_sep
  have : u ∈ grow c r B A := mem_union_left _ hu
  have : w ∈ grow c r B A := mem_union_left _ hw
  have vm : v ∈ grow c r A B := mem_union_left _ hv
  have := disjoint_left.mp sep ha
  have := disjoint_left.mp sep hd
  have := disjoint_left.mp sep vm
  apply avoid
  apply cycle _ xa au uv vw wd ((c.symmetric _ _).trans yd)
    ((c.symmetric _ _).trans col)
  simp;grind (splits := 60)

theorem cross_one {x a b : Vertex 25} (hx : x ∈ off A B)
    (ha : a ∈ heavy c r A B) (hb : b ∈ B) (ne : a ≠ x)
    (xa : c.color x a = r) (xb : c.color x b = r) : False := by
  obtain ⟨u,hu,au,ub⟩ := s.new_link (mem_union_right A ha : a ∈ grow c r A B) b
  obtain ⟨v,hv,w,hw,z,hz,vz,wu,wb,uv,vw,wz,zb⟩ := s.swap.four hu hb
  obtain ⟨nx,nb⟩ := off_not hx
  obtain ⟨ja,jb⟩ := off_not (heavy_sub ha)
  have := disjoint_left.mp s.sep hv
  have := disjoint_left.mp s.sep hz
  apply avoid
  apply cycle _ xa au uv vw wz zb ((c.symmetric _ _).trans xb)
  simp;grind (splits := 60)

theorem grow_closed : Closed c r (grow c r A B) (grow c r B A) := by
  have f := s.close avoid
  refine ⟨f.grow_miss,f.swap.grow_miss,f.grow_sep,?_,s.new_align avoid,s.swap.new_align avoid⟩
  intro x a b hx ha hb xa xb
  have ax : a ≠ x := fun e => (off_not hx).1 (e ▸ ha)
  have bx : b ≠ x := fun e => (off_not hx).2 (e ▸ hb)
  have ab := disjoint_left.mp f.grow_sep ha
  rcases mem_union.mp ha with la|la <;> rcases mem_union.mp hb with lb|lb
  · exact s.single avoid (far hx) la lb xa xb
  · exact s.swap.cross_one avoid (off_flip (far hx)) lb la bx xb xa
  · exact s.cross_one avoid (far hx) la lb ax xa xb
  obtain ⟨u,hu,au,_⟩ := s.new_link ha a
  obtain ⟨v,hv,bv,_⟩ := s.swap.new_link hb b
  obtain ⟨p,hp,q,hq,pv,qu,up,pq,qv⟩ := s.swap.three hu hv
  obtain ⟨nx,nb⟩ := off_not (far hx)
  obtain ⟨ja,jb⟩ := off_not (heavy_sub la)
  obtain ⟨ka,kb⟩ := off_not (heavy_sub lb)
  have := disjoint_left.mp s.sep hv
  have := disjoint_left.mp s.sep hp
  apply avoid
  apply cycle _ xa au up pq qv ((c.symmetric _ _).trans bv) ((c.symmetric _ _).trans xb)
  simp;grind (splits := 60)

end BipCore
end Erdos556.Seven
namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A B : Finset (Vertex 25)} {r : Color} {x : Vertex 25}

theorem new_fork {a b y z : Vertex 25} (s : BipCore c r A B) (avoid : ¬ HasMonoCycle c 7)
    (hx : x ∈ off (grow c r A B) (grow c r B A))
    (hy : y ∈ off (grow c r A B) (grow c r B A))
    (hz : z ∈ off (grow c r A B) (grow c r B A))
    (xz : x ≠ z) (zy : z ≠ y) (ha : a ∈ grow c r A B) (hb : b ∈ B)
    (xa : c.color x a = r) (yb : c.color y b = r)
    (l : c.color x z = r) (h : c.color z y = r) : False := by
  have gb : b ∈ grow c r B A := mem_union_left _ hb
  have ne : x ≠ y := fun e => (s.grow_closed avoid).single hx ha gb xa (e.symm ▸ yb)
  rcases mem_union.mp ha with oa|oa
  · exact s.no_fork avoid (far hx) (far hy) (far hz) xz zy oa hb xa yb l h
  obtain ⟨u,hu,au,ub⟩ := s.new_link ha b
  obtain ⟨v,hv,uv,vb,_⟩ := s.swap.link hu hb a
  have gu : u ∈ grow c r B A := mem_union_left _ hu
  have gv : v ∈ grow c r A B := mem_union_left _ hv
  have sep := (s.close avoid).grow_sep
  obtain ⟨nx,nb⟩ := off_not hx
  obtain ⟨ny,nyb⟩ := off_not hy
  obtain ⟨nz,nzb⟩ := off_not hz
  have := disjoint_left.mp sep ha
  have := disjoint_left.mp sep gv
  have := (off_not (heavy_sub oa)).1
  apply avoid
  apply cycle _ xa au uv vb ((c.symmetric _ _).trans yb)
    ((c.symmetric _ _).trans h) ((c.symmetric _ _).trans l)
  simp;grind (splits := 60)

theorem new_sep (s : BipCore c r A B) (avoid : ¬ HasMonoCycle c 7)
    (empty : #(heavy c r A B) = 0 ∨ #(heavy c r B A) = 0) :
    Separated c r (grow c r A B) (grow c r B A) := by
  intro x y z a b hx hy hz xz zy ha hb xa yb l h
  rcases empty with e|e
  · have oa : a ∈ A := by simpa [grow,card_eq_zero.mp e] using ha
    exact new_fork s.swap avoid (off_flip hy) (off_flip hx) (off_flip hz)
      zy.symm xz.symm hb oa yb xa ((c.symmetric _ _).trans h) ((c.symmetric _ _).trans l)
  · have ob : b ∈ B := by simpa [grow,card_eq_zero.mp e] using hb
    exact new_fork s avoid hx hy hz xz zy ha ob xa yb l h

private theorem one_shore (s : BipCore c r A B) (avoid : ¬HasMonoCycle c 7)
    (hx : x ∈ off (grow c r A B) (grow c r B A))
    (hit : 2 ≤ #(touch c r (grow c r A B) x)) :
    #(touch c r (grow c r A B ∪ grow c r B A) x) ≤ 1 + #(heavy c r A B) := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(touch c r (grow c r A B) x) by omega)
  obtain ⟨ag,xa⟩ := mem_filter.mp ha
  have sub : touch c r (grow c r A B ∪ grow c r B A) x ⊆
      touch c r A x ∪ heavy c r A B := by
    intro y hy
    obtain ⟨gy,xy⟩ := mem_filter.mp hy
    have ga := (mem_union.mp gy).resolve_right
      (fun h => (s.grow_closed avoid).single hx ag h xa xy)
    rcases mem_union.mp ga with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨h,xy⟩)
    · exact mem_union_right _ h
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (light (off_flip hx)) _))

theorem outside_price (s : BipCore c r A B) (avoid : ¬HasMonoCycle c 7)
    (hx : x ∈ off (grow c r A B) (grow c r B A)) :
    #(touch c r (grow c r A B ∪ grow c r B A) x) ≤
    1 + (if x ∈ heavy c r (grow c r B A) (grow c r A B) then #(heavy c r A B) else 0) +
    (if x ∈ heavy c r (grow c r A B) (grow c r B A) then #(heavy c r B A) else 0) := by
  by_cases h : x ∈ heavy c r (grow c r B A) (grow c r A B)
  · rw [if_pos h]
    exact (one_shore s avoid hx (mem_filter.mp h).2).trans (Nat.le_add_right ..)
  rw [if_neg h]
  by_cases j : x ∈ heavy c r (grow c r A B) (grow c r B A)
  · rw [if_pos j,union_comm (grow c r A B),Nat.add_zero]
    exact one_shore s.swap avoid (off_flip hx) (mem_filter.mp j).2
  rw [if_neg j,Nat.add_zero]
  have leh : #(touch c r (grow c r A B) x) ≤ 1 :=
    Nat.le_of_not_gt fun k => h (mem_filter.mpr ⟨off_flip hx,k⟩)
  have lej : #(touch c r (grow c r B A) x) ≤ 1 :=
    Nat.le_of_not_gt fun k => j (mem_filter.mpr ⟨hx,k⟩)
  by_cases hm : ∃ a ∈ grow c r A B, c.color x a = r
  · obtain ⟨a,ag,xa⟩ := hm
    apply le_trans _ leh
    apply card_le_card
    intro y hy
    obtain ⟨gy,xy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_union.mp gy).resolve_right
      (fun m => (s.grow_closed avoid).single hx ag m xa xy),xy⟩
  apply le_trans _ lej
  apply card_le_card
  intro y hy
  obtain ⟨gy,xy⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(mem_union.mp gy).resolve_left (fun m => hm ⟨y,m,xy⟩),xy⟩

theorem outside_six (s : BipCore c r A B) (avoid : ¬HasMonoCycle c 7)
    (hx : x ∈ off (grow c r A B) (grow c r B A)) :
    #(touch c r (grow c r A B ∪ grow c r B A) x) ≤ 6 := by
  have cap := outside_price s avoid hx
  have := s.lower
  have := (s.close avoid).grow_cap avoid
  have := (s.close avoid).swap.grow_cap avoid
  have dis := (s.grow_closed avoid).heavy_sep
  split_ifs at cap with h j
  · exact (disjoint_left.mp dis j h).elim
  all_goals omega

theorem outside_sum (s : BipCore c r A B) (avoid : ¬HasMonoCycle c 7) :
    let D := grow c r A B
    let W := grow c r B A
    let T := off D W
    (∑ x ∈ T, #(touch c r (D ∪ W) x)) ≤ #T +
      (10 - #W) * #(heavy c r A B) + (10 - #D) * #(heavy c r B A) := by
  intro D W T
  have cap := sum_le_sum (s:=T) (fun x hx => outside_price s avoid hx)
  change (∑ x ∈ T, #(touch c r (D ∪ W) x)) ≤ ∑ x ∈ T,
    (1 + (if x ∈ heavy c r W D then #(heavy c r A B) else 0) +
      (if x ∈ heavy c r D W then #(heavy c r B A) else 0)) at cap
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter] at cap
  have eq : T.filter (· ∈ heavy c r W D) = heavy c r W D := by
    ext x;exact mem_filter.trans (and_iff_right_of_imp (fun h => off_flip (heavy_sub h)))
  have eq' : T.filter (· ∈ heavy c r D W) = heavy c r D W := by
    ext x;exact mem_filter.trans (and_iff_right_of_imp (fun h => heavy_sub h))
  rw [eq,eq'] at cap
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at cap
  have l : #W + #(heavy c r W D) ≤ 10 := (s.grow_closed avoid).swap.grow_cap avoid
  have r' : #D + #(heavy c r D W) ≤ 10 := (s.grow_closed avoid).grow_cap avoid
  exact cap.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega :
    #(heavy c r W D) ≤ 10 - #W)) _) (Nat.mul_le_mul_right _ (by omega)))

end Erdos556.Seven
namespace Erdos556.Seven
open Finset
abbrev V25 := Vertex 25
variable {c : Coloring 25} {A B U T H : Finset V25} {r : Color}

def cross (c : Coloring 25) (r : Color) (S T : Finset V25) :=
  ∑ x ∈ T, #(touch c r S x)

def twice (c : Coloring 25) (r : Color) (T : Finset V25) :=
  ∑ x ∈ T, #(touch c r (T.erase x) x)

def bill (c : Coloring 25) (r : Color) (S T : Finset V25) :=
  ∑ x ∈ T, (2 * #(touch c r S x) + #(touch c r (T.erase x) x))

theorem cross_flip : cross c r U T = cross c r T U := by
  simp only [cross,touch,card_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl fun j _ => by rw [c.symmetric])

theorem cross_join (d : Disjoint H T) :
    cross c r (H ∪ T) U = cross c r H U + cross c r T U := by
  unfold cross
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold touch
  rw [filter_union,card_union_of_disjoint (d.mono (filter_subset ..) (filter_subset ..))]

theorem twice_join (d : Disjoint H T) :
    twice c r (H ∪ T) = twice c r H + twice c r T + 2 * cross c r H T := by
  have side (H T : Finset V25) (d : Disjoint H T) :
      (∑ x ∈ H, #(touch c r ((H ∪ T).erase x) x)) = twice c r H + cross c r T H := by
    unfold twice cross
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have eq : (H ∪ T).erase x = H.erase x ∪ T := by
      rw [erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp d hx)]
    rw [eq]
    unfold touch
    rw [filter_union,card_union_of_disjoint
      (d.mono ((filter_subset ..).trans (erase_subset ..)) (filter_subset ..))]
  unfold twice
  rw [sum_union d,side H T d,union_comm H T,side T H d.symm,cross_flip (U:=T)]
  unfold twice
  omega

theorem bill_eq : bill c r U T = 2 * cross c r U T + twice c r T := by
  unfold bill cross twice
  rw [sum_add_distrib,mul_sum]

theorem bill_split (d : Disjoint H T) (u : Disjoint U H) :
    bill c r U (H ∪ T) = bill c r U H + 2 * cross c r (U ∪ H) T + twice c r T := by
  rw [bill_eq,bill_eq,cross_join u,twice_join d]
  have eq : cross c r U (H ∪ T) = cross c r U H + cross c r U T := sum_union d
  rw [eq];omega

theorem erase_twice {x : V25} (hx : x ∈ T) :
    twice c r T = twice c r (T.erase x) + 2 * #(touch c r (T.erase x) x) := by
  have d : Disjoint (T.erase x) ({x} : Finset V25) := by simp
  have h := twice_join (c:=c) (r:=r) d
  rw [union_comm,singleton_union,insert_erase hx] at h
  simpa [twice,cross,touch] using h

theorem increase (n u : ℕ) (sz : #T = n+1)
    (hyp : ∀ B : Finset V25, #B = n → twice c r B ≤ u) :
    n * twice c r T ≤ (n + 1) * u + twice c r T := by
  have h (x : V25) (hx : x ∈ T) :
      twice c r T ≤ u + 2 * #(touch c r (T.erase x) x) := by
    rw [erase_twice hx]
    exact Nat.add_le_add_right (hyp _ (by rw [card_erase_of_mem hx,sz];omega)) _
  have sum := sum_le_sum h
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
    ← mul_sum,sz] at sum
  change (n+1) * twice c r T ≤ (n+1) * u + 2 * twice c r T at sum
  rw [Nat.add_mul,Nat.one_mul] at sum
  omega

def SmallCaps (c : Coloring 25) (r : Color) : Prop :=
  (∀ T : Finset V25, #T = 7 → twice c r T ≤ 32) ∧
  (∀ T : Finset V25, #T = 8 → twice c r T ≤ 38) ∧
  (∀ T : Finset V25, #T = 9 → twice c r T ≤ 46) ∧
  (∀ T : Finset V25, #T = 10 → twice c r T ≤ 52)

def allowance : ℕ → ℕ
  | 7 => 32
  | 8 => 38
  | 9 => 46
  | 10 => 52
  | 11 => 64
  | 12 => 77
  | 13 => 91
  | _ => 0

theorem SmallCaps.upper (s : SmallCaps c r) (lo : 7 ≤ #T) (hi : #T ≤ 13) :
    twice c r T ≤ allowance #T := by
  obtain ⟨h7,h8,h9,h10⟩ := s
  have h11 (U : Finset V25) (h : #U = 11) : twice c r U ≤ 64 := by
    have := increase 10 52 h h10
    omega
  have h12 (U : Finset V25) (h : #U = 12) : twice c r U ≤ 77 := by
    have := increase 11 64 h h11
    omega
  have h13 (U : Finset V25) (h : #U = 13) : twice c r U ≤ 91 := by
    have := increase 12 77 h h12
    omega
  have e : #T = 7 ∨ #T = 8 ∨ #T = 9 ∨ #T = 10 ∨ #T = 11 ∨ #T = 12 ∨ #T = 13 := by omega
  rcases e with h|h|h|h|h|h|h <;> rw [h]
  · exact h7 _ h
  · exact h8 _ h
  · exact h9 _ h
  · exact h10 _ h
  · exact h11 _ h
  · exact h12 _ h
  · exact h13 _ h

end Erdos556.Seven
#print axioms Erdos556.Seven.BipCore.grow_closed
#print axioms Erdos556.Seven.outside_sum
#print axioms Erdos556.Seven.SmallCaps.upper
