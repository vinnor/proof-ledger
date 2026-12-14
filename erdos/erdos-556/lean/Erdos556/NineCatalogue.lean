import Erdos556.NineDense
import Erdos556.OddBip

/-! Verification of the ordinary dense-cycle catalogue.
Work relative to the selected cycle, rotated to put a given vertex first.
Bit masks only accelerate finite path searches: every witness is checked
for distinctness, endpoints, order and edge support before use. -/
namespace Erdos556.Nine.Gap

open Finset Six Levels

namespace Chords

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C : Finset V} {ℓ : Nat} [NeZero ℓ] {f : Fin ℓ → V}

abbrev Arc (ℓ : Nat) := Fin ℓ × Fin ℓ
abbrev Path (ℓ : Nat) := Nat × List (Fin ℓ)

structure Book (ℓ : Nat) where
  chords : List (Arc ℓ)
  short : Fin ℓ → List (Path ℓ)
  long : Fin ℓ → List (Path ℓ)

def cycleArcs (ℓ : Nat) : List (Arc ℓ) :=
  (List.finRange ℓ).map fun i => (i,next i)

def arcs (b : Book ℓ) : List (Arc ℓ) :=
  let E := cycleArcs ℓ ++ b.chords
  E ++ E.map Prod.swap

def covers (b : Book ℓ) : Bool :=
  decide (arcs b).Nodup && (List.finRange ℓ).all fun i =>
    (List.finRange ℓ).all fun j => i == j || (arcs b).contains (i,j)

def available (b : Book ℓ) (m : Nat) (i j : Fin ℓ) : Bool :=
  next i == j || next j == i ||
    (List.finRange b.chords.length).any fun k =>
      m.testBit k.val && (b.chords.get k == (i,j) || b.chords.get k == (j,i))

def valid (b : Book ℓ) (r : Nat) (j : Fin ℓ) (p : Path ℓ) : Bool :=
  p.2.length == r && p.2.head? == some 0 && p.2.getLast? == some j &&
    decide p.2.Nodup && decide (p.2.IsChain (fun x y => available b p.1 x y = true))

def genuine (b : Book ℓ) : Bool :=
  (List.finRange ℓ).all fun j =>
    (b.short j).all (valid b (ℓ-1) j) && (b.long j).all (valid b ℓ j)

def hit (r : List (Path ℓ)) (m : Nat) : Bool :=
  r.any fun a => (a.1 &&& m) == a.1

def rate (ℓ e : Nat) : Nat :=
  if ℓ = 5 then if 9 ≤ e then 1 else 2 else if 17 ≤ e then 2 else 3

def row (b : Book ℓ) (m e : Nat) : Bool :=
  (List.finRange ℓ).all (fun j => j.val == 0 || hit (b.short j) m) &&
  decide (((List.finRange ℓ).filter (fun j => !(hit (b.long j) m))).length ≤ rate ℓ e)

def search (b : Book ℓ) : Nat → Nat → Nat → Bool
  | 0, m, e => decide (e < (if ℓ = 5 then 8 else 16)) || row b m e
  | n+1, m, e => decide (e+n+1 < (if ℓ = 5 then 8 else 16)) ||
    (search b n (Nat.bit true m) (e+1) && search b n (Nat.bit false m) e)

def checked (b : Book ℓ) : Bool :=
  covers b && genuine b && search b b.chords.length 0 ℓ

def code : List Bool → Nat
  | [] => 0
  | b::r => Nat.bit b (code r)

def count : List Bool → Nat
  | [] => 0
  | b::r => count r + (if b then 1 else 0)

theorem decode {r : List Bool} (i : Fin r.length) :
    (code r).testBit i.val = r.get i := by
  induction r with
  | nil => exact Fin.elim0 i
  | cons b r ih =>
    obtain ⟨_|j,h⟩ := i
    · exact Nat.testBit_bit_zero _ _
    · rw [code,Nat.testBit_bit_succ]
      exact ih ⟨j,Nat.lt_of_succ_lt_succ h⟩

omit [NeZero ℓ] in
theorem sound {b : Book ℓ} {s : List Bool} {r : List Bool}
    (ok : search b s.length (code r) (ℓ+count r) = true)
    (dense : (if ℓ = 5 then 8 else 16) ≤ ℓ+count (s++r)) :
    row b (code (s++r)) (ℓ+count (s++r)) = true := by
  induction s using List.reverseRecOn generalizing r with
  | nil =>
    simp only [List.nil_append] at dense ⊢
    simpa [search,not_lt.mpr dense] using ok
  | append_singleton s x ih =>
    have le (v w : List Bool) : count (v++w) ≤ count w + v.length := by
      induction v with
      | nil => simp
      | cons b v iv =>
        simp only [List.cons_append,List.length_cons,count]
        split <;> omega
    have bd := le (s++[x]) r
    simp only [List.length_append,List.length_singleton] at bd ok
    have n : ¬ ℓ + count r + s.length + 1 < (if ℓ = 5 then 8 else 16) := by omega
    rw [search,decide_eq_false n,Bool.false_or,Bool.and_eq_true] at ok
    rw [List.append_assoc,List.singleton_append] at dense ⊢
    apply ih _ dense
    cases x
    · simpa [code,count] using ok.2
    · simpa [code,count,Nat.add_assoc] using ok.1


def selected (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin ℓ → V) (e : Arc ℓ) :=
  decide (G.Adj (f e.1) (f e.2))

def bits (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin ℓ → V) (b : Book ℓ) :=
  b.chords.map (selected G f)

omit [DecidableEq V] [NeZero ℓ] in
private theorem bitSum (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin ℓ → V)
    (a : List (Arc ℓ)) :
    (a.map (fun e => if G.Adj (f e.1) (f e.2) then 1 else 0)).sum =
    count (a.map (selected G f)) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [List.map_cons,List.sum_cons,ih,count,selected,decide_eq_true_eq]
    exact Nat.add_comm _ _

omit [NeZero ℓ] in
theorem edgeCount {b : Book ℓ} (ok : covers b = true)
    (fi : Function.Injective f) (image : univ.image f = C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) :
    edges G C = ℓ+count (bits G f b) := by
  let val := fun e : Arc ℓ => if G.Adj (f e.1) (f e.2) then 1 else 0
  obtain ⟨nd,cover⟩ := Bool.and_eq_true _ _ |>.mp ok
  have ant : (univ : Finset (Fin ℓ)) ×ˢ (univ : Finset (Fin ℓ)) = (univ : Finset (Arc ℓ)) := by ext;simp
  have e : 2*edges G C = ∑ a : Arc ℓ, val a := by
    rw [←hand,←image,sum_image fi.injOn,←ant,sum_product]
    apply sum_congr rfl
    intro x _
    unfold d N
    rw [card_filter,sum_image fi.injOn]
  have cov : (∑ a : Arc ℓ, val a) = ((arcs b).map val).sum := by
    rw [←List.sum_toFinset _ (of_decide_eq_true nd)]
    symm
    apply sum_subset (subset_univ _)
    rintro ⟨i,j⟩ _ no
    have r := List.all_eq_true.mp (List.all_eq_true.mp cover i (List.mem_finRange _))
      j (List.mem_finRange _)
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at r
    rcases r with rfl|m
    · simp
    · exact False.elim (no (List.mem_toFinset.mpr m))
  have sym : val ∘ Prod.swap = val := by
    funext x
    simp [val,SimpleGraph.adj_comm]
  have ring : ((cycleArcs ℓ).map val).sum = ℓ := by
    simp [cycleArcs,List.map_map,Function.comp_def,val,fe]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [e,cov]
  simp only [arcs,List.map_append,List.sum_append,List.map_map,sym,ring]
  unfold bits
  rw [←bitSum]
  change ℓ + ((b.chords).map val).sum + (ℓ + ((b.chords).map val).sum) = _
  exact (two_mul _).symm

omit [DecidableEq V] [NeZero ℓ] in
theorem usable {b : Book ℓ} {m : Nat} (fe : ∀ i, G.Adj (f i) (f (next i)))
    (sub : m &&& code (bits G f b) = m) (i j : Fin ℓ) (ok : available b m i j) :
    G.Adj (f i) (f j) := by
  simp only [available,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,
    Bool.and_eq_true] at ok
  rcases ok with (h|h)|⟨k,_,bit,e⟩
  · rw [←h];exact fe i
  · rw [←h];exact (fe j).symm
  have v := congrArg (fun t : Nat => t.testBit k.val) sub
  simp only [Nat.testBit_and,bit,Bool.true_and] at v
  have w := decode (r:=bits G f b) ⟨k.val,by simp [bits]⟩
  simp only [bits,List.get_eq_getElem,List.getElem_map,selected] at w
  have edge : G.Adj (f (b.chords.get k).1) (f (b.chords.get k).2) := of_decide_eq_true
    (w.symm.trans v)
  rcases e with e|e
  · rw [e] at edge;exact edge
  · rw [e] at edge;exact edge.symm

structure Labeled (G : SimpleGraph V) (C : Finset V) (f : Fin ℓ → V) : Prop where
  inj : Function.Injective f
  image : univ.image f = C
  edge : ∀ i, G.Adj (f i) (f (next i))

omit [DecidableRel G.Adj] [NeZero ℓ] in
theorem Labeled.mem (s : Labeled G C f) (i : Fin ℓ) : f i ∈ C := by
  rw [←s.image]
  exact mem_image_of_mem _ (mem_univ _)

theorem Labeled.path (s : Labeled G C f) {b : Book ℓ} {r : List (Path ℓ)}
    {n : Nat} {j : Fin ℓ}
    (good : r.all (valid b n j)) (use : hit r (code (bits G f b))) :
    ∃ L : List V, L.Nodup ∧ L.length = n ∧ L.head? = some (f 0) ∧
      L.getLast? = some (f j) ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ C := by
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp use
  have v := List.all_eq_true.mp good _ hp
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨len,first⟩,last⟩,nd⟩,ch⟩ := v
  refine ⟨p.2.map f,nd.map s.inj,by simpa using len,by simp [first],by simp [last],
    List.isChain_map _ |>.mpr (ch.imp (usable s.edge (eq_of_beq e))),?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact s.mem _

theorem Labeled.row (s : Labeled G C f) {b : Book ℓ} (ok : checked b)
    (dense : (if ℓ = 5 then 8 else 16) ≤ edges G C) :
    row b (code (bits G f b)) (edges G C) := by
  obtain ⟨⟨v,_⟩,e⟩ := (show (covers b = true ∧ genuine b = true) ∧
    search b b.chords.length 0 ℓ = true from by simpa only [checked,Bool.and_eq_true] using ok)
  rw [edgeCount v s.inj s.image s.edge] at dense ⊢
  have h := sound (s:=bits G f b) (r:=[]) (b:=b)
    (by simpa [bits,code,count] using e) (by simpa using dense)
  simpa using h

omit [DecidableRel G.Adj] in
theorem label (s : Rim G S C ℓ) {v : V} (vc : v ∈ C) :
    ∃ f : Fin ℓ → V, Labeled G C f ∧ f 0 = v := by
  obtain ⟨g,gi,gm,ge⟩ := s.cycle
  have onto : univ.image g = C := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact gm _
    · simp [s.card,card_image_of_injective _ gi]
  obtain ⟨i,_,rfl⟩ := mem_image.mp (onto.symm ▸ vc : v ∈ univ.image g)
  let f := fun j => g (i+j)
  have fi : Function.Injective f := fun _ _ e => add_left_cancel (gi e)
  refine ⟨f,⟨fi,?_,?_⟩,by simp [f]⟩
  · apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact gm _
    · simp [s.card,card_image_of_injective _ fi]
  · intro j
    have e := ge (i+j)
    rw [next_eq_add_one s.size,add_assoc] at e
    rw [next_eq_add_one s.size]
    exact e

theorem Labeled.reject (s : Rim G S C ℓ) (lab : Labeled G C f)
    {b : Book ℓ} {r : List (Path ℓ)} {n : Nat} {j : Fin ℓ}
    (good : r.all (valid b n j)) {x y : V} {P : List V}
    (len : P.length+n = ℓ+2) (nd : P.Nodup)
    (ch : P.IsChain G.Adj) (sub : ∀ z ∈ P, z ∈ S \ C)
    (first : P.head? = some x) (last : P.getLast? = some y)
    (xi : G.Adj x (f j)) (y0 : G.Adj y (f 0)) :
    ¬hit r (code (bits G f b)) := by
  intro use
  obtain ⟨L,dl,ll,hl,tl,cl,ml⟩ := lab.path good use
  have p : P ≠ [] := by intro e;simp [e] at first
  have l : L ≠ [] := by intro e;simp [e] at hl
  have nd' : (P++L).Nodup := List.nodup_append.mpr ⟨nd,dl,by
    intro z hz w hw e
    subst w
    exact (mem_sdiff.mp (sub _ hz)).2 (ml _ hw)⟩
  have ch' : (P++L).IsChain G.Adj := List.isChain_append.mpr
    ⟨ch,cl,by simp [last,hl,y0]⟩
  apply s.no
  rw [←len,←ll,←List.length_append]
  refine OddBip.close G nd' ch' ?_ (by rwa [List.head?_append_of_ne_nil _ p])
    (by rwa [List.getLast?_append_of_ne_nil _ l]) xi
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · exact (mem_sdiff.mp (sub _ h)).1
  · exact s.sub (ml _ h)

theorem unique {b : Book ℓ} (ok : checked b)
    (s : Rim G S C ℓ) (dense : (if ℓ = 5 then 8 else 16) ≤ edges G C)
    (x : V) (hx : x ∈ level (S \ C) (d G C) 1)
    (y : V) (hy : y ∈ level (S \ C) (d G C) 0)
    (z : V) (hz : z ∈ S \ C) (zx : G.Adj z x) (zy : G.Adj z y) : x = y := by
  by_contra ne
  obtain ⟨xu,xm⟩ := mem_filter.mp hx
  obtain ⟨yu,ym⟩ := mem_filter.mp hy
  obtain ⟨u,hu⟩ := card_pos.mp ym
  obtain ⟨uc,yu'⟩ := mem_filter.mp hu
  obtain ⟨f,lab,e⟩ := label s uc
  obtain ⟨v,hv,vn⟩ := exists_mem_ne xm u
  obtain ⟨vc,xv⟩ := mem_filter.mp hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp (lab.image.symm ▸ vc : v ∈ univ.image f)
  have nj : ¬j.val = 0 := fun t => vn ((congrArg f (Fin.ext t)).trans e)
  have valid := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).1).2
  have sh := (Bool.and_eq_true _ _ |>.mp
    (List.all_eq_true.mp valid j (List.mem_finRange _))).1
  have r := (Bool.and_eq_true _ _ |>.mp (lab.row ok dense)).1
  have act := List.all_eq_true.mp r j (List.mem_finRange _)
  simp only [Bool.or_eq_true,beq_iff_eq,nj,false_or] at act
  refine lab.reject s (j:=j) sh (P:=[x,z,y]) (by have := s.size;simp;omega)
    (by simp [zx.ne.symm,ne,zy.ne]) (by simp [zx.symm,zy]) ?_ rfl rfl xv
    (by rwa [e]) act
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl <;> assumption

theorem close {b : Book ℓ} (ok : checked b)
    (s : Rim G S C ℓ) (dense : (if ℓ = 5 then 8 else 16) ≤ edges G C)
    (x : V) (xu : x ∈ S \ C)
    (y : V) (hy : y ∈ level (S \ C) (d G C) 0)
    (xy : G.Adj x y) : d G C x ≤ rate ℓ (edges G C) := by
  obtain ⟨yu,ym⟩ := mem_filter.mp hy
  obtain ⟨u,hu⟩ := card_pos.mp ym
  obtain ⟨uc,yu'⟩ := mem_filter.mp hu
  obtain ⟨f,lab,e⟩ := label s uc
  have valid := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).1).2
  have r := (Bool.and_eq_true _ _ |>.mp (lab.row ok dense)).2
  let L := (List.finRange ℓ).filter (fun j => !(hit (b.long j) (code (bits G f b))))
  have cap : L.length ≤ rate ℓ (edges G C) := of_decide_eq_true r
  have sub : N G C x ⊆ L.toFinset.image f := by
    intro v hv
    obtain ⟨vc,xv⟩ := mem_filter.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp (lab.image.symm ▸ vc : v ∈ univ.image f)
    refine mem_image.mpr ⟨j,List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩),rfl⟩
    have lg := (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp valid j (List.mem_finRange _))).2
    have no := lab.reject s (j:=j) lg (P:=[x,y]) (by simp;omega)
      (by simp [xy.ne]) (by simp [xy]) (by
        intro w hw
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl <;> assumption) rfl rfl xv (by rwa [e])
    simpa using no
  exact (card_le_card sub).trans (card_image_le.trans (L.toFinset_card_le.trans cap))

theorem build {b : Book ℓ} (ok : checked b)
    (s : Rim G S C ℓ) (ord : ℓ = 5 ∨ ℓ = 7)
    (dense : (if ℓ = 5 then 8 else 16) ≤ edges G C) :
    ∃ k, Catalogue G S C ℓ k := by
  have max := bound_edges G C
  rw [s.card] at max
  refine ⟨rate ℓ (edges G C),?_,?_,?_,unique ok s dense,close ok s dense⟩
  · unfold rate
    split <;> split <;> omega
  · intro eq
    rw [rate,if_pos eq]
    split <;> omega
  · rcases ord with rfl|rfl
    · change edges G C ≤ 10 at max
      simp only [rate,Ordinary.allowance,if_true]
      split <;> split <;> omega
    · change edges G C ≤ 21 at max
      simp only [rate,Ordinary.allowance,if_neg (by decide : ¬ (7:Nat)=5)]
      split <;> split <;> omega

#print axioms Erdos556.Nine.Gap.Chords.build
end Chords
end Erdos556.Nine.Gap
