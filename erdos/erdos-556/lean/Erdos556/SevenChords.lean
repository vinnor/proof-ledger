import Erdos556.SevenNearHamilton

/-! Chord rigidity at equality. In an n-ring two advances of lengths
a and b, separated by zero or one ordinary steps, give a seven-cycle
when a+b+5=n. Equality in the resulting two translate bounds forces an
entire distance class. -/
namespace Erdos556.SevenExtremal
open Finset SimpleGraph Six Levels EvenCore
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : Nat} [NeZero n] {S : Finset V} {v : Fin n → V}

structure Round (G : SimpleGraph V) (S : Finset V) (v : Fin n → V) : Prop where
  size : #S=n
  vi : Function.Injective v
  mem : ∀ i, v i ∈ S
  step : ∀ i, G.Adj (v i) (v (next i))
  avoid : ¬ Occurs G S 7

namespace Round
variable (h : Round G S v)

def chords (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin n → V) (r : Nat) :=
  univ.filter fun i => G.Adj (v i) (v (i+Fin.ofNat n r))

def val (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin n → V) (r : Nat) := #(chords G v r)

include h

theorem total : (∑ r ∈ range n, val G v r) = 2*edges G S := by
  have row (x : V) (i : Fin n) :
      (∑ r ∈ range n, if G.Adj x (v (i+Fin.ofNat n r)) then 1 else 0) = d G S x := by
    let p := fun r => v (i+Fin.ofNat n r)
    have pi : Set.InjOn p (range n) := by
      intro a ha b hb e
      have z := congrArg Fin.val (add_left_cancel (h.vi e))
      simpa [Fin.val_ofNat,Nat.mod_eq_of_lt (mem_range.mp ha),
        Nat.mod_eq_of_lt (mem_range.mp hb)] using z
    have eq : (range n).image p = S := eq_of_subset_of_card_le
      (fun _ hm => by obtain ⟨j,_,rfl⟩ := mem_image.mp hm;exact h.mem _)
      (by rw [card_image_of_injOn pi,card_range,h.size])
    unfold d N
    rw [card_filter,← eq,sum_image pi]
  have eq : univ.image v = S := eq_of_subset_of_card_le
    (fun _ hm => by obtain ⟨j,_,rfl⟩ := mem_image.mp hm;exact h.mem _)
    (by rw [card_image_of_injective _ h.vi,card_univ,Fintype.card_fin,h.size])
  simp only [val,chords,card_filter]
  rw [sum_comm]
  simp_rw [row]
  rw [← sum_image (f:=d G S) h.vi.injOn,eq,hand]

omit h [DecidableEq V] in
theorem rev (a b : Nat) (sum : a+b=n) : val G v a=val G v b := by
  let perm := Equiv.addRight (Fin.ofNat n a)
  let f := fun i => if G.Adj (v i) (v (i+Fin.ofNat n b)) then (1 : Nat) else 0
  simp only [val,chords,card_filter]
  rw [← Equiv.sum_comp perm f]
  refine sum_congr rfl fun i _ => ?_
  change _ = if G.Adj (v (i+Fin.ofNat n a)) (v (i+Fin.ofNat n a+Fin.ofNat n b)) then (1 : Nat) else 0
  rw [add_assoc,← ofAdd,sum]
  simp [SimpleGraph.adj_comm]

omit [DecidableEq V] in
theorem first (hn : 2 ≤ n) : val G v 0=0 ∧ val G v 1=n := by
  have all (i : Fin n) : G.Adj (v i) (v (i+Fin.ofNat n 1)) := by
    have e := h.step i
    rw [next_eq_add_one hn] at e
    exact e
  constructor
  · simp [val,chords]
  unfold val chords
  rw [filter_true_of_mem (fun i _ => all i),card_univ,Fintype.card_fin]

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem conflict {a b : Nat} (pa : 0<a) (pb : 0<b) (sum : a+b+5=n)
    (i : Fin n) {t : Nat} (st : t ≤ 1) (e : G.Adj (v i) (v (i+Fin.ofNat n a)))
    (f : G.Adj (v (i+Fin.ofNat n (a+t))) (v (i+Fin.ofNat n (a+t)+Fin.ofNat n b))) :
    False := by
  let p := fun r => v (i+Fin.ofNat n r)
  have path (r) : G.Adj (p r) (p (r+1)) := by
    have q := h.step (i+Fin.ofNat n r)
    rw [next_eq_add_one (by omega),add_assoc,← ofSucc (by omega)] at q
    exact q
  let q := fun j : Nat => if j=0 then 0 else if j ≤ t+1 then a+j-1 else a+b+j-2
  have bound (j) (hj : j<7) : q j<n := by unfold q;split_ifs <;> omega
  rw [add_assoc,← ofAdd] at f
  apply h.avoid
  refine occurs_nat G (w:=fun j => p (q j)) (fun _ _ => h.mem _) ?_ ?_ ?_
  · intro r s hr hs eq
    have z := congrArg Fin.val (add_left_cancel (h.vi eq))
    rw [Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt (bound r hr),
      Nat.mod_eq_of_lt (bound s hs)] at z
    unfold q at z;split_ifs at z <;> omega
  · intro j _
    by_cases z : j=0
    · subst j
      rw [show q 0=0 by simp [q],show q (0+1)=a by unfold q;split_ifs <;> (first | contradiction | omega),
        show p 0=v i by simp [p]]
      exact e
    by_cases y : j=t+1
    · rw [show q j=a+t by unfold q;split_ifs <;> (first | contradiction | omega),
        show q (j+1)=a+t+b by unfold q;split_ifs <;> (first | contradiction | omega)]
      exact f
    rw [show q (j+1)=q j+1 by unfold q;split_ifs <;> (first | contradiction | omega)]
    exact path _
  · change G.Adj (p (q 6)) (p (q 0))
    have z := path (q 6)
    rw [show q 6+1=n by unfold q;split_ifs <;> (first | contradiction | omega)] at z
    simpa [p,q] using z

omit [DecidableEq V] in
theorem clash {a b : Nat} (pa : 0<a) (pb : 0<b) (sum : a+b+5=n) :
    val G v a + val G v b ≤ n ∧
    (val G v a + val G v b = n → val G v a = 0 ∨ val G v a = n) := by
  let A := chords G v a
  let B := chords G v b
  let f := fun (t : Nat) (i : Fin n) => i+Fin.ofNat n (a+t)
  have sub (t) (ht : t≤1) : A.image (f t) ⊆ univ \ B := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun e => h.conflict pa pb sum i ht
      (mem_filter.mp hi).2 (mem_filter.mp e).2⟩
  have bc : #B ≤ n := by simpa using card_le_univ B
  have cnt : #(univ \ B)=n-#B := by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have count (t) : #(A.image (f t))=#A :=
    card_image_of_injective _ fun _ _ e => add_right_cancel e
  change #A + #B ≤ n ∧ (#A + #B = n → #A=0 ∨ #A=n)
  constructor
  · have z := card_le_card (sub 0 (by decide))
    rw [count,cnt] at z;omega
  intro e
  have full := eq_of_subset_of_card_le (sub 0 (by decide)) (by rw [count,cnt];omega)
  have shift (i) (hi : i ∈ A) : i+1 ∈ A := by
    have y := sub 1 le_rfl (mem_image_of_mem _ hi)
    rw [← full] at y
    obtain ⟨j,hj,eq⟩ := mem_image.mp y
    unfold f at eq
    rw [Nat.add_zero,ofSucc (by omega),← add_assoc,add_right_comm i] at eq
    rwa [← add_right_cancel eq]
  by_cases z : #A=0
  · exact .inl z
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
  have along (r : Nat) : i+Fin.ofNat n r ∈ A := by
    induction r with
    | zero => simpa using hi
    | succ r ih => rw [ofSucc (by omega),← add_assoc];exact shift _ ih
  have all : A=univ := eq_univ_of_forall fun j => by
    have f : Fin.ofNat n (j-i).val=j-i := by
      apply Fin.ext;rw [Fin.val_ofNat,Nat.mod_eq_of_lt (j-i).isLt]
    simpa [f] using along (j-i).val
  right;rw [all,card_univ,Fintype.card_fin]

omit h [DecidableEq V] in
theorem val_le (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin n → V) (a : Nat) :
    val G v a ≤ n := by simpa [val] using card_le_univ (chords G v a)

omit h [DecidableEq V] in
theorem full {r : Nat} (e : val G v r = n) (i : Fin n) :
    G.Adj (v i) (v (i+Fin.ofNat n r)) := by
  have eq : chords G v r = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];exact e.ge)
  have m : i ∈ chords G v r := by rw [eq];exact mem_univ _
  exact (mem_filter.mp m).2

omit h [DecidableEq V] in
theorem empty {r : Nat} (e : val G v r = 0) (i : Fin n) :
    ¬G.Adj (v i) (v (i+Fin.ofNat n r)) := by
  intro adj
  have pos : 0 < val G v r := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,adj⟩⟩
  omega

omit [DecidableEq V] in
theorem witness {r : Nat} (hn : 2 ≤ n)
    (w : Fin 7 → Fin n) (inj : ∀ i j, w i=w j → i=j)
    (walk : ∀ i, w (next i)=w i+1 ∨ w (next i)=w i+Fin.ofNat n r ∨
      w i=w (next i)+1 ∨ w i=w (next i)+Fin.ofNat n r) : val G v r ≠ n := by
  intro eq
  have unit (j : Fin n) : G.Adj (v j) (v (j+1)) := by
    rw [← next_eq_add_one hn]
    exact h.step j
  apply h.avoid
  refine ⟨fun i => v (w i),fun _ _ e => inj _ _ (h.vi e),fun _ => h.mem _,?_⟩
  intro i
  change G.Adj (v (w i)) (v (w (next i)))
  rcases walk i with e|e|e|e
  · rw [e];exact unit _
  · rw [e];exact full eq _
  · rw [e];exact (unit _).symm
  · rw [e];exact (full eq _).symm
end Round

open Round

theorem tenEq {v : Fin 10 → V} (h : Round G S v) (dense : 25 ≤ edges G S) :
    val G v 2=0 ∧ val G v 3=10 ∧ val G v 4=0 ∧ val G v 5=10 := by
  have t := h.total
  simp only [show 10=Nat.succ 9 from rfl,sum_range_succ,sum_range_zero,Nat.zero_add] at t
  have f := h.first (by decide)
  have x := h.clash (a:=2) (b:=3) (by decide) (by decide) (by decide)
  have y := h.clash (a:=1) (b:=4) (by decide) (by decide) (by decide)
  have z := val_le G v 5
  have no := h.witness (r:=2) (by decide)
    (fun i => ([0,2,4,6,7,8,9] : List (Fin 10)).get ⟨i.val,i.isLt⟩)
    (by decide +kernel) (by decide +kernel)
  have a := rev (G:=G) (v:=v) 1 9 (by decide)
  have b := rev (G:=G) (v:=v) 2 8 (by decide)
  have c := rev (G:=G) (v:=v) 3 7 (by decide)
  have d' := rev (G:=G) (v:=v) 4 6 (by decide)
  omega

theorem elevenGap {v : Fin 11 → V} (h : Round G S v) : edges G S ≤ 27 := by
  have t := h.total
  simp only [show 11=Nat.succ 10 from rfl,sum_range_succ,sum_range_zero,Nat.zero_add] at t
  have f := h.first (by decide)
  have x := h.clash (a:=2) (b:=4) (by decide) (by decide) (by decide)
  have y := h.clash (a:=1) (b:=5) (by decide) (by decide) (by decide)
  have z := h.clash (a:=3) (b:=3) (by decide) (by decide) (by decide)
  have a := rev (G:=G) (v:=v) 1 10 (by decide)
  have b := rev (G:=G) (v:=v) 2 9 (by decide)
  have c := rev (G:=G) (v:=v) 3 8 (by decide)
  have d' := rev (G:=G) (v:=v) 4 7 (by decide)
  have e := rev (G:=G) (v:=v) 5 6 (by decide)
  omega

theorem twelveEq {v : Fin 12 → V} (h : Round G S v) (dense : 36 ≤ edges G S) :
    val G v 2=0 ∧ val G v 3=12 ∧ val G v 4=0 ∧ val G v 5=12 ∧ val G v 6=0 := by
  have t := h.total
  simp only [show 12=Nat.succ 11 from rfl,sum_range_succ,sum_range_zero,Nat.zero_add] at t
  have f := h.first (by decide)
  have x := h.clash (a:=2) (b:=5) (by decide) (by decide) (by decide)
  have y := h.clash (a:=1) (b:=6) (by decide) (by decide) (by decide)
  have z := h.clash (a:=4) (b:=3) (by decide) (by decide) (by decide)
  have no := h.witness (r:=2) (by decide)
    (fun i => ([0,2,4,6,8,10,11] : List (Fin 12)).get ⟨i.val,i.isLt⟩)
    (by decide +kernel) (by decide +kernel)
  have no' := h.witness (r:=4) (by decide)
    (fun i => ([0,4,8,9,10,2,1] : List (Fin 12)).get ⟨i.val,i.isLt⟩)
    (by decide +kernel) (by decide +kernel)
  have a := rev (G:=G) (v:=v) 1 11 (by decide)
  have b := rev (G:=G) (v:=v) 2 10 (by decide)
  have c := rev (G:=G) (v:=v) 3 9 (by decide)
  have d' := rev (G:=G) (v:=v) 4 8 (by decide)
  have e := rev (G:=G) (v:=v) 5 7 (by decide)
  omega

def CompleteSides (G : SimpleGraph V) (S : Finset V) :=
  ∃ f : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ f x ≠ f y

omit [DecidableEq V] in
theorem Round.colour (h : Round G S v) (even : n%2=0)
    (classify : ∀ r<n, val G v r = if r%2=0 then 0 else n) :
    CompleteSides G S := by
  classical
  have eq : univ.image v = S := eq_of_subset_of_card_le
    (fun _ hx => by obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact h.mem _)
    (by rw [card_image_of_injective _ h.vi,card_univ,Fintype.card_fin,h.size])
  let f := fun x => if e : ∃ i, v i=x then decide (e.choose.val%2=1) else false
  have law (i) : f (v i) = decide (i.val%2=1) := by
    have e : ∃ j, v j=v i := ⟨i,rfl⟩
    simp only [f,dif_pos e,h.vi e.choose_spec]
  refine ⟨f,?_⟩
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp (eq.symm ▸ hx)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (eq.symm ▸ hy)
  rw [law,law]
  let r := (j-i).val
  have hr : r<n := (j-i).isLt
  have add : i+Fin.ofNat n r=j := by
    have e : Fin.ofNat n r=j-i := Fin.ext ((Fin.val_ofNat ..).trans (Nat.mod_eq_of_lt hr))
    rw [e,add_sub_cancel]
  have raw := congrArg Fin.val add
  rw [Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt hr] at raw
  have sum : i.val+r=j.val ∨ i.val+r=j.val+n := by
    by_cases sm : i.val+r<n
    · rw [Nat.mod_eq_of_lt sm] at raw;omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at raw
    omega
  have c := classify r hr
  split at c
  · have bad := Round.empty c i
    rw [add] at bad
    simp [bad,ne_eq,decide_eq_decide]
    have hm : i.val%2=j.val%2 := by omega
    rw [hm]
  · have a := Round.full c i
    rw [add] at a
    simp [a,ne_eq,decide_eq_decide]
    have hm : i.val%2≠j.val%2 := by omega
    intro e;exact hm (by omega)

theorem tenSides (size : #S=10) (ring : Occurs G S 10)
    (avoid : ¬ Occurs G S 7) (dense : 25 ≤ edges G S) : CompleteSides G S := by
  obtain ⟨v,vi,vm,va⟩ := ring
  have h : Round G S v := ⟨size,vi,vm,va,avoid⟩
  obtain ⟨e2,e3,e4,e5⟩ := tenEq h dense
  obtain ⟨e0,e1⟩ := h.first (by decide)
  have e9 := (rev (G:=G) (v:=v) 9 1 (by decide)).trans e1
  have e8 := (rev (G:=G) (v:=v) 8 2 (by decide)).trans e2
  have e7 := (rev (G:=G) (v:=v) 7 3 (by decide)).trans e3
  have e6 := (rev (G:=G) (v:=v) 6 4 (by decide)).trans e4
  apply h.colour (by decide)
  intro r hr
  have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem twelveSides (size : #S=12) (ring : Occurs G S 12)
    (avoid : ¬ Occurs G S 7) (dense : 36 ≤ edges G S) : CompleteSides G S := by
  obtain ⟨v,vi,vm,va⟩ := ring
  have h : Round G S v := ⟨size,vi,vm,va,avoid⟩
  obtain ⟨e2,e3,e4,e5,e6⟩ := twelveEq h dense
  obtain ⟨e0,e1⟩ := h.first (by decide)
  have e11 := (rev (G:=G) (v:=v) 11 1 (by decide)).trans e1
  have e10 := (rev (G:=G) (v:=v) 10 2 (by decide)).trans e2
  have e9 := (rev (G:=G) (v:=v) 9 3 (by decide)).trans e3
  have e8 := (rev (G:=G) (v:=v) 8 4 (by decide)).trans e4
  have e7 := (rev (G:=G) (v:=v) 7 5 (by decide)).trans e5
  apply h.colour (by decide)
  intro r hr
  have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨
      r=10 ∨ r=11 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

end Erdos556.SevenExtremal
#print axioms Erdos556.SevenExtremal.tenSides
#print axioms Erdos556.SevenExtremal.elevenGap
#print axioms Erdos556.SevenExtremal.twelveSides
