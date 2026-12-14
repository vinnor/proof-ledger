import Erdos556.OddTeenGrowth
import Erdos556.OddGain
import Erdos556.OddPanFinish
import Erdos556.OddTeenSeed
import Erdos556.OddParity

/-! Odd Ramsey bound down to n = 25.

First we establish a standalone parity lift for cycles through an apex.
The main proof instead uses a short-ear estimate, a quadratic charge for
recursive deletions and the three-layer bipartite growth estimate. -/
namespace Erdos556.OddTwelve
open Finset SimpleGraph Six Levels OddGeneral OddFinite OddEar OddLower EvenCore
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}

section Lift
variable [NeZero l] {f : Fin l → V} {s : V → Bool}

/- The zero-th vertex is the apex; positions 1 through l−1 alternate. -/
omit [DecidableRel G.Adj] in
theorem sides (hl : 3 ≤ l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) (a : f 0 = x)
    (bip : ∀ u ∈ S.erase x, ∀ w ∈ S.erase x, G.Adj u w → s u ≠ s w)
    (j : Fin l) (nz : j.val ≠ 0) :
    s (f j) = if j.val%2 = 1 then s (f 1) else !s (f 1) := by
  let h := fun i => s (f (Fin.ofNat l (i+1)))
  have step (i : ℕ) (hi : i+1 < l-1) : h i ≠ h (i+1) := by
    have away (z : ℕ) (lo : 1 ≤ z) (up : z < l) : f (Fin.ofNat l z) ∈ S.erase x := by
      refine mem_erase.mpr ⟨?_,sub (fm _)⟩
      intro e
      have eq := congrArg Fin.val (fi (e.trans a.symm))
      change z%l = 0 at eq
      rw [Nat.mod_eq_of_lt up] at eq;omega
    apply bip _ (away _ (by omega) (by omega)) _ (away _ (by omega) (by omega))
    have e := fe (Fin.ofNat l (i+1))
    rw [next_eq_add_one (by omega),← ofSucc (by omega)] at e
    exact e
  have w := Core.alternating_values h step (j.val-1) (by omega)
  have j0 : Fin.ofNat l j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  unfold h at w
  rw [Nat.sub_add_cancel (show 1 ≤ j.val by omega),j0] at w
  change s (f j) = if (j.val-1)%2=0 then s (f 1) else !s (f 1) at w
  simpa only [show (j.val-1)%2=0 ↔ j.val%2=1 by omega] using w

omit [DecidableRel G.Adj] in
theorem orient (hl : 3 ≤ l) (odd : l%2 = 1) (sub : C ⊆ S)
    (cycle : Occurs G C l) (xc : x ∈ C) (hC : #C = l)
    (bip : ∀ u ∈ S.erase x, ∀ w ∈ S.erase x, G.Adj u w → s u ≠ s w)
    (b : Bool) : ∃ f : Fin l → V, Function.Injective f ∧ (∀ i, f i ∈ C) ∧
      (∀ i, G.Adj (f i) (f (next i))) ∧ f 0 = x ∧ s (f 1) = b := by
  obtain ⟨g,gi,gm,ge⟩ := cycle
  have cover : univ.image g = C := by
    apply eq_of_subset_of_card_le (fun u hu => by obtain ⟨i,_,rfl⟩ := mem_image.mp hu; exact gm _)
    simp [card_image_of_injective _ gi,hC]
  obtain ⟨u,_,ax⟩ := mem_image.mp (show x ∈ univ.image g by rw [cover];exact xc)
  let f := fun j => g (u+j)
  have fi : Function.Injective f := fun _ _ e => add_left_cancel (gi e)
  have fm (i) : f i ∈ C := gm _
  have fe (i) : G.Adj (f i) (f (next i)) := by
    simpa [f,next_eq_add_one (n:=l) (by omega),add_assoc] using ge (u+i)
  have a : f 0 = x := by simp [f,ax]
  by_cases ok : s (f 1) = b
  · exact ⟨f,fi,fm,fe,a,ok⟩
  refine ⟨fun j => f (-j),fun _ _ e => neg_injective (fi e),fun _ => fm _,?_,by simpa,?_⟩
  · intro i
    have t := (fe (-(next i))).symm
    have eq : next (-(next i)) = -i := by
      rw [next_eq_add_one (by omega),next_eq_add_one (by omega)]
      simp
    rw [eq] at t;exact t
  have val : (-1 : Fin l).val = l-1 := by
    have h : next (-1 : Fin l) = 0 := by rw [next_eq_add_one (by omega)];simp
    by_contra! bad
    have hi := next_val_of_lt (i:=(-1 : Fin l)) (by omega)
    rw [h] at hi;simp at hi
  have st := sides hl sub fi fm fe a bip (-1 : Fin l) (by omega)
  rw [st,if_neg (by omega)]
  cases h : s (f 1) <;> cases b <;> simp_all

def lift (i : ℕ) (j : Fin l) := if j.val = 0 ∧ i%2=1 then l else j.val

theorem residue (i : ℕ) (j : Fin l) : Fin.ofNat l (lift i j) = j := by
  apply Fin.ext
  change lift i j % l = j.val
  unfold lift;split
  · rename_i z;rw [z.1,Nat.mod_self]
  exact Nat.mod_eq_of_lt j.isLt

/-- Orient the odd cycle to match the first exterior vertex. All
lifted positions have one parity, and no two are equal. -/
theorem parityWindow (hl : 3 ≤ l) (odd : l%2=1) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬Occurs G S (l+2))
    (xc : x ∈ C)
    (bip : ∀ u ∈ S.erase x, ∀ w ∈ S.erase x, G.Adj u w → s u ≠ s w)
    (n : p ≤ l+1)
    (vm : ∀ i, i < p → v i ∈ S \ C)
    (vi : ∀ i j, i < p → j < p → v i = v j → i = j)
    (ve : ∀ i, i+1 < p → G.Adj (v i) (v (i+1))) :
    2 * (∑ i ∈ range p, d G C (v i)) ≤ l+p := by
  obtain ⟨f,fi,fm,fe,a,start⟩ := orient hl odd sub cycle xc hC bip (s (v 0))
  have away (i : ℕ) (hi : i < p) : v i ∈ S.erase x :=
    mem_erase.mpr ⟨fun h => (mem_sdiff.mp (vm i hi)).2 (h.symm ▸ xc),(mem_sdiff.mp (vm i hi)).1⟩
  have step (i : ℕ) (hi : i+1 < p) : s (v i) ≠ s (v (i+1)) :=
    bip _ (away _ (by omega)) _ (away _ hi) (ve i hi)
  have par (i : ℕ) (hi : i < p) (j : Fin l) (edge : G.Adj (v i) (f j)) :
      lift i j % 2 = i%2 := by
    unfold lift
    by_cases z : j.val = 0
    · split <;> omega
    have nz : f j ≠ x := fun e => z (congrArg Fin.val (fi (e.trans a.symm)))
    have no := bip _ (away i hi) _ (mem_erase.mpr ⟨nz,fm j |> sub⟩) edge
    have q := sides hl sub fi fm fe a bip j z
    rw [start] at q
    have w := Core.alternating_values (fun i => s (v i)) step i hi
    rw [if_neg (by omega)]
    split_ifs at w q <;> first | omega | exact False.elim (no (w.trans q.symm))
  let A := ((range p) ×ˢ (univ : Finset (Fin l))).filter
    fun z => G.Adj (v z.1) (f z.2)
  have card : #A = ∑ i ∈ range p, d G C (v i) := by
    unfold A
    rw [card_filter,sum_product]
    apply sum_congr rfl
    intro i _
    simpa using (row G hC fi fm (v i) 0).symm
  let h := fun q : ℕ × Fin l => (lift q.1 q.2+p-1-q.1)/2
  have info (i : ℕ) (j : Fin l) (mem : (i,j) ∈ A) :
      i < p ∧ G.Adj (v i) (f j) ∧ lift i j % 2 = i%2 ∧ lift i j ≤ l := by
    obtain ⟨m,e⟩ := mem_filter.mp mem
    have ip : i < p := mem_range.mp (mem_product.mp m).1
    exact ⟨ip,e,par _ ip _ e,by unfold lift;split <;>omega⟩
  have bad {i t : ℕ} {j w : Fin l} (low : i < t) (hi : t < p)
      (e : lift t w = lift i j + (t-i)) (a1 : G.Adj (v i) (f j))
      (a2 : G.Adj (v t) (f w)) : False := by
    have eq : w = j + Fin.ofNat l (t-i) := by
      calc
        w = Fin.ofNat l (lift t w) := (residue t w).symm
        _ = j + Fin.ofNat l (t-i) := by rw [e,ofAdd,residue]
    apply avoid
    apply detour G (by omega) sub fi fm fe (x:=fun z => v (i+z)) (q:=t-i)
      (by omega) (by omega) _ _ _ (a:=j)
    · simpa using a1
    · rw [show i+(t-i)=t by omega,← eq];exact a2
    · intro z hz;exact vm _ (by omega)
    · intro y z hy hz e; exact Nat.add_left_cancel (vi _ _ (by omega) (by omega) e)
    · intro y hy;exact ve _ (by omega)
  have cap : #A ≤ #(range ((l+p)/2)) := by
    apply card_le_card_of_injOn h
    · rintro ⟨i,j⟩ u
      obtain ⟨ip,_,o,m⟩ := info i j u
      change h (i,j) ∈ range _
      rw [mem_range]
      change (lift i j+p-1-i)/2 < (l+p)/2
      omega
    rintro ⟨i,j⟩ u ⟨t,w⟩ d eq
    obtain ⟨ip,a1,o,m⟩ := info i j u
    obtain ⟨tp,a2,oo,mm⟩ := info t w d
    change (lift i j+p-1-i)/2 = (lift t w+p-1-t)/2 at eq
    rcases lt_trichotomy i t with g|g|g
    · exact False.elim (bad g tp (by omega) a1 a2)
    · subst t
      have f : lift i j = lift i w := by omega
      have e := congrArg (Fin.ofNat l) f
      rw [residue,residue] at e
      rw [e]
    exact False.elim (bad g ip (by omega) a2 a1)
  rw [card_range,card] at cap
  omega
end Lift

open PPDC.Dual

def endBonus (a : ℕ) : ℕ := if a = 0 then 1 else 0

section Pricing
variable {A : Type}

def part (a b : ℕ) := 2*(a-1) + if 0 < a ∧ 0 < b then 1 else 0

def prices (w : A → ℕ) : Price A where
  b x := ↑(2*(w x-1)+1 : ℕ)
  e x y := ↑(part (w x) (w y) + part (w y) (w x))
  symm x y := by rw [Nat.add_comm]

theorem pieces {a b : ℕ} (h : 2 ≤ a+b) :
    part a b + part b a + 2 = 2*a+2*b := by unfold part;split_ifs <;> omega

def plus (w : A → ℕ) (o : Option A) : ℕ := o.elim 0 (fun x => endBonus (w x))

theorem pathPrice (w : A → ℕ) (p : List A)
    (h : p.IsChain (fun x y => 2 ≤ w x + w y)) :
    value (prices w) p + 2 * p.length =
      4*((p.map w).sum : ℤ) + 2*plus w p.head? + 2*plus w p.getLast? := by
  induction p with
  | nil => simp [value,links,term,plus]
  | cons a p ih =>
    cases p with
    | nil =>
      simp only [value,links,term,plus,prices,List.head?_cons,List.head?_nil,
        List.getLast?_singleton,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Option.elim_some,Option.elim_none,endBonus]
      split <;> omega
    | cons b p =>
      specialize ih h.tail
      have e : 2 ≤ w a + w b := (List.isChain_cons.mp h).1 b rfl
      have q := pieces e
      unfold value at ih ⊢
      rw [links]
      simp only [List.head?_cons,List.getLast?_cons_cons,term,prices,plus,Option.elim_some,
        List.map_cons,List.sum_cons,List.length_cons,endBonus] at ih ⊢
      split_ifs at * <;> omega

theorem trimOne (w : ℕ → ℕ) (z : ℕ)
    (h : ∀ i q, i+q ≤ z → 2*(∑ j ∈ range q, w (i+j)) ≤ l+q) :
    2*(∑ j ∈ range z, w j) + endBonus (w 0) ≤ l+z + (if z = 0 then 1 else 0) := by
  have a := h 0 z (by omega)
  simp only [zero_add] at a
  cases z with
  | zero => simp [endBonus];split <;> omega
  | succ n =>
    have b := h 1 n (by omega)
    simp only [Nat.add_comm 1] at b
    rw [sum_range_succ'] at a ⊢
    unfold endBonus
    split_ifs <;> omega

theorem trimBoth (w : ℕ → ℕ) (z : ℕ) (hl : 3 ≤ l)
    (h : ∀ i q, i+q ≤ z+1 → 2*(∑ j ∈ range q, w (i+j)) ≤ l+q) :
    2*(∑ j ∈ range (z+1), w j) + endBonus (w 0) + endBonus (w z) ≤ l+z+1 := by
  have a := trimOne w (z+1) h
  have b := trimOne (l:=l) w z (fun i q le => h i q (by omega))
  rw [sum_range_succ] at a ⊢
  by_cases n : z=0
  · subst z;simp only [sum_range_zero,endBonus] at *;split_ifs at * <;> omega
  unfold endBonus at *
  split_ifs at * <;> omega
end Pricing

theorem priceCap (hl : 3 ≤ l) (odd : l%2=1) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬Occurs G S (l+2))
    (xc : x ∈ C) {s : V → Bool}
    (bip : ∀ u ∈ S.erase x, ∀ w ∈ S.erase x, G.Adj u w → s u ≠ s w) :
    capped (prices (fun i : ↥(S \ C) => d G C i.val))
      ((retained G (d G C)).induce (↑(S \ C) : Set V)) (2 * (l : ℤ)) := by
  intro p nd ch
  let _ : NeZero l := ⟨by omega⟩
  by_cases hp : p = []
  · simp [hp,value,term,links]
  let y := fun i : ℕ => p[i]?.getD (p.head hp)
  have hy (i : ℕ) (h : i < p.length) : y i = p[i] := by
    simp [y, List.getElem?_eq_getElem h]
  let f := fun i => d G C (y i).val
  have step (i : ℕ) (h : i+1 < p.length) :
      G.Adj (y i).val (y (i+1)).val ∧ 2 ≤ f i + f (i+1) := by
    unfold f; rw [hy _ (by omega), hy _ h]
    exact ch.getElem i h
  have bound (s r : ℕ) (sr : s+r ≤ p.length) (len : r ≤ l+1) :
      (∑ i ∈ range r, f (s+i)) ≤ l := by
    refine window G (by omega) hC sub cycle avoid (x:=fun i => (y (s+i)).val) len
      (fun i _ => (y (s+i)).property) ?_ (fun i hi => (step (s+i) (by omega)).1)
    intro i j hi hj eq
    have e : y (s+i) = y (s+j) := Subtype.ext eq
    rw [hy _ (by omega),hy _ (by omega)] at e
    exact Nat.add_left_cancel (nd.getElem_inj_iff.mp e)
  have len : p.length ≤ l+1 := by
    by_contra h
    have z (s : ℕ) (hs : s ≤ 1) : f (s+0) = 0 :=
      zero_first (fun i => f (s+i)) (bound s (l+1) (by omega) le_rfl)
        (fun i hi => (step (s+i) (by omega)).2)
    have a : f 0 = 0 := z 0 (by decide)
    have b : f 1 = 0 := z 1 (by decide)
    have c : 2 ≤ f 0 + f 1 := (step 0 (by omega)).2
    omega
  let w := fun i : ↥(S \ C) => d G C i.val
  have par (i q : ℕ) (le : i+q ≤ p.length) :
      2*(∑ j ∈ range q, f (i+j)) ≤ l+q := by
    apply parityWindow (v:=fun j => (y (i+j)).val) hl odd hC sub cycle avoid xc bip
      (by omega) (fun j _ => (y (i+j)).property)
    · intro a b ha hb eq
      have e : y (i+a) = y (i+b) := Subtype.ext eq
      rw [hy _ (by omega),hy _ (by omega)] at e
      exact Nat.add_left_cancel (nd.getElem_inj_iff.mp e)
    · intro j hj; exact (step _ (by omega)).1
  have total := pathPrice w p (ch.imp (fun _ _ e => e.2))
  have h := sum_list p w y hy
  change (p.map w).sum = ∑ i ∈ range p.length, f i at h
  rw [h] at total
  have start : plus w p.head? = endBonus (f 0) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (List.length_pos_iff.mpr hp)]
    unfold f;rw [hy _ (List.length_pos_iff.mpr hp)];rfl
  have stop : plus w p.getLast? = endBonus (f (p.length-1)) := by
    have le : p.length-1 < p.length := by have := List.length_pos_iff.mpr hp;omega
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem le]
    unfold f;rw [hy _ le];rfl
  rw [start,stop] at total
  have eq : p.length-1+1 = p.length := by have := List.length_pos_iff.mpr hp;omega
  have z := trimBoth f (p.length-1) hl (by rw [eq];exact par)
  rw [eq] at z
  change value (prices w) p ≤ _
  omega

def vertex (a : ℕ) := 2*(a-1)+1

section Scores
variable {A : Type} [Fintype A]

theorem scorePrices (H : SimpleGraph A) [DecidableRel H.Adj] (w : A → ℕ) :
    score (prices w) H =
      2 * ((∑ i, (vertex (w i) + ∑ j, if H.Adj i j then part (w i) (w j) else 0)) : ℕ) := by
  have sym : (∑ i, ∑ j, if H.Adj i j then (part (w j) (w i) : ℤ) else 0) =
      (∑ i, ∑ j, if H.Adj i j then (part (w i) (w j) : ℤ) else 0) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => if_congr (H.adj_comm j i) rfl rfl
  have split (i j : A) :
      (if H.Adj i j then (prices w).e i j else 0) =
      (if H.Adj i j then (part (w i) (w j) : ℤ) else 0) +
      (if H.Adj i j then (part (w j) (w i) : ℤ) else 0) := by split <;> simp [prices]
  unfold score
  simp only [split,sum_add_distrib,sym]
  have h : ∀ x, (prices w).b x = (vertex (w x) : ℤ) := fun _ => rfl
  simp only [h,← mul_sum,Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  omega
end Scores

def bill (G : SimpleGraph V) [DecidableRel G.Adj] (U C : Finset V) (u : V) :=
  vertex (d G C u) + ∑ z ∈ U, if G.Adj u z then part (d G C u) (d G C z) else 0

theorem parityCharge (hl : 3 ≤ l) (odd : l%2=1) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬Occurs G S (l+2))
    (xc : x ∈ C) {s : V → Bool}
    (bip : ∀ u ∈ S.erase x, ∀ w ∈ S.erase x, G.Adj u w → s u ≠ s w) :
    (∑ u ∈ S \ C, bill G (S \ C) C u) ≤ l * #(S \ C) := by
  let U := S \ C
  let w := fun i : ↥U => d G C i.val
  let H : SimpleGraph ↥U := (retained G (d G C)).induce (U : Set V)
  have cap := dual_bound (prices w) H _ (priceCap hl odd hC sub cycle avoid xc bip)
  rw [scorePrices,Fintype.card_coe] at cap
  have rows (i : ↥U) :
      vertex (w i) + (∑ j, if H.Adj i j then part (w i) (w j) else 0) = bill G U C i := by
    unfold bill
    rw [← sum_coe_sort U (fun z => if G.Adj i.val z then part (d G C i.val) (d G C z) else 0)]
    apply congrArg (vertex (w i) + ·)
    apply sum_congr rfl
    intro j _
    have e : H.Adj i j ↔ G.Adj i.val j.val ∧ 2 ≤ w i + w j := Iff.rfl
    change (if H.Adj i j then part (w i) (w j) else 0) =
      (if G.Adj i.val j.val then part (w i) (w j) else 0)
    rw [if_congr e rfl rfl]
    by_cases h : G.Adj i.val j.val
    · simp only [h,true_and,if_true]; unfold part;split_ifs <;> omega
    · simp [h]
  have sumRows := sum_congr (s₁:=univ) rfl (fun i _ => rows i)
  rw [sumRows] at cap
  rw [sum_coe_sort U (bill G U C),mul_assoc,← Nat.cast_mul] at cap
  unfold U at *
  omega

theorem localPay {a u Z : ℕ} (small : a ≤ k+1) (pos : 0 < a) :
    2*(k+1)*a ≤ 2*(a-1)*(u+1)+1+(u-Z)+(k+1+min k Z) + 2*(k+1)*(k-u) := by
  have h := Nat.mul_le_mul_left (2*(a-1)) (show k+1 ≤ (u+1)+(k-u) by omega)
  rw [Nat.mul_add _ (u+1) (k-u)] at h
  have v := Nat.mul_le_mul_right (k-u) (show 2*(a-1) ≤ 2*k by omega)
  have de := congrArg (fun n => (2*(k+1))*n) (Nat.sub_add_cancel pos)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc 2,Nat.mul_comm (k+1) (a-1),← Nat.mul_assoc] at de
  have fee : 2*(k+1)*(k-u) = (2*k)*(k-u)+2*(k-u) := by rw [Nat.mul_add 2 k, Nat.mul_one,Nat.add_mul]
  omega

omit [DecidableEq V] in
theorem localBill {U : Finset V} (u : V) (small : d G C u ≤ k+1) :
    let Z := counts G C U 0
    2*(k+1)*d G C u + (if d G C u = 0 then k+2+min k Z else 0) ≤
      bill G U C u + (k+1+min k Z) + 2*(k+1)*(k-d G U u) := by
  let Z := counts G C U 0
  by_cases zero : d G C u = 0
  · simp only [bill,vertex,zero,mul_zero,if_true,zero_add,Nat.zero_sub]
    omega
  have pay := localPay (k:=k) (u:=d G U u) (Z:=Z) small (by omega)
  have count : d G U u - Z ≤ #((N G U u).filter fun y => 0 < d G C y) := by
    have b := card_filter_add_card_filter_not (s:=N G U u) (fun y => 0 < d G C y)
    have le : #((N G U u).filter fun y => ¬0 < d G C y) ≤ Z := by
      apply card_le_card
      intro v hv
      obtain ⟨m,q⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨(mem_filter.mp m).1,by omega⟩
    change #(N G U u)-Z ≤ _;omega
  have eq : bill G U C u = 2*(d G C u-1)*(d G U u+1)+1+
      #((N G U u).filter fun y => 0 < d G C y) := by
    unfold bill vertex part
    rw [← sum_filter]
    simp only [show 0 < d G C u by omega,true_and,sum_add_distrib,sum_const,
      smul_eq_mul,← card_filter]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (2*(d G C u-1))]
    unfold d N
    ac_rfl
  dsimp only
  rw [eq,if_neg zero]
  unfold Z at *
  omega

private theorem monotoneCredit {M Z : ℕ} (high : 3*k+2 ≤ M) :
    (k+1+min k Z)*M + (2*k+2)*k ≤ (2*k+1)*M + (k+2+min k Z)*Z := by
  let z := min k Z
  have zk : z ≤ k := min_le_left _ _
  have u := Nat.mul_le_mul_left (k+2+z) (show z ≤ Z from min_le_right _ _)
  have b := Nat.mul_le_mul_left (k-z) (show k+2+k+z ≤ M by omega)
  have l := Nat.mul_le_mul_right M zk
  have j := Nat.mul_le_mul_right (k+2+k+z) zk
  rw [Nat.sub_mul,Nat.sub_mul] at b
  change (k+1+z)*M + (2*k+2)*k ≤ (2*k+1)*M + (k+2+z)*Z
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_comm z k,Nat.one_mul] at b u j ⊢
  omega

theorem apexCredit (hl : 3 ≤ l) (odd : l%2=1) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬Occurs G S (l+2))
    (xc : x ∈ C) {s : V → Bool}
    (bip : ∀ u ∈ S.erase x, ∀ w ∈ S.erase x, G.Adj u w → s u ≠ s w)
    (hu : l+1 ≤ 2*k) (size : #S ≤ 8*k+1) :
    let U := S \ C
    let M := 8*k+1-l
    2*(k+1)*OddGeneral.contacts G C U + (2*k+2)*k ≤
      l*M + (2*k+1)*M + 2*(k+1)*shortfall G k U := by
  let U := S \ C
  let M := 8*k+1-l
  let Z := counts G C U 0
  have card : #U+l = #S := by rw [← hC];exact card_sdiff_add_card_eq_card sub
  have upper : #U ≤ M := by unfold M;omega
  have nz : NeZero l := ⟨by omega⟩
  have small (u : V) (h : u ∈ U) : d G C u ≤ k+1 := by
    have p := parityWindow (v:=fun _ => u) (p:=1) hl odd hC sub cycle avoid xc bip
      (by omega) (fun _ _ => h) (fun _ _ a b _ => by omega) (fun _ h => by omega)
    simp only [sum_range_one] at p
    omega
  have b := parityCharge hl odd hC sub cycle avoid xc bip
  have h := sum_le_sum (fun u h => localBill (G:=G) (U:=U) _ (small u h))
  simp only [sum_add_distrib,← mul_sum] at h
  simp only [← sum_filter,sum_const,smul_eq_mul] at h
  have p := monotoneCredit (k:=k) (M:=M) (Z:=Z) (by unfold M;omega)
  have aa := Nat.mul_le_mul_left l upper
  have bb := Nat.mul_le_mul_right (k+1+min k Z) upper
  rw [Nat.mul_comm M,Nat.mul_add #U,Nat.mul_add #U, mul_one] at bb
  rw [Nat.mul_comm (k+2+min k Z) Z] at p
  dsimp only [OddGeneral.contacts,shortfall]
  unfold Z counts U M at *
  omega

def sigma (k : ℕ) := if k = 12 then 2 else 0

def smallTable (k l : ℕ) : Prop :=
  let m := 8*k+1-l
  let e := (l-1)*(l-1)/4 + (l-1)
  l*m + (2*k+1)*m + 2*(k+1)*e <
    2*(k+1)*(k*l + sigma k + 1) + (2*k+2)*k

instance (k l : ℕ) : Decidable (smallTable k l) := by unfold smallTable;infer_instance

theorem smallCheck : ∀ i : Fin 4, ∀ j : Fin 9,
    (if 12+i.val ≤ 13 then 13 else 15) ≤ 13+2*j.val → 13+2*j.val < 2*(12+i.val) →
      smallTable (12+i.val) (13+2*j.val) := by decide +kernel

/-- The exact single-apex credit for the four teen indices. -/
theorem apex (hk : 12 ≤ k) (up : k ≤ 15) (size : #S ≤ 8*k+1)
    (hl : (if k ≤ 13 then 13 else 15) ≤ l) (odd : l%2=1) (hu : l+1 ≤ 2*k)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬Occurs G S (l+2))
    (xc : x ∈ C) (miss : ¬OddBlock.OddIn G (S.erase x)) :
    edges G C + OddGeneral.contacts G C (S \ C) ≤ k*l + sigma k + shortfall G k (S \ C) := by
  have low : 13 ≤ l := by split at hl <;> omega
  obtain ⟨s,bip⟩ := OddBip.bipOfNoOdd G miss
  have pay := apexCredit (by omega) odd hC sub cycle avoid xc bip hu size
  have sm : ¬OddBlock.OddIn G (C.erase x) := by
    rintro ⟨j,hj,jo,f,fi,fm,fe⟩
    exact miss ⟨j,hj,jo,f,fi,fun i => erase_subset_erase _ sub (fm i),fe⟩
  have cost := OddBlock.mantel G sm
  rw [card_erase_of_mem xc,hC] at cost
  have cut := split_edges G (singleton_subset_iff.mpr xc)
  have one : edges G {x} = 0 := by simpa [pairs] using bound_edges G {x}
  rw [one,sdiff_singleton_eq_erase,sum_singleton] at cut
  have le : d G (C.erase x) x ≤ l-1 := by
    apply (card_le_card (filter_subset ..)).trans
    rw [card_erase_of_mem xc,hC]
  have credit := Nat.mul_le_mul_left (2*(k+1))
    (show edges G C ≤ (l-1)*(l-1)/4 + (l-1) by omega)
  have h := smallCheck ⟨k-12,by omega⟩ ⟨(l-13)/2,by omega⟩
  simp only [show 12+(k-12)=k by omega,show 13+2*((l-13)/2)=l by omega] at h
  have num := h hl (by omega)
  unfold smallTable at num
  by_contra! bad
  have p := Nat.mul_le_mul_left (2*(k+1)) (show k*l+sigma k+1+shortfall G k (S \ C) ≤
      edges G C + OddGeneral.contacts G C (S \ C) by omega)
  rw [Nat.mul_add (2*(k+1)) (_+1),Nat.mul_add (2*(k+1)) (edges G C)] at p
  omega

#print axioms Erdos556.OddTwelve.parityWindow
#print axioms Erdos556.OddTwelve.parityCharge
#print axioms Erdos556.OddTwelve.apex

open OddMid (firstContact lastContact weakBound need)



def toll (b i : ℕ) := 2 + (if i < b ∨ 24-i < b then 1 else 0) + (i-(25-b)) + (b-i)

/-- Internal positions cannot have simultaneous first and last contacts. -/
theorem interior {b : ℕ} (hb : b ≤ 9) (e : Least G S D r p v) (hp : 23 ≤ p) (hr : r ≤ b)
    {i : ℕ} (lo : 3 ≤ i) (hi : i ≤ 19) :
    d G D (v i) + d G ((Icc 1 p).image v) (v i) ≤ toll b i := by
  have core : d G D (v i) ≤ (if i < b ∨ 24-i < b then 1 else 0) := by
    by_cases z : i < b ∨ 24-i < b
    case neg =>
      rw [if_neg z]
      suffices N G D (v i) = ∅ by simp [d,this]
      ext x
      simp only [N,mem_filter,notMem_empty,iff_false]
      rintro ⟨xd,a⟩
      have f := firstContact e (by omega : r ≤ i) (by omega) xd a
      have g := lastContact e (by omega : 2 ≤ i) (by omega) xd a
      have := e.inj _ _ (by omega) (by omega) (f.symm.trans g)
      omega
    rw [if_pos z]
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xd,a⟩ := mem_filter.mp hx
    obtain ⟨yd,b⟩ := mem_filter.mp hy
    by_cases h : r ≤ i
    · exact (firstContact e h (by omega) xd a).trans (firstContact e h (by omega) yd b).symm
    exact (lastContact e (by omega) (by omega) xd a).trans
      (lastContact e (by omega) (by omega) yd b).symm
  let J := ({i-1,i+1} : Finset ℕ) ∪ (Icc 1 (i-(25-b)) ∪ Icc (p+i+1-b+1) p)
  have span : N G ((Icc 1 p).image v) (v i) ⊆ J.image v := by
    intro x hx
    obtain ⟨a,adj⟩ := mem_filter.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp a
    obtain ⟨jl,ju⟩ := mem_Icc.mp hj
    have ne : i ≠ j := fun h => adj.ne (congrArg v h)
    have f : i+2 ≤ j → r ≤ p-j+i+1 → False := by
      intro ij le
      exact e.bypass (b:=0) (by omega) ju ij (by decide) (by omega) (v 0) (fun _ => adj) (by simp)
    have g : j+2 ≤ i → r ≤ p-i+j+1 → False := by
      intro ji le
      exact e.bypass (b:=0) jl (by omega) ji (by decide) (by omega) (v 0) (fun _ => adj.symm) (by simp)
    apply mem_image_of_mem
    simp only [J,mem_union,mem_insert,mem_singleton,mem_Icc]
    by_contra! bad
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact f (by omega) (by omega)
    exact g (by omega) (by omega)
  have le := (card_le_card span).trans (card_image_le (f:=v))
  have sz : #J ≤ 2+(i-(25-b))+(b-i) := by
    have nb : #({i-1,i+1} : Finset ℕ) ≤ 2 := by
      simp [show i-1 ≠ i+1 by omega]
    have v := (card_union_le ({i-1,i+1} : Finset ℕ) (Icc 1 (i-(25-b)) ∪ Icc (p+i+1-b+1) p)).trans
      (Nat.add_le_add nb (card_union_le ..))
    rw [Nat.card_Icc,Nat.card_Icc] at v
    unfold J;omega
  unfold toll d at *
  omega

theorem costSum {b : ℕ} (e : b=6 ∨ b=9) :
    (∑ i ∈ Icc 3 19, toll b i) ≤ if b=6 then 45 else 80 := by
  rcases e with rfl|rfl <;> decide +kernel


theorem short (e : Least G S D r p v) (hk : 12 ≤ k) (hr : r ≤ 9) (large : 4*k+2 < #S → r ≤ 6)
    (sd : D ⊆ S) (count : #D+r = 2*k+1)
    (size : #S ≤ 8*k+1) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (full : 4*k+2 < #S → #(S.filter fun x => d G S x ≤ k) = 0) :
    p ≤ 2*k-2 := by
  by_contra! bad
  have hp : 23 ≤ p := by omega
  let I := Finset.Icc 3 19
  let T := I.image v
  have tiv : Set.InjOn v I := by
    intro i hi j hj eq
    obtain ⟨_,a⟩ := mem_Icc.mp hi
    obtain ⟨_,b⟩ := mem_Icc.mp hj
    exact e.inj _ _ (by omega) (by omega) eq
  have c : #T = 17 := by
    unfold T
    rw [card_image_of_injOn tiv]
    decide
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact (mem_sdiff.mp (e.internal i (by omega) (by omega))).1
  let Q := (Icc 1 p).image v
  let X := (S \ D) \ Q
  have qs : Q ⊆ S \ D := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact e.internal _ (mem_Icc.mp h).1 (mem_Icc.mp h).2
  have cq : #Q = p := by
    have inj : Set.InjOn v (Icc 1 p) := by
      intro i hi j hj eq
      exact e.inj _ _ ((mem_Icc.mp hi).2.trans (by omega))
        ((mem_Icc.mp hj).2.trans (by omega)) eq
    unfold Q;rw [card_image_of_injOn inj,Nat.card_Icc];omega
  have small : #X ≤ if 4*k+2 < #S then 4*k+7 else 11 := by
    have a := card_sdiff_add_card_eq_card sd
    have b := card_sdiff_add_card_eq_card qs
    unfold X;split
    · have := large (by omega);omega
    omega
  have near (x : V) (hx : x ∈ X) : d G T x ≤ 3 := by
    obtain ⟨xu,xq⟩ := mem_sdiff.mp hx
    have fresh (t : ℕ) (ht : t ≤ p+1) : x ≠ v t := by
      intro eq
      have out := (mem_sdiff.mp xu).2
      by_cases z : t = 0
      · subst t; exact out (eq.symm ▸ e.start)
      by_cases u : t = p+1
      · subst t; exact out (eq.symm ▸ e.stop)
      exact xq (mem_image.mpr ⟨t,mem_Icc.mpr ⟨by omega,by omega⟩,eq.symm⟩)
    let J := I.filter fun i => G.Adj x (v i)
    have eq : d G T x = #J := by
      unfold d N T
      rw [filter_image, card_image_of_injOn (tiv.mono (filter_subset ..))]
    rw [eq]
    by_cases ne : J.Nonempty
    · obtain ⟨i,hi,m⟩ := exists_min_image J id ne
      obtain ⟨ui,a⟩ := mem_filter.mp hi
      have wi := (mem_Icc.mp ui).1
      have span : J ⊆ {i,i+1,i+2} := by
        intro j hj
        have le : i ≤ j := m j hj
        obtain ⟨uj,b⟩ := mem_filter.mp hj
        have wj := (mem_Icc.mp uj).2
        have n : ¬ i+3 ≤ j := fun g => e.bypass (b:=1) (i:=i) (j:=j) (by omega) (by omega)
          g (by decide) (by omega) x (by simp) (fun _ => ⟨xu,fresh,a.symm,b⟩)
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card span).trans (by simp)
    · simp [not_nonempty_iff_eq_empty.mp ne]
  have outer := sum_le_sum near
  rw [sum_const,smul_eq_mul] at outer
  have eq : (∑ x ∈ T, d G X x) = ∑ x ∈ X, d G T x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G T X (fun _ => 1)
  let b := if 4*k+2 < #S then 6 else 9
  have bb : b=6 ∨ b=9 := by unfold b;split <;> omega
  have rb : r ≤ b := by unfold b;split; exact large (by omega);omega
  have upper : (∑ x ∈ T, d G S x) ≤ (if b=6 then 45 else 80) + ∑ x ∈ T, d G X x := by
    unfold T
    rw [sum_image tiv,sum_image tiv]
    apply le_trans _ (Nat.add_le_add_right (costSum bb) _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have v1 := interior (by omega : b ≤ 9) e hp rb (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    rw [split_d G sd,split_d G qs,← Nat.add_assoc]
    exact Nat.add_le_add_right v1 _
  let R := T.filter fun x => k < d G S x
  have sizeR : 16 ≤ #R := by
    have le := (card_le_card (filter_subset_filter (fun x => d G S x ≤ k) sub)).trans weak
    have split := card_filter_add_card_filter_not (s:=T) (fun x => d G S x ≤ k)
    simp only [not_le] at split
    unfold R
    omega
  have lower : #R*(k+1) ≤ ∑ x ∈ T, d G S x := by
    calc
      _ = ∑ _ ∈ R, (k+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ R, d G S x := sum_le_sum (fun x hx => show k+1 ≤ d G S x from (mem_filter.mp hx).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
  by_cases high : 4*k+2 < #S
  · rw [if_pos high] at small
    rw [if_pos (by simp [b,high] : b=6)] at upper
    have stronger : 17 ≤ #R := by
      have le := (card_le_card (filter_subset_filter (fun x => d G S x ≤ k) sub)).trans (full high).le
      have split := card_filter_add_card_filter_not (s:=T) (fun x => d G S x ≤ k)
      simp only [not_le] at split
      unfold R;omega
    have := Nat.mul_le_mul_right (k+1) stronger
    omega
  rw [if_neg high] at small
  rw [if_neg (by simp [b,high] : b≠6)] at upper
  have := Nat.mul_le_mul_right (k+1) sizeR
  omega



def w (k r : ℕ) := 6*(k-1-target r)
def alpha (k r : ℕ) := w k r + min (w k r) k
def testAt (k l r m t : ℕ) :=
  2*l*m + 12*(k+2*(k*t)) + 4*(w k r-min (w k r) k) <
    alpha k r*m + 12*need k l r
def cut (r : ℕ) := if r=2 then 13 else 9
def table (k l r : ℕ) :=
  target r*(cut r-2) + k < need k l r ∧
  testAt k l r (cut r) 1 ∧ testAt k l r (8*k+1-l) 0 ∧ testAt k l r (4*k+2-l) 1

instance (k l r : ℕ) : Decidable (table k l r) := by unfold table testAt; infer_instance

set_option maxHeartbeats 5000000 in
theorem verify : ∀ i : Fin 4, ∀ j : Fin 7, ∀ s : Fin 8,
    2*(12+i.val)+1 ≤ 17+2*j.val+(s.val+2) → 17+2*j.val < 2*(12+i.val) →
    table (12+i.val) (17+2*j.val) (s.val+2) := by
  decide +kernel

theorem cert (hk : 12 ≤ k) (up : k ≤ 15) (hl : 17 ≤ l) (odd : l%2=1)
    (hu : l+1 ≤ 2*k) (lo : 2 ≤ r) (hi : r ≤ 9) (ld : 2*k+1 ≤ l+r) :
    table k l r := by
  have h := verify ⟨k-12,by omega⟩ ⟨(l-17)/2,by omega⟩ ⟨r-2,by omega⟩
  simp only [show 12+(k-12)=k by omega,show 17+2*((l-17)/2)=l by omega,
    show r-2+2=r by omega] at h
  exact h ld (by omega)

theorem interpolate {m n : ℕ} (ma : cut r ≤ m) (mn : m ≤ n)
    (a : testAt k l r (cut r) t) (b : testAt k l r n t) : testAt k l r m t := by
  unfold testAt at *
  by_cases h : 2*l ≤ alpha k r
  · have p := Nat.mul_le_mul_right (m-cut r) h
    have g := Nat.mul_le_mul_left (2*l) ma
    have j := Nat.mul_le_mul_left (alpha k r) ma
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega
  · have p := Nat.mul_le_mul_right (n-m) (show alpha k r ≤ 2*l by omega)
    have g := Nat.mul_le_mul_left (2*l) mn
    have j := Nat.mul_le_mul_left (alpha k r) mn
    rw [Nat.mul_sub,Nat.mul_sub] at p
    omega

theorem margin {m a h : ℕ} (hk : 12 ≤ k) (hi : r ≤ 9)
    (ma : cut r ≤ m) (mb : m+l ≤ 8*k+1) (ht : t ≤ 1) (att : t = 1 → m+l ≤ 4*k+2)
    (half : 2*h ≤ m+4) (eq : a+h=m) (hcert : table k l r) :
    l*m + 6*(k+2*(k*t)) + 6*a + 6*(target r*a) <
      6*(k*a) + k*h + 6*need k l r := by
  obtain ⟨_,start,top,mid⟩ := hcert
  have val : testAt k l r m t := by
    rcases show t = 0 ∨ t = 1 by omega with rfl|rfl
    · apply interpolate ma (by omega : m ≤ 8*k+1-l) _ top
      unfold testAt at start ⊢
      rw [mul_zero]; rw [mul_one] at start; omega
    · exact interpolate ma (by have := att rfl;omega) start mid
  let s := min (w k r) k
  have p := Nat.mul_le_mul_right (2*h) (show s ≤ k by unfold s;omega)
  have g := Nat.mul_le_mul_left (w k r - s) (show m ≤ 2*a+4 by omega)
  rw [Nat.mul_add,Nat.sub_mul,Nat.sub_mul] at g
  have j := Nat.mul_le_mul_right m (show s ≤ w k r by unfold s;omega)
  have q := Nat.mul_le_mul_right (2*a) (show s ≤ w k r by unfold s;omega)
  have z := congrArg (fun u => s*u) eq
  rw [Nat.mul_add] at z
  change 2*l*m+12*(k+2*(k*t))+4*(w k r-s) < (w k r+s)*m+12*need k l r at val
  rw [Nat.add_mul] at val
  rw [Nat.mul_left_comm,Nat.mul_left_comm k] at p
  rw [Nat.mul_left_comm,Nat.mul_left_comm s] at g
  rw [Nat.mul_left_comm,Nat.mul_left_comm (w k r)] at q
  have e : w k r + 6*target r+6 = 6*k := by unfold w target;omega
  have e' := congrArg (fun u => u*a) e
  simp only [Nat.add_mul,Nat.mul_assoc] at e'
  rw [Nat.mul_assoc 2] at val
  omega
/-- High exterior contacts are charged together with the cost of
deleting their incident exterior edges. -/
theorem mixed (hk : 12 ≤ k) (low : 17 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ t) :
    let U := S \ C
    let H := U.filter fun x => (l+2)/3 < d G C x
    let L := U \ H
    6 * OddGeneral.contacts G C U + 6*edges G U + k*#H ≤
      6*edges G L + l*#U + 6*(k*#H + #L + k + k*t) := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  let R := retained G (d G C)
  let W := fun x => d G C x * (d R U x + 1)
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have eq (x : V) (a : 2 ≤ d G C x) : d G U x = d R U x := by
    change #(U.filter (G.Adj x)) = #(U.filter (R.Adj x))
    congr 1
    ext y
    rw [mem_filter,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have light (x : V) (hx : x ∈ L) :
      6*d G C x ≤ W x + 6 + 6*(if d G S x ≤ k then k else 0) := by
    obtain ⟨xu,out⟩ := mem_sdiff.mp hx
    have b : ¬(l+2)/3 < d G C x := fun h => out (mem_filter.mpr ⟨xu,h⟩)
    by_cases small : d G S x ≤ k
    · rw [if_pos small];omega
    rw [if_neg small]
    by_cases a : 2 ≤ d G C x
    · rw [split_d G sub] at small
      have big : 6 ≤ d R U x + 1 := by rw [← eq x a]; unfold U; omega
      have p := Nat.mul_le_mul_left (d G C x) big
      unfold W;omega
    omega
  have heavy (x : V) (hx : x ∈ H) :
      6*d G C x + 6*d G U x + k ≤ W x + 6*k + 6*(d G C x-k) := by
    have a := (mem_filter.mp hx).2
    have b : 6 ≤ d G C x := by omega
    unfold W
    rw [← eq x (by omega),Nat.mul_add,mul_one]
    have := Nat.mul_le_mul_right (d G U x) b
    omega
  have p := sum_le_sum light
  have q := sum_le_sum heavy
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at p q
  have small : #(L.filter fun x => d G S x ≤ k) ≤ t :=
    (card_le_card (filter_subset_filter _ (ls.trans sdiff_subset))).trans weak
  have st := Nat.mul_le_mul_right k small
  rw [Nat.mul_comm t k] at st
  have budget : (∑ x ∈ L, W x) + ∑ x ∈ H, W x ≤ l*#U :=
    (sum_sdiff hs (f:=W)).le.trans (chargeAll G (by omega) hC sub cycle avoid)
  have hc : (∑ x ∈ H, (d G C x-k)) ≤ k := by
    by_cases high : ∃ x ∈ H, k < d G C x
    · obtain ⟨x,hx,h⟩ := high
      rw [sum_eq_single_of_mem x hx]
      · have b : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
        omega
      intro y hy ne
      have := pair_cap G (by omega) hC sub cycle avoid x (hs hx) y (hs hy) ne.symm
      omega
    push Not at high
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (high _ hx))]
    omega
  have pe : edges G U ≤ edges G L + ∑ x ∈ H, d G U x := EvenCore.peel G hs
  have totals : (∑ x ∈ L, d G C x) + ∑ x ∈ H, d G C x = ∑ x ∈ U, d G C x := sum_sdiff hs
  change 6 * (∑ x ∈ U, d G C x) + 6*edges G U + k*#H ≤
    6*edges G L + l*#U + 6*(k*#H + #L + k + k*t)
  rw [Nat.mul_comm #H k] at q
  omega

theorem exterior12 (hk : 12 ≤ k) (up : k ≤ 15) (lo : 2 ≤ r) (hi : r ≤ 9)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1)
    (ht : t ≤ 1) (att : t=1 → #S ≤ 4*k+2) (st : blockStrict G k t S)
    (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (hl : 17 ≤ l) (odd : l%2 = 1) (hu : l+1 ≤ 2*k) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (dl : 2*k+1 ≤ l+r)
    (h : k * #(S \ C) + need k l r ≤ OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k*t) :
    ∃ L ⊆ S \ C, target r * (#L-1) < edges G L := by
  let U := S \ C
  let H := U.filter fun x => (l+2)/3 < d G C x
  let L := U \ H
  have hs : H ⊆ U := filter_subset ..
  have ls : L ⊆ U := sdiff_subset
  have card : #U+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have parts : #L + #H = #U := card_sdiff_add_card_eq_card hs
  have tc := cert hk up hl odd hu lo hi dl
  have tk := Nat.mul_le_mul_left k ht
  rw [mul_one] at tk
  by_cases small : #U < cut r
  · have pay := tc.1
    have le : OddGeneral.contacts G C U ≤ k * #U := by
      refine sumPair G (by omega) ?_
      intro x hx y hy ne
      exact (pair_cap G (by omega) hC sub cycle avoid x hx y hy ne).trans hu
    have q := Nat.mul_le_mul_left (target r) (show #U-1 ≤ cut r-2 by omega)
    refine ⟨U,Subset.rfl,?_⟩
    unfold U at *
    omega
  obtain ⟨a,_,_⟩ := highs53 G hl odd hu hC sub cycle avoid weak hs
    (fun x hx => (mem_filter.mp hx).2)
  have d := mixed hk (by omega : 17 ≤ l) hu hC sub cycle avoid (weakBound st ht weak)
  change 6 * OddGeneral.contacts G C U + 6*edges G U + k*#H ≤
    6*edges G L + l*#U + 6*(k*#H + #L + k + k*t) at d
  have num := margin hk hi (show cut r ≤ #U by omega) (by omega : #U+l ≤ 8*k+1)
    ht (by intro e;have := att e;omega) a parts tc
  have eq := congrArg (fun u => k*u) parts
  rw [Nat.mul_add] at eq
  refine ⟨L,ls,?_⟩
  have q := Nat.mul_le_mul_left (target r) (Nat.sub_le #L 1)
  unfold U at *
  omega


def minSeed (k : ℕ) := if k ≤ 13 then 13 else 15
def gap (k m : ℕ) := if 4*k+2 < m then 6 else 9


theorem smallPan (hk : 12 ≤ k) (up : k ≤ 15) {t : ℕ} (ht : t ≤ 1)
    (size : 2*k+2 ≤ #S) (cap : #S ≤ 8*k+1)
    (attached : t=1 → #S ≤ 4*k+2)
    (h : blockStrict G k t S) (weak : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (nc : OddBlock.NoCut G S)
    (o : OddBlock.OddIn G S) (avoid : ¬ Occurs G S (2*k+1)) :
    ∃ l, ∃ C ⊆ S, minSeed k ≤ l ∧ l%2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G S (l+2) ∧ edges G C + peelCost (min l (2*k-gap k #S)) ≤
        pairs (min l (2*k-gap k #S)) + peelCost l := by
  obtain ⟨l,hl,hi,odd,c,missing⟩ :=
    OddTeenSeed.seed12 G hk up cap ht attached h weak o nc avoid
  have big : 13 ≤ l := by split at hl <;> omega
  have sm : gap k #S ≤ 9 := by unfold gap;split <;> omega
  obtain ⟨f,fi,fm,fe⟩ := c
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  have hu : l+1 ≤ 2*k := by omega
  refine ⟨l,C,sub,hl,odd,hu,hC,cycle,missing,?_⟩
  obtain ⟨D,dc,δ,dense⟩ := adaptive G C
  rw [hC] at dense
  have dl := (card_le_card dc).trans hC.le
  by_cases little : #D ≤ 2*k-gap k #S
  · have cost := price_mono (d:=#D) (n:=min l (2*k-gap k #S)) (by omega) (by omega)
    omega
  let r := 2*k+1-#D
  have count : #D+r = 2*k+1 := by unfold r;omega
  have lo : 2 ≤ r := by omega
  have rt : r ≤ 9 := by omega
  have card : #(S \ C)+l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have aa := (demands G h sub (by omega)).2
  have credit : k * #(S \ C) + need k l r ≤
      OddGeneral.contacts G C (S \ C) + edges G (S \ C) + k*t := by
    rw [← card,Nat.mul_add] at aa
    unfold need
    rw [show 2*k+1-r = #D by omega]
    have fee : peelCost l ≤ peelCost #D + k * (l-#D) := by
      suffices ∀ i : ℕ, #D ≤ i → i ≤ l → peelCost i ≤ peelCost #D + k*(i-#D)
        from this l dl le_rfl
      intro i le
      induction i, le using Nat.le_induction with
      | base => simp
      | succ i hi ih =>
        intro small
        have := ih (by omega)
        rw [peelCost,show i+1-#D = i-#D+1 by omega,Nat.mul_add,mul_one]
        omega
    have kd := Nat.mul_le_mul_left k dl
    rw [Nat.mul_sub] at fee
    have cost : pairs #D ≤ k * #D := by
      unfold pairs
      have b := Nat.mul_le_mul_left #D (show #D-1 ≤ 2*k by omega)
      rw [Nat.mul_left_comm,Nat.mul_comm #D k] at b
      omega
    omega
  have full : 4*k+2 < #S → #(S.filter fun x => d G S x ≤ k) = 0 := by
    intro big
    have h0 := weakBound h ht weak
    have := attached
    by_cases z : t=1
    · have := attached z;omega
    omega
  have sd := dc.trans sub
  have dr := (card_le_card dc).trans hC.le
  obtain ⟨L,ls,pay⟩ := exterior12 hk up lo rt size (by omega) ht attached h weak (by omega) odd hu hC sub cycle
    missing (by omega) credit
  have out : L ⊆ S \ D := by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp (ls hx)
    exact mem_sdiff.mpr ⟨a,fun d => b (dc d)⟩
  obtain ⟨p,v,e⟩ := minimize (earOfDensity nc sd (by omega) out (r:=r)
    (by unfold target;omega) (by unfold target;omega) pay)
  have ep := e.eligible
  have early : 4*k+2 < #S → r ≤ 6 := by
    intro high
    rw [gap,if_pos high] at little
    omega
  have lenBound := short e hk rt early sd count cap weak full
  have len : 2*k+1-p+p = 2*k+1 := by omega
  exfalso
  apply avoid
  rw [← len]
  exact close e.toEar sd (by omega) δ (by omega) (by omega)



open OddPanFinish (charge)

/-- Exact singleton allowance, retaining the saving of k² compared
with charging every exterior vertex at the price k. -/
private theorem singleton {z a m : ℕ} (hm : 2*k ≤ m) (ha : z+a ≤ m) :
    a * min k z + k*k ≤ k*m := by
  have ha' : a + min k z ≤ m := by omega
  have h := Nat.mul_le_mul_left (min k z) ha'
  have h' := Nat.mul_le_mul_right (m-(k+min k z)) (show min k z ≤ k by omega)
  have h1 := congrArg (fun t => min k z * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  have h2 := congrArg (fun t => k * t)
    (Nat.sub_add_cancel (show k+min k z ≤ m by omega))
  simp only [Nat.mul_add] at h h1 h2
  rw [Nat.mul_comm a]
  rw [Nat.mul_comm k (min k z)] at h2
  omega



theorem contactCharge (hl : 13 ≤ l) (hu : l+1 ≤ 2*k) (hC : #C = l)
    (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {m : ℕ} (hm : 2*k ≤ m) (um : #(S \ C) ≤ m) :
    OddGeneral.contacts G C (S \ C) ≤ shortfall G k (S \ C) + charge k l m := by
  let U := S \ C
  have a := retainedSupport G (by omega) hC sub cycle avoid k
  have c := exceptionCost G (by omega) hC sub cycle avoid (by omega : l ≤ 2*k+1)
    (b:=l) (fun x _ => (card_le_card (filter_subset ..)).trans hC.le)
  have exc := Nat.mul_le_mul_left k c
  have counts_le : counts G C U 0 + counts G C U 1 ≤ #U := by
    unfold counts
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
    · rw [Finset.disjoint_left]
      intro x p q
      have v := (mem_filter.mp p).2
      have w := (mem_filter.mp q).2
      omega
  change #U ≤ m at um
  have pay := singleton (k:=k) hm (counts_le.trans um)
  have total := Nat.mul_le_mul_left l um
  by_cases lo : OddGeneral.contacts G C U ≤ shortfall G k U
  · exact lo.trans (Nat.le_add_right _ _)
  change OddGeneral.contacts G C U ≤ shortfall G k U + charge k l m
  have bound : OddGeneral.contacts G C U - shortfall G k U ≤ charge k l m := by
    apply (Nat.le_div_iff_mul_le (show 0 < k+1 by omega)).mpr
    rw [Nat.mul_comm,Nat.mul_sub]
    have p := Nat.mul_le_mul_left (k+1) (le_of_not_ge lo)
    unfold U at *
    omega
  omega


def tight (k l : ℕ) :=
  let d := min l (2*k-9)
  pairs d + peelCost l + charge k l (4*k+2-l) + k ≤ peelCost d + k*l

instance (k l : ℕ) : Decidable (tight k l) := by unfold tight; infer_instance

theorem tightTable : ∀ i : Fin 4, ∀ j : Fin 9,
    minSeed (12+i.val) ≤ 13+2*j.val → 13+2*j.val < 2*(12+i.val) →
    tight (12+i.val) (13+2*j.val) := by
  decide +kernel

theorem tightCheck (hk : 12 ≤ k) (up : k ≤ 15)
    (hl : minSeed k ≤ l) (odd : l%2=1) (hu : l+1 ≤ 2*k) : tight k l := by
  have lo : 13 ≤ l := by unfold minSeed at hl;split at hl <;>omega
  have h := tightTable ⟨k-12,by omega⟩ ⟨(l-13)/2,by omega⟩
  simp only [show 12+(k-12)=k by omega,show 13+2*((l-13)/2)=l by omega] at h
  exact h hl (by omega)



open OddBlock
variable {H : Finset V}

theorem unattached (G : SimpleGraph V) [DecidableRel G.Adj]
    (hk : 12 ≤ k) (ku : k ≤ 15) (global : #H ≤ 8*k+1) (st : strict G k H)
    (odd : OddIn G H) (avoid : ¬Occurs G H (2*k+1)) :
    4*k+2 < #H ∧ ∃ l, ∃ C ⊆ H, minSeed k ≤ l ∧ l%2 = 1 ∧ l+1 ≤ 2*k ∧ #C = l ∧ Occurs G C l ∧
      ¬ Occurs G H (l+2) ∧ edges G C + peelCost (min l (2*k-6)) ≤
        pairs (min l (2*k-6)) + peelCost l := by
  classical
  let P : Finset V → Prop := fun S => OddIn G S ∧ ∃ z, Piece G H S z
  have n := odd_size G odd
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #H by omega)
  have whole : P H := ⟨odd,v,Subset.refl _,hv,fun _ _ _ _ h _ => h⟩
  obtain ⟨S,hS,hm⟩ := exists_min_image (H.powerset.filter P) card
    ⟨H,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),whole⟩⟩
  obtain ⟨occ,w,pc⟩ := (mem_filter.mp hS).2
  have least : LeastPiece G H S := fun T z pt ot =>
    hm T (mem_filter.mpr ⟨mem_powerset.mpr pt.1,ot,z,pt⟩)
  have free : ¬Occurs G S (2*k+1) := by
    rintro ⟨f,fi,fm,fa⟩
    exact avoid ⟨f,fi,fun i => pc.1 (fm i),fa⟩
  have bl := transfer G st pc
  have lo := size_avoid G bl (by have := odd_size G occ;omega) (by omega) free
  have low := at_most_one G st pc
  have nc := no_cut G global (by omega) st pc least occ
  have bad {t : ℕ} (ht : t ≤ 1) (cap : #S ≤ 4*k+2)
      (block : blockStrict G k t S) : False := by
    obtain ⟨l,C,sub,hl,o,hu,hC,cycle,missing,dense⟩ :=
      smallPan hk ku ht lo (by omega) (fun _ => cap) block low nc occ free
    have lim := tightCheck hk ku hl o hu
    have bot : 13 ≤ l := by unfold minSeed at hl;split at hl <;>omega
    have um : #(S \ C) ≤ 4*k+2-l := by
      have a := card_sdiff_add_card_eq_card sub
      omega
    have pay := contactCharge bot hu hC sub cycle missing (by omega) um
    have d := (demands G block sub (by omega)).1
    have q := Nat.mul_le_mul_left k ht
    rw [hC] at d
    rw [gap,if_neg (by omega)] at dense
    unfold tight at lim
    omega
  have big : 4*k+2 < #S := by
    by_contra! small
    exact bad le_rfl small bl
  have eq : S = H := by
    by_contra ne
    have := small_piece G global st pc least ne
    omega
  subst S
  have res := smallPan hk ku (by decide : 0 ≤ 1) lo global (by simp) (strict_block G st)
    low nc occ free
  rw [gap,if_pos big] at res
  exact ⟨big,res⟩

#print axioms Erdos556.OddTwelve.short
#print axioms Erdos556.OddTwelve.verify
#print axioms Erdos556.OddTwelve.smallPan
#print axioms Erdos556.OddTwelve.unattached

/-- Interior charge accumulated along an odd-cycle deletion sequence.
A half-linear, half-quadratic interpolation pays for each deletion. -/
def reserve (k m : ℕ) :=
  let x := m - 4*k
  let y := 4*k+1
  (10*k*(x*y+x*x))/(y*y)

theorem reserve_mono {a b : ℕ} (h : a ≤ b) : reserve k a ≤ reserve k b := by
  unfold reserve
  have u := Nat.sub_le_sub_right h (4*k)
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_right _ u) (Nat.mul_le_mul u u)))

theorem reserve_bound (hk : 12 ≤ k) (up : k ≤ 15) (m : ℕ) (hm : m ≤ 8*k+1) :
    reserve k m ≤ 240+20*(k-12) := by
  apply (reserve_mono hm).trans
  rcases show k=12 ∨ k=13 ∨ k=14 ∨ k=15 by omega with rfl|rfl|rfl|rfl <;> decide +kernel

def loss (k l m : ℕ) :=
  let d := min l (2*k-6)
  pairs d + peelCost l + charge k l (m-l) + reserve k (m-l) ≤
    peelCost d + k*l + reserve k m

instance (k l m : ℕ) : Decidable (loss k l m) := by unfold loss; infer_instance

set_option maxHeartbeats 9000000 in
theorem costTable : ∀ i : Fin 4, ∀ j : Fin 9, ∀ a : Fin 59,
    let k := 12+i.val
    let l := 13+2*j.val
    minSeed k ≤ l → l < 2*k → 4*k+3+a.val ≤ 8*k+1 → loss k l (4*k+3+a.val) := by
  decide +kernel

theorem lossCheck {m : ℕ} (hk : 12 ≤ k) (up : k ≤ 15)
    (hl : minSeed k ≤ l) (odd : l%2=1) (hu : l+1 ≤ 2*k)
    (big : 4*k+2 < m) (cap : m ≤ 8*k+1) : loss k l m := by
  have lo : 13 ≤ l := by unfold minSeed at hl;split at hl <;>omega
  have h := costTable ⟨k-12,by omega⟩ ⟨(l-13)/2,by omega⟩ ⟨m-(4*k+3),by omega⟩
  simp only [show 12+(k-12)=k by omega,show 13+2*((l-13)/2)=l by omega,
    show 4*k+3+(m-(4*k+3))=m by omega] at h
  exact h hl (by omega) cap


private theorem step (hk : 12 ≤ k) (ku : k ≤ 15) (size : #S ≤ 8*k+1)
    (st : strict G k S) (avoid : ¬Occurs G S (2*k+1)) (oddS : OddIn G S) :
    ∃ R ⊆ S, #R+13 ≤ #S ∧
      edges G S + k*#R + reserve k #R ≤ edges G R + k*#S + reserve k #S := by
  obtain ⟨large,l,C,sub,hl,o,hu,hC,cycle,missing,dense⟩ := unattached G hk ku size st oddS avoid
  let U := S \ C
  let X := U.filter fun x => d G U x < k
  have xs : X ⊆ U := filter_subset ..
  let R := U \ X
  have rs : R ⊆ S := sdiff_subset.trans sdiff_subset
  have a : #U + #C = #S := card_sdiff_add_card_eq_card sub
  have b : #R + #X = #U := card_sdiff_add_card_eq_card xs
  have eq : edges G S = edges G U + edges G C + OddGeneral.contacts G C U := by
    have sw : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,sw]
    rfl
  have rem : shortfall G k U + ∑ x ∈ X, d G U x = k * #X := by
    have diff : shortfall G k U = ∑ x ∈ X, (k - d G U x) := by
      unfold shortfall X
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split <;> omega
    rw [diff,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ X, k := sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
      _ = k * #X := by rw [sum_const,smul_eq_mul,mul_comm]
  have pe : edges G U ≤ edges G R + ∑ x ∈ X, d G U x := EvenCore.peel G xs
  have sep : k * #S = k * #R + k * #X + k * #C := by
    rw [← Nat.mul_add,← Nat.mul_add,b,a]
  have bot : 13 ≤ l := by unfold minSeed at hl; split at hl <;> omega
  refine ⟨R,rs,by omega,?_⟩
  have num := lossCheck hk ku hl o hu large size
  have ch := contactCharge bot hu hC sub cycle missing (by omega : 2*k ≤ #S-l)
    (show #U ≤ #S-l by omega)
  unfold loss at num
  rw [hC] at sep
  change OddGeneral.contacts G C U ≤ shortfall G k U + charge k l (#S-l) at ch
  have mo := reserve_mono (k:=k) (show #R ≤ #S-l by omega)
  omega


/-- Recursive deletion when every bipartite subgraph has nonpositive surplus. -/
theorem emptyGain (hk : 12 ≤ k) (ku : k ≤ 15) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬Occurs G H (2*k+1))
    (zero : ∀ T ⊆ H, ¬ OddIn G T → edges G T ≤ k*#T) :
    edges G H ≤ k*#H + reserve k #H := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases odd : OddIn G H
    · obtain ⟨R,rs,sm,credit⟩ := step hk ku size st avoid odd
      obtain ⟨T,tr,tg,best⟩ := optimize G R k
      have le := card_le_card tr
      have th := tr.trans rs
      have price : reserve k #T ≤ reserve k #R := reserve_mono le
      have no : ¬ Occurs G T (2*k+1) := by
        rintro ⟨f,fi,fm,fe⟩
        exact avoid ⟨f,fi,fun i => th (fm i),fe⟩
      have q := ih T ⟨th,fun h => by have := card_le_card h;omega⟩ (by omega) tg no
        (fun U s => zero U (s.trans th))
      omega
    exact (zero H Subset.rfl odd).trans (Nat.le_add_right _ _)

/-- Uniform low-order edge budget, with no strictness assumption. -/
theorem low (hk : 12 ≤ k) (ku : k ≤ 15) (size : #S ≤ 4*k)
    (avoid : ¬Occurs G S (2*k+1)) : edges G S ≤ k*#S := by
  obtain ⟨T,sub,st,best⟩ := optimize G S k
  have le := (card_le_card sub).trans size
  have no : ¬Occurs G T (2*k+1) := by
    rintro ⟨f,fi,fm,fe⟩
    exact avoid ⟨f,fi,fun i => sub (fm i),fe⟩
  have free : ¬OddIn G T := by
    intro h
    have := (unattached G hk ku (by omega) st h no).1
    omega
  have p := mantel G free
  have q := Nat.mul_le_mul_right #T le
  rw [Nat.mul_assoc] at q
  omega

theorem bestBip (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (H : Finset V) :
    ∃ B ⊆ H, ¬OddIn G B ∧ strict G k B ∧
      ∀ R ⊆ H, ¬OddIn G R → edges G R + k*#B ≤ edges G B + k*#R := by
  classical
  let F := H.powerset.filter fun T => ¬OddIn G T
  let f := fun T => (edges G T : ℤ) - ↑(k * #T)
  have nil : (∅ : Finset V) ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun h =>
      by have := odd_size G h; simp at this⟩
  obtain ⟨A,ha,max⟩ := exists_max_image F f ⟨_,nil⟩
  obtain ⟨B,bs,st,ge⟩ := optimize G A k
  have free : ¬OddIn G B := by
    rintro ⟨l,hl,o,f,fi,fm,fe⟩
    exact (mem_filter.mp ha).2 ⟨l,hl,o,f,fi,fun i => bs (fm i),fe⟩
  refine ⟨B,bs.trans (mem_powerset.mp (mem_filter.mp ha).1),free,st,?_⟩
  intro R sub h
  have q := max R (mem_filter.mpr ⟨mem_powerset.mpr sub,h⟩)
  unfold f at q; omega

#print axioms Erdos556.OddTwelve.emptyGain
#print axioms Erdos556.OddTwelve.costTable
#print axioms Erdos556.OddTwelve.low
#print axioms Erdos556.OddTwelve.bestBip


/-- The original three-colour Ramsey bound for every odd n ≥ 25. -/
theorem ramsey_odd12 (n : ℕ) (hn : 25 ≤ n) (odd : n%2 = 1) :
    RamseyCycle n (4*n-3) := by
  by_cases high : 33 ≤ n
  · exact OddGain.ramsey_odd16 n high odd
  intro c
  let k := n/2
  have hk : 12 ≤ k := by unfold k;omega
  have up : k ≤ 15 := by unfold k;omega
  have eq : 4*n-3 = 8*k+1 := by unfold k;omega
  by_contra no
  have avoid : ¬ HasMonoCycle c (2*k+1) := by
    rw [show 2*k+1 = n by unfold k;omega]
    exact no
  have limit (H : Finset (Vertex (4*n-3))) : #H ≤ 8*k+1 :=
    (card_le_univ _).trans (by simp [eq])
  have none (g : Color) (H : Finset (Vertex (4*n-3))) :
      ¬ Occurs (c.colourGraph g) H (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,g,fun _ _ e => fi e,fun i => (fe i).2⟩
  apply OddTeenRound.ofGain hk up eq avoid
  intro g H st
  obtain ⟨B,sub,free,bs,best⟩ := bestBip (c.colourGraph g) k H
  refine ⟨B,bs,free,?_⟩
  by_cases ne : B.Nonempty
  · exact OddTeenGrowth.grow hk up eq avoid sub bs ne free best
      (fun T small => low hk up small (none g T))
  have z := not_nonempty_iff_eq_empty.mp ne
  subst B
  have empty : edges (c.colourGraph g) ∅ = 0 := by
    simpa [pairs] using bound_edges (c.colourGraph g) ∅
  simp only [empty,card_empty,mul_zero,zero_add,add_zero] at best ⊢
  have upper := emptyGain hk up (limit H) st (none g H) best
  exact upper.trans (Nat.add_le_add_left (by
    rw [OddTeenRound.budget,if_pos rfl]
    exact reserve_bound hk up _ (limit H)) _)

#print axioms Erdos556.OddTwelve.ramsey_odd12
end Erdos556.OddTwelve
