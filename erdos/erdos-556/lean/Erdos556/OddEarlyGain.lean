import Erdos556.OddProfile
import Erdos556.OddEarly
import Erdos556.NineChordRows
import Erdos556.NinePrune

/-! The empty bipartite optimum at k=5.

The threshold arrays come from exploratory calculations and are
verified here by kernel reduction. The odd-rim profile adapts the
charged-level argument; repeated midpoint contacts are counted using
the private-neighbour bound from the order-nine circular argument.
The five-rim catalogue is shared with order nine. The recursive step
adapts the order-nine gluing argument to three nested forbidden lengths. -/
namespace Erdos556.OddEarly.Fifth
open Finset SimpleGraph Six Levels Nine.Gap

def p5 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,50,55,60,65,70,75,80,85,90,100,105,110,115,120,130,136,142,148,155,165,173,180,187,199,209,218,226,234,247,257,267] : List Nat)[n]?.getD 0
def p7 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,50,55,60,65,70,75,80,85,90,100,105,110,115,122,130,136,145,152,159,166,174,183,190,200,209,218,226,235,247,257,267] : List Nat)[n]?.getD 0
def p9 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,50,55,60,65,70,75,80,85,91,100,106,112,119,126,133,140,147,155,163,171,179,187,196,204,213,222,231,241,250,259,269] : List Nat)[n]?.getD 0

def profile (l : Nat) := if l=5 then p5 else if l=7 then p7 else p9
def prior (l : Nat) := if l=5 then OddEarly.base 5 else if l=7 then p5 else p7
variable {p H L : Nat → Nat} {l m E A b c t low : Nat}

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {U S C : Finset V} {a : V → Nat}

theorem oddRealize {l : Nat} (hl : 5 ≤ l)
    (scarce : edges G U ≤ #U + p (#U - #(level U a (l/2))))
    (cap : ∀ x ∈ U, a x ≤ l)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ l+1)
    (budget : Budget G U a l) (ih : ∀ T ⊆ U, edges G T ≤ p #T) :
    ∃ b c t low, oddProfile p (fun i => #(level U a i)) (charge G U a)
      l #U (edges G U) (∑ x ∈ U, a x) b c t low := by
  obtain ⟨b,hs,hb,hbig,hrest⟩ : ∃ b : Nat, (b = 1 ∨ (l+1)/2 < b) ∧ b ≤ l ∧
      (b ≠ 1 → ∃ x ∈ U, a x = b ∧ ∀ y ∈ U, y ≠ x → a y ≤ min ((l+1)/2) (l+1-b)) ∧
      (b = 1 → ∀ x ∈ U, a x ≤ (l+1)/2) := by
    by_cases ex : ∃ x ∈ U, (l+1)/2 < a x
    · obtain ⟨x,hx,h⟩ := ex
      refine ⟨a x,Or.inr h,cap _ hx,fun _ => ⟨x,hx,rfl,?_⟩,by omega⟩
      intro y hy ne
      have := pair y hy x hx ne
      apply le_min <;> omega
    · exact ⟨1,Or.inl rfl,by omega,by simp,fun _ x hx =>
        le_of_not_gt fun h => ex ⟨x,hx,h⟩⟩
  let c := min ((l+1)/2) (l+1-b)
  let t := b-c
  have hc : 1 ≤ c := by unfold c; omega
  have hn : 1 ≤ c+t := by omega
  have all : ∀ x ∈ U, a x ≤ c+t := by
    intro x hx
    by_cases he : b = 1
    · have := hrest he x hx; unfold c; omega
    · obtain ⟨y,_,hy,hh⟩ := hbig he
      by_cases heq : x = y
      · subst x; unfold t; omega
      · exact le_trans (hh x hx heq) (Nat.le_add_right ..)
  have tail : ∀ i, c ≤ i → i < c+t → #(level U a i) = 1 := by
    intro i hi hi'
    have he : b ≠ 1 := by unfold t at hi'; omega
    obtain ⟨x,hx,hxa,hother⟩ := hbig he
    have eq : level U a i = {x} := by
      ext y
      simp only [level,mem_filter,mem_singleton]
      constructor
      · intro h
        by_contra ne
        exact not_lt_of_ge (le_trans (hother y h.1 ne) hi) h.2
      · rintro rfl
        exact ⟨hx,by unfold t at hi';omega⟩
    rw [eq,card_singleton]
  have hlow := low_charge G ih a
  refine ⟨b,c,t,if b = 1 then 0 else 1,hs,hb,rfl,rfl,rfl,card_le_card (filter_subset ..),
    fun i => card_le_card (levelSub (Nat.le_succ i)),?_,tail,?_,ih U (Subset.refl _),
    scarce,hlow.1,hlow.2,fun i hi _ => high_charge G ih i hi,?_⟩
  · intro i hi
    split
    · omega
    next he =>
      obtain ⟨x,hx,hxa,_⟩ := hbig he
      have ib : i < b := lt_trans (lt_of_lt_of_le hi (min_le_left _ _)) (hs.resolve_left he)
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hxa.symm ▸ ib⟩⟩
  · rw [level_area hn all,tail_area hc tail,add_assoc]
  · unfold Budget at budget
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at budget
    rw [level_measure (d (retained G a) U) hn all] at budget
    unfold charge
    omega


theorem thinBound (r : Rim G S C l) (hl : 5 ≤ l) (room : l+2 ≤ #S)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T)
    (ok : thin l p #S = true) :
    edges G S ≤ edges G C + (p #S - inner l #S) := by
  have size : #S = l + #(S \ C) := by
    rw [card_sdiff_of_subset r.sub,r.card]
    omega
  obtain ⟨b,c,t,o,u⟩ := oddRealize G hl (r.scarce ih) (fun x _ => r.cap x)
    (pair_cap G r.size r.card r.sub r.cycle r.no) r.budget ih
  rw [size] at ok
  have h := profileBound u hl (by omega) ok
  rw [←size] at h
  rw [split_edges G (show S \ C ⊆ S from sdiff_subset),Finset.sdiff_sdiff_eq_self r.sub]
  omega
#print axioms Erdos556.OddEarly.Fifth.thinBound
end Erdos556.OddEarly.Fifth

namespace Erdos556.OddEarly.Fifth
open Finset SimpleGraph Six Levels Nine.Gap

def heavy (l n : Nat) :=
  let m := n-l
  let p := profile l
  if l=5 then decide (33 < n) || denseTest p 5 10 n
  else decide (pairs l+p (m-1)+l+m ≤ p n+1) &&
    allTo (fun u => decide (pairs l+p u+2*m ≤ p n+u)) m

def line (l n : Nat) :=
  let p := profile l
  decide (prior l n ≤ p n) &&
  if n < 11 then decide (pairs n ≤ p n)
  else decide (inner l n ≤ p n ∧ p (n-1)+5 ≤ p n) && heavy l n && thin l p n

section Tables
set_option maxRecDepth 12000
set_option maxHeartbeats 15000000
set_option Elab.async false

def casesAt (n : Nat) := line 5 n && line 7 n && line 9 n

theorem rows0 : allTo casesAt 0 = true := by decide +kernel
theorem rows1 : allTo casesAt 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows0⟩
theorem rows2 : allTo casesAt 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows1⟩
theorem rows3 : allTo casesAt 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows2⟩
theorem rows4 : allTo casesAt 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows3⟩
theorem rows5 : allTo casesAt 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows4⟩
theorem rows6 : allTo casesAt 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows5⟩
theorem rows7 : allTo casesAt 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows6⟩
theorem rows8 : allTo casesAt 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows7⟩
theorem rows9 : allTo casesAt 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows8⟩
theorem rows10 : allTo casesAt 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows9⟩
theorem rows11 : allTo casesAt 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows10⟩
theorem rows12 : allTo casesAt 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows11⟩
theorem rows13 : allTo casesAt 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows12⟩
theorem rows14 : allTo casesAt 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows13⟩
theorem rows15 : allTo casesAt 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows14⟩
theorem rows16 : allTo casesAt 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows15⟩
theorem rows17 : allTo casesAt 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows16⟩
theorem rows18 : allTo casesAt 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows17⟩
theorem rows19 : allTo casesAt 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows18⟩
theorem rows20 : allTo casesAt 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows19⟩
theorem rows21 : allTo casesAt 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows20⟩
theorem rows22 : allTo casesAt 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows21⟩
theorem rows23 : allTo casesAt 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows22⟩
theorem rows24 : allTo casesAt 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows23⟩
theorem rows25 : allTo casesAt 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows24⟩
theorem rows26 : allTo casesAt 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows25⟩
theorem rows27 : allTo casesAt 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows26⟩
theorem rows28 : allTo casesAt 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows27⟩
theorem rows29 : allTo casesAt 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows28⟩
theorem rows30 : allTo casesAt 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows29⟩
theorem rows31 : allTo casesAt 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows30⟩
theorem rows32 : allTo casesAt 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows31⟩
theorem rows33 : allTo casesAt 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows32⟩
theorem rows34 : allTo casesAt 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows33⟩
theorem rows35 : allTo casesAt 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows34⟩
theorem rows36 : allTo casesAt 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows35⟩
theorem rows37 : allTo casesAt 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows36⟩
theorem rows38 : allTo casesAt 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows37⟩
theorem rows39 : allTo casesAt 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows38⟩
theorem rows40 : allTo casesAt 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows39⟩
theorem rows41 : allTo casesAt 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows40⟩

#print axioms Erdos556.OddEarly.Fifth.rows41
end Tables
end Erdos556.OddEarly.Fifth


namespace Erdos556.OddEarly.Fifth
open Finset SimpleGraph Six Levels Nine.Gap

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {l : Nat} {S C : Finset V}

private theorem rise (r : Rim G S C l) (ord : l=5 ∨ l=7 ∨ l=9)
    (low : 11 ≤ #S) (small : #S ≤ 41) (hd : ∀ x ∈ S, 6 ≤ d G S x)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ profile l #T)
    (pay : inner l #S ≤ profile l #S)
    (hvy : heavy l #S = true) (ok : thin l (profile l) #S = true) :
    edges G S ≤ profile l #S := by
  by_cases sparse : edges G C ≤ inner l #S
  · have := thinBound G r (by omega) (by omega) ih ok
    omega
  by_cases five : l=5
  · subst l
    have small5 : #S ≤ 33 := by
      have u := bound_edges G C
      rw [r.card] at u
      change edges G C ≤ 10 at u
      unfold inner at sparse
      split_ifs at sparse <;> omega
    have dense : 8 ≤ edges G C := by unfold inner at sparse;split_ifs at sparse <;> omega
    obtain ⟨_,cat⟩ := catalogue G r (Or.inl rfl) dense
    apply Catalogue.reduce r (Or.inl rfl) (by omega) small5
      (fun x hx => (show 5 ≤ 6 by decide).trans (hd x hx)) cat ih
    · simpa [heavy,not_lt_of_ge small5] using hvy
    decide
  have dense : pairs l - (l-4) < edges G C := by
    rcases show l=7 ∨ l=9 by omega with rfl|rfl
    · exact Nat.lt_of_not_ge sparse
    · exact Nat.lt_of_not_ge sparse
  simp only [heavy,if_neg five,Bool.and_eq_true,decide_eq_true_eq] at hvy
  have step := near r (by omega) dense ih
  rw [card_sdiff_of_subset r.sub,r.card] at step
  rcases step with p|⟨u,a,b⟩
  · omega
  have := of_decide_eq_true (extract hvy.2 a)
  omega

private theorem data {n : Nat} (ord : l=5 ∨ l=7 ∨ l=9) (small : n ≤ 41) :
    prior l n ≤ profile l n ∧ (n < 11 → pairs n ≤ profile l n) ∧
    (11 ≤ n → inner l n ≤ profile l n ∧ profile l (n-1)+5 ≤ profile l n ∧
      heavy l n = true ∧ thin l (profile l) n = true) := by
  have checked : casesAt n = true := Levels.extract rows41 small
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  have row : line l n = true := by
    rcases ord with rfl|rfl|rfl
    · exact a
    · exact b
    exact c
  obtain ⟨prior,rem⟩ := Bool.and_eq_true_iff.mp row
  refine ⟨of_decide_eq_true prior,?_,?_⟩
  · intro h
    rw [if_pos h] at rem
    exact of_decide_eq_true rem
  intro h
  rw [if_neg (not_lt_of_ge h)] at rem
  obtain ⟨pair,v⟩ := Bool.and_eq_true_iff.mp rem
  obtain ⟨pos,hvy⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨x,y⟩ := of_decide_eq_true pos
  exact ⟨x,y,hvy,v⟩

/-- Averaging from the truncated bipartite optimum only matters above
the threshold 8k−7. The lift requires the maximum, not an additive loss. -/
def allowance (n : Nat) :=
  max (OddEarly.base 5 n) (if 8*5-7 < n then 5*n*(n-1)/(8*5-8) else 0)
def entry (l : Nat) := if l=5 then allowance else prior l
theorem paid : allTo (fun n => decide (allowance n ≤ profile 5 n)) 41 = true := by
  decide +kernel

/-- As in the order-nine gluing proof, apply strong induction at
each forbidden length before transferring the result to the next. -/
private theorem lift (ord : l=5 ∨ l=7 ∨ l=9) (small : #S ≤ 41)
    (miss : ¬ Occurs G S (l+2))
    (previous : ∀ T ⊆ S, ¬ Occurs G T l → edges G T ≤ entry l #T) :
    edges G S ≤ profile l #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨ok,tiny,many⟩ := data ord small
    by_cases present : Occurs G S l
    case neg =>
      have h := previous _ Subset.rfl present
      unfold entry at h
      split at h
      · subst l
        exact h.trans (of_decide_eq_true (extract paid small))
      exact h.trans ok
    by_cases low : 11 ≤ #S
    case neg => exact (bound_edges G S).trans (tiny (by omega))
    obtain ⟨x1,x2,x3,x4⟩ := many low
    have bound (T : Finset V) (lt : T ⊂ S) : edges G T ≤ profile l #T := by
      apply ih T lt ((card_lt_card lt).le.trans small) _ (fun U ut => previous U (ut.trans lt.1))
      rintro ⟨v,inj,m,a⟩
      exact miss ⟨v,inj,fun i => lt.1 (m i),a⟩
    by_cases high : ∀ x ∈ S, 6 ≤ d G S x
    case neg =>
      push Not at high
      obtain ⟨x,hx,q⟩ := high
      have e := split_edges G (singleton_subset_iff.mpr hx)
      have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
      have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
      rw [sdiff_singleton_eq_erase,one,sum_singleton] at e
      have s := bound _ (erase_ssubset hx)
      rw [card_erase_of_mem hx] at s
      omega
    obtain ⟨v,inj,m,a⟩ := present
    let C := univ.image v
    have s : C ⊆ S := by
      intro z mz
      obtain ⟨i,_,rfl⟩ := mem_image.mp mz;exact m _
    have card : #C=l := by unfold C;rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    have r : Rim G S C l :=
      ⟨by omega,card,s,⟨v,inj,fun i => mem_image_of_mem _ (mem_univ i),a⟩,miss⟩
    apply rise r ord low small high _ x1 x3 x4
    intro T sub
    have lt := card_le_card sub
    rw [card_sdiff_of_subset s,card] at lt
    exact bound T (Nine.Gap.Thin.strictCard (sub.trans sdiff_subset) (by omega))

end Erdos556.OddEarly.Fifth

namespace Erdos556.OddEarly.Fifth
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {l : Nat} {S C : Finset V}

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem subNo (h : ¬Occurs G S l) (cs : C ⊆ S) : ¬Occurs G C l := by
  rintro ⟨v,inj,m,a⟩
  exact h ⟨v,inj,fun i => cs (m i),a⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem gap (a : ¬ Occurs G S 5) (b : ¬ Occurs G S 7)
    (c : ¬ Occurs G S 9) (d : ¬ Occurs G S 11) : Without G 5 S := by
  intro q lo hi odd
  rcases show q=5 ∨ q=7 ∨ q=9 ∨ q=11 by omega with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d

theorem base5 (small : #S ≤ 41) (no : ¬ Occurs G S 11)
    (nine : ¬ Occurs G S 9) (seven : ¬ Occurs G S 7) (init : ∀ T ⊆ S, Without G 5 T → edges G T ≤ allowance #T) :
    edges G S ≤ profile 5 #S := by
  refine lift (S:=S) (G:=G) (l:=5) (Or.inl rfl) small seven ?_
  intro T ts five
  have h := gap five (subNo seven ts) (subNo nine ts) (subNo no ts)
  rw [show entry 5 = allowance by rfl]
  exact init T ts h

end Erdos556.OddEarly.Fifth

namespace Erdos556.OddEarly.Fifth
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {l : Nat} {S C : Finset V}

theorem eq57 : profile 5 = entry 7 := by
  simp [profile,entry,prior]

theorem base7 (small : #S ≤ 41) (no : ¬ Occurs G S 11)
    (nine : ¬ Occurs G S 9) (init : ∀ T ⊆ S, Without G 5 T → edges G T ≤ allowance #T) :
    edges G S ≤ profile 7 #S := by
  have prev (T) (ts : T ⊆ S) (seven : ¬Occurs G T 7) : edges G T ≤ entry 7 #T := by
    have n11 : ¬Occurs G T 11 := by
      rintro ⟨v,inj,m,a⟩
      exact no ⟨v,inj,fun i => ts (m i),a⟩
    have n9 : ¬Occurs G T 9 := by
      rintro ⟨v,inj,m,a⟩
      exact nine ⟨v,inj,fun i => ts (m i),a⟩
    have t := base5 (S:=T) (G:=G) ((card_le_card ts).trans small) n11 n9 seven (fun _ h => init _ (h.trans ts))
    exact le_trans t (le_of_eq (congrFun eq57 #T))
  exact lift (S:=S) (G:=G) (l:=7) (Or.inr (Or.inl rfl)) small nine prev
theorem eq79 : profile 7 = entry 9 := by simp [profile,entry,prior]
theorem eq9 : profile 9 = p9 := by simp [profile]

theorem full (small : #S ≤ 41) (no : ¬ Occurs G S 11)
    (init : ∀ T ⊆ S, Without G 5 T → edges G T ≤ allowance #T) : edges G S ≤ p9 #S := by
  have prev (T) (ts : T ⊆ S) (nine : ¬Occurs G T 9) : edges G T ≤ entry 9 #T := by
    have n11 : ¬Occurs G T 11 := by
      rintro ⟨v,inj,m,a⟩
      exact no ⟨v,inj,fun i => ts (m i),a⟩
    have t := base7 (S:=T) (G:=G) ((card_le_card ts).trans small) n11 nine (fun _ h => init _ (h.trans ts))
    exact le_trans t (le_of_eq (congrFun eq79 #T))
  have v := lift (S:=S) (G:=G) (l:=9) (Or.inr (Or.inr rfl)) small no prev
  exact le_trans v (le_of_eq (congrFun eq9 #S))

theorem cap : allTo (fun n => decide (p9 n ≤ 5*n+64)) 41 = true := by decide +kernel
end Erdos556.OddEarly.Fifth

namespace Erdos556.OddEarly
open Finset SimpleGraph Levels

theorem fullOfBase {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (small : #S ≤ 41) (no : ¬Occurs G S 11)
    (init : ∀ T ⊆ S, Without G 5 T →
      edges G T ≤ max (base 5 #T) (if 8*5-7 < #T then 5*#T*(#T-1)/(8*5-8) else 0)) :
    edges G S ≤ 5*#S+64 :=
  (Fifth.full small no init).trans (of_decide_eq_true (extract Fifth.cap small))

theorem five {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (small : #S ≤ 41) (no : ¬Occurs G S 11)
    (bip : BipCap G 5 0 S) : edges G S ≤ 5*#S+64 := by
  apply fullOfBase G S small no
  intro T ts h
  have ok := (OddEarly.noShort (k:=5) (β:=0) le_rfl (by decide)
    ((card_le_card ts).trans small) h (bip.mono ts)).2
  rw [Nat.add_zero] at ok
  exact ok.trans (le_max_left ..)

#print axioms Erdos556.OddEarly.fullOfBase
#print axioms Erdos556.OddEarly.five
end Erdos556.OddEarly
