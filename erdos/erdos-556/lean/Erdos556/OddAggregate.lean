import Erdos556.OddEar
import Erdos556.OddBip

/-! Rounding the three ordinary optima. We charge at every integral
weight level simultaneously, avoiding any assumption about a choice
of matching or orientation. -/
namespace Erdos556.OddAggregate
open Finset SimpleGraph Six Levels OddGeneral
abbrev Word := Option Bool × Option Bool × Option Bool
abbrev Point := Bool × Bool × Bool
abbrev Slot := Color × Bool × Bool

def bit (x : Word) (i : Color) := if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2

def star (x : Word) (i : Color) : Prop := bit x i = none
instance (x : Word) (i : Color) : Decidable (star x i) :=
  inferInstanceAs (Decidable (bit x i = none))

def nstar (x : Word) :=
  (if star x 0 then 1 else 0) + (if star x 1 then 1 else 0) + (if star x 2 then 1 else 0 : ℕ)

def wt (x : Word) := match nstar x with
  | 0 => 8
  | 1 => 4
  | 2 => 2
  | _ => 1

def fits (w : Option Bool) (b : Bool) : Bool := w.isNone || w == some b
def val (x : Word) (p : Point) : ℕ :=
  if fits x.1 p.1 && fits x.2.1 p.2.1 && fits x.2.2 p.2.2 then wt x else 0

def meet (a b : Option Bool) : Bool := a.isNone || b.isNone || a == b
def overlaps (x y : Word) : Bool :=
  meet x.1 y.1 && meet x.2.1 y.2.1 && meet x.2.2 y.2.2

def cost (x y : Word) := if overlaps x y then min (wt x) (wt y) else 0

def loss (x y : Word) : ℕ :=
  if overlaps x y then
    if nstar x = 1 ∧ nstar y = 1 ∧ x ≠ y then 2
    else if nstar x = 2 ∧ (nstar y = 1 ∨ nstar y = 2) ∧
      ((!x.1.isNone && y.1.isNone) || (!x.2.1.isNone && y.2.1.isNone) ||
        (!x.2.2.isNone && y.2.2.isNone)) then 1
    else 0
  else 0

def label (e : Slot) : Word :=
  if e.1 = 0 then (none,some e.2.1,some e.2.2)
  else if e.1 = 1 then (some e.2.1,none,some e.2.2)
  else (some e.2.1,some e.2.2,none)

def eight (f : Point → ℕ) :=
  f (true,true,true)+f (true,true,false)+f (true,false,true)+f (true,false,false)+
  f (false,true,true)+f (false,true,false)+f (false,false,true)+f (false,false,false)

theorem eightSum (f : Point → ℕ) : ∑ p, f p = eight f := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,eight]
  omega

theorem mass : ∀ x : Word, eight (val x) = 8 ∧
    eight (fun p => val x p * val x p) = 8 * wt x ∧ wt x ≤ 8 ∧ nstar x ≤ 3 := by
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem pay : ∀ x y : Word,
    eight (fun p => val x p * val y p) + 8*loss x y ≤ 8 * cost x y := by
  decide +kernel

/-- No strict optimum, or indeed any strict induced subset of the
allowed order, contains an odd cycle in a target-avoiding graph. -/
theorem strictNoOdd {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Finset V} {k : ℕ} (hk : 53 ≤ k) (size : #H ≤ 8*k+1)
    (st : strict G k H) (avoid : ¬ Occurs G H (2*k+1)) : ¬ OddBlock.OddIn G H := by
  intro odd
  obtain ⟨S,t,sub,large,up,attached,ht,h,w,o,nc⟩ :=
    OddBlock.extract G size (by omega) st odd avoid
  have cap : #S + k*t ≤ 8*k+1 := by
    rcases show t = 0 ∨ t = 1 by omega with e|e
    · simpa [e]
    · have := attached e
      rw [e,mul_one]; omega
  have seed := OddLong.long G (by omega) w o nc
  obtain ⟨f,fi,fm,fe⟩ := OddEar.force53 hk ht large cap h w nc seed
  exact avoid ⟨f,fi,fun i => sub (fm i),fe⟩

theorem allowed : ∀ x y : Word, ∀ j : Color, overlaps x y = true →
    star x j ∨ star y j ∨ bit x j = bit y j := by decide +kernel

theorem transverse : ∀ x : Word, nstar x = 2 →
    ∃ i : Color, ∀ y : Word, star y i → nstar y ≠ 3 → 1 ≤ loss x y := by decide +kernel

theorem smallLoss : ∀ x : Word, loss x x = 0 := by decide +kernel

theorem slots : ∀ e : Slot, nstar (label e) = 1 ∧
    (∀ i, star (label e) i ↔ i = e.1) ∧
    (∀ f : Slot, label e = label f → e = f) := by decide +kernel

theorem oneSlot : ∀ x : Word, nstar x = 1 → ∃ e : Slot, label e = x := by decide +kernel

variable {m k : ℕ} {c : Coloring m}

structure Pack (c : Coloring m) (k : ℕ) where
  B : Color → Finset (Vertex m)
  w : Vertex m → Word
  outside : ∀ i x, star (w x) i ↔ x ∉ B i
  separate : ∀ i x, x ∈ B i → ∀ y, y ∈ B i → (c.colourGraph i).Adj x y →
    bit (w x) i ≠ bit (w y) i
  floor : ∀ i, (3*k)/2 ≤ #((univ : Finset (Vertex m)) \ B i)
  cap : ∀ i, ∀ X ⊆ univ \ B i,
    edges (c.colourGraph i) X + ∑ x ∈ X, d (c.colourGraph i) (B i) x ≤ k * #X

section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype V]

def pair (A B : Finset V) (x y : V) : ℕ :=
  if x ∈ A ∧ y ∈ B ∧ G.Adj x y then 1 else 0

theorem pairSum (A B : Finset V) :
    ∑ x, ∑ y, pair G A B x y = ∑ x ∈ A, d G B x := by
  calc
    _ = ∑ x, if x ∈ A then d G B x else 0 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ A
      · rw [if_pos hx]
        unfold d N
        rw [card_filter,← univ_inter B,← sum_ite_mem]
        simp [pair,hx,ite_and]
      simp [pair,hx]
    _ = _ := by rw [sum_ite_mem,univ_inter]

theorem pairSwap (A B : Finset V) :
    ∑ x, ∑ y, pair G A B x y = ∑ x, ∑ y, pair G B A x y := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [pair,G.adj_comm (u:=y) (v:=x)]
  grind

end

namespace Pack
variable (T : Pack c k)

def levelSet (j : Color) (i : ℕ) :=
  (univ \ T.B j).filter fun x => i < wt (T.w x)

def paid (j : Color) (i : ℕ) (x y : Vertex m) :=
  let A := T.levelSet j i
  let G := c.colourGraph j
  pair G A A x y + pair G A (T.B j) x y + pair G (T.B j) A x y

theorem layer (j : Color) (i : ℕ) :
    ∑ x, ∑ y, T.paid j i x y ≤ 2*k*#(T.levelSet j i) := by
  let A := T.levelSet j i
  have h := T.cap j A (filter_subset ..)
  unfold paid
  simp only [sum_add_distrib]
  rw [pairSwap _ (T.B j) (T.levelSet j i),pairSum,pairSum,hand,Nat.mul_assoc]
  unfold A at h; omega

theorem payAt (x y : Vertex m) (ne : x ≠ y) (i : ℕ)
    (cheap : i < cost (T.w x) (T.w y)) :
    1 ≤ T.paid (c.color x y) i x y := by
  let j := c.color x y
  have ov : overlaps (T.w x) (T.w y) = true := by
    by_contra n
    simp [cost,n] at cheap
  rw [cost,if_pos ov] at cheap
  have u := lt_min_iff.mp cheap
  have e : (c.colourGraph j).Adj x y := ⟨ne,rfl⟩
  have one : x ∉ T.B j ∨ y ∉ T.B j := by
    rcases allowed _ _ j ov with a|b|d
    · exact .inl ((T.outside j x).mp a)
    · exact .inr ((T.outside j y).mp b)
    by_contra! h
    exact T.separate j x h.1 y h.2 e d
  change 1 ≤ T.paid j i x y
  by_cases a : x ∈ T.B j <;> by_cases b : y ∈ T.B j
  · exact False.elim (one.elim (fun n => n a) (fun n => n b))
  all_goals simp [paid,pair,levelSet,a,b,u.1,u.2,e]


def due (x y : Vertex m) : ℕ := if x = y then 0 else cost (T.w x) (T.w y)

theorem dueLe (x y : Vertex m) :
    T.due x y ≤ ∑ j : Color, ∑ i ∈ range 8, T.paid j i x y := by
  by_cases e : x = y
  · simp [due,e]
  rw [due,if_neg e]
  let b := cost (T.w x) (T.w y)
  have le : b ≤ 8 := by
    have := (mass (T.w x)).2.2.1
    unfold b cost; split <;> omega
  calc
    b = ∑ _ ∈ range b, 1 := by simp
    _ ≤ ∑ i ∈ range b, T.paid (c.color x y) i x y :=
      sum_le_sum fun i hi => T.payAt x y e i (mem_range.mp hi)
    _ ≤ ∑ i ∈ range 8, T.paid (c.color x y) i x y :=
      sum_le_sum_of_subset_of_nonneg (range_mono le) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := single_le_sum (f:=fun j => ∑ i ∈ range 8, T.paid j i x y)
      (fun _ _ => Nat.zero_le _) (mem_univ _)

theorem totalLayers (j : Color) :
    (∑ i ∈ range 8, #(T.levelSet j i)) =
      ∑ x, if star (T.w x) j then wt (T.w x) else 0 := by
  have re (i : ℕ) : T.levelSet j i =
      univ.filter fun x => star (T.w x) j ∧ i < wt (T.w x) := by
    ext x
    simp [levelSet,T.outside]
  simp only [re,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases a : star (T.w x) j
  · simp only [a,true_and,if_true]
    rw [← card_filter]
    have e : (range 8).filter (fun i => i < wt (T.w x)) = range (wt (T.w x)) := by
      ext i; simp; have := (mass (T.w x)).2.2.1; omega
    rw [e,card_range]
  simp [a]

theorem starCost : ∀ x : Word, (∑ j : Color, if star x j then wt x else 0) =
    nstar x * wt x := by
  intro x
  have u : (univ : Finset Color) = {0,1,2} := by decide
  rw [u]
  simp [nstar,Nat.add_mul,ite_mul,Nat.add_assoc]

theorem totalDue :
    ∑ x, ∑ y, T.due x y ≤ 2*k*∑ x, nstar (T.w x) * wt (T.w x) := by
  have swap (j : Color) :
      (∑ x, ∑ y, ∑ i ∈ range 8, T.paid j i x y) ≤
      2*k*∑ x, if star (T.w x) j then wt (T.w x) else 0 := by
    rw [← T.totalLayers, mul_sum]
    simp_rw [show ∀ x, (∑ y, ∑ i ∈ range 8, T.paid j i x y) =
      ∑ i ∈ range 8, ∑ y, T.paid j i x y from fun x => sum_comm]
    rw [sum_comm]
    exact sum_le_sum (fun i _ => T.layer j i)
  have all := sum_le_sum (s:=univ) fun j _ => swap j
  rw [← mul_sum, sum_comm (s:=univ) (t:=univ) (f:=fun j x => if star (T.w x) j then wt (T.w x) else 0)] at all
  simp only [starCost] at all
  apply le_trans _ all
  have cost := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => T.dueLe x y
  apply le_trans cost
  rw [sum_comm (f:=fun j x => ∑ y, ∑ i ∈ range 8, T.paid j i x y)]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)

def totalLoss := ∑ x, ∑ y, loss (T.w x) (T.w y)
def load (p : Point) := ∑ x, val (T.w x) p

theorem capacity :
    m*m + T.totalLoss ≤ (∑ x, wt (T.w x)) + 2*k*∑ x, nstar (T.w x) * wt (T.w x) := by
  have massSum : (∑ p, T.load p) = m*8 := by
    unfold load
    rw [sum_comm]
    have h := sum_const_nat (s:=univ) (f:=fun x => ∑ p, val (T.w x) p)
      (m:=8) (fun x _ => by rw [eightSum];exact (mass _).1)
    simpa using h
  have low : 8*(m*m) ≤ ∑ p, T.load p * T.load p := by
    have h (p : Point) : m*T.load p + m*T.load p ≤ T.load p*T.load p + m*m := by
      rcases le_total m (T.load p) with h|h
      · obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le h
        rw [eq]; grind
      obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le h
      have g : ∀ b : ℕ, (b+r)*b + (b+r)*b ≤ b*b + (b+r)*(b+r) := by intro b; grind
      exact (show ∀ a b : ℕ, a = b+r → a*b+a*b ≤ b*b+a*a from
        fun a b e => by rw [e]; exact g b) m _ eq
    have all := sum_le_sum (s:=univ) fun p _ => h p
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,massSum,sum_const,smul_eq_mul,
      show #(univ : Finset Point) = 8 by decide,Nat.mul_left_comm m m 8] at all
    rw [Nat.mul_comm m 8, Nat.mul_left_comm m 8] at all
    omega
  have per (x y : Vertex m) :
      (∑ p, val (T.w x) p * val (T.w y) p) + 8*loss (T.w x) (T.w y) ≤
        8*(T.due x y + if y = x then wt (T.w x) else 0) := by
    rw [eightSum]
    by_cases h : x = y
    · subst y; simp [due,smallLoss,(mass _).2.1]
    simpa [due,h,Ne.symm h] using pay (T.w x) (T.w y)
  have all := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => per x y
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true] at all
  have eq : (∑ x, ∑ y, ∑ p, val (T.w x) p * val (T.w y) p) = ∑ p, T.load p*T.load p := by
    unfold load
    simp_rw [show ∀ x, (∑ y, ∑ p, val (T.w x) p * val (T.w y) p) =
      ∑ p, ∑ y, val (T.w x) p * val (T.w y) p from fun x => sum_comm]
    rw [sum_comm]
    simp only [sum_mul_sum]
  rw [eq] at all
  have := T.totalDue
  unfold totalLoss
  omega


def group (i : ℕ) := univ.filter fun x => nstar (T.w x) = i

theorem price (hk : 1 ≤ k) (x : Word) :
    wt x + 2*k*(nstar x * wt x) + (if nstar x = 0 then 8*k-4 else 0) +
    (if nstar x = 2 then 2 else 0) + (if nstar x = 3 then 2*k+3 else 0) = 8*k+4 := by
  have := (mass x).2.2.2
  rcases show nstar x = 0 ∨ nstar x = 1 ∨ nstar x = 2 ∨ nstar x = 3 by omega with h|h|h|h <;>
    simp [wt,h] <;> omega

theorem allowance (hk : 1 ≤ k) (eq : m = 8*k+1) :
    T.totalLoss + #(T.group 0)*(8*k-4) + #(T.group 2)*2 + #(T.group 3)*(2*k+3) ≤ 3*m := by
  have p := sum_congr (s₁:=(univ : Finset (Vertex m))) rfl fun x _ => price hk (T.w x)
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at p
  have tot : m*m + m*3 = 8*(m*k)+m*4 := by
    rw [← Nat.mul_add, show m+3 = 8*k+4 by omega,Nat.mul_add, Nat.mul_left_comm m 8]
  rw [Nat.mul_add #(T.group 3), Nat.mul_left_comm #(T.group 3) 2]
  have a := T.capacity
  unfold group
  omega

theorem faceCharge : #(T.group 2)*((3*k)/2-#(T.group 3)) ≤ T.totalLoss := by
  have row (x : Vertex m) (h : x ∈ T.group 2) :
      (3*k)/2-#(T.group 3) ≤ ∑ y, loss (T.w x) (T.w y) := by
    obtain ⟨i,forced⟩ := transverse _ (mem_filter.mp h).2
    let A := (univ \ T.B i) \ T.group 3
    have cover : univ \ T.B i ⊆ A ∪ T.group 3 := by
      intro y hy; by_cases d : y ∈ T.group 3
      · exact mem_union_right _ d
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy,d⟩)
    have count := (T.floor i).trans ((card_le_card cover).trans (card_union_le ..))
    calc
      _ ≤ ∑ _ ∈ A, 1 := by rw [sum_const,smul_eq_mul,mul_one];omega
      _ ≤ ∑ y ∈ A, loss (T.w x) (T.w y) := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨a,b⟩ := mem_sdiff.mp hy
        exact forced _ ((T.outside i y).mpr (mem_sdiff.mp a).2)
          (fun e => b (mem_filter.mpr ⟨mem_univ _,e⟩))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have tot := sum_le_sum row
  rw [sum_const,smul_eq_mul] at tot
  exact tot.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))

theorem bounds (hk : 53 ≤ k) (eq : m = 8*k+1) :
    T.totalLoss ≤ 24*k+3 ∧ #(T.group 0) ≤ 3 ∧ #(T.group 2) ≤ 18 ∧ #(T.group 3) ≤ 11 := by
  have val := T.allowance (by omega) eq
  have a : #(T.group 0) ≤ 3 := by
    by_contra! bad
    have := Nat.mul_le_mul_right (8*k-4) (show 4 ≤ #(T.group 0) by omega)
    omega
  have b : #(T.group 3) ≤ 11 := by
    by_contra! bad
    have := Nat.mul_le_mul_right (2*k+3) (show 12 ≤ #(T.group 3) by omega)
    omega
  refine ⟨by omega,a,?_,b⟩
  by_contra! bad
  have p := T.faceCharge
  have := Nat.mul_le_mul_right ((3*k)/2-#(T.group 3)) (show 19 ≤ #(T.group 2) by omega)
  omega

end Pack

private theorem sideFloor (hk : 4 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1))
    (j : Color) (B : Finset (Vertex m)) (s : Vertex m → Bool)
    (col : ∀ x ∈ B, ∀ y ∈ B, (c.colourGraph j).Adj x y → s x ≠ s y)
    (cap : ∀ x ∉ B, d (c.colourGraph j) B x ≤ k) :
    (3*k)/2 ≤ #(univ \ B) := by
  let X := univ \ B
  let L := B.filter fun x => s x = false
  let R := B \ L
  have ls : L ⊆ B := filter_subset ..
  have rs : R ⊆ B := sdiff_subset
  have free (A : Finset (Vertex m)) (ab : A ⊆ B)
      (v : Bool) (mono : ∀ x ∈ A, s x = v) : Repair.Free c j A.toList := by
    intro x hx y hy ne e
    have a := mem_toList.mp hx
    have b := mem_toList.mp hy
    exact col x (ab a) y (ab b) ⟨ne,e⟩ ((mono _ a).trans (mono _ b).symm)
  have nd (A : Finset (Vertex m)) (ab : A ⊆ B) : (X.toList ++ A.toList).Nodup := by
    refine List.nodup_append.mpr ⟨X.nodup_toList,A.nodup_toList,?_⟩
    intro x hx y hy h
    subst y
    exact (mem_sdiff.mp (mem_toList.mp hx)).2 (ab (mem_toList.mp hy))
  have degree (A : Finset (Vertex m)) (ab : A ⊆ B) (x : Vertex m) (out : x ∉ B) :
      Repair.contacts c x j A.toList = d (c.colourGraph j) A x := by
    unfold Repair.contacts d N
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (A.nodup_toList.filter _),List.toFinset_filter,toList_toFinset]
    congr 1
    ext y
    rw [mem_filter,mem_filter,decide_eq_true_eq]
    exact ⟨fun p => ⟨p.1,fun e => out (e.symm ▸ ab p.1),p.2⟩,fun p => ⟨p.1,p.2.2⟩⟩
  have fl := free L ls false (fun x hx => (mem_filter.mp hx).2)
  have fr := free R rs true (by
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    simpa [L,a] using b)
  have order : L.toList.length + R.toList.length + X.toList.length = 8*k+1 := by
    have b : #R+#L = #B := card_sdiff_add_card_eq_card ls
    have xs : #X+#B = m := (card_sdiff_add_card_eq_card (subset_univ B)).trans (by simp)
    simp only [length_toList]; omega
  have floor := Repair.correctedAssignment (σ:=0) hk avoid (Repair.sideLawExact hk avoid)
    order (nd L ls) (nd R rs) fl fr (by
      intro x hx
      have out := (mem_sdiff.mp (mem_toList.mp hx)).2
      rw [degree L ls x out,degree R rs x out,← split_d _ ls x]
      exact cap x out)
  simpa only [length_toList,Nat.sub_zero] using floor

private theorem best {V : Type} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∃ B, strict G k B ∧ ∀ X ⊆ univ \ B, edges G X + ∑ x ∈ X, d G B x ≤ k * #X := by
  let f := fun B : Finset V => (edges G B : ℤ) - ↑(k * #B)
  obtain ⟨S,_,max⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨B,_,st,h⟩ := optimize G S k
  refine ⟨B,st,?_⟩
  intro X xs
  have d : Disjoint X B := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (xs hx)).2)
  have m := max (X ∪ B) (mem_univ _)
  have e := split_edges G (show X ⊆ X ∪ B from subset_union_left)
  have rem : (X ∪ B) \ X = B := by
    ext v
    have n : v ∈ B → v ∉ X := fun b x => disjoint_left.mp d x b
    simp; tauto
  rw [rem] at e
  unfold f at m
  rw [card_union_of_disjoint d,Nat.mul_add] at m
  omega

theorem pack (hk : 53 ≤ k) (eq : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1)) :
    Nonempty (Pack c k) := by
  choose B st cap using fun j => best (c.colourGraph j) k
  have no (j : Color) : ¬ OddBlock.OddIn (c.colourGraph j) (B j) := by
    have lim : #(B j) ≤ m := (card_le_univ _).trans (by simp)
    apply strictNoOdd _ hk (by omega) (st j)
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,j,fun _ _ e => fi e,fun i => (fe i).2⟩
  choose side col using fun j => OddBip.bipOfNoOdd _ (no j)
  let b := fun x j => if x ∈ B j then some (side j x) else none
  let w := fun x => (b x 0,b x 1,b x 2)
  have entry (x : Vertex m) (j : Color) : bit (w x) j = b x j := by
    fin_cases j <;> rfl
  refine ⟨⟨B,w,?_,?_,?_,cap⟩⟩
  · intro i x; simp [star,entry,b]
  · intro i x hx y hy e
    simpa [entry,b,hx,hy] using col i x hx y hy e
  · intro i
    apply sideFloor (by omega) eq avoid i (B i) (side i) (col i)
    intro x hx
    have a := cap i {x} (singleton_subset_iff.mpr (by simp [hx]))
    rw [sum_singleton,card_singleton,mul_one] at a
    omega

#print axioms Erdos556.OddAggregate.strictNoOdd
#print axioms Erdos556.OddAggregate.pack
#print axioms Erdos556.OddAggregate.Pack.capacity
#print axioms Erdos556.OddAggregate.Pack.bounds
end Erdos556.OddAggregate
