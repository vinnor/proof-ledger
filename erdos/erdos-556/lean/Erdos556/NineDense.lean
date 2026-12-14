import Erdos556.NineCircular

/-! Ordinary dense-cycle charging for the H empty-core case.
Only the private-neighbour and adjacent-contact conclusions of the
internal catalogue are needed. -/
namespace Erdos556.Nine.Gap

open Finset Six Levels

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {a : V → Nat} {ℓ k : Nat}

def lost (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x : V) :=
  4 - d G U x

def reward (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (a : V → Nat) (x : V) : Nat :=
  let r := d G (level U a 0) x
  if r = 0 then 0 else a x - 1 - (4-r)

def winners (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (a : V → Nat) :=
  (level U a 0).filter fun x => 0 < reward G U a x

structure Ordinary (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (a : V → Nat) (ℓ k : Nat) : Prop where
  size : #U + ℓ ≤ 33
  ord : ℓ = 5 ∨ ℓ = 7
  rate : k ≤ 3
  cap : ∀ x ∈ U, a x ≤ ℓ
  pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ ℓ+1
  degree : ∀ x ∈ U, 5 ≤ a x + d G U x
  unique : ∀ x ∈ level U a 1, ∀ y ∈ level U a 0,
    ∀ z ∈ U, G.Adj z x → G.Adj z y → x = y
  close : ∀ x ∈ U, ∀ y ∈ level U a 0, G.Adj x y → a x ≤ k

namespace Ordinary

local notation "P" => level U a 0
local notation "H" => level U a 1
local notation "Z" => U \ level U a 0
local notation "W" => winners G U a

omit [DecidableEq V] in
theorem sparsity (s : Ordinary G U a ℓ k) (z : V) (hz : z ∈ U) : d G H z ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  exact s.unique x hx y (levelSub (by decide : 0 ≤ 1) hy) z hz ex ey

omit [DecidableEq V] in
theorem winner (s : Ordinary G U a ℓ k) (x : V) (hx : x ∈ W) :
    x ∈ H ∧ a x ≤ k ∧ 3 ≤ d G P x ∧
    5 * reward G U a x ≤ (k-1)*(d G P x+1) := by
  obtain ⟨xp,pay⟩ := mem_filter.mp hx
  have xu := (mem_filter.mp xp).1
  have r : 0 < d G P x := by unfold reward at pay; dsimp only at pay; split at pay <;> omega
  obtain ⟨y,hy⟩ := card_pos.mp r
  obtain ⟨yp,ex⟩ := mem_filter.mp hy
  have cap := s.close _ xu _ yp ex
  have rate := s.rate
  simp only [reward,if_neg r.ne'] at pay ⊢
  refine ⟨mem_filter.mpr ⟨xu,by omega⟩,cap,by omega,?_⟩
  have hk : k=2 ∨ k=3 := by omega
  rcases hk with rfl|rfl <;> simp only [Nat.reduceSub,Nat.one_mul] <;> omega


omit [DecidableEq V] in
theorem leaf (s : Ordinary G U a ℓ k) {x y : V}
    (hx : x ∈ W) (hy : y ∈ P) (xy : G.Adj x y) :
    a y = 1 ∧ d G P y ≤ 1 := by
  obtain ⟨xh,_,r,_⟩ := s.winner _ hx
  obtain ⟨yu,yp⟩ := mem_filter.mp hy
  have xu := (mem_filter.mp xh).1
  have single : a y = 1 := by
    by_contra h
    have yh : y ∈ H := mem_filter.mpr ⟨yu,by omega⟩
    have sub : N G P x ⊆ {y} := by
      intro z hz
      obtain ⟨zp,ez⟩ := mem_filter.mp hz
      exact mem_singleton.mpr (s.unique _ yh _ zp _ xu xy ez).symm
    have b : d G P x ≤ 1 := (card_le_card sub).trans (card_singleton _).le
    omega
  refine ⟨single,?_⟩
  have sub : N G P y ⊆ {x} := by
    intro z hz
    obtain ⟨zp,ez⟩ := mem_filter.mp hz
    exact mem_singleton.mpr (s.unique _ xh _ zp _ yu xy.symm ez).symm
  exact (card_le_card sub).trans (card_singleton _).le

omit [DecidableEq V] in
private theorem flip (A B : Finset V) :
    (∑ x ∈ A, d G B x) = ∑ y ∈ B, d G A y := by
  simpa [d] using sum_cross_weighted G A B (fun _ => 1)

theorem groups (s : Ordinary G U a ℓ k) :
    5*(∑ x ∈ W, reward G U a x) ≤ (k-1)*#P := by
  have sub : W ⊆ P := filter_subset ..
  have cost : (∑ x ∈ W, d G P x) ≤ #P - #W := by
    rw [flip,←card_sdiff_of_subset sub]
    have eq : ∀ x ∈ W, d G W x = 0 := by
      intro x hx
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨yw,e⟩ := mem_filter.mp hy
      have b := (s.leaf hx (sub yw) e).1
      exact (Nat.lt_irrefl 1) (b ▸ (mem_filter.mp (s.winner _ yw).1).2)
    rw [←sum_sdiff sub,sum_eq_zero eq,add_zero]
    have sum : (∑ x ∈ P \ W, d G W x) ≤ ∑ _ ∈ P \ W, 1 := by
      apply sum_le_sum
      intro x hx
      have xu := (mem_filter.mp (mem_sdiff.mp hx).1).1
      apply le_trans _ (s.sparsity _ xu)
      exact card_le_card (filter_subset_filter _ fun y hy => (s.winner _ hy).1)
    simpa using sum
  rw [mul_sum]
  apply le_trans (sum_le_sum (s:=W) (fun x hx => (s.winner x hx).2.2.2))
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  apply Nat.mul_le_mul_left
  have := card_le_card sub
  omega

theorem save (s : Ordinary G U a ℓ k) :
    (∑ x ∈ H, d G Z x) + (if (W).Nonempty then 3 else 0) ≤ #Z := by
  rw [flip]
  have sub : Z ⊆ U := sdiff_subset
  have small (T : Finset V) (h : T ⊆ Z) : (∑ x ∈ T, d G H x) ≤ #T := by
    simpa using sum_le_sum (s:=T) (f:=fun x => d G H x) (g:=fun _ => 1)
      (fun x hx => s.sparsity x (sub (h hx)))
  split
  next w =>
    obtain ⟨x,hx⟩ := w
    obtain ⟨xh,_,r,_⟩ := s.winner _ hx
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(N G P x) from lt_of_lt_of_le (by decide) r)
    obtain ⟨yp,xy⟩ := mem_filter.mp hy
    have yu := (mem_filter.mp yp).1
    obtain ⟨single,b⟩ := s.leaf hx yp xy
    have dy := s.degree y yu
    rw [split_d G (show P ⊆ U from filter_subset ..)] at dy
    have mn : 3 ≤ #(N G Z y) := by change 3 ≤ d G Z y; omega
    have nb : N G Z y ⊆ Z := filter_subset ..
    have zero : ∀ z ∈ N G Z y, d G H z = 0 := by
      intro z hz
      obtain ⟨zu,yz⟩ := mem_filter.mp hz
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨vh,zv⟩ := mem_filter.mp hv
      have e := s.unique v vh y yp z (sub zu) zv yz.symm
      have := (mem_filter.mp vh).2
      rw [e] at this
      omega
    have st := small _ (sdiff_subset (t:=N G Z y))
    rw [card_sdiff_of_subset nb] at st
    rw [←sum_sdiff nb,sum_eq_zero zero]
    have := card_le_card nb
    omega
  next _ => simpa using small Z (Subset.refl _)

omit [DecidableEq V] in
theorem over (s : Ordinary G U a ℓ k) :
    (∑ x ∈ P, (a x - 5)) ≤
      (if ℓ = 5 then 0 else if (W).Nonempty then 1 else 2) := by
  have h : ∀ x ∈ P, a x ≤ ℓ := fun x hx => s.cap _ (mem_filter.mp hx).1
  split
  next five =>
    exact (sum_eq_zero fun x hx => Nat.sub_eq_zero_of_le ((h _ hx).trans five.le)).le
  next not5 =>
    have seven := s.ord.resolve_left not5
    by_cases ex : ∃ x ∈ P, 5 < a x
    · obtain ⟨x,xp,big⟩ := ex
      have xu := (mem_filter.mp xp).1
      have other (y) (yp : y ∈ P) (ne : y ≠ x) : a x+a y ≤ ℓ+1 :=
        s.pair _ xu _ (mem_filter.mp yp).1 ne.symm
      rw [sum_eq_single_of_mem x xp (fun y yp ne => Nat.sub_eq_zero_of_le
        (by have := other _ yp ne; omega))]
      split
      next w =>
        obtain ⟨y,hy⟩ := w
        obtain ⟨yh,cap,_,_⟩ := s.winner _ hy
        have ne : y ≠ x := by intro e; rw [e] at cap; have := s.rate; omega
        have := other _ (mem_filter.mp hy).1 ne
        have := (mem_filter.mp yh).2
        omega
      next _ => have := h x xp; omega
    · rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le
        (le_of_not_gt (fun e => ex ⟨x,hx,e⟩)))]
      exact Nat.zero_le _

theorem account :
    (∑ x ∈ U, a x) ≤ #P + (∑ x ∈ U, lost G U x) +
      (∑ x ∈ H, d G Z x) + (∑ x ∈ P, (a x - 5)) +
      ∑ x ∈ W, reward G U a x := by
  have sub : P ⊆ U := filter_subset ..
  have aux : (∑ x ∈ U, a x) = ∑ x ∈ P, a x := by
    symm
    apply sum_subset sub
    intro x hx no
    exact Nat.eq_zero_of_not_pos (fun t => no (mem_filter.mpr ⟨hx,t⟩))
  have pos : (∑ x ∈ W, reward G U a x) = ∑ x ∈ P, reward G U a x := by
    apply sum_subset (filter_subset ..)
    intro x hx no
    exact Nat.eq_zero_of_not_pos (fun t => no (mem_filter.mpr ⟨hx,t⟩))
  have eq : H = (P).filter fun x => 1 < a x := by
    ext x
    simp only [level,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,by have := h.2;omega⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [aux,pos,eq,sum_filter]
  have cost := sum_le_sum_of_subset sub (f:=lost G U)
  have item : (∑ x ∈ P, a x) ≤ ∑ x ∈ P,
      (1 + lost G U x + (if 1 < a x then d G Z x else 0) + (a x - 5) + reward G U a x) := by
    refine sum_le_sum fun x _ => ?_
    simp only [lost,reward,split_d G sub]
    split <;> split <;> omega
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at item
  omega

def allowance (ℓ k : Nat) :=
  if ℓ = 5 then if k ≤ 1 then 0 else 2
  else if k ≤ 2 then 2 else 7

theorem bill (s : Ordinary G U a ℓ k) (legal : ℓ = 5 → k ≤ 2) :
    (∑ x ∈ U, a x) ≤ #U + (∑ x ∈ U, lost G U x) + allowance ℓ k := by
  have sub : P ⊆ U := filter_subset ..
  have part : #Z + #P = #U := by rw [card_sdiff_of_subset sub];have := card_le_card sub;omega
  have total := account (G:=G) (U:=U) (a:=a)
  have g := s.groups
  have v := s.over
  have z := s.save
  have n := s.size
  have r := s.rate
  have ord := s.ord
  by_cases ex : (W).Nonempty
  · rw [if_pos ex] at z v
    have k' : k = 2 ∨ k = 3 := by
      obtain ⟨x,hx⟩ := ex
      obtain ⟨xh,c,_,_⟩ := s.winner x hx
      have := (mem_filter.mp xh).2
      omega
    unfold allowance
    rcases k' with rfl|rfl <;> simp only [Nat.reduceSub,Nat.one_mul] at g <;>
      split <;> split <;> split at v <;> omega
  · rw [if_neg ex] at z v
    rw [not_nonempty_iff_eq_empty.mp ex,sum_empty] at total
    unfold allowance
    split <;> split <;> split at v <;> omega
end Ordinary

/-- Catalogue output required for the ordinary dense-cycle classes.
The capacities are explicit; no choice of cycle minimizing chords is needed. -/
structure Catalogue (G : SimpleGraph V) [DecidableRel G.Adj]
    (S C : Finset V) (ℓ k : Nat) : Prop where
  rate : k ≤ 3
  legal : ℓ = 5 → k ≤ 2
  bound : edges G C + Ordinary.allowance ℓ k ≤ (if ℓ = 5 then 10 else 23)
  unique : ∀ x ∈ level (S \ C) (d G C) 1, ∀ y ∈ level (S \ C) (d G C) 0,
    ∀ z ∈ S \ C, G.Adj z x → G.Adj z y → x = y
  close : ∀ x ∈ S \ C, ∀ y ∈ level (S \ C) (d G C) 0, G.Adj x y → d G C x ≤ k

variable {S C : Finset V}

theorem Catalogue.ordinary (s : Rim G S C ℓ) (ord : ℓ = 5 ∨ ℓ = 7)
    (small : #S ≤ 33) (hd : ∀ x ∈ S, 5 ≤ d G S x) (cat : Catalogue G S C ℓ k) :
    Ordinary G (S \ C) (d G C) ℓ k := by
  refine ⟨?_,ord,cat.rate,fun x _ => s.cap x,
    pair_cap G s.size s.card s.sub s.cycle s.no,?_,cat.unique,cat.close⟩
  · rw [card_sdiff_of_subset s.sub,s.card];have := card_le_card s.sub;rw [s.card] at this;omega
  · intro x hx
    rw [←split_d G s.sub]
    exact hd _ (mem_sdiff.mp hx).1

theorem Catalogue.price (s : Rim G S C ℓ) (ord : ℓ = 5 ∨ ℓ = 7)
    (small : #S ≤ 33) (hd : ∀ x ∈ S, 5 ≤ d G S x) (cat : Catalogue G S C ℓ k) :
    edges G C + (∑ x ∈ S \ C, d G C x) ≤
      (if ℓ = 5 then 10 else 23) + #(S \ C) + (∑ x ∈ S \ C, lost G (S \ C) x) := by
  have h := (cat.ordinary s ord small hd).bill cat.legal
  have b := cat.bound
  omega

#print axioms Erdos556.Nine.Gap.Catalogue.price
end Erdos556.Nine.Gap
