import Erdos556.NineDense
import Erdos556.NineLayerTables
import Erdos556.OddPaths

/-! Dense-cycle deletion and the eight-vertex exterior exception. -/
namespace Erdos556.Nine.Gap

open Finset Six Levels

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C U : Finset V} {ℓ k : Nat} {a : V → Nat} {p : Nat → Nat}

def tall (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :=
  U.filter fun x => 4 ≤ d G U x

theorem prune (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    edges G U + (∑ x ∈ U, lost G U x) ≤
      edges G (tall G U) + 4*(#U - #(tall G U)) := by
  let D := U \ tall G U
  have sub : tall G U ⊆ U := filter_subset ..
  have ds : D ⊆ U := sdiff_subset
  have eq : U \ D = tall G U := Finset.sdiff_sdiff_eq_self sub
  have cnt : #D = #U - #(tall G U) := card_sdiff_of_subset sub
  have nil : ∀ x ∈ tall G U, lost G U x = 0 :=
    fun _ hx => Nat.sub_eq_zero_of_le (mem_filter.mp hx).2
  have pay : (∑ x ∈ D, (d G U x + lost G U x)) = 4*#D := by
    rw [sum_congr rfl (g:=fun _ => 4) (by
      intro x hx
      obtain ⟨xu,xt⟩ := mem_sdiff.mp hx
      have lt : ¬4 ≤ d G U x := fun e => xt (mem_filter.mpr ⟨xu,e⟩)
      unfold lost
      omega)]
    simp [Nat.mul_comm]
  have part := split_edges G ds
  rw [eq] at part
  rw [sum_add_distrib] at pay
  have e : (∑ x ∈ D, d G U x) = 2*edges G D + ∑ x ∈ D, d G (tall G U) x := by
    simp only [split_d G ds,eq,sum_add_distrib,hand]
  rw [←sum_sdiff sub,sum_eq_zero nil,←cnt]
  change edges G U + ((∑ x ∈ D, lost G U x) + 0) ≤ _
  omega

theorem Ordinary.retains (s : Ordinary G U a ℓ k) (hu : 2 ≤ #U) :
    4 ≤ #(tall G U) := by
  let T := tall G U
  have sub : T ⊆ U := filter_subset ..
  have deg (z : V) (hz : z ∈ U) : d G U z ≤ d G T z + 1 := by
    rw [split_d G sub]
    apply Nat.add_le_add_left
    refine le_trans ?_ (s.sparsity z hz)
    apply card_le_card
    apply filter_subset_filter
    intro x hx
    obtain ⟨xu,xt⟩ := mem_sdiff.mp hx
    have := s.degree _ xu
    have lt : ¬4 ≤ d G U x := fun e => xt (mem_filter.mpr ⟨xu,e⟩)
    exact mem_filter.mpr ⟨xu,by omega⟩
  by_cases ne : T.Nonempty
  · obtain ⟨z,hz⟩ := ne
    have b := deg z (sub hz)
    have lo : 4 ≤ d G U z := (mem_filter.mp hz).2
    have sh : d G T z ≤ #(T.erase z) := by
      rw [←OddPaths.own_drop G z]
      exact card_le_card (filter_subset ..)
    rw [card_erase_of_mem hz] at sh
    change 4 ≤ #T
    omega
  rw [not_nonempty_iff_eq_empty.mp ne] at deg
  simp only [d,N,filter_empty,card_empty,Nat.zero_add] at deg
  have few : ∀ z ∈ U, d G U z ≤ 1 := deg
  have heavy (z) (hz : z ∈ U) : 4 ≤ a z := by
    have := few z hz;have := s.degree z hz;omega
  have huge (z) (hz : z ∈ U) : 5 ≤ a z := by
    have zz := heavy z hz
    by_cases e : 0 < d G U z
    · obtain ⟨y,hy⟩ := card_pos.mp e
      obtain ⟨yu,zy⟩ := mem_filter.mp hy
      have := heavy y yu
      have := s.close z hz y (mem_filter.mpr ⟨yu,by omega⟩) zy
      have := s.rate
      omega
    have := s.degree z hz
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hu
  have := huge _ hx;have := huge _ hy
  have := s.pair _ hx _ hy ne
  have := s.ord
  omega

private theorem direction (i j : Fin 7) :
    ∃ t : Fin 6, i + Fin.ofNat 7 t.val = j ∨ j + Fin.ofNat 7 t.val = i := by
  revert i j
  decide +kernel

private theorem detourEight {f : Fin 7 → V} (s : Rim G S C 7)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (size : #(S \ C) = 8)
    (δ : ∀ u ∈ S \ C, #(S \ C) + 2 ≤ 2*d G (S \ C) u)
    {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (ne : x ≠ y)
    (i : Fin 7) (r : Nat) (hr : r ≤ 5) (left : G.Adj x (f i))
    (right : G.Adj y (f (i + Fin.ofNat 7 r))) : False := by
  obtain ⟨g,gi,gm,gs,gt,ge⟩ :=
    OddPaths.williamson G δ hy hx ne.symm (q:=8-r) (by omega) (by omega)
  let v := fun j => f (i + Fin.ofNat 7 j)
  let w := fun j : Nat => if j ≤ r then v j else
    if h : j-1-r < 8-r then g ⟨j-1-r,h⟩ else x
  have one (j) (h : j ≤ r) : w j = v j := if_pos h
  have two (j) (h : r < j) (k : j < 9) : w j = g ⟨j-1-r,by omega⟩ := by
    simp only [w,if_neg h.not_ge,dif_pos (show j-1-r < 8-r by omega)]
  have sep (a : Nat) (b : Fin (8-r)) : v a ≠ g b :=
    fun e => (mem_sdiff.mp (gm b)).2 (e ▸ fm _)
  apply s.no
  apply occurs_nat G (w:=w)
  · intro j hj
    by_cases le : j ≤ r
    · rw [one _ le];exact s.sub (fm _)
    · rw [two _ (by omega) hj];exact (mem_sdiff.mp (gm _)).1
  · intro j k hj hk e
    by_cases a : j ≤ r <;> by_cases b : k ≤ r
    · rw [one _ a,one _ b] at e
      have eq := congrArg Fin.val (add_left_cancel (fi e))
      simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt (show j < 7 by omega),
        Nat.mod_eq_of_lt (show k < 7 by omega)] using eq
    · rw [one _ a,two _ (by omega) hk] at e
      exact False.elim (sep _ _ e)
    · rw [two _ (by omega) hj,one _ b] at e
      exact False.elim (sep _ _ e.symm)
    · rw [two _ (by omega) hj,two _ (by omega) hk] at e
      have t : j-1-r = k-1-r := congrArg Fin.val (gi e)
      omega
  · intro j hj
    rcases lt_trichotomy j r with h|h|h
    · rw [one _ h.le,one _ h]
      have e := fe (i + Fin.ofNat 7 j)
      rw [next_eq_add_one (by decide),add_assoc,←EvenCore.ofSucc (by decide)] at e
      exact e
    · subst j
      rw [one _ le_rfl,two _ (by omega) hj,show
        (⟨r+1-1-r,by omega⟩ : Fin (8-r)) = ⟨0,by omega⟩ by ext;dsimp;omega,gs]
      exact right.symm
    · rw [two _ h (by omega),two _ (by omega) hj]
      exact ge _ _ (by dsimp;omega)
  · rw [one 0 (by omega),two (9-1) (by omega) (by omega),show
      (⟨9-1-1-r,by omega⟩ : Fin (8-r)) = ⟨8-r-1,by omega⟩ by ext;dsimp;omega,gt]
    simpa [v] using left

theorem eight (s : Rim G S C 7) (size : #(S \ C) = 8)
    (many : 26 ≤ edges G (S \ C)) : edges G S ≤ 56 := by
  let U := S \ C
  have δ : ∀ u ∈ U, #U + 2 ≤ 2*d G U u := by
    intro u hu
    have sub : {u} ⊆ U := singleton_subset_iff.mpr hu
    have h := split_edges G sub
    rw [sum_singleton,sdiff_singleton_eq_erase,OddPaths.own_drop] at h
    have lo := bound_edges G (U.erase u)
    rw [card_erase_of_mem hu,size] at lo
    have one := bound_edges G {u}
    rw [card_singleton] at one
    change edges G (U.erase u) ≤ 21 at lo
    change edges G {u} ≤ 0 at one
    change #U = 8 at size
    change 26 ≤ edges G U at many
    omega
  obtain ⟨f,fi,fm,fe⟩ := s.cycle
  have onto : univ.image f = C := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact fm _
    · simp [s.card,card_image_of_injective _ fi]
  have hit (x : V) (hx : x ∈ level U (d G C) 0) : ∃ i, G.Adj x (f i) := by
    obtain ⟨y,hy⟩ := card_pos.mp (mem_filter.mp hx).2
    obtain ⟨yc,xy⟩ := mem_filter.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp (onto.symm ▸ yc : y ∈ univ.image f)
    exact ⟨i,xy⟩
  have single : #(level U (d G C) 0) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨i,xi⟩ := hit x hx
    obtain ⟨j,yj⟩ := hit y hy
    have xu := (mem_filter.mp hx).1
    have yu := (mem_filter.mp hy).1
    obtain ⟨t,h|h⟩ := direction i j
    · rw [←h] at yj
      exact detourEight s fi fm fe size δ xu yu ne i t.val (by omega) xi yj
    · rw [←h] at xi
      exact detourEight s fi fm fe size δ yu xu (Ne.symm ne) j t.val (by omega) yj xi
  have eq : (∑ x ∈ level U (d G C) 0, d G C x) = ∑ x ∈ U, d G C x := by
    apply sum_subset (filter_subset ..)
    intro x hx no
    exact Nat.eq_zero_of_not_pos (fun e => no (mem_filter.mpr ⟨hx,e⟩))
  have b : (∑ x ∈ U, d G C x) ≤ 7 := by
    rw [←eq]
    have v := sum_le_sum (s:=level U (d G C) 0) (f:=d G C) (g:=fun _ => 7)
      (fun x _ => s.cap x)
    rw [sum_const,smul_eq_mul] at v
    omega
  have c := bound_edges G C
  have u := bound_edges G U
  rw [s.card] at c
  rw [size] at u
  change edges G C ≤ 21 at c
  change edges G U ≤ 28 at u
  have sub : U ⊆ S := sdiff_subset
  rw [split_edges G sub,show S \ U = C from Finset.sdiff_sdiff_eq_self s.sub]
  omega

theorem Catalogue.reduce (s : Rim G S C ℓ) (ord : ℓ = 5 ∨ ℓ = 7)
    (low : 9 ≤ #S) (small : #S ≤ 33) (hd : ∀ x ∈ S, 5 ≤ d G S x)
    (cat : Catalogue G S C ℓ k) (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T)
    (test : denseTest p ℓ (if ℓ = 5 then 10 else 23) #S = true)
    (at15 : ℓ = 7 → p 15 = 56) : edges G S ≤ p #S := by
  let U := S \ C
  let T := tall G U
  have sub : U ⊆ S := sdiff_subset
  have sz : #U = #S-ℓ := by unfold U;rw [card_sdiff_of_subset s.sub,s.card]
  have ts : T ⊆ U := filter_subset ..
  have cnt : #T ≤ #U := card_le_card ts
  have minT : 4 ≤ #T := (cat.ordinary s ord small hd).retains (by change 2 ≤ #U;omega)
  have e : edges G S = edges G C + edges G U + ∑ x ∈ U, d G C x := by
    rw [split_edges G sub,show S \ U = C from Finset.sdiff_sdiff_eq_self s.sub]
  have cost := cat.price s ord small hd
  change edges G C + (∑ x ∈ U, d G C x) ≤
    (if ℓ = 5 then 10 else 23) + #U + (∑ x ∈ U, lost G U x) at cost
  unfold denseTest at test
  simp only [←sz] at test
  have site := extract test cnt
  simp only [Bool.or_eq_true,decide_eq_true_eq] at site
  rcases site with (bad|⟨rfl,eightU,eightT⟩)|bill
  · omega
  · have n : #S = 15 := by omega
    rw [n,at15 rfl]
    by_cases big : 26 ≤ edges G U
    · exact eight s eightU big
    have eq : T = U := eq_of_subset_of_card_le ts (by omega)
    have zero : (∑ x ∈ U, lost G U x) = 0 := by
      apply sum_eq_zero
      intro x hx
      have xt : x ∈ T := eq.symm ▸ hx
      exact Nat.sub_eq_zero_of_le (mem_filter.mp xt).2
    rw [if_neg (by decide : ¬(7:Nat)=5)] at cost
    omega
  · have h := ih T ts
    have del : edges G U + (∑ x ∈ U, lost G U x) ≤ edges G T + 4*(#U-#T) := prune G U
    omega

#print axioms Erdos556.Nine.Gap.Catalogue.reduce
end Erdos556.Nine.Gap
