import Erdos556.EvenMidArithmetic
import Erdos556.LevelsClosure
import Erdos556.EvenDeletion
import Erdos556.CycleGap

namespace Erdos556.Mid
open Finset SimpleGraph Six Levels

/-- A zero-contact vertex can cause at most one unit of missed retained
degree at each singleton. This saves the star-case analysis of missing chords. -/
theorem singles {s z m t : Nat} (h : s+z ≤ m) :
    s * min t z ≤ t * max t (m-t) := by
  by_cases lo : s ≤ t
  · exact Nat.mul_le_mul lo (by omega)
  by_cases hi : t ≤ z
  · rw [min_eq_left hi,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [min_eq_right (by omega)]
  have h' := Nat.mul_le_mul_left (t-z) (show t ≤ s by omega)
  rw [Nat.sub_mul,Nat.sub_mul] at h'
  have hh := Nat.mul_le_mul_left t (show s+z ≤ max t (m-t)+t by omega)
  rw [Nat.mul_add,Nat.mul_add] at hh
  rw [Nat.mul_comm s z]
  rw [Nat.mul_comm z t] at h'
  have hts := Nat.mul_le_mul_right s (show z ≤ t by omega)
  have ht := Nat.mul_le_mul_left t (show z ≤ t by omega)
  omega

theorem local_cost (a t b r z : Nat) (hr : 2 ≤ a → r = b) (hz : a = 1 → b ≤ r+z) :
    (t+1)*a ≤ a*(r+1) + (t+1)*(t-b) + t*(a-1-t) + (if a = 1 then min t z else 0) := by
  by_cases zero : a = 0
  · simp [zero]
  by_cases one : a = 1
  · have h := hz one
    have e : t-b ≤ (t+1)*(t-b) := by rw [Nat.succ_mul];omega
    rw [if_pos one,one,Nat.one_mul,Nat.mul_one]
    omega
  rw [if_neg one,hr (by omega)]
  have lo : (t+1)*a ≤ a*(b+1)+a*(t-b) := by
    rw [← Nat.mul_add,Nat.mul_comm (t+1)]
    exact Nat.mul_le_mul_left _ (by omega)
  have y := Nat.mul_le_mul_right (t-b) (show a ≤ (t+1)+(a-1-t) by omega)
  rw [Nat.add_mul] at y
  have q := Nat.mul_le_mul_left (a-1-t) (show t-b ≤ t by omega)
  rw [Nat.mul_comm (a-1-t) t] at q
  omega

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C U : Finset V} {l t : Nat} {a : V → Nat}

omit [DecidableEq V] in
theorem ordinary {c : Nat} (hc : ∀ x ∈ U, a x ≤ c) :
    (∑ x ∈ U, a x) ≤ #U + (c-1)*#(level U a 1) := by
  have e : (∑ x ∈ U, a x) ≤ ∑ x ∈ U, (1 + if 1 < a x then c-1 else 0) := by
    apply sum_le_sum
    intro x hx
    have := hc x hx
    split <;> omega
  rw [sum_add_distrib,← sum_filter] at e
  simpa [level,mul_comm] using e

theorem parameters (hl : 6 ≤ l) (he : l % 2 = 0) (ht : l/2 ≤ t+1)
    (cap : ∀ x ∈ U, a x ≤ l)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x+a y ≤ l+1) :
    ∃ b j, (b = 1 ∨ l/2 < b) ∧ b ≤ l ∧
      (if b = 1 then 0 else 1)+j = #(level U a 1) ∧
      (∑ x ∈ U, a x) ≤ raw l #U b j ∧ (∑ x ∈ U, (a x-1-t)) ≤ b-1-t := by
  by_cases ex : ∃ x ∈ U, l/2 < a x
  · obtain ⟨x,hx,dx⟩ := ex
    have ax := cap x hx
    have he' : a x ≠ 1 := by omega
    let c := min (l/2) (l+1-a x)
    let R := U.erase x
    have rest : ∀ y ∈ R, a y ≤ c := by
      intro y hy
      obtain ⟨ne,hy⟩ := mem_erase.mp hy
      have h := pair y hy x hx ne
      exact le_min (by omega) (by omega)
    have eq : level R a 1 = (level U a 1).erase x := by
      ext u
      simp [level,R]
      grind
    have hm : x ∈ level U a 1 := mem_filter.mpr ⟨hx,by omega⟩
    refine ⟨a x,#(level R a 1),Or.inr dx,ax,?_,?_,?_⟩
    · rw [eq,if_neg he',card_erase_of_mem hm]
      have := card_pos.mpr ⟨_,hm⟩
      omega
    · have h := ordinary rest
      have e := add_sum_erase U a hx
      have r : #R+1 = #U := card_erase_add_one hx
      change a x + (∑ y ∈ R, a y) = _ at e
      change _ ≤ #U+(c-1)*_+(a x-1)
      omega
    · have e := add_sum_erase U (fun y => a y-1-t) hx
      have z : ∑ y ∈ R, (a y-1-t) = 0 := sum_eq_zero fun y hy => by
        have h := (rest y hy).trans (min_le_left _ _)
        omega
      unfold R at z
      rw [z] at e
      omega
  · have lo : ∀ x ∈ U, a x ≤ l/2 := fun x hx => le_of_not_gt fun h => ex ⟨x,hx,h⟩
    refine ⟨1,#(level U a 1),Or.inl rfl,by omega,by simp,?_,?_⟩
    · simpa [raw,min_eq_left (show l/2 ≤ l by omega)] using ordinary lo
    · have z : ∑ x ∈ U, (a x-1-t) = 0 := sum_eq_zero fun x hx => by
        have := lo x hx
        omega
      omega

theorem witness (hl : 6 ≤ l) (he : l % 2 = 0) (ht : l/2 ≤ t+1)
    (cap : ∀ x ∈ U, a x ≤ l)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x+a y ≤ l+1)
    (hb : Budget G U a l) :
    ∃ b j, Contact l #U (∑ x ∈ U, a x) (∑ x ∈ U, (t-d G U x)) b j t := by
  obtain ⟨b,j,hs,btop,eq,raw',exp⟩ := parameters hl he ht cap pair
  let H := level U a 1
  let Z := U.filter fun x => a x = 0
  let R := U.filter fun x => a x = 1
  let J := retained G a
  have card : #R + #Z ≤ #U - #H := by
    have s : R ∪ Z ⊆ U \ H := by
      intro y hy
      simp only [R,Z,mem_union,mem_filter] at hy
      simp only [mem_sdiff,H,level,mem_filter]
      rcases hy with h|h <;> exact ⟨h.1,fun e => by have := e.2;have := h.2;omega⟩
    have d' : Disjoint R Z := disjoint_left.mpr (fun x hx hy =>
      by have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega)
    have e := card_le_card s
    rw [card_union_of_disjoint d',card_sdiff_of_subset (show H ⊆ U from filter_subset ..)] at e
    exact e
  have hr (x : V) (e : 2 ≤ a x) : d J U x = d G U x := by
    unfold d
    congr 1
    ext y
    simp only [N,mem_filter]
    change (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y) ↔ _
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by omega⟩⟩
  have hz (x : V) (e : a x = 1) : d G U x ≤ d J U x + #Z := by
    have s : N G U x ⊆ N J U x ∪ Z := by
      intro y hy
      obtain ⟨yu,xy⟩ := mem_filter.mp hy
      by_cases h : a y = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨yu,h⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨yu,xy,by omega⟩)
    exact (card_le_card s).trans (card_union_le ..)
  have h := sum_le_sum (s:=U) (fun x _ =>
    local_cost (a x) t (d G U x) (d J U x) #Z (hr x) (hz x))
  simp only [sum_add_distrib,← mul_sum] at h
  rw [← sum_filter,sum_const] at h
  change _ ≤ _ + #R * min t #Z at h
  refine ⟨b,j,hs,btop,eq.trans_le (card_le_card (filter_subset ..)),raw',?_⟩
  unfold toll
  rw [show #U-(if b=1 then 0 else 1)-j = #U-#H by rw [Nat.sub_sub,eq]]
  have ex' := Nat.mul_le_mul_left t exp
  have single := singles (t:=t) card
  change (∑ x ∈ U, a x * (d J U x+1)) ≤ l*#U at hb
  omega

theorem peel_cost (p : Nat → Nat) (ih : ∀ T ⊆ U, edges G T ≤ p #T) (t : Nat) :
    ∃ u ≤ #U, edges G U + (∑ x ∈ U, (t-d G U x)) ≤ p u + t*(#U-u) := by
  let X := U.filter fun x => d G U x < t
  have sub : X ⊆ U := filter_subset ..
  have c := EvenCore.peel G sub
  have e := ih _ (sdiff_subset (s:=U) (t:=X))
  have move : (∑ x ∈ X, (t-d G U x)) = ∑ x ∈ U, (t-d G U x) := by
    apply sum_subset sub
    intro x hx hx'
    have : ¬d G U x < t := fun h => hx' (mem_filter.mpr ⟨hx,h⟩)
    omega
  have z : (∑ x ∈ X, d G U x) + (∑ x ∈ U, (t-d G U x)) = t*#X := by
    rw [← move,← sum_add_distrib]
    have h : ∑ x ∈ X, (d G U x + (t-d G U x)) = ∑ _ ∈ X, t :=
      sum_congr rfl fun x hx => Nat.add_sub_of_le (mem_filter.mp hx).2.le
    rw [h,sum_const,mul_comm]
    rfl
  have ci := card_sdiff_add_card_eq_card sub
  refine ⟨#(U \ X),by omega,?_⟩
  rw [show #U - #(U \ X) = #X by omega]
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem no_six (hf : ¬ Occurs G S 6) : NoSix G S := by
  intro a ha b hb c hc e he f hf' g hg hn ab bc ce ef fg ga
  let L := [a,b,c,e,f,g]
  let q : Fin 6 → V := fun i => L.get ⟨i.val,by exact i.isLt⟩
  apply hf
  refine ⟨q,?_,?_,?_⟩
  · intro x y eq
    exact Fin.ext (congrArg Fin.val (List.nodup_iff_injective_get.mp hn eq))
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact he
    · exact hf'
    · exact hg
  · intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact ce
    · exact ef
    · exact fg
    · exact ga

theorem deletion {code aux : Nat} (hl : 6 ≤ l) (he : l % 2 = 0)
    (cycle : Occurs G S l) (avoid : ¬ Occurs G S (l+2))
    (ih : ∀ T ⊂ S, edges G T ≤ lookup code #T)
    (check : opt code aux #S l = true) :
    edges G S ≤ lookup code #S := by
  obtain ⟨f,inj,mem,adj⟩ := cycle
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem i
  have hC : #C = l := by simp [C,card_image_of_injective _ inj]
  have ring : Occurs G C l := ⟨f,inj,fun i => mem_image_of_mem _ (mem_univ i),adj⟩
  let U := S \ C
  have hu : #U = #S-l := by unfold U;rw [card_sdiff_of_subset sub,hC]
  have us : U ⊂ S := by
    have := card_le_card sub
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
    intro eq;rw [eq] at hu;omega
  have ind : ∀ T ⊆ U, edges G T ≤ lookup code #T := fun _ h =>
    ih _ (Finset.ssubset_of_subset_of_ssubset h us)
  have cap : ∀ x ∈ U, d G C x ≤ l := fun x _ =>
    (card_le_card (show N G C x ⊆ C from filter_subset ..)).trans hC.le
  have eq : edges G S = edges G U + edges G C + ∑ x ∈ U, d G C x := by
    have e := split_edges G sub
    have r : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [e,r]
  have ec := bound_edges G C
  rw [hC] at ec
  apply opt_sound check
  dsimp only
  rw [← hu]
  by_cases lo : edges G C ≤ pairs l - (l-4)
  · right;right
    intro t ht
    obtain ⟨u,hu',eh⟩ := peel_cost G _ ind t
    have pair := pair_cap G (by omega) hC sub ring avoid
    have budget := EvenCore.charge G (by omega) he hC sub ring avoid
    obtain ⟨b,j,cont⟩ := witness G hl he ht cap pair budget
    refine ⟨u,hu',_,_,b,j,cont,?_⟩
    omega
  rcases near_delete G ind (near_shape G S C hl sub hC avoid (by omega)) cap with e|⟨u,h,e⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨u,h,by omega⟩)

theorem graph_bound {n upper code aux : Nat} (hn : 14 ≤ n) (he : n%2=0)
    (hu : n ≤ upper) (cert : certificate upper code aux = true)
    (hs : #S ≤ 4*upper-3) (free : ¬ Occurs G S n) :
    edges G S ≤ lookup code #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have h := extract cert hs
    simp only [row,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨small,opts⟩
    · exact (bound_edges G S).trans h
    by_cases h6 : Occurs G S 6
    · obtain ⟨l,hl,hln,he',cycle,avoid⟩ :=
        two_step_gap (Occurs G S) (by omega : 6 < n) (by omega) h6 free
      have len : l ≤ #S := by
        obtain ⟨f,inj,mem,_⟩ := cycle
        have s : univ.image f ⊆ S := by
          intro x hx
          obtain ⟨i,_,rfl⟩ := mem_image.mp hx
          exact mem i
        simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using card_le_card s
      have opt' := extract opts (show l/2 ≤ upper/2 by omega)
      rw [if_pos (by omega),show 2*(l/2)=l by omega] at opt'
      refine deletion G hl he' cycle avoid ?_ opt'
      intro T ht
      refine ih T ht ((card_le_card ht.subset).trans hs) ?_
      rintro ⟨v,vi,vm,va⟩
      exact free ⟨v,vi,fun i => ht.subset (vm i),va⟩
    · exact base_sound small (six_quadratic G (no_six G h6))

theorem ramsey_mid (n : Nat) (hn : 14 ≤ n) (hi : n ≤ 48) (he : n%2 = 0) :
    RamseyCycle n (4*n-3) := by
  obtain ⟨N,code,aux,hu,cert,dense⟩ := finite_cases n hn hi he
  intro c
  have h : 3 * lookup code (4*n-3) < (4*n-3).choose 2 := by
    rw [Nat.choose_two_right]
    exact dense
  obtain ⟨k,hk⟩ := exists_colour_above c h
  let g := c.colourGraph k
  by_contra no
  have f : ¬Occurs g univ n := by
    rintro ⟨v,inj,_,adj⟩
    exact no ⟨v,k,fun _ _ e => inj e,fun i => (adj i).2⟩
  have card : #(univ : Finset (Vertex (4*n-3))) = 4*n-3 := by simp
  have b := graph_bound g hn he hu cert (by rw [card];omega) f
  have eq (v : Vertex (4*n-3)) : d g univ v = g.degree v := by
    simp [d,Six.N,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have hs := hand g univ
  simp only [eq,SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
  change lookup code (4*n-3) < g.edgeFinset.card at hk
  rw [card] at b
  omega

end Erdos556.Mid
#print axioms Erdos556.Mid.witness
#print axioms Erdos556.Mid.graph_bound
#print axioms Erdos556.Mid.ramsey_mid
