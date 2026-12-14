import Erdos556.EvenDeletion
import Erdos556.EightSeed
import Erdos556.EvenLarge
import Erdos556.CycleGap

namespace Erdos556.EvenCore
open Finset SimpleGraph Six Levels EvenLarge

lemma numeric {n l T p m : ℕ} (hn : 50 ≤ n) (hl : 8 ≤ l) (he : l % 2 = 0)
    (hu : l+2 ≤ n) (hT : T+4 = 4*n) (hm : m+l ≤ T+1) (hp : p ≤ m)
    (hsave : 6*p+T+6 ≤ 6*(T+1+l))
    (h : (T+6)*T*l ≤ (T+6)*6*(pairs l + l + p) + 36*(l*m)) : False := by
  have pair : 2 * pairs l + l ≤ l*l := by
    have x : 2*pairs l ≤ l*(l-1) := by unfold pairs; omega
    have y : l*(l-1)+l = l*l := by
      rw [← Nat.mul_succ,show (l-1).succ = l by omega]
    omega
  have a := Rat.natCast_le_natCast.mpr h
  have b := Rat.natCast_le_natCast.mpr pair
  have c := Rat.natCast_le_natCast.mpr hm
  have d := Rat.natCast_le_natCast.mpr hp
  have e := Rat.natCast_le_natCast.mpr hsave
  have g := congrArg (fun s : ℕ => (s : Rat)) hT
  have f := Rat.natCast_le_natCast.mpr hu
  have j := Rat.natCast_le_natCast.mpr hn
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at a b c d e f g j
  have eq : (T : Rat) = 4*n-4 := by grind
  have pos : 0 ≤ (T : Rat) + 6 := by have := Rat.natCast_nonneg (a:=T); grind
  have ml : 0 ≤ (l : Rat) := Rat.natCast_nonneg
  have cl := Rat.mul_le_mul_of_nonneg_left c ml
  have bl := Rat.mul_le_mul_of_nonneg_left b pos
  by_cases h8 : l = 8
  · subst l
    have sav := Rat.mul_le_mul_of_nonneg_left e pos
    rw [eq] at sav
    have strict := eight n j
    unfold P at strict
    rw [eq] at a bl cl
    grind
  · have lo : 10 ≤ (l : Rat) := Rat.natCast_le_natCast.mpr (show 10 ≤ l by omega)
    have strict := lower n l j lo (by grind)
    have pm : (p : Rat) + l ≤ T + 1 := by grind
    have cp := Rat.mul_le_mul_of_nonneg_left pm pos
    rw [eq] at cp
    unfold P at strict
    rw [eq] at a bl cl
    grind

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {n T : ℕ}

lemma seed (ht : tight G S T) (hT : 196 ≤ T) (hs : #S ≤ T+1) :
    Occurs G S 8 := by
  let H := G.induce (S : Set V)
  have ne : (univ : Finset ↥S).Nonempty := by
    obtain ⟨x,hx⟩ := ht.1
    exact ⟨⟨x,hx⟩, mem_univ _⟩
  obtain ⟨v,hv,md⟩ := exists_min_image univ (d H univ) ne
  have dv : d H univ v = d G S v.val := by
    rw [← degree_in G S v]
    change d H univ v = H.degree v
    simp [d,N,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have vv := tight_min G ht (by omega) v.val v.property
  have sz : #(univ : Finset ↥S) ≤ 6 * d H univ v := by
    rw [card_univ,Fintype.card_coe,dv]; omega
  exact (occurs_iff_induce G (by decide : 2 ≤ 8)).mpr
    (Eight.seed (G:=H) hv (by omega) md sz)

theorem large_dense (ht : tight G S T) (hn : 50 ≤ n) (he : n % 2 = 0)
    (eq : T+4 = 4*n) (hs : #S ≤ T+1) : Occurs G S n := by
  by_contra no
  have st := seed ht (by omega) hs
  obtain ⟨l,hl,hu,hle,cyc,avoid⟩ :=
    two_step_gap (Occurs G S) (by omega : 8 < n) (by omega) st no
  obtain ⟨f,fi,fm,fe⟩ := cyc
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  have h := charge_delete G ht (by omega) (by omega) hC sub cycle avoid (by omega)
  have s := positive_saving G ht (by omega) hs (by omega) (by omega) hC sub cycle avoid
  have card := card_sdiff_add_card_eq_card sub
  exact numeric hn hl (by omega) hu eq (by omega) (card_le_card (filter_subset ..)) s h

/-- Erdős #556 for all even orders at least 50. The obtained cycle belongs
to a single colour attaining at least a third of the host edges. -/
theorem ramsey_even_large (n : ℕ) (hn : 50 ≤ n) (he : n % 2 = 0) :
    RamseyCycle n (4*n-3) := by
  intro c
  let m := 4*n-3
  let T := m - 1
  have em : m = T+1 := by unfold T m; omega
  have eq : T+4 = 4*n := by omega
  have pos : 0 < m.choose 2 := Nat.choose_pos (by omega)
  obtain ⟨k,hk⟩ := exists_colour_above (m:=m) c (B:=(m.choose 2 - 1)/3) (by omega)
  let H := c.colourGraph k
  have card : #(univ : Finset (Vertex m)) = m := by simp
  have edge : edges H univ = H.edgeFinset.card := by
    have hs := hand H univ
    have dU (x : Vertex m) : d H univ x = H.degree x := by
      simp [d,N,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
    simp only [dU,SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
    omega
  have den : T * #(univ : Finset (Vertex m)) ≤ 6 * edges H univ := by
    rw [card,edge,Nat.mul_comm T]
    change (m.choose 2 - 1) / 3 < H.edgeFinset.card at hk
    rw [Nat.choose_two_right] at hk
    have even : m * T % 2 = 0 := by
      have h : T = 2 * (2*n-2) := by omega
      rw [h,← Nat.mul_assoc,Nat.mul_comm m 2,Nat.mul_assoc,Nat.mul_mod_right]
    change (m * T / 2 - 1) / 3 < H.edgeFinset.card at hk
    omega
  obtain ⟨S,sub,ht⟩ := minimal H (card_pos.mp (by omega)) den
  have sz := card_le_card sub
  obtain ⟨f,fi,_,fe⟩ := large_dense ht hn he eq (by omega)
  exact ⟨f,k,fun _ _ e => fi e,fun i => (fe i).2⟩

#print axioms Erdos556.EvenCore.numeric
#print axioms Erdos556.EvenCore.large_dense
#print axioms Erdos556.EvenCore.ramsey_even_large
end Erdos556.EvenCore
