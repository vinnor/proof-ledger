import Erdos556.NinePrune
import Erdos556.NineOddBase
import Erdos556.NineLargeOrder
import Erdos556.NineAnchored
set_option Elab.async false

/-! Supplement H.  Pass from the base bound to the five- and seven-rim
profiles, and apply the resulting edge bound to an empty bipartite
optimum.  The only separate input is the finite dense-rim catalogue. -/
namespace Erdos556.Nine.Gap

open Finset SimpleGraph Six Levels OddBlock

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ℓ : Nat} {S C : Finset V}

private def profile (ℓ : Nat) := if ℓ=5 then five else seven
private def prior (ℓ : Nat) := if ℓ=5 then base else five
private def inner (ℓ : Nat) := if ℓ=5 then 7 else 15

private theorem raiseRim (r : Rim G S C ℓ) (ord : ℓ=5 ∨ ℓ=7)
    (low : 9 ≤ #S) (small : #S ≤ 33) (hd : ∀ x ∈ S, 5 ≤ d G S x)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ profile ℓ #T)
    (cat : (if ℓ=5 then 8 else 16) ≤ edges G C → ∃ k, Catalogue G S C ℓ k) :
    edges G S ≤ profile ℓ #S := by
  have line := extract bridgeTable small
  rw [bridgeTest,if_neg (by omega)] at line
  simp only [Bool.and_eq_true,decide_eq_true_eq] at line
  by_cases dense : (if ℓ=5 then 8 else 16) ≤ edges G C
  · obtain ⟨_,book⟩ := cat dense
    apply Catalogue.reduce r ord low small hd book ih
    · rcases ord with rfl|rfl
      · exact line.2.1.2
      exact line.2.2
    rintro rfl;decide
  have cap : edges G C ≤ inner ℓ := by
    unfold inner;split_ifs at dense ⊢ <;> omega
  have room : inner ℓ ≤ profile ℓ #S := by
    rcases ord with rfl|rfl
    · exact line.2.1.1.2.2.1
    exact line.2.1.1.2.2.2
  have a := thin #S low small
  have test : ∀ H L E A, Layers (profile ℓ) H L ℓ #(S \ C) E A →
      E + A ≤ profile ℓ #S - inner ℓ := by
    rw [card_sdiff_of_subset r.sub,r.card]
    rcases ord with rfl|rfl
    · exact a.1
    exact a.2
  have bound := r.reduce (by omega) ih test
  omega

private theorem liftBound (G : SimpleGraph V) [DecidableRel G.Adj]
    (cat : ∀ {W C : Finset V} {ℓ : Nat}, Rim G W C ℓ → (ℓ=5 ∨ ℓ=7) →
      (if ℓ=5 then 8 else 16) ≤ edges G C → ∃ k, Catalogue G W C ℓ k)
    (ord : ℓ=5 ∨ ℓ=7) (S : Finset V) (small : #S ≤ 33)
    (miss : ¬Occurs G S (ℓ+2))
    (previous : ∀ T ⊆ S, ¬Occurs G T ℓ → edges G T ≤ prior ℓ #T) :
    edges G S ≤ profile ℓ #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have line := extract bridgeTable small
    rw [bridgeTest,Bool.and_eq_true,decide_eq_true_eq] at line
    by_cases present : Occurs G S ℓ
    case neg =>
      apply (previous S (Subset.refl _) present).trans
      rcases ord with rfl|rfl
      · exact line.1.1
      exact line.1.2
    by_cases low : 9 ≤ #S
    case neg =>
      have a := extract baseTable small
      rw [baseTest,if_pos (by omega),decide_eq_true_eq] at a
      apply ((bound_edges G S).trans a).trans
      rcases ord with rfl|rfl
      · exact line.1.1
      exact line.1.1.trans line.1.2
    have bound (T : Finset V) (lt : T ⊂ S) : edges G T ≤ profile ℓ #T := by
      apply ih T lt ((card_lt_card lt).le.trans small) _ (fun U ut => previous U (ut.trans lt.1))
      rintro ⟨v,inj,m,a⟩
      exact miss ⟨v,inj,fun i => lt.1 (m i),a⟩
    by_cases high : ∀ x ∈ S, 5 ≤ d G S x
    case neg =>
      push Not at high
      obtain ⟨x,hx,q⟩ := high
      have e := split_edges G (singleton_subset_iff.mpr hx)
      have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
      have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
      rw [sdiff_singleton_eq_erase,one,sum_singleton] at e
      have s := bound _ (erase_ssubset hx)
      rw [card_erase_of_mem hx] at s
      rw [if_neg (by omega)] at line
      simp only [Bool.and_eq_true,decide_eq_true_eq] at line
      have del : profile ℓ (#S-1)+4 ≤ profile ℓ #S := by
        rcases ord with rfl|rfl
        · exact line.2.1.1.1
        exact line.2.1.1.2.1
      omega
    obtain ⟨v,inj,m,a⟩ := present
    let C := univ.image v
    have s : C ⊆ S := by
      intro z mz
      obtain ⟨i,_,rfl⟩ := mem_image.mp mz;exact m _
    have card : #C=ℓ := by unfold C;rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    have r : Rim G S C ℓ :=
      ⟨by omega,card,s,⟨v,inj,fun i => mem_image_of_mem _ (mem_univ i),a⟩,miss⟩
    apply raiseRim r ord low small high _ (cat r ord)
    intro T sub
    have lt := card_le_card sub
    rw [card_sdiff_of_subset s,card] at lt
    exact bound T (Thin.strictCard (sub.trans sdiff_subset) (by omega))

theorem finalCap (G : SimpleGraph V) [DecidableRel G.Adj]
    (cat : ∀ {W C : Finset V} {ℓ : Nat}, Rim G W C ℓ → (ℓ=5 ∨ ℓ=7) →
      (if ℓ=5 then 8 else 16) ≤ edges G C → ∃ k, Catalogue G W C ℓ k)
    (S : Finset V) (small : #S ≤ 33) (nine : ¬Occurs G S 9)
    (bip : ∀ T ⊆ S, ¬OddIn G T → edges G T ≤ 4*#T) : edges G S ≤ seven #S := by
  have sevenUp := liftBound G cat (ℓ:=7) (Or.inr rfl) S small nine
  have fiveUp (T : Finset V) (ts : T ⊆ S) (noSeven : ¬ Occurs G T 7) :
      edges G T ≤ prior 7 #T := by
    have lift := liftBound G cat (ℓ:=5) (Or.inl rfl) T ((card_le_card ts).trans small) noSeven
    have prev (U : Finset V) (ut : U ⊆ T) (noFive : ¬ Occurs G U 5) :
        edges G U ≤ prior 5 #U := by
      have us := ut.trans ts
      have n7 : ¬ Occurs G U 7 := by
        rintro ⟨v,inj,m,a⟩
        exact noSeven ⟨v,inj,fun i => ut (m i),a⟩
      have n9 : ¬ Occurs G U 9 := by
        rintro ⟨v,inj,m,a⟩
        exact nine ⟨v,inj,fun i => us (m i),a⟩
      rw [prior,if_pos rfl]
      exact baseBound G U ((card_le_card us).trans small) noFive n7 n9 (fun A au => bip A (au.trans us))
    have pp := lift prev
    rw [prior,if_neg (by decide : ¬(7:Nat)=5)]
    rw [profile,if_pos rfl] at pp
    exact pp
  have pp := sevenUp fiveUp
  rw [profile,if_neg (by decide : ¬(7:Nat)=5)] at pp
  exact pp

end Erdos556.Nine.Gap

namespace Erdos556.Nine
open Finset SimpleGraph Gap Levels

private theorem alignment (c : Coloring 33) (g : Color) (S : Finset (Vertex 33)) :
    Core.e c g (Detour.restrict S) = edges (c.colourGraph g) S := by
  induction S using Finset.induction_on with
  | empty =>
    have e : Core.e c g (Detour.restrict ∅)=0 := by
      apply Core.freeEdges
      intro i hi
      have m := Core.mem_verts.mp hi
      simp [Detour.restrict] at m
    simp [e,edges]
  | @insert x S hx ih =>
    let G := c.colourGraph g
    have t := split_edges G (show {x} ⊆ insert x S by simp)
    have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
    have rem : insert x S \ {x}=S := by ext i;simp;grind
    rw [rem,one,sum_singleton,Nat.add_zero] at t
    rw [Blocks.insertEdges _ _ hx,ih]
    exact t.symm

private theorem emptyCap {c : Coloring 33} {g : Color} {B L R : Core.Mask 33}
    (s : Setup c g B L R) (empty : Core.size B=0)
    (T : Finset (Vertex 33)) (no : ¬OddBlock.OddIn (c.colourGraph g) T) :
    edges (c.colourGraph g) T ≤ 4*#T := by
  obtain ⟨side,proper⟩ := OddBip.bipOfNoOdd _ no
  have good : Core.Bip c g (Detour.restrict T) := by
    refine ⟨side,?_⟩
    intro i j ne mi mj e
    exact proper i (of_decide_eq_true mi) j (of_decide_eq_true mj) ⟨ne,e⟩
  have h := s.opt.best _ good
  have b := s.bound
  have a := s.split
  rw [show Core.size L=0 by omega,Nat.zero_mul] at b
  unfold Core.phi at h
  rw [empty,Detour.sizeRestrict,alignment] at h
  omega

theorem ramsey_nine_of_catalogue (cat : ∀ {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S C : Finset V} {ℓ : Nat},
    Rim G S C ℓ → (ℓ=5 ∨ ℓ=7) → (if ℓ=5 then 8 else 16) ≤ edges G C →
      ∃ k, Catalogue G S C ℓ k) : RamseyCycle 9 33 := by
  intro c
  by_contra avoid
  obtain ⟨g,B,L,R,s⟩ := setup c
  rcases Blocks.residual s avoid with empty|big
  · have miss : ¬Occurs (c.colourGraph g) univ 9 := by
      rintro ⟨v,inj,_,adj⟩
      exact avoid ⟨v,g,fun _ _ e => inj e,fun i => (adj i).2⟩
    have limit := finalCap (c.colourGraph g) (cat _) univ (by simp) miss
      (fun T _ => emptyCap s empty T)
    rw [card_univ,Fintype.card_fin,top,←alignment,
      show Detour.restrict univ=Core.whole 33 by funext i;simp [Detour.restrict,Core.whole]] at limit
    exact Nat.not_le_of_lt (show 175 < _ from s.dense) limit
  exact largeImpossible s avoid big

end Erdos556.Nine
#print axioms Erdos556.Nine.Gap.finalCap
#print axioms Erdos556.Nine.ramsey_nine_of_catalogue
