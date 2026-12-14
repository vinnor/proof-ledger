import Erdos556.OddEarlyTable

/-! Hereditary bipartite gap induction for the early odd range.
The initial gap β may be nonzero; it enters only once. -/
namespace Erdos556.OddEarly

open Finset Six Levels OddBlock Nine.Gap

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S C : Finset V} {k ℓ β : Nat} {p q j P : Nat → Nat}

def Tail (G : SimpleGraph V) (k ℓ : Nat) (S : Finset V) :=
  ∀ n : Nat, ℓ+2 ≤ n → n ≤ 2*k+1 → n%2=1 → ¬Occurs G S n

def Bound (G : SimpleGraph V) [DecidableRel G.Adj] (k ℓ : Nat) (p : Nat → Nat) :=
  ∀ (S : Finset V) (β : Nat), #S ≤ 8*k+1 → Tail G k ℓ S → BipCap G k β S →
    edges G S ≤ p #S + β

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Tail.mono (h : Tail G k ℓ S) (sub : C ⊆ S) : Tail G k ℓ C := by
  rintro n l u parity ⟨f,fi,fm,fe⟩
  exact h n l u parity ⟨f,fi,fun i => sub (fm i),fe⟩

theorem start (G : SimpleGraph V) [DecidableRel G.Adj] (lo : 5 ≤ k) (hi : k ≤ 9) :
    Bound G k 3 (base k) := fun _ _ small no bip => (noShort lo hi small no bip).2

private theorem rimStep (r : Rim G S C ℓ) (len : 5 ≤ ℓ)
    (big : 2*k+1 ≤ #S) (pass : test k ℓ #S q p (j #S) (P #S))
    (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T + β) : edges G S ≤ p #S + β := by
  have eq : #S-ℓ = #(S \ C) := by rw [card_sdiff_of_subset r.sub,r.card]
  rw [test,if_neg (by omega)] at pass
  simp only [Bool.and_eq_true,decide_eq_true_eq,eq] at pass
  obtain ⟨⟨⟨⟨⟨_,wide⟩,pay⟩,sites⟩,rows⟩,one⟩ := pass
  by_cases thin : edges G C ≤ thinCost ℓ
  · have price : Envelope (fun i => p i+β) #(S \ C) (j #S) (P #S+β) := by
      intro u uh
      have row := extract rows uh
      rw [Bool.and_eq_true,decide_eq_true_eq] at row
      dsimp only
      omega
    have a := affine r ih price wide sites
    omega
  have bigL : 6 ≤ ℓ := by
    by_contra b
    have f : ℓ = 5 := by omega
    have d := bound_edges G C
    rw [r.card,f] at d
    rw [f] at thin
    exact thin d
  have ne : ℓ ≠ 5 := by omega
  rw [thinCost,if_neg ne] at thin
  have n := near (p:=fun i => p i + β) r bigL (by omega) ih
  rcases n with e|⟨u,hu,d⟩
  · simp only [Bool.or_eq_true,decide_eq_true_eq] at one
    omega
  · have row := extract rows hu
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at row
    omega

theorem advance (earlier : Bound G k (ℓ-2) q)
    (len : 5 ≤ ℓ) (up : ℓ ≤ 2*k-1) (odd : ℓ%2=1)
    (ok : stage k ℓ q p j P = true) : Bound G k ℓ p := by
  intro S β small no bip
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have row := extract ok small
    by_cases early : #S < 2*k+1
    · rw [test,if_pos early,decide_eq_true_eq] at row
      exact (bound_edges G S).trans (row.trans (Nat.le_add_right ..))
    by_cases has : Occurs G S ℓ
    case neg =>
      have prior : Tail G k (ℓ-2) S := by
        intro n lo hi parity
        by_cases nℓ : n = ℓ
        · exact nℓ.symm ▸ has
        exact no n (by omega) hi parity
      have bound := earlier S β small prior bip
      rw [test,if_neg early] at row
      simp only [Bool.and_eq_true,decide_eq_true_eq] at row
      omega
    obtain ⟨f,fi,fm,fe⟩ := has
    let C := univ.image f
    have card : #C = ℓ := by simp [C,card_image_of_injective _ fi]
    have sub : C ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact fm _
    have r : Rim G S C ℓ := ⟨by omega,card,sub,⟨f,fi,fun i =>
      mem_image_of_mem _ (mem_univ i),fe⟩,no _ le_rfl (by omega) (by omega)⟩
    apply rimStep r len (by omega) row
    intro T ht
    have ts := ht.trans (show S \ C ⊆ S from sdiff_subset)
    have order := card_le_card ht
    rw [card_sdiff_of_subset sub,card] at order
    exact ih T (Thin.strictCard ts (by omega)) ((card_le_card ts).trans small)
      (no.mono ts) (bip.mono ts)

theorem upper8 (G : SimpleGraph V) [DecidableRel G.Adj] : Bound G 8 15 p8_15 := by
  have h3 := start (k:=8) G (by decide) (by decide)
  have h5 := advance (ℓ:=5) h3 (by decide) (by decide) (by decide) ok8_5
  have h7 := advance (ℓ:=7) h5 (by decide) (by decide) (by decide) ok8_7
  have h9 := advance (ℓ:=9) h7 (by decide) (by decide) (by decide) ok8_9
  have h11 := advance (ℓ:=11) h9 (by decide) (by decide) (by decide) ok8_11
  have h13 := advance (ℓ:=13) h11 (by decide) (by decide) (by decide) ok8_13
  have h15 := advance (ℓ:=15) h13 (by decide) (by decide) (by decide) ok8_15
  exact h15

theorem final8 (size : #S ≤ 65) (no : ¬ Occurs G S 17) (bip : BipCap G 8 β S) :
    edges G S ≤ 8*#S + 156 + β := by
  have tail : Tail G 8 15 S := by
    intro n low high _
    rw [show n=17 by omega]
    exact no
  have num : ∀ i : Fin 66, p8_15 i.val ≤ 8*i.val+156 := by decide +kernel
  exact (upper8 G S _ size tail bip).trans
    (Nat.add_le_add_right (num ⟨#S,by omega⟩) β)

theorem upper9 (G : SimpleGraph V) [DecidableRel G.Adj] : Bound G 9 17 p9_17 := by
  have h3 := start (k:=9) G (by decide) (by decide)
  have h5 := advance (ℓ:=5) h3 (by decide) (by decide) (by decide) ok9_5
  have h7 := advance (ℓ:=7) h5 (by decide) (by decide) (by decide) ok9_7
  have h9 := advance (ℓ:=9) h7 (by decide) (by decide) (by decide) ok9_9
  have h11 := advance (ℓ:=11) h9 (by decide) (by decide) (by decide) ok9_11
  have h13 := advance (ℓ:=13) h11 (by decide) (by decide) (by decide) ok9_13
  have h15 := advance (ℓ:=15) h13 (by decide) (by decide) (by decide) ok9_15
  have h17 := advance (ℓ:=17) h15 (by decide) (by decide) (by decide) ok9_17
  exact h17

theorem final9 (size : #S ≤ 73) (no : ¬ Occurs G S 19) (bip : BipCap G 9 β S) :
    edges G S ≤ 9*#S + 179 + β := by
  have tail : Tail G 9 17 S := by
    intro n low high _
    rw [show n=19 by omega]
    exact no
  have num : ∀ i : Fin 74, p9_17 i.val ≤ 9*i.val+179 := by decide +kernel
  exact (upper9 G S _ size tail bip).trans
    (Nat.add_le_add_right (num ⟨#S,by omega⟩) β)

/-- Relative gap bounds; the actual maxima 156 and 179 are a little
stronger than needed by the k=8,9 overlap calculation. -/
theorem final89 (G : SimpleGraph V) [DecidableRel G.Adj] (lo : 8 ≤ k) (hi : k ≤ 9)
    (S : Finset V) (size : #S ≤ 8*k+1) (no : ¬ Occurs G S (2*k+1))
    (bip : BipCap G k β S) :
    edges G S ≤ k*#S + (if k=8 then 156 else 179) + β := by
  rcases show k=8 ∨ k=9 by omega with rfl|rfl
  · exact final8 size no bip
  exact final9 size no bip

#print axioms Erdos556.OddEarly.final89
end Erdos556.OddEarly
