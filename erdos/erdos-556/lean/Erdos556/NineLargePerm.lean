import Erdos556.NineLarge

/-! Supplement H, six-label reordering. Coordinates 0 through 5 are
the given path, 6 and 7 are the two exterior vertices, 8 the optional
common neighbour, and 9 the outsider. Each displayed detour is an
explicit ordered list of eight *core* indices. The arithmetic choices
come from the eight optional edges; the exceptional three missing
chords are excluded by the separate hypothesis `good`. -/
namespace Erdos556.Nine.Large.Trial

open Core Repair Detour

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
    {P : List (Vertex 33)} {x a d u w : Vertex 33}

namespace Reorder

private structure Choices (r : Nat → Nat → Prop) : Prop where
  pick03 : r 4 1 ∨ r 2 5 ∧ r 9 1 ∨ r 9 2 ∨ r 2 5 ∧ r 9 4 ∨ r 0 5 ∧ r 9 1 ∧ r 9 4
  pick04 : r 2 5 ∨ r 4 1 ∧ r 9 3 ∨ r 9 1 ∨ r 9 2 ∨ r 9 3 ∧ r 9 4
  pick05 : r 4 1 ∧ r 9 3 ∨ r 9 1 ∨ r 9 2 ∧ r 9 3 ∨ r 4 1 ∧ r 9 2 ∨ r 9 4
  pick14 : r 0 3 ∨ r 2 5 ∨ r 0 5 ∧ r 9 3 ∨ r 0 5 ∧ r 9 2
  pick15 : r 9 3 ∨ r 0 3 ∨ r 4 1 ∧ r 9 2 ∨ r 9 1 ∧ r 9 2 ∨ r 9 4
  pick25 : r 9 3 ∨ r 4 1 ∨ r 0 3 ∧ r 9 1 ∨ r 0 3 ∧ r 9 4 ∨ r 0 5 ∧ r 9 1 ∧ r 9 4

private theorem choices (r : Nat → Nat → Prop)
    (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Nat)
    (h₀ : b₀ ≤ 1 ∧ (r 0 3 ↔ b₀ = 1))
    (h₁ : b₁ ≤ 1 ∧ (r 0 5 ↔ b₁ = 1))
    (h₂ : b₂ ≤ 1 ∧ (r 2 5 ↔ b₂ = 1))
    (h₃ : b₃ ≤ 1 ∧ (r 4 1 ↔ b₃ = 1))
    (h₄ : b₄ ≤ 1 ∧ (r 9 1 ↔ b₄ = 1))
    (h₅ : b₅ ≤ 1 ∧ (r 9 2 ↔ b₅ = 1))
    (h₆ : b₆ ≤ 1 ∧ (r 9 3 ↔ b₆ = 1))
    (h₇ : b₇ ≤ 1 ∧ (r 9 4 ↔ b₇ = 1))
    (rich : b₀+b₁+b₂+b₃+b₄+b₅+b₆+b₇ ≥ 5)
    (good : r 0 3 ∨ r 0 5 ∨ r 2 5) : Choices r := by
  simp only [h₀.2,h₁.2,h₂.2] at good
  constructor <;> simp only [h₀.2,h₁.2,h₂.2,h₃.2,h₄.2,h₅.2,h₆.2,h₇.2] <;> omega

private structure Frame (r : Nat → Nat → Prop) (n : Nat) : Prop where
  rev : ∀ {i j}, r i j → r j i
  picks : Choices r
  e90 : r 9 0
  e01 : r 0 1
  e12 : r 1 2
  e23 : r 2 3
  e34 : r 3 4
  e45 : r 4 5
  e59 : r 5 9
  blocked : ∀ Q : List Nat, Q.Nodup → (∀ i ∈ Q, i < n) → Q.length = 8 →
    (9 :: (Q ++ [9])).IsChain r → False

variable {r : Nat → Nat → Prop} {n : Nat}

private theorem pair01 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 0) (hj : r 7 1)
    (e67 : r 6 7) : False := by
  refine h.blocked [0,6,7,1,2,3,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,7,1,2,3,4,5], j < 8) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.rev hi,e67,hj,h.e12,h.e23,h.e34,h.e45,h.e59⟩

private theorem pair02 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 0) (hj : r 7 2)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  refine h.blocked [0,6,8,7,2,3,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,8,7,2,3,4,5], j < 9) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.rev hi,e68,e87,hj,h.e23,h.e34,h.e45,h.e59⟩

private theorem pair03 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 0) (hj : r 7 3)
    (e67 : r 6 7) : False := by
  rcases h.picks.pick03 with e41|⟨e25,e91⟩|e92|⟨e25,e94⟩|⟨e05,e91,e94⟩
  · refine h.blocked [0,6,7,3,2,1,4,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,7,3,2,1,4,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e67,hj,h.rev h.e23,h.rev h.e12,h.rev e41,h.e45,h.e59⟩
  · refine h.blocked [0,6,7,3,4,5,2,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,7,3,4,5,2,1], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e67,hj,h.e34,h.e45,h.rev e25,h.rev h.e12,h.rev e91⟩
  · refine h.blocked [2,1,0,6,7,3,4,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,1,0,6,7,3,4,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.rev h.e12,h.rev h.e01,h.rev hi,e67,hj,h.e34,h.e45,h.e59⟩
  · refine h.blocked [4,3,7,6,0,1,2,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,3,7,6,0,1,2,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev h.e34,h.rev hj,h.rev e67,hi,h.e01,h.e12,e25,h.e59⟩
  · refine h.blocked [4,5,0,6,7,3,2,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,5,0,6,7,3,2,1], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.e45,h.rev e05,h.rev hi,e67,hj,h.rev h.e23,h.rev h.e12,h.rev e91⟩

private theorem pair04 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 0) (hj : r 7 4)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  rcases h.picks.pick04 with e25|⟨e41,e93⟩|e91|e92|⟨e93,e94⟩
  · refine h.blocked [0,6,8,7,4,3,2,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,8,7,4,3,2,5], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e68,e87,hj,h.rev h.e34,h.rev h.e23,e25,h.e59⟩
  · refine h.blocked [0,6,8,7,4,1,2,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,8,7,4,1,2,3], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e68,e87,hj,e41,h.e12,h.e23,h.rev e93⟩
  · refine h.blocked [0,6,8,7,4,3,2,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,8,7,4,3,2,1], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e68,e87,hj,h.rev h.e34,h.rev h.e23,h.rev h.e12,h.rev e91⟩
  · refine h.blocked [2,1,0,6,8,7,4,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,1,0,6,8,7,4,5], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.rev h.e12,h.rev h.e01,h.rev hi,e68,e87,hj,h.e45,h.e59⟩
  · refine h.blocked [4,7,8,6,0,1,2,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,7,8,6,0,1,2,3], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev hj,h.rev e87,h.rev e68,hi,h.e01,h.e12,h.e23,h.rev e93⟩

private theorem pair05 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 0) (hj : r 7 5)
    (e67 : r 6 7) : False := by
  rcases h.picks.pick05 with ⟨e41,e93⟩|e91|⟨e92,e93⟩|⟨e41,e92⟩|e94
  · refine h.blocked [0,6,7,5,4,1,2,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,7,5,4,1,2,3], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e67,hj,h.rev h.e45,e41,h.e12,h.e23,h.rev e93⟩
  · refine h.blocked [0,6,7,5,4,3,2,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,6,7,5,4,3,2,1], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.rev hi,e67,hj,h.rev h.e45,h.rev h.e34,h.rev h.e23,h.rev h.e12,h.rev e91⟩
  · refine h.blocked [2,1,0,6,7,5,4,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,1,0,6,7,5,4,3], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.rev h.e12,h.rev h.e01,h.rev hi,e67,hj,h.rev h.e45,h.rev h.e34,h.rev e93⟩
  · refine h.blocked [2,3,4,1,0,6,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,3,4,1,0,6,7,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.e23,h.e34,e41,h.rev h.e01,h.rev hi,e67,hj,h.e59⟩
  · refine h.blocked [4,3,2,1,0,6,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,3,2,1,0,6,7,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev h.e34,h.rev h.e23,h.rev h.e12,h.rev h.e01,h.rev hi,e67,hj,h.e59⟩

private theorem pair12 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 1) (hj : r 7 2)
    (e67 : r 6 7) : False := by
  refine h.blocked [0,1,6,7,2,3,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,6,7,2,3,4,5], j < 8) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.rev hi,e67,hj,h.e23,h.e34,h.e45,h.e59⟩

private theorem pair13 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 1) (hj : r 7 3)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  refine h.blocked [0,1,6,8,7,3,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,6,8,7,3,4,5], j < 9) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.rev hi,e68,e87,hj,h.e34,h.e45,h.e59⟩

private theorem pair14 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 1) (hj : r 7 4)
    (e67 : r 6 7) : False := by
  rcases h.picks.pick14 with e03|e25|⟨e05,e93⟩|⟨e05,e92⟩
  · refine h.blocked [0,3,2,1,6,7,4,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,3,2,1,6,7,4,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,e03,h.rev h.e23,h.rev h.e12,h.rev hi,e67,hj,h.e45,h.e59⟩
  · refine h.blocked [0,1,6,7,4,3,2,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,6,7,4,3,2,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.e01,h.rev hi,e67,hj,h.rev h.e34,h.rev h.e23,e25,h.e59⟩
  · refine h.blocked [0,5,4,7,6,1,2,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,5,4,7,6,1,2,3], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,e05,h.rev h.e45,h.rev hj,h.rev e67,hi,h.e12,h.e23,h.rev e93⟩
  · refine h.blocked [2,3,4,7,6,1,0,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,3,4,7,6,1,0,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.e23,h.e34,h.rev hj,h.rev e67,hi,h.rev h.e01,e05,h.e59⟩

private theorem pair15 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 1) (hj : r 7 5)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  rcases h.picks.pick15 with e93|e03|⟨e41,e92⟩|⟨e91,e92⟩|e94
  · refine h.blocked [0,1,6,8,7,5,4,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,6,8,7,5,4,3], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.e01,h.rev hi,e68,e87,hj,h.rev h.e45,h.rev h.e34,h.rev e93⟩
  · refine h.blocked [0,3,2,1,6,8,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,3,2,1,6,8,7,5], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,e03,h.rev h.e23,h.rev h.e12,h.rev hi,e68,e87,hj,h.e59⟩
  · refine h.blocked [2,3,4,1,6,8,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,3,4,1,6,8,7,5], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.e23,h.e34,e41,h.rev hi,e68,e87,hj,h.e59⟩
  · refine h.blocked [2,3,4,5,7,8,6,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [2,3,4,5,7,8,6,1], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e92,h.e23,h.e34,h.e45,h.rev hj,h.rev e87,h.rev e68,hi,h.rev e91⟩
  · refine h.blocked [4,3,2,1,6,8,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,3,2,1,6,8,7,5], j < 9) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev h.e34,h.rev h.e23,h.rev h.e12,h.rev hi,e68,e87,hj,h.e59⟩

private theorem pair23 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 2) (hj : r 7 3)
    (e67 : r 6 7) : False := by
  refine h.blocked [0,1,2,6,7,3,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,6,7,3,4,5], j < 8) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.e12,h.rev hi,e67,hj,h.e34,h.e45,h.e59⟩

private theorem pair24 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 2) (hj : r 7 4)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  refine h.blocked [0,1,2,6,8,7,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,6,8,7,4,5], j < 9) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.e12,h.rev hi,e68,e87,hj,h.e45,h.e59⟩

private theorem pair25 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 2) (hj : r 7 5)
    (e67 : r 6 7) : False := by
  rcases h.picks.pick25 with e93|e41|⟨e03,e91⟩|⟨e03,e94⟩|⟨e05,e91,e94⟩
  · refine h.blocked [0,1,2,6,7,5,4,3] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,6,7,5,4,3], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.e01,h.e12,h.rev hi,e67,hj,h.rev h.e45,h.rev h.e34,h.rev e93⟩
  · refine h.blocked [0,1,4,3,2,6,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,4,3,2,6,7,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,h.e01,h.rev e41,h.rev h.e34,h.rev h.e23,h.rev hi,e67,hj,h.e59⟩
  · refine h.blocked [0,3,4,5,7,6,2,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,3,4,5,7,6,2,1], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨h.e90,e03,h.e34,h.e45,h.rev hj,h.rev e67,hi,h.rev h.e12,h.rev e91⟩
  · refine h.blocked [4,3,0,1,2,6,7,5] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,3,0,1,2,6,7,5], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev h.e34,h.rev e03,h.e01,h.e12,h.rev hi,e67,hj,h.e59⟩
  · refine h.blocked [4,3,2,6,7,5,0,1] (by decide) ?_ rfl ?_
    · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [4,3,2,6,7,5,0,1], j < 8) i m) hn
    · simp only [List.cons_append,List.nil_append,
        List.isChain_cons_cons,List.isChain_singleton,and_true]
      exact ⟨e94,h.rev h.e34,h.rev h.e23,h.rev hi,e67,hj,h.rev e05,h.e01,h.rev e91⟩

private theorem pair34 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 3) (hj : r 7 4)
    (e67 : r 6 7) : False := by
  refine h.blocked [0,1,2,3,6,7,4,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,3,6,7,4,5], j < 8) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.e12,h.e23,h.rev hi,e67,hj,h.e45,h.e59⟩

private theorem pair35 (h : Frame r n) (hn : 9 ≤ n) (hi : r 6 3) (hj : r 7 5)
    (e68 : r 6 8) (e87 : r 8 7) : False := by
  refine h.blocked [0,1,2,3,6,8,7,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,3,6,8,7,5], j < 9) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.e12,h.e23,h.rev hi,e68,e87,hj,h.e59⟩

private theorem pair45 (h : Frame r n) (hn : 8 ≤ n) (hi : r 6 4) (hj : r 7 5)
    (e67 : r 6 7) : False := by
  refine h.blocked [0,1,2,3,4,6,7,5] (by decide) ?_ rfl ?_
  · exact fun i m => lt_of_lt_of_le ((by decide : ∀ j ∈ [0,1,2,3,4,6,7,5], j < 8) i m) hn
  · simp only [List.cons_append,List.nil_append,
      List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨h.e90,h.e01,h.e12,h.e23,h.e34,h.rev hi,e67,hj,h.e59⟩

private theorem cases6 (i j : Fin 6) : i < j →
    i = 0 ∧ j = 1 ∨ i = 0 ∧ j = 2 ∨ i = 0 ∧ j = 3 ∨
    i = 0 ∧ j = 4 ∨ i = 0 ∧ j = 5 ∨ i = 1 ∧ j = 2 ∨
    i = 1 ∧ j = 3 ∨ i = 1 ∧ j = 4 ∨ i = 1 ∧ j = 5 ∨
    i = 2 ∧ j = 3 ∨ i = 2 ∧ j = 4 ∨ i = 2 ∧ j = 5 ∨
    i = 3 ∧ j = 4 ∨ i = 3 ∧ j = 5 ∨ i = 4 ∧ j = 5 := by
  revert i j; decide +kernel

private theorem cover (h : Frame r n) (i j : Fin 6) (lt : i < j)
    (hi : r 6 i.val) (hj : r 7 j.val)
    (conn : (i.val%2 ≠ j.val%2 ∧ 8 ≤ n ∧ r 6 7) ∨
      (i.val%2 = j.val%2 ∧ 9 ≤ n ∧ r 6 8 ∧ r 8 7)) : False := by
  rcases cases6 i j lt with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (0 : Nat)%2 ≠ 1%2) t.1)
    exact pair01 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair02 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (0 : Nat)%2 ≠ 3%2) t.1)
    exact pair03 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair04 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (0 : Nat)%2 ≠ 5%2) t.1)
    exact pair05 h k hi hj e
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (1 : Nat)%2 ≠ 2%2) t.1)
    exact pair12 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair13 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (1 : Nat)%2 ≠ 4%2) t.1)
    exact pair14 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair15 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (2 : Nat)%2 ≠ 3%2) t.1)
    exact pair23 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair24 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (2 : Nat)%2 ≠ 5%2) t.1)
    exact pair25 h k hi hj e
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (3 : Nat)%2 ≠ 4%2) t.1)
    exact pair34 h k hi hj e
  · obtain ⟨_,k,e,f⟩ := conn.resolve_left (fun t => t.1 (by decide))
    exact pair35 h k hi hj e f
  · obtain ⟨_,k,e⟩ := conn.resolve_right (fun t => (by decide : (4 : Nat)%2 ≠ 5%2) t.1)
    exact pair45 h k hi hj e

/-! Reading the finite witnesses in the original graph. -/

private def read (T : List (Vertex 33)) (x : Vertex 33) (i : Nat) : Vertex 33 :=
  T[i]?.getD x

private def arcAt (c : Coloring 33) (g : Color) (T : List (Vertex 33)) (x : Vertex 33)
    (i j : Nat) : Prop := c.color (read T x i) (read T x j) = g

private theorem readAt {T : List (Vertex 33)} (x : Vertex 33) {i : Nat} (h : i < T.length) :
    read T x i = T[i] := by simp [read,List.getElem?_eq_getElem h]

private theorem readNine {T : List (Vertex 33)} (x : Vertex 33) (h : T.length ≤ 9) :
    read T x 9 = x := by simp [read,List.getElem?_eq_none h]

private theorem blockedList (t : Trial c g B L R x a d P) {T : List (Vertex 33)}
    (nd : T.Nodup) (sub : T ⊆ verts B) (len : T.length ≤ 9) (q : P.length = 6)
    (Q : List Nat) (nq : Q.Nodup) (bound : ∀ i ∈ Q, i < T.length) (sz : Q.length = 8)
    (chain : (9 :: (Q ++ [9])).IsChain (arcAt c g T x)) : False := by
  apply t.blocked (Q.map (read T x))
  · apply nq.map_on
    intro i mi j mj e
    rw [readAt x (bound i mi),readAt x (bound j mj)] at e
    exact (List.getElem_inj nd).mp e
  · intro i mi
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp mi
    rw [readAt x (bound j m)]
    exact sub (List.getElem_mem _)
  · rw [List.length_map,sz,q]
  · have ch : ((9 :: (Q ++ [9])).map (read T x)).IsChain (Green c g) :=
      (List.isChain_map _).mpr chain
    simpa only [List.map_cons,List.map_append,List.map_nil,readNine x len] using ch

private theorem price (c : Coloring 33) (g : Color) (a d : Vertex 33) :
    extra c g a d ≤ 1 ∧ (c.color a d = g ↔ extra c g a d = 1) := by
  rw [c.symmetric a d]
  unfold extra
  split <;> simp_all

private def row (v : Fin 6 → Vertex 33) := [v 0,v 1,v 2,v 3,v 4,v 5]

private theorem frame (t : Trial c g B L R x a d P) (v : Fin 6 → Vertex 33)
    (eq : P = row v)
    (rich : extra c g (v 0) (v 3) + extra c g (v 0) (v 5) + extra c g (v 2) (v 5) +
      extra c g (v 4) (v 1) + extra c g x (v 1) + extra c g x (v 2) +
      extra c g x (v 3) + extra c g x (v 4) ≥ 5)
    (good : c.color (v 3) (v 0)=g ∨ c.color (v 5) (v 0)=g ∨ c.color (v 5) (v 2)=g)
    {S : List (Vertex 33)} (nd : S.Nodup) (sub : ∀ i ∈ S, i ∈ exterior B P)
    (small : S.length ≤ 3) :
    Frame (arcAt c g (row v ++ S) x) (row v ++ S).length := by
  subst P
  let T := row v ++ S
  have len : T.length ≤ 9 := by simp only [T,row,List.length_append,List.length_cons,List.length_nil]; omega
  have sep : (row v).Disjoint S := by
    intro i m n
    exact (Finset.mem_sdiff.mp (sub i n)).2 (List.mem_toFinset.mpr m)
  have inside : T ⊆ verts B := by
    intro i m
    rcases List.mem_append.mp m with l|r
    · exact t.seed.sub l
    · exact List.mem_toFinset.mp (Finset.mem_sdiff.mp (sub _ r)).1
  have almost := t.seed.chain
  simp only [row,List.isChain_cons_cons,List.isChain_singleton,and_true] at almost
  obtain ⟨e01,e12,e23,e34,e45⟩ := almost
  have hd : v 0 = a := Option.some.inj t.seed.head
  have tl : v 5 = d := Option.some.inj t.seed.last
  have picks : Choices (arcAt c g T x) := by
    refine choices _ _ _ _ _ _ _ _ _
      (price c g (v 0) (v 3)) (price c g (v 0) (v 5)) (price c g (v 2) (v 5))
      (price c g (v 4) (v 1)) ?_ ?_ ?_ ?_ rich ?_
    · unfold arcAt; rw [readNine x len]; exact price c g x (v 1)
    · unfold arcAt; rw [readNine x len]; exact price c g x (v 2)
    · unfold arcAt; rw [readNine x len]; exact price c g x (v 3)
    · unfold arcAt; rw [readNine x len]; exact price c g x (v 4)
    · rw [c.symmetric (v 3) (v 0),c.symmetric (v 5) (v 0),c.symmetric (v 5) (v 2)] at good
      exact good
  refine ⟨fun e => (c.symmetric _ _).trans e,picks,?_,e01,e12,e23,e34,e45,?_,
    blockedList t (t.seed.nd.append nd sep) inside len rfl⟩
  · unfold arcAt
    rw [readNine x len]
    change c.color x (v 0) = g
    rw [hd]; exact t.first
  · unfold arcAt
    rw [readNine x len]
    change c.color (v 5) x = g
    rw [tl]; exact t.last

private theorem readLabel (v : Fin 6 → Vertex 33) (S : List (Vertex 33)) (x : Vertex 33) :
    ∀ i : Fin 6, read (row v ++ S) x i.val = v i := by
  simp [Fin.forall_fin_succ,read,row]

private theorem orderedDetour (t : Trial c g B L R x a d P) (v : Fin 6 → Vertex 33)
    (eq : P = row v)
    (rich : extra c g (v 0) (v 3) + extra c g (v 0) (v 5) + extra c g (v 2) (v 5) +
      extra c g (v 4) (v 1) + extra c g x (v 1) + extra c g x (v 2) +
      extra c g x (v 3) + extra c g x (v 4) ≥ 5)
    (good : c.color (v 3) (v 0)=g ∨ c.color (v 5) (v 0)=g ∨ c.color (v 5) (v 2)=g)
    (mu : u ∈ exterior B P) (mw : w ∈ exterior B P) (ne : u ≠ w)
    (i j : Fin 6) (lt : i < j) (hit : c.color u (v i)=g) (hit' : c.color w (v j)=g)
    (conn : (i.val%2 ≠ j.val%2 ∧ c.color u w=g) ∨
      (i.val%2 = j.val%2 ∧ ∃ z ∈ exterior B P, z ≠ u ∧ z ≠ w ∧ c.color u z=g ∧ c.color z w=g)) :
    False := by
  rcases conn with ⟨pr,e⟩|⟨pr,z,mz,zu,zw,uz,zw'⟩
  · have h := frame t v eq rich good (S := [u,w]) (by simp [ne])
      (by simp [mu,mw]) (by simp)
    refine cover h i j lt ?_ ?_ (.inl ⟨pr,le_rfl,e⟩)
    · unfold arcAt; rw [readLabel]; exact hit
    · unfold arcAt; rw [readLabel]; exact hit'
  · have h := frame t v eq rich good (S := [u,w,z]) (by simp [ne,zu.symm,zw.symm])
      (by simp [mu,mw,mz]) (by simp)
    refine cover h i j lt ?_ ?_ (.inr ⟨pr,le_rfl,uz,zw'⟩)
    · unfold arcAt; rw [readLabel]; exact hit
    · unfold arcAt; rw [readLabel]; exact hit'

end Reorder

/-- All distinct contacts of two positive exterior vertices prohibit
an edge across or a common exterior neighbour on the same shore. -/
theorem detour (t : Trial c g B L R x a d P) (v : Fin 6 → Vertex 33)
    (eq : P = [v 0,v 1,v 2,v 3,v 4,v 5])
    (rich : extra c g (v 0) (v 3) + extra c g (v 0) (v 5) + extra c g (v 2) (v 5) +
      extra c g (v 4) (v 1) + extra c g x (v 1) + extra c g x (v 2) +
      extra c g x (v 3) + extra c g x (v 4) ≥ 5)
    (good : c.color (v 3) (v 0)=g ∨ c.color (v 5) (v 0)=g ∨ c.color (v 5) (v 2)=g)
    {u w : Vertex 33} (mu : u ∈ exterior B P) (mw : w ∈ exterior B P) (ne : u ≠ w)
    (i j : Fin 6) (ij : i ≠ j) (hit : c.color u (v i)=g) (hit' : c.color w (v j)=g)
    (conn : (i.val%2 ≠ j.val%2 ∧ c.color u w=g) ∨
      (i.val%2 = j.val%2 ∧ ∃ z ∈ exterior B P, z ≠ u ∧ z ≠ w ∧ c.color u z=g ∧ c.color z w=g)) :
    False := by
  rcases lt_or_gt_of_ne ij with lt|lt
  · exact Reorder.orderedDetour t v eq rich good mu mw ne i j lt hit hit' conn
  · refine Reorder.orderedDetour t v eq rich good mw mu ne.symm j i lt hit' hit ?_
    rcases conn with ⟨pr,e⟩|⟨pr,z,mz,zu,zw,uz,zw'⟩
    · exact .inl ⟨pr.symm,(c.symmetric _ _).trans e⟩
    · exact .inr ⟨pr.symm,z,mz,zw,zu,(c.symmetric _ _).trans zw',(c.symmetric _ _).trans uz⟩

#print axioms Erdos556.Nine.Large.Trial.detour

end Erdos556.Nine.Large.Trial
