import Erdos556.Foundation
import Erdos556.OddBlock

namespace Erdos556.OddSmall.Low

variable {V : Type}

/-- A Boolean colouring that separates the endpoints of every edge inside `S`. -/
def Bip (G : SimpleGraph V) (S : Finset V) (s : V → Bool) : Prop :=
  ∀ x, x ∈ S → ∀ y, y ∈ S → G.Adj x y → s x ≠ s y

/-- Every two steps restore the initial colour, so an odd cycle cannot close. -/
theorem oddColours {n : Nat} (hn : 3 ≤ n) (ho : n % 2 = 1) (b : Fin n → Bool)
    (h : ∀ i, b i ≠ b (next i)) : False := by
  have twice : ∀ a c d : Bool, a ≠ c → c ≠ d → d = a := by
    intro a c d
    cases a <;> cases c <;> cases d <;> simp
  let first : Fin n := ⟨0, by omega⟩
  have evenPos (k : Nat) (hk : 2 * k < n) : b ⟨2 * k, hk⟩ = b first := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hprev : 2 * k < n := by omega
      let i : Fin n := ⟨2 * k, hprev⟩
      have h₁ : (next i).val = 2 * k + 1 :=
        next_val_of_lt (i := i) (by dsimp [i]; omega)
      have h₂ : next (next i) = ⟨2 * (k + 1), hk⟩ := by
        apply Fin.ext
        have hstep : (next i).val + 1 < n := by omega
        rw [next_val_of_lt hstep]
        change (next i).val + 1 = 2 * (k + 1)
        omega
      rw [← h₂]
      exact (twice _ _ _ (h i) (h (next i))).trans (ih hprev)
  let last : Fin n := ⟨2 * (n / 2), by omega⟩
  have wrap : next last = first := by
    apply Fin.ext
    exact next_val_of_last (by dsimp [last]; omega)
  apply h last
  rw [wrap]
  exact evenPos (n / 2) last.isLt

variable {G : SimpleGraph V} {S : Finset V} {s : V → Bool}

/-- Pull back the colouring to the positions of a proposed odd cycle. -/
theorem noOdd (hs : Bip G S s) {T : Finset V} (ht : T ⊆ S) : ¬ OddBlock.OddIn G T := by
  rintro ⟨n, hn, ho, f, _, hmem, hadj⟩
  exact oddColours hn ho (fun i => s (f i))
    (fun i => hs _ (ht (hmem i)) _ (ht (hmem (next i))) (hadj i))

theorem Bip.noOdd (hs : Bip G S s) : ¬ OddBlock.OddIn G S :=
  Erdos556.OddSmall.Low.noOdd hs (fun ⦃_⦄ hx => hx)

end Erdos556.OddSmall.Low
