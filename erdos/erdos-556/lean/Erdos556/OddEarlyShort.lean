import Erdos556.OddFiveLong

/-! A strict bipartite part of order at most 30 and shore sizes at most
16 has a four-edge path between any two vertices on the same shore.
In the absence of such a path each other row must miss almost an
entire endpoint neighbourhood. -/
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral OddSmall.Low Repair.TwoColour
open private Erdos556.OddEarly.Seed.leastSeed Erdos556.OddEarly.Seed.even from Erdos556.OddEarlySeed
open Lift

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S A B X Y Z : Finset V} {x y : V} {s : V → Bool}

private theorem rowLoss (xb : X ⊆ B) (yb : Y ⊆ B) (zb : Z ⊆ B)
    (dx : 6 ≤ #X) (dy : 6 ≤ #Y)
    (miss : ∀ u ∈ X ∩ Z, ∀ v ∈ Y ∩ Z, u = v) :
    #Z + 5 ≤ #B ∧ (7 ≤ #X ∨ 7 ≤ #Y → #Z + 6 ≤ #B) ∧
      (8 ≤ #X → 8 ≤ #Y → #Z + 7 ≤ #B) := by
  have h : #(X ∪ Z) ≤ #B := card_le_card (union_subset xb zb)
  have k : #(Y ∪ Z) ≤ #B := card_le_card (union_subset yb zb)
  have e := card_union_add_card_inter X Z
  have f := card_union_add_card_inter Y Z
  by_cases hx : (X ∩ Z).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hx,card_empty] at e
    omega
  by_cases hy : (Y ∩ Z).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hy,card_empty] at f
    omega
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have cx : #(X ∩ Z) ≤ 1 :=
    card_le_one.mpr fun _ a _ b => (miss _ a _ hv).trans (miss _ b _ hv).symm
  have cy : #(Y ∩ Z) ≤ 1 :=
    card_le_one.mpr fun _ a _ b => (miss _ hu _ a).symm.trans (miss _ hu _ b)
  omega

set_option maxHeartbeats 1500000 in
private theorem rowPrice : ∀ a b : Fin 17, a.val+b.val ≤ 28 → 6 ≤ b.val →
    12 + a.val*(b.val-5) ≤ 5*(a.val+b.val+2) ∧
    b.val+7 + a.val*(b.val-6) ≤ 5*(a.val+b.val+2) ∧
    2*b.val + a.val*(b.val-7) ≤ 5*(a.val+b.val+2) := by decide +kernel

omit [DecidableEq V] in
private theorem totalLoss (aa : #A ≤ 16) (bb : #B ≤ 16) (ab : #A+#B ≤ 28)
    (dx : 6 ≤ d G B x) (dy : 6 ≤ d G B y)
    (loss : ∀ z ∈ A, d G B z + 5 ≤ #B ∧
      (7 ≤ d G B x ∨ 7 ≤ d G B y → d G B z + 6 ≤ #B) ∧
      (8 ≤ d G B x → 8 ≤ d G B y → d G B z + 7 ≤ #B)) :
    d G B x + d G B y + (∑ z ∈ A, d G B z) ≤ 5*(#A+#B+2) := by
  have ex : d G B x ≤ #B := card_filter_le ..
  have ey : d G B y ≤ #B := card_filter_le ..
  obtain ⟨p,q,r⟩ := rowPrice ⟨#A,by omega⟩ ⟨#B,by omega⟩ ab (dx.trans ex)
  dsimp only at p q r
  by_cases both : 8 ≤ d G B x ∧ 8 ≤ d G B y
  · have h := cut (G:=G) (A:=A) (B:=B) (q:=#B-7) fun z hz =>
      Nat.le_sub_of_add_le ((loss z hz).2.2 both.1 both.2)
    omega
  by_cases one : 7 ≤ d G B x ∨ 7 ≤ d G B y
  · have h := cut (G:=G) (A:=A) (B:=B) (q:=#B-6) fun z hz =>
      Nat.le_sub_of_add_le ((loss z hz).2.1 one)
    omega
  have h := cut (G:=G) (A:=A) (B:=B) (q:=#B-5) fun z hz =>
    Nat.le_sub_of_add_le ((loss z hz).1)
  omega

private theorem samePath (b : Bip G S s) (st : strict G 5 S)
    (lo : 21 ≤ #S) (size : #S ≤ 30) (lim : ∀ w, #(S.filter fun z => s z=w) ≤ 16)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (same : s x = s y) :
    ∃ P : List V, PathOn G S x y P ∧ 4 ≤ P.length ∧ P.length ≤ 6 := by
  let L := side s S (s x)
  let B := side s S (!s x)
  let A := (L.erase x).erase y
  have xl : x ∈ L := mem_filter.mpr ⟨hx,rfl⟩
  have yl : y ∈ L.erase x := mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨hy,same.symm⟩⟩
  have card : #A + 2 = #L := by
    have a := card_erase_add_one yl
    have c := card_erase_add_one xl
    unfold A;omega
  have eq : #L + #B = #S := Lift.two S s (s x)
  have aa : #L ≤ 16 := lim _
  have bb : #B ≤ 16 := lim _
  have dx : 6 ≤ d G B x := by
    rw [show d G B x = d G S x from (opp b Subset.rfl hx rfl).symm]
    exact strict_degree G st _ hx
  have dy : 6 ≤ d G B y := by
    rw [show d G B y = d G S y from (opp b Subset.rfl hy same.symm).symm]
    exact strict_degree G st _ hy
  by_contra bad
  have miss (z : V) (hz : z ∈ A) (u : V) (hu : u ∈ N G B x ∩ N G B z)
      (v : V) (hv : v ∈ N G B y ∩ N G B z) : u = v := by
    by_contra uv
    obtain ⟨zy,zl⟩ := mem_erase.mp hz
    obtain ⟨zx,zl⟩ := mem_erase.mp zl
    obtain ⟨zs,_⟩ := mem_filter.mp zl
    obtain ⟨ub,xu⟩ := mem_filter.mp (mem_inter.mp hu).1
    obtain ⟨vb,yv⟩ := mem_filter.mp (mem_inter.mp hv).1
    obtain ⟨us,_⟩ := mem_filter.mp ub
    obtain ⟨vs,_⟩ := mem_filter.mp vb
    have zu := (mem_filter.mp (mem_inter.mp hu).2).2
    have zv := (mem_filter.mp (mem_inter.mp hv).2).2
    have xv : x ≠ v := fun e => b _ hy _ vs yv (same.symm.trans (congrArg s e))
    have uy : u ≠ y := fun e => b _ hx _ us xu (same.trans (congrArg s e.symm))
    apply bad
    refine ⟨[x,u,z,v,y],⟨?_,by simp [hx,us,zs,vs,hy],?_,rfl,rfl⟩,by simp,by simp⟩
    · simp [xu.ne,zx.symm,xv,ne,zu.ne.symm,uv,uy,zv.ne,zy,yv.ne.symm]
    simp [xu,zu.symm,zv,yv.symm]
  have total := totalLoss (A:=A) (by omega) bb (by omega) dx dy
    (fun z hz => rowLoss (filter_subset ..) (filter_subset ..) (filter_subset ..)
      dx dy (miss z hz))
  have e : edges G S = ∑ z ∈ L, d G B z := shore b Subset.rfl _
  rw [←add_sum_erase _ _ xl,←add_sum_erase _ _ yl] at e
  have density := st ∅ (empty_ssubset.mpr (card_pos.mp (by omega)))
  rw [card_empty,Nat.mul_zero] at density
  unfold A at total card
  omega

theorem shortSeed5 (b : Bip G S s) (st : strict G 5 S)
    (lo : 21 ≤ #S) (size : #S ≤ 30) (lim : ∀ w, #(S.filter fun z => s z=w) ≤ 16)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    (start : ∃ Q : List V, PathOn G S x y Q ∧ 4 ≤ Q.length) :
    ∃ P : List V, PathOn G S x y P ∧ 4 ≤ P.length ∧ P.length ≤ 6 := by
  by_cases same : s x = s y
  · exact samePath b st lo size lim hx hy ne same
  obtain ⟨P,p⟩ := Erdos556.OddEarly.Seed.leastSeed start
  refine ⟨P,p.path,p.long,?_⟩
  have parity := Erdos556.OddEarly.Seed.even p b same
  by_contra! long
  exact fiveLong p b st size (by omega)

#print axioms Erdos556.OddEarly.shortSeed5
end Erdos556.OddEarly
