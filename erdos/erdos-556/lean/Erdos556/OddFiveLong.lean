import Erdos556.OddMidLowSeed

/-! Long candidates for the shortest four-vertex seed at k=5.
Every exterior vertex misses all neighbours of at least one of
positions zero and six in the opposite exterior shore. Otherwise
a shortcut with either one or three internal vertices is available. -/
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral OddSmall.Low Repair.TwoColour Lift
open private Erdos556.OddEarly.Seed.internal Erdos556.OddEarly.Seed.charge
  Erdos556.OddEarly.Seed.limit from Erdos556.OddEarlySeed
open private Erdos556.OddEarly.available Erdos556.OddEarly.sparse from Erdos556.OddMidLowSeed
open private Erdos556.OddSmall.Low.rangeParity from Erdos556.OddSmallRange

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {s : V → Bool} {P : List V}

private theorem shortExterior (p : Seed G S x y 4 P) (b : Bip G S s)
    (st : strict G 5 S) (lo : 8 ≤ P.length) (up : P.length ≤ 10) :
    4*edges G (S \ P.toFinset) ≤ (#(S \ P.toFinset)-3)*(#(S \ P.toFinset)-3) := by
  let U := S \ P.toFinset
  let X := side s U (!s x)
  let Y := side s U (s x)
  let F := fun i => N G U (P.get i)
  let i : Fin P.length := ⟨0,by omega⟩
  let r : Fin P.length := ⟨6,by omega⟩
  have iv : i.val = 0 := rfl
  have rv : r.val = 6 := rfl
  have us : U ⊆ S := sdiff_subset
  have part (a : Fin P.length) (v : V) (h : v ∈ F a) :
      v ∈ S ∧ v ∉ P ∧ G.Adj (P.get a) v :=
    ⟨us (mem_filter.mp h).1,fun t => (mem_sdiff.mp (mem_filter.mp h).1).2
      (List.mem_toFinset.mpr t),(mem_filter.mp h).2⟩
  have lab (a : Fin P.length) (ok : a.val=0 ∨ a.val=6) : F a ⊆ X := by
    intro v hv
    obtain ⟨vs,_,vh⟩ := part a v hv
    have ne := b _ (p.path.2.1 _ (P.get_mem a)) _ vs vh
    have z := Erdos556.OddSmall.Low.rangeParity b p.path.2.1 p.path.2.2.1 p.path.2.2.2.1 a
    rw [z.mpr (by omega)] at ne
    refine mem_filter.mpr ⟨(mem_filter.mp hv).1,?_⟩
    revert ne
    cases s x <;> cases s v <;> simp
  have many (a : Fin P.length) (ok : a.val=0 ∨ a.val=6) : 3 ≤ #(F a) := by
    have v := Erdos556.OddEarly.available p st lo up a (by omega)
    change 3 ≤ d G (S \ P.toFinset) (P.get a)
    split_ifs at v <;> omega
  have charge (z : V) (hz : z ∈ Y) : d G X z ≤ #X-3 := by
    have zu := (mem_filter.mp hz).1
    have zs := us zu
    have nz : z ∉ P := fun h => (mem_sdiff.mp zu).2 (List.mem_toFinset.mpr h)
    have short (a : Fin P.length) (ok : a.val=0 ∨ a.val=6)
        (dis : Disjoint (N G X z) (F a)) : d G X z ≤ #X-3 := by
      have bound := card_le_card (union_subset (show N G X z ⊆ X from filter_subset ..)
        (lab a ok))
      rw [card_union_of_disjoint dis] at bound
      have h := many a ok
      unfold d
      omega
    by_cases dis : Disjoint (N G X z) (F i)
    · exact short i (Or.inl iv) dis
    apply short r (Or.inr rv)
    obtain ⟨v,vz,vi⟩ := not_disjoint_iff.mp dis
    refine disjoint_left.mpr fun w wz wr => ?_
    obtain ⟨vs,nv,vh⟩ := part i v vi
    obtain ⟨ws,nw,wh⟩ := part r w wr
    by_cases eq : v=w
    · subst w
      have h := p.cut (i:=i) (j:=r) (by omega) (R:=[v]) (by simp)
        (by simp [vs]) (by simp [nv]) (by simp)
        (by simpa using vh) (by simpa using wh.symm) (by simp)
      simp only [List.length_cons,List.length_nil] at h
      omega
    have a : G.Adj z v := (mem_filter.mp vz).2
    have d : G.Adj z w := (mem_filter.mp wz).2
    have h := p.cut (i:=i) (j:=r) (by omega) (R:=[v,z,w])
      (by simp [a.ne.symm,eq,d.ne]) (by simp [vs,zs,ws]) (by simp [nv,nz,nw])
      (by simp [a.symm,d]) (by simpa using vh) (by simpa using wh.symm) (by simp)
    simp only [List.length_cons,List.length_nil] at h
    omega
  have bound := sum_le_sum charge
  have exactE : edges G U = ∑ z ∈ Y, d G X z := shore b us (s x)
  rw [←exactE,sum_const,smul_eq_mul] at bound
  have xsz := (many i (Or.inl iv)).trans (card_le_card (lab i (Or.inl iv)))
  have ord : #Y + #X = #U := Lift.two U s (s x)
  have h : 4*(#Y*(#X-3)) ≤ (#U-3)*(#U-3) := by
    let a := #Y
    let b := #X-3
    have eq : #U-3 = a+b := by unfold a b;omega
    rw [eq]
    have aux (v w : Nat) (le : v ≤ w) : 2*(v*w) ≤ v*v+w*w := by
      have p := Nat.mul_le_mul_right (w-v) le
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w v] at p
      have q := Nat.mul_le_mul_left v le
      have r := Nat.mul_le_mul_left w le
      rw [Nat.mul_comm w v] at r
      rw [Nat.sub_le_iff_le_add] at p
      have t := Nat.sub_add_cancel r
      omega
    have v : 2*(a*b) ≤ a*a+b*b := by
      rcases le_total a b with h|h
      · exact aux _ _ h
      rw [Nat.mul_comm a b,Nat.add_comm];exact aux _ _ h
    change 4*(a*b) ≤ (a+b)*(a+b)
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm b a]
    omega
  exact (Nat.mul_le_mul_left _ bound).trans h

theorem fiveLong (p : Seed G S x y 4 P) (b : Bip G S s)
    (st : strict G 5 S) (size : #S ≤ 30) (lo : 8 ≤ P.length) : False := by
  by_cases big : 11 ≤ P.length
  · have pay := Erdos556.OddEarly.Seed.charge p b st (Or.inl rfl) big
    rw [Erdos556.OddEarly.Seed.limit,if_pos rfl] at pay
    omega
  let C := P.toFinset
  let U := S \ C
  have cs : C ⊆ S := fun _ h => p.path.2.1 _ (List.mem_toFinset.mp h)
  have len : #C = P.length := List.toFinset_card_of_nodup p.path.1
  have order : #U + #C = #S := card_sdiff_add_card_eq_card cs
  have charge : (∑ z ∈ U, d G C z) ≤ #U * 2 := by
    have h := sum_le_sum (s:=U) (fun z hz => Erdos556.OddEarly.sparse p b lo hz)
    rw [sum_const,smul_eq_mul] at h
    exact h
  have internal := (Erdos556.OddEarly.Seed.internal p b (Or.inl rfl)).1
  rw [Erdos556.OddEarly.Seed.limit,if_pos rfl] at internal
  change edges G C ≤ _ at internal
  have block : 4*edges G U ≤ (#U-3)*(#U-3) := shortExterior p b st lo (by omega)
  have sq := Nat.mul_le_mul_right (#U-3) (show #U-3 ≤ 19 by omega)
  have div : edges G S = edges G C + edges G U + ∑ z ∈ U, d G C z := by
    have eq : S \ U = C := by
      ext x
      simp only [U,mem_sdiff]
      exact ⟨fun h => of_not_not fun no => h.2 ⟨h.1,no⟩, fun hx => ⟨cs hx,fun d => d.2 hx⟩⟩
    have v := split_edges G (show U ⊆ S from sdiff_subset)
    rwa [eq] at v
  have density := st ∅ (empty_ssubset.mpr (card_pos.mp (by omega)))
  rw [card_empty,Nat.mul_zero] at density
  omega

#print axioms Erdos556.OddEarly.fiveLong
end Erdos556.OddEarly
