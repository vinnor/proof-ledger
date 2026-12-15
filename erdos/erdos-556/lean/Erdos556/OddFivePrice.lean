import Erdos556.OddMidLowRound
import Erdos556.OddEarlyLarge
import Erdos556.OddElevenOre

/-! Pricing the residue of a truncated optimum for order eleven.
A sharp order-eleven price saves five edges at every larger order.
At a saturated core we save one more: equality would force a clique
of ten all touching the core, with two contacts on the same shore. -/
namespace Erdos556.OddEarly.Five
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddSmall.Low OddBlock
open private Erdos556.OddTeenGrowth.step Erdos556.OddTeenGrowth.outside from Erdos556.OddTeenGrowth

variable {c : Coloring 41} {g : Color} {B U K : Finset (Vertex 41)} {s : Vertex 41 → Bool}

private theorem cliquePath (card : #K=10)
    (full : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (c.colourGraph g).Adj a b)
    {a b : Vertex 41} (ma : a ∈ K) (mb : b ∈ K) (ne : a ≠ b) :
    route c g K a b 10 := by
  let C := (K.erase a).erase b
  let P := (a :: C.toList) ++ [b]
  have na : a ∉ C := by simp [C]
  have nb : b ∉ C := by simp [C]
  have sub : C ⊆ K := (erase_subset ..).trans (erase_subset ..)
  have inside : ∀ z ∈ P, z ∈ K := by
    intro z h
    simp only [P,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,mem_toList] at h
    rcases h with (rfl|m)|rfl
    · exact ma
    · exact sub m
    exact mb
  have nd : P.Nodup := by
    simp [P,List.nodup_append,na,nb,ne,C.nodup_toList]
  have ch : P.IsChain (c.colourGraph g).Adj := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    exact full _ (inside _ (List.getElem_mem _)) _ (inside _ (List.getElem_mem _))
      (fun e => by have := nd.getElem_inj_iff.mp e;omega)
  have len : #C=8 := by
    unfold C
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mb⟩),card_erase_of_mem ma,card]
  exact ⟨P,⟨nd,inside,ch,rfl,by rw [show P = (a :: C.toList) ++ [b] by rfl,List.getLast?_append];rfl⟩,by simp [P,len]⟩

private theorem omitContact (avoid : ¬HasMonoCycle c 11)
    (p : Supply c g B s 5 5) (sub : K ⊆ univ \ B) (card : #K=10)
    (full : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (c.colourGraph g).Adj a b) :
    ∃ z ∈ K, d (c.colourGraph g) B z = 0 := by
  by_contra! all
  have has (z) (hz : z ∈ K) : ∃ x ∈ B, (c.colourGraph g).Adj z x := by
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero (all z hz))
    exact ⟨x,mem_filter.mp hx⟩
  choose! f hf h using has
  have inj : Set.InjOn (fun z => s (f z)) (K : Set (Vertex 41)) := by
    intro x hx y hy e
    by_contra ne
    by_cases eq : f x = f y
    · have r : route c g K x y (2*5) := cliquePath card full hx hy ne
      have out : f x ∉ K := fun m => (mem_sdiff.mp (sub m)).2 (hf x hx)
      have adj : (c.colourGraph g).Adj y (f x) := eq.symm ▸ h y hy
      exact avoid (r.one out (h x hx).symm.2 adj.symm.2)
    have r := p.paths _ (hf x hx) _ (hf y hy) eq (2*5-1) (by decide) (by decide)
      (iff_of_true e (by decide))
    exact avoid (r.two (by decide) (mem_sdiff.mp (sub hx)).2 (mem_sdiff.mp (sub hy)).2
      ne (h x hx).2 (h y hy).2 (full _ hx _ hy ne).2)
  have cap : #K ≤ 2 := by
    rw [←card_image_of_injOn inj]
    exact (card_le_univ _).trans (by decide)
  omega

private theorem saturated (avoid : ¬HasMonoCycle c 11)
    (p : Supply c g B s 5 5) (size : #B=30)
    (out : ∀ z ∈ univ \ B, d (c.colourGraph g) B z ≤ 1) :
    edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B + 56 := by
  let G := c.colourGraph g
  let U := univ \ B
  have n : #U=11 := by simp [U,card_sdiff_of_subset (subset_univ B),size]
  have no : ¬Occurs G U 11 := by
    rintro ⟨f,fi,_,e⟩
    exact avoid ⟨f,g,fun _ _ h => fi h,fun i => (e i).2⟩
  have eq : univ \ U = B := by simp [U]
  have count : edges G univ = edges G B + edges G U + ∑ z ∈ U, d G B z := by
    have a := split_edges G (subset_univ U)
    rwa [eq] at a
  have cap (T : Finset (Vertex 41)) (h : T ⊆ U) :
      (∑ z ∈ T, d G B z) ≤ #T := by
    simpa using sum_le_sum (s:=T) (fun z hz => out z (h hz))
  obtain ⟨bound,hard⟩ := ex11 G n no
  change edges G U ≤ _ at bound
  change edges G univ ≤ edges G B + 56
  by_cases e : edges G U = 46
  · obtain ⟨x,mx,_,full⟩ := hard e
    obtain ⟨z,mz,dz⟩ := omitContact avoid p (show U.erase x ⊆ U from erase_subset ..)
      (by rw [card_erase_of_mem mx,n]) full
    have h : z ∈ U := (mem_erase.mp mz).2
    have a := cap (U.erase z) (erase_subset ..)
    rw [card_erase_of_mem h] at a
    have b := add_sum_erase U (d G B) h
    change d G B z = 0 at dz
    omega
  have := cap U Subset.rfl
  omega

def budget (n : ℕ) : ℕ :=
  if n=0 then 64 else ([1,4,7,10,14,18,23,29,35,42] : List ℕ)[30-n]?.getD 0

private def bill (t a : ℕ) : Bool :=
  decide (46 + peelCost (11+t-a) + a*(t-a) ≤
    peelCost 11 + 4*(11+t-a) + budget (30-t))

private theorem test : allTo (fun t => if t=0 then true else allTo (bill t) t) 9 = true := by
  decide +kernel

theorem growth (avoid : ¬HasMonoCycle c 11)
    (lo : 21 ≤ #B) (p : Supply c g B s 5 5)
    (best : ∀ T : Finset (Vertex 41), #T ≤ 33 → ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + 5 * #B ≤ edges (c.colourGraph g) B + 5 * #T) :
    edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
      5 * #(univ \ B) + budget #B := by
  let G := c.colourGraph g
  let A := Low.raise G B
  let C := Low.raise G A
  have ba : B ⊆ A := subset_union_left
  have ac : A ⊆ C := subset_union_left
  obtain ⟨_,r⟩ := p.grow (by decide) avoid
  obtain ⟨_,v⟩ := r.grow (by decide) avoid
  have bound : #C ≤ 30 := v.cap (by decide) (by decide) rfl avoid
  have first : ∀ x ∈ univ \ A, d G B x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show B ⊆ B from Subset.rfl)
  have second : ∀ x ∈ univ \ C, d G A x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show A ⊆ A from Subset.rfl)
  have one := card_sdiff_add_card_eq_card ba
  have two := card_sdiff_add_card_eq_card ac
  have u : #(univ \ A)+#A=41 := (card_sdiff_add_card_eq_card (subset_univ A)).trans (by simp)
  have w : #(univ \ B)+#B=41 := (card_sdiff_add_card_eq_card (subset_univ B)).trans (by simp)
  by_cases sat : #B = 30
  · have e : B=A := eq_of_subset_of_card_le ba (by omega)
    rw [←e] at first
    have h := saturated avoid p sat first
    rw [sat,show #(univ \ B)=11 by omega,show budget 30=1 by decide]
    omega
  have cut := Erdos556.OddTeenGrowth.step G ba ac (subset_univ _) first second
  have bestA : edges G A + 5*#B ≤ edges G B + 5*#A := best A (by omega) r.bip.noOdd
  let U := univ \ A
  let a := #(A \ B)
  let t := 30-#B
  have exactU : #U = 11+t-a := by unfold U t a;omega
  have pay : edges G U + peelCost 11 ≤ 46 + peelCost #U := adaptive11 avoid g U (by unfold U;omega)
  have hi : a ≤ t := by unfold a t;omega
  have row := extract (i:=t) test (by unfold t;omega)
  rw [if_neg (show t≠0 by unfold t;omega)] at row
  have loss := extract row hi
  rw [bill,decide_eq_true_eq,←exactU,show 30-t=#B by unfold t;omega] at loss
  have cs := Nat.mul_le_mul_left a (show #(C \ A) ≤ t-a by unfold a t;omega)
  unfold U t a G at *
  omega

#print axioms Erdos556.OddEarly.Five.growth
end Erdos556.OddEarly.Five
