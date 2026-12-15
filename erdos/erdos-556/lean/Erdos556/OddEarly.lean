import Erdos556.OddEarlyFinite
import Erdos556.NineOddBase

/-! Common hereditary bounds for k=5 through 9.
The bipartite surplus is charged only once, even at a cut. -/
namespace Erdos556.OddEarly

open Finset Six Levels OddBlock Nine.Gap.Thin

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C : Finset V} {k β : Nat}

def BipCap (G : SimpleGraph V) [DecidableRel G.Adj] (k β : Nat) (S : Finset V) :=
  ∀ T ⊆ S, ¬OddIn G T → edges G T ≤ k*#T+β

def Without (G : SimpleGraph V) (k : Nat) (S : Finset V) :=
  ∀ n : Nat, 5 ≤ n → n ≤ 2*k+1 → n%2=1 → ¬Occurs G S n

omit [DecidableEq V] in
theorem BipCap.mono (h : BipCap G k β S) (sub : C ⊆ S) : BipCap G k β C :=
  fun T t => h T (t.trans sub)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Without.mono (h : Without G k S) (sub : C ⊆ S) : Without G k C := by
  rintro n lo hi par ⟨f,fi,fm,fe⟩
  exact h n lo hi par ⟨f,fi,fun i => sub (fm i),fe⟩

private theorem removeOdd (lo : 5 ≤ k)
    (odd : OddIn G S) (nc : NoCut G S) (big : 2*k+1 ≤ #S)
    (deg : ∀ x ∈ S, k+1 ≤ d G S x) (none : Without G k S) :
    ∃ C ⊆ S, 2*k+3 ≤ #C ∧
      edges G S ≤ edges G (S \ C) + (#C+2 + 3*(#S-#C)) := by
  classical
  have has : ∃ n, 5 ≤ n ∧ n%2=1 ∧ Occurs G S n := by
    obtain ⟨n,hn,par,cyc⟩ := odd
    by_cases e : n = 3
    · exact triangleEar nc (e ▸ cyc) (by omega) (fun x hx => by have := deg x hx;omega)
    exact ⟨n,by omega,par,cyc⟩
  let n := Nat.find has
  obtain ⟨nn,par,v,vi,vm,ve⟩ : 5 ≤ n ∧ n%2=1 ∧ Occurs G S n := Nat.find_spec has
  have lower : 2*k+3 ≤ n := by
    have ne : ¬ n ≤ 2*k+1 := fun e => none n nn e par ⟨v,vi,vm,ve⟩
    omega
  let _ : NeZero n := ⟨by omega⟩
  have r : Ring G S v := ⟨by omega,par,vi,vm,ve,
    fun _ a b lt cyc => Nat.find_min has lt ⟨a,b,cyc⟩⟩
  let C := univ.image v
  have sub : C ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact vm _
  have eq : #C = n := by simp [C,card_image_of_injective _ vi]
  have cost : edges G C ≤ n+2 := r.edgesCap
  have price : (∑ x ∈ S \ C, d G C x) ≤ 3*(#S-#C) := by
    rw [←card_sdiff_of_subset sub,Nat.mul_comm,←Nat.nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun x hx => r.touches (mem_sdiff.mp hx).1 ?_
    intro i e
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
  refine ⟨C,sub,by omega,?_⟩
  rw [split_edges G (show S \ C ⊆ S from sdiff_subset),Finset.sdiff_sdiff_eq_self sub]
  omega

/-- Obtain both the unconditioned edge bound and the relative gap bound.
This is the base case of descending short-odd-cycle restrictions. -/
theorem noShort (lo : 5 ≤ k) (hi : k ≤ 9)
    (small : #S ≤ 8*k+1) (none : Without G k S) (bip : BipCap G k β S) :
    edges G S ≤ absolute k #S ∧ edges G S ≤ base k #S + β := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have line := atBase lo hi small
    unfold baseLine at line
    by_cases early : #S < 2*k+1
    · rw [if_pos early,decide_eq_true_eq] at line
      have := bound_edges G S
      omega
    rw [if_neg early] at line
    simp only [Bool.and_eq_true,decide_eq_true_eq] at line
    obtain ⟨⟨⟨lowQ,lowP,quarter,bcap⟩,cuts⟩,price⟩ := line
    have sub (T) (h : T ⊂ S) : edges G T ≤ absolute k #T ∧ edges G T ≤ base k #T + β :=
      ih T h ((card_lt_card h).le.trans small) (none.mono h.1) (bip.mono h.1)
    by_cases odd : OddIn G S
    case neg =>
      have a := mantel G odd
      have b := bip S (Subset.refl _) odd
      omega
    by_cases high : ∀ x ∈ S, k+1 ≤ d G S x
    case neg =>
      push Not at high
      obtain ⟨x,hx,h⟩ := high
      have e := split_edges G (singleton_subset_iff.mpr hx)
      have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
      rw [sdiff_singleton_eq_erase,one,sum_singleton,OddPaths.own_drop] at e
      have a := sub _ (erase_ssubset hx)
      rw [card_erase_of_mem hx] at a
      omega
    by_cases nc : NoCut G S
    case neg =>
      obtain ⟨A,B,a,b,c,e⟩ := cutSplit nc
      have x := card_lt_card a
      have y := card_lt_card b
      have w := extract cuts x.le
      simp only [show #S+1-#A = #B by omega,Bool.or_eq_true,decide_eq_true_eq] at w
      have u := sub _ a
      have v := sub _ b
      omega
    obtain ⟨C,cs,t,cost⟩ := removeOdd lo odd nc (by omega) high none
    have w := extract price (card_le_card cs)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at w
    have a := sub (S \ C) (strictCard sdiff_subset (by rw [card_sdiff_of_subset cs];omega))
    rw [card_sdiff_of_subset cs] at a
    omega

#print axioms Erdos556.OddEarly.noShort

/-- The largest allowed residual price includes the cost of deleting
a variable-sized subset at the chosen integral slope. -/
def Envelope (p : Nat → Nat) (m j P : Nat) := ∀ t ≤ m, p t + j*(m-t) ≤ P

structure Costs (H L : Nat → Nat) (ℓ m E A j P : Nat) : Prop where
  top : H 0 ≤ m
  mono : ∀ i, H (i+1) ≤ H i
  rare : ∀ i, ℓ/2 < i → H i ≤ 1
  area : A = H 0 + prefixSum H (ℓ-1)
  budget : A + L 0 + prefixSum L (ℓ-1) ≤ ℓ*m
  edges : E ≤ P
  low : E + j*H 0 ≤ L 0 + P + min j (m-H 0)*(H 0-H 1)
  high : ∀ i, 1 ≤ i → E + j*H i ≤ L i + P

open Nine.Gap (Rim)

variable {p : Nat → Nat} {ℓ j P : Nat}

theorem costs (r : Rim G S C ℓ) (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T)
    (price : Envelope p #(S \ C) j P) :
    Costs (fun i => #(level (S \ C) (d G C) i)) (charge G (S \ C) (d G C))
      ℓ #(S \ C) (edges G (S \ C)) (∑ x ∈ S \ C, d G C x) j P := by
  let a := d G C
  let U := S \ C
  let H := fun i => #(level U a i)
  let L := charge G U a
  have bound : ∀ x ∈ U, a x ≤ ℓ := fun x _ => r.cap x
  have hi (i) (pos : 1 ≤ i) : edges G U + j*H i ≤ L i + P := by
    have c : edges G U ≤ L i + p (#U-H i) := high_charge G ih i pos
    have h : H i ≤ #U := card_filter_le ..
    have b : p (#U-H i) + j*H i ≤ P := by
      have d : p (#U-H i) + j*(#U-(#U-H i)) ≤ P := price _ (Nat.sub_le ..)
      rwa [show #U-(#U-H i)=H i by omega] at d
    omega
  have lo : 1 ≤ ℓ := by have := r.size;omega
  refine ⟨card_filter_le ..,fun _ => card_le_card (levelSub (Nat.le_succ _)),
    ?_,level_area lo bound,?_,?_,?_,hi⟩
  · intro i h
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨mx,dx⟩ := mem_filter.mp hx
    obtain ⟨my,dy⟩ := mem_filter.mp hy
    have := pair_cap G r.size r.card r.sub r.cycle r.no x mx y my ne
    omega
  · have b := r.budget
    unfold Budget at b
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at b
    rw [level_measure (d (retained G a) U) lo bound] at b
    rw [add_comm,←add_assoc] at b
    exact b
  · have b := ih _ (Subset.refl _)
    have h := price _ le_rfl
    omega
  · change edges G U + j*H 0 ≤ L 0 + P + min j (#U-H 0)*(H 0-H 1)
    have h0 : H 0 ≤ #U := card_filter_le ..
    have h1 : H 1 ≤ H 0 := card_le_card (levelSub (by decide : 0 ≤ 1))
    rcases Nat.le_total j (#U-H 0) with e|e
    · have le : L 1 ≤ L 0 := sum_le_sum_of_subset (levelSub (by decide : 0 ≤ 1))
      have b := hi 1 (by decide)
      rw [min_eq_left e,Nat.mul_sub]
      have := Nat.mul_le_mul_left j h1
      omega
    · rw [min_eq_right e]
      have c : edges G U ≤ L 0 + (p (#U-H 0)+(#U-H 0)*(#U-(#U-H 0)-H 1)) :=
        (low_charge G ih a).1
      have b : p (#U-H 0) + j*(#U-(#U-H 0)) ≤ P := price _ (Nat.sub_le ..)
      rw [show #U-(#U-H 0)=H 0 by omega] at c b
      omega

namespace Costs

variable {H L : Nat → Nat} {m E A : Nat}

theorem weak (s : Costs H L ℓ m E A j P) (d : Nat) (pos : 1 ≤ d) :
    H d ≤ H 1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : d=0
    · subst d; exact le_rfl
    exact (s.mono d).trans (ih (by omega))

private theorem count (s : Costs H L ℓ m E A j P) (d : Nat) :
    prefixSum H d ≤ min d (ℓ/2)*H 1 + (d-ℓ/2) := by
  induction d with
  | zero => simp [prefixSum]
  | succ d ih =>
    rw [prefixSum]
    rcases lt_or_ge d (ℓ/2) with h|h
    · rw [min_eq_left h.le] at ih
      rw [min_eq_left h,Nat.succ_mul]
      have w := s.weak (d+1) (by omega)
      omega
    · rw [min_eq_right h] at ih
      rw [min_eq_right (by omega : ℓ/2 ≤ d+1)]
      have w := s.rare (d+1) (by omega)
      omega

theorem raw (s : Costs H L ℓ m E A j P) :
    A ≤ H 0 + (ℓ/2)*H 1 + ℓ/2 := by
  have a := s.count (ℓ-1)
  have b := Nat.mul_le_mul_right (H 1) (min_le_right (ℓ-1) (ℓ/2))
  have := s.area
  omega

private theorem aggregate (s : Costs H L ℓ m E A j P) (wide : ℓ/2 ≤ j) (d : Nat) :
    j * prefixSum H d ≤ prefixSum L d + min d j * (P-E) + j * (d-j) := by
  induction d with
  | zero => simp [prefixSum]
  | succ d ih =>
    rw [prefixSum,prefixSum,Nat.mul_add]
    rcases lt_or_ge d j with h|h
    · rw [min_eq_left h.le,Nat.sub_eq_zero_of_le h.le,Nat.mul_zero] at ih
      rw [min_eq_left h,Nat.succ_mul,Nat.sub_eq_zero_of_le h,Nat.mul_zero]
      have := s.high (d+1) (by omega)
      omega
    · rw [min_eq_right h] at ih
      rw [min_eq_right (by omega : j ≤ d+1),show d+1-j=d-j+1 by omega,Nat.mul_succ]
      have := Nat.mul_le_mul_left j (s.rare (d+1) (by omega))
      rw [Nat.mul_one] at this
      omega

theorem cash (s : Costs H L ℓ m E A j P) (wide : ℓ/2 ≤ j) :
    (j+1)*(A+E) ≤ (j+1)*P + ℓ*m + min j (m-H 0)*(H 0-H 1) + j*(ℓ-1-j) := by
  have a := s.aggregate wide (ℓ-1)
  have b := Nat.mul_le_mul_right (P-E) (min_le_right (ℓ-1) j)
  have c := congrArg (j*·) s.area
  rw [Nat.mul_add] at c
  have d := s.budget
  have e := s.edges
  have f := s.low
  have g : j*(P-E)+j*E=j*P := by rw [←Nat.mul_add,Nat.sub_add_cancel e]
  rw [Nat.mul_add,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
  omega

end Costs

#print axioms Erdos556.OddEarly.Costs.cash

/-- Once the threshold R is fixed, an over-budget contact count forces
at least floor((R-y)/(ℓ/2)) heavy vertices. Thus only the truncated
number of zero-contact vertices has to be enumerated. -/
def site (ℓ m j R z : Nat) : Bool :=
  let y := m-z
  let h := (R-y)/(ℓ/2)
  decide (y + ℓ/2*y + ℓ/2 ≤ R) ||
    decide (ℓ*m + z*(y-h) + j*(ℓ-1-j) < (j+1)*(R+1))

theorem cashBound {H L : Nat → Nat} {m E A R : Nat} (s : Costs H L ℓ m E A j P)
    (wide : ℓ/2 ≤ j) (lo : 2 ≤ ℓ) (ok : allTo (site ℓ m j R) j = true) :
    E+A ≤ P+R := by
  let z := min j (m-H 0)
  let y := m-z
  have le : H 0 ≤ y := by unfold y z;have := s.top;omega
  have cap : H 1 ≤ y := (s.mono 0).trans le
  have test := extract ok (show z ≤ j from min_le_left ..)
  simp only [site,Bool.or_eq_true,decide_eq_true_eq] at test
  have e := s.edges
  have raw := s.raw
  by_contra bad
  rcases test with h|h
  · have := Nat.mul_le_mul_left (ℓ/2) cap
    unfold y at *
    omega
  have heavy : (R-y)/(ℓ/2) ≤ H 1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < ℓ/2)).mpr
    rw [Nat.mul_comm,Nat.mul_succ]
    omega
  have paid := s.cash wide
  have b := Nat.mul_le_mul_left z (show H 0-H 1 ≤ y-(R-y)/(ℓ/2) by omega)
  have strict := Nat.mul_le_mul_left (j+1) (show P+(R+1) ≤ A+E by omega)
  rw [Nat.mul_add] at strict
  unfold y z at *
  omega

theorem affine (r : Rim G S C ℓ) (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T)
    (price : Envelope p #(S \ C) j P) (wide : ℓ/2 ≤ j) {R : Nat}
    (ok : allTo (site ℓ #(S \ C) j R) j = true) :
    edges G S ≤ edges G C + P + R := by
  have h := cashBound (costs r ih price) wide r.size ok
  rw [split_edges G (show S \ C ⊆ S from sdiff_subset),Finset.sdiff_sdiff_eq_self r.sub]
  omega

#print axioms Erdos556.OddEarly.affine

/-- The Hamiltonian closure argument for dense rims is parity-free. -/
theorem near (r : Rim G S C ℓ) (long : 6 ≤ ℓ)
    (dense : pairs ℓ - (ℓ-4) < edges G C)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T) :
    let m := #(S \ C)
    edges G S + 1 ≤ pairs ℓ + p (m-1) + ℓ + m ∨
    ∃ u ≤ m, edges G S + u ≤ pairs ℓ + p u + 2*m := by
  have shape : Shape G (S \ C) (d G C) := by
    constructor
    · intro x hx y hy ne
      obtain ⟨xu,dx⟩ := mem_filter.mp hx
      obtain ⟨yu,dy⟩ := mem_filter.mp hy
      exact heavy_limit G long r.card dense r.sub r.no xu yu ne dx dy
    · intro x hx y hy adj
      obtain ⟨xu,dx⟩ := mem_filter.mp hx
      exact heavy_zero G long r.card dense r.sub r.no xu hy dx adj
    · intro x hx y hy ne z hz xz yz
      obtain ⟨xu,dx⟩ := mem_filter.mp hx
      obtain ⟨yu,dy⟩ := mem_filter.mp hy
      exact heavy_sep G long r.card dense r.sub r.no xu yu hz ne dx dy xz yz
  have a := bound_edges G C
  rw [r.card] at a
  have e := split_edges G (show S \ C ⊆ S from sdiff_subset)
  rw [Finset.sdiff_sdiff_eq_self r.sub] at e
  rcases near_delete G ih shape (fun x _ => r.cap x) with b|⟨u,h,b⟩
  · exact Or.inl (by omega)
  exact Or.inr ⟨u,h,by omega⟩

#print axioms Erdos556.OddEarly.near
end Erdos556.OddEarly
