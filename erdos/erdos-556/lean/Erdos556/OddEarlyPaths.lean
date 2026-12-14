import Erdos556.OddEarlyPathFinite
import Erdos556.OddEarlyMany
import Erdos556.OddEarlyPrice
import Erdos556.OddEarlySeed

/-! Prescribed paths in bipartite cores in the early odd range. A vertex
which misses too few of the opposite positives sees a representative of
every admissible spine label. Consecutive representatives must coincide. -/
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour OddSmall Low

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y z u v : V} {P : List V} {s : V → Bool} {k : ℕ}

namespace Lift

def side (s : V → Bool) (T : Finset V) (b : Bool) := T.filter fun x => s x = b
def quota (L : ℕ) (a b : Bool) := L/2 + if a=b then L%2 else 0
def need (k L : ℕ) (a b : Bool) := k+1-quota L a b

theorem apart (s : V → Bool) (U : Finset V) (b : Bool) :
    Disjoint (side s U b) (side s U (!b)) ∧ side s U b ∪ side s U (!b) = U := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro z h g
    have e := (mem_filter.mp h).2.symm.trans (mem_filter.mp g).2
    cases b <;> simp at e
  ext z;cases b <;> cases e : s z <;> simp [side,e]

structure Data (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (s : V → Bool)
    (k : ℕ) (x y : V) (P : List V) : Prop where
  stuck : Stuck G S x y P
  bip : Bip G S s
  st : strict G k S
  lo : 4 ≤ P.length
  hi : P.length+2 ≤ 2*k
  cap : ∀ b, #(side s S b) ≤ 4*k

def active (G : SimpleGraph V) [DecidableRel G.Adj] (S C : Finset V) :=
  (S \ C).filter fun z => 0 < d G C z

namespace Data
variable (p : Data G S s k x y P)
include p

theorem sub : P.toFinset ⊆ S := fun _ h => p.stuck.path.2.1 _ (List.mem_toFinset.mp h)

omit [DecidableEq V] in
theorem atIndex (i : Fin P.length) :
    s (P.get i)=s x ↔ i.val%2=0 :=
  parity p.bip p.stuck.path.2.1 p.stuck.path.2.2.1 p.stuck.path.2.2.2.1 i

theorem lower (w : Bool) :
    quota P.length (s x) w ≤ #(side s P.toFinset w) := by
  let t := if s x = w then 0 else 1
  let i := fun j : ℕ => if h : 2*j+t < P.length then P[2*j+t] else x
  have gi (j : ℕ) (hj : j ∈ range (quota P.length (s x) w)) : 2*j+t < P.length := by
    rw [mem_range] at hj
    unfold quota at hj;unfold t;split_ifs at hj ⊢ <;> omega
  rw [←card_range (quota P.length (s x) w)]
  apply card_le_card_of_injOn i
  · intro j hj
    have h := p.atIndex ⟨2*j+t,gi j hj⟩
    unfold i
    rw [dif_pos (gi j hj)]
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),?_⟩
    simp only [List.get_eq_getElem] at h
    by_cases he : s x = w
    · rw [←he]
      exact h.mpr (by simp [t,he])
    have n := mt h.mp (by simp [t,he])
    revert n he
    cases s x <;> cases w <;> simp
  intro u hu v hv e
  unfold i at e
  rw [dif_pos (gi u hu),dif_pos (gi v hv)] at e
  exact (show u=v by have := p.stuck.path.1.getElem_inj_iff.mp e;omega)

theorem upper (w : Bool) : #(side s P.toFinset w) ≤ quota P.length (s x) w := by
  obtain ⟨d,e⟩ := apart s P.toFinset w
  have l := card_union_of_disjoint d
  rw [e,List.toFinset_card_of_nodup p.stuck.path.1] at l
  have a := p.lower (!w)
  unfold quota at *
  cases w <;> cases hx : s x <;> simp [hx] at a l ⊢ <;> omega

theorem room (b : Bool) : #(side s (S \ P.toFinset) b) + quota P.length (s x) b ≤ 4*k := by
  have u : side s (S \ P.toFinset) b ∪ side s P.toFinset b ⊆ side s S b := by
    unfold side;rw [←filter_union,sdiff_union_of_subset p.sub]
  have a : Disjoint (side s (S \ P.toFinset) b) (side s P.toFinset b) :=
    sdiff_disjoint.mono (filter_subset ..) (filter_subset ..)
  have q := (card_le_card u).trans (p.cap b)
  rw [card_union_of_disjoint a] at q
  exact le_trans (Nat.add_le_add_left (p.lower b) _) q

theorem neighbours (m : z ∈ S) (b : Bool) (lz : s z= !b) :
    d G P.toFinset z ≤ quota P.length (s x) b := by
  apply le_trans _ (p.upper b)
  apply card_le_card
  intro j mj
  obtain ⟨h,e⟩ := mem_filter.mp mj
  have r := p.bip _ m _ (p.sub h) e
  rw [lz] at r
  refine mem_filter.mpr ⟨h,?_⟩
  revert r;cases b <;> cases s j <;> simp

theorem supply {b : Bool} (i : Fin P.length) (si : s (P.get i)= !b) :
    need k P.length (s x) b ≤ d G (side s (active G S P.toFinset) b) (P.get i) := by
  have m : P.get i ∈ P.toFinset := List.mem_toFinset.mpr (P.get_mem _)
  have a := p.neighbours (p.sub m) b si
  have t := strict_degree G p.st (P.get i) (p.sub m)
  rw [split_d G p.sub] at t
  have le : need k P.length (s x) b ≤ d G (S \ P.toFinset) (P.get i) := by
    unfold need;omega
  apply le.trans
  apply card_le_card
  intro y my
  obtain ⟨u,h⟩ := mem_filter.mp my
  have r := p.bip _ (p.sub m) _ (mem_sdiff.mp u).1 h
  rw [si] at r
  have pos : 0 < d G P.toFinset y := card_pos.mpr ⟨_,mem_filter.mpr ⟨m,h.symm⟩⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨u,pos⟩,?_⟩,h⟩
  revert r;cases b <;> cases s y <;> simp

theorem floor (b : Bool) :
    need k P.length (s x) b ≤ #(side s (active G S P.toFinset) b) := by
  have l := p.lo
  let i : Fin P.length := ⟨if s x=b then 1 else 0,by split <;> omega⟩
  have q := p.atIndex i
  have si : s (P.get i)= !b := by
    change _ ↔ (if s x=b then 1 else 0)%2=0 at q
    revert q;cases b <;> cases s (P.get i) <;> cases s x <;> simp
  exact (p.supply i si).trans (card_filter_le ..)

theorem see {b : Bool} (over : let A := side s (active G S P.toFinset) b
    #A < d G A z + need k P.length (s x) b)
    (i : Fin P.length) (si : s (P.get i)= !b) :
    ∃ u ∈ N G (side s (active G S P.toFinset) b) z, G.Adj u (P.get i) := by
  let A := side s (active G S P.toFinset) b
  have m : N G A z ⊆ A := filter_subset ..
  have f := p.supply i si
  have l := card_sdiff_add_card_eq_card m
  by_contra! bad
  have a : N G A (P.get i) ⊆ A \ N G A z := by
    intro y my
    obtain ⟨r,h⟩ := mem_filter.mp my
    exact mem_sdiff.mpr ⟨r,fun yN => bad y yN h.symm⟩
  have le : need k P.length (s x) b ≤ #(A \ N G A z) := f.trans (card_le_card a)
  change #A < #(N G A z)+need k P.length (s x) b at over
  omega

omit [DecidableEq V] in
theorem same (i j : Fin P.length) (eq : i.val%2 = j.val%2) :
    s (P.get i)=s (P.get j) := by
  have f := p.atIndex i
  have g := p.atIndex j
  rw [eq] at f
  have e := f.trans g.symm
  revert e
  cases s (P.get i) <;> cases s (P.get j) <;> cases s x <;> simp

theorem witness {b : Bool}
    (hu : u ∈ side s (active G S P.toFinset) b) :
    ∃ i : Fin P.length, s (P.get i)= !b ∧ G.Adj u (P.get i) := by
  obtain ⟨mu,su⟩ := mem_filter.mp hu
  obtain ⟨nu,pos⟩ := mem_filter.mp mu
  obtain ⟨w,mw⟩ := card_pos.mp pos
  obtain ⟨h,e⟩ := mem_filter.mp mw
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp h)
  have r := p.bip _ (mem_sdiff.mp nu).1 _ (p.sub h) e
  rw [su] at r
  refine ⟨i,?_,e⟩
  revert r;cases b <;> cases s (P.get i) <;> simp

theorem linked (hz : z ∈ S \ P.toFinset)
    {b : Bool} (hu : u ∈ N G (side s (active G S P.toFinset) b) z)
    (hv : v ∈ N G (side s (active G S P.toFinset) b) z)
    {i j : Fin P.length} (step : j.val = i.val+2)
    (a : G.Adj u (P.get i)) (c : G.Adj v (P.get j)) : u=v := by
  by_contra ne
  obtain ⟨mu,h⟩ := mem_filter.mp hu
  obtain ⟨mv,e⟩ := mem_filter.mp hv
  have gu := (mem_filter.mp (mem_filter.mp mu).1).1
  have gv := (mem_filter.mp (mem_filter.mp mv).1).1
  have q : Outside G S P [u,z,v] := by
    constructor
    · intro w wmem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at wmem
      rcases wmem with rfl|rfl|rfl <;> assumption
    · simp [ne,h.ne.symm,e.ne]
    · simp [h.symm,e]
  exact splice p.stuck q (i:=⟨0,by simp⟩) (j:=⟨2,by simp⟩)
    (a:=i) (b:=j) (by simp) (by simpa using step) a c

theorem sparse {b : Bool} (hz : z ∈ S \ P.toFinset)
    (over : let A := side s (active G S P.toFinset) b
    #A < d G A z + need k P.length (s x) b) :
    d G (side s (active G S P.toFinset) b) z ≤ 1 := by
  let A := side s (active G S P.toFinset) b
  have l := p.lo
  let t := if s x=b then 1 else 0
  have st : t ≤ 1 := by unfold t;split <;> omega
  let i : Fin P.length := ⟨t,by omega⟩
  let j : Fin P.length := ⟨t+2,by omega⟩
  have si : s (P.get i)= !b := by
    have q := p.atIndex i
    change _ ↔ (if s x=b then 1 else 0)%2=0 at q
    revert q;cases b <;> cases s (P.get i) <;> cases s x <;> simp
  obtain ⟨a,ha,ea⟩ := p.see over i si
  obtain ⟨c,hc,ec⟩ := p.see over j ((p.same j i (by change (t+2)%2=t%2;omega)).trans si)
  have ac := p.linked hz ha hc rfl ea ec
  have key (v : V) (mv : v ∈ N G A z) (r : Fin P.length)
      (sr : s (P.get r)= !b) (ev : G.Adj v (P.get r)) : v=a := by
    induction n : r.val using Nat.strong_induction_on generalizing v r with
    | h n ih =>
      have eq : r.val%2 = t := by
        have pr := p.atIndex r
        rw [sr] at pr
        unfold t
        revert pr
        cases b <;> cases s x <;> simp
      by_cases h : r.val=t
      · have e : r=i := Fin.ext h
        subst r
        exact (p.linked hz mv hc rfl ev ec).trans ac.symm
      let r' : Fin P.length := ⟨r.val-2,by omega⟩
      have u : r'.val=r.val-2 := rfl
      have sr' := (p.same r' r (by omega)).trans sr
      obtain ⟨w,mw,ew⟩ := p.see over r' sr'
      exact (p.linked hz mw mv (by omega) ew ev).symm.trans (ih _ (by omega) w mw r' sr' ew rfl)
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨r,sr,eu⟩ := p.witness (mem_filter.mp hu).1
  obtain ⟨i,si,ev⟩ := p.witness (mem_filter.mp hv).1
  exact (key _ hu r sr eu).trans (key _ hv i si ev).symm

theorem near (hz : z ∈ S \ P.toFinset) (hu : u ∈ S \ P.toFinset)
    (h : G.Adj z u) {i j : Fin P.length} (step : j.val = i.val+1)
    (a : G.Adj z (P.get i)) (c : G.Adj u (P.get j)) : False := by
  have q : Outside G S P [z,u] := by
    constructor
    · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff];exact ⟨hz,hu,fun _ => trivial⟩
    · simp [h.ne]
    · simp [h]
  exact splice p.stuck q (i:=⟨0,by simp⟩) (j:=⟨1,by simp⟩)
    (a:=i) (b:=j) (by simp) (by simpa using step) a c

theorem avoid {b : Bool} (hz : z ∈ side s (active G S P.toFinset) (!b)) :
    d G (side s (active G S P.toFinset) b) z ≤
      #(side s (active G S P.toFinset) b) - need k P.length (s x) b := by
  by_contra! lt
  have over : #(side s (active G S P.toFinset) b) <
      d G (side s (active G S P.toFinset) b) z + need k P.length (s x) b := by omega
  have mz := (mem_filter.mp (mem_filter.mp hz).1).1
  obtain ⟨i,si,ei⟩ := p.witness hz
  rw [Bool.not_not] at si
  have l := p.lo
  have side' (j : Fin P.length) (h : j.val=i.val+1 ∨ i.val=j.val+1) :
      s (P.get j)= !b := by
    have a := p.atIndex i
    have c := p.atIndex j
    rw [si] at a
    revert a c
    cases s (P.get j) <;> cases b <;> cases s x <;> simp <;> omega
  by_cases hi : i.val+1<P.length
  · let j : Fin P.length := ⟨i.val+1,hi⟩
    obtain ⟨u,hu,eu⟩ := p.see over j (side' j (Or.inl rfl))
    obtain ⟨mu,e⟩ := mem_filter.mp hu
    exact p.near mz (mem_filter.mp (mem_filter.mp mu).1).1 e rfl ei eu
  let j : Fin P.length := ⟨i.val-1,by omega⟩
  have ij : i.val=j.val+1 := by change i.val=i.val-1+1;omega
  obtain ⟨u,hu,eu⟩ := p.see over j (side' j (Or.inr ij))
  obtain ⟨mu,e⟩ := mem_filter.mp hu
  exact p.near (mem_filter.mp (mem_filter.mp mu).1).1 mz e.symm ij eu ei

theorem spare (hz : z ∈ S \ P.toFinset) (b : Bool) :
    let A := side s (active G S P.toFinset) b
    d G A z ≤ #A - min (need k P.length (s x) b) (#A-1) := by
  intro A
  by_cases over : #A < d G A z + need k P.length (s x) b
  · have a : d G A z ≤ 1 := p.sparse hz over
    have u : d G A z ≤ #A := card_filter_le ..
    omega
  omega

end Data

variable {A B U W Z : Finset V}

omit [DecidableEq V] in
theorem flip (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (∑ x ∈ A, d G B x) = ∑ y ∈ B, d G A y := by
  simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G A B (fun _ => 1)

omit [DecidableEq V] in
theorem opp (bip : Bip G S s) (sub : B ⊆ S) (mz : z ∈ S) {b : Bool} (sz : s z = b) :
    d G B z = d G (side s B (!b)) z := by
  unfold d
  congr 1
  ext v
  simp only [N,side,mem_filter]
  refine ⟨fun ⟨h,e⟩ => ⟨⟨h,?_⟩,e⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have r := bip _ mz _ (sub h) e
  rw [sz] at r
  revert r;cases b <;> cases s v <;> simp

omit [DecidableEq V] in
theorem oppSum (bip : Bip G S s) (a : A ⊆ S) (d' : B ⊆ S) (b : Bool) :
    (∑ z ∈ side s A b, d G B z) = ∑ z ∈ side s A b, d G (side s B (!b)) z := by
  refine sum_congr rfl fun z hz => ?_
  exact opp bip d' (a (mem_filter.mp hz).1) (mem_filter.mp hz).2

theorem shore (bip : Bip G S s) (sub : A ⊆ S) (b : Bool) :
    edges G A = ∑ z ∈ side s A b, d G (side s A (!b)) z := by
  have e := hand G A
  obtain ⟨d',u⟩ := apart s A b
  have l := sum_union d' (f:=d G A)
  rw [u,e,oppSum bip sub sub,oppSum bip sub sub (!b),Bool.not_not,flip G _ (side s A b)] at l
  omega

theorem part (sub : W ⊆ U) (s : V → Bool) (b : Bool) :
    #(side s W b) + #(side s (U \ W) b) = #(side s U b) := by
  have a : Disjoint (side s W b) (side s (U \ W) b) :=
    disjoint_sdiff.mono (filter_subset ..) (filter_subset ..)
  rw [←card_union_of_disjoint a,side,side,←filter_union,union_sdiff_of_subset sub];rfl

theorem two (A : Finset V) (s : V → Bool) (b : Bool) :
    #(side s A b) + #(side s A (!b)) = #A := by
  obtain ⟨d,e⟩ := apart s A b
  rw [←card_union_of_disjoint d,e]

omit [DecidableEq V] in
theorem cut {q : ℕ} (bound : ∀ z ∈ A, d G B z ≤ q) :
    (∑ z ∈ A, d G B z) ≤ #A*q := by
  simpa using sum_le_card_nsmul A (fun z => d G B z) q bound

def bill (n X : ℕ) := X - min n (X-1)

theorem spread (bip : Bip G S s) (us : U ⊆ S) (sub : W ⊆ U)
    (b : Bool) (n : Bool → ℕ)
    (bound : ∀ c z, z ∈ U → d G (side s W c) z ≤ bill (n c) #(side s W c)) (k : ℕ) :
    k*#(side s W b) ≤ edges G W + shortfall G k U +
      #(side s (U \ W) (!b))*bill (n b) #(side s W b) := by
  let A := side s W b
  have a : A ⊆ U := (filter_subset ..).trans sub
  have e : ∑ _ ∈ A, k ≤ ∑ z ∈ A, (d G U z + (k-d G U z)) :=
    sum_le_sum fun _ _ => by omega
  have f : (∑ z ∈ A, (k-d G U z)) ≤ shortfall G k U := sum_le_sum_of_subset a
  rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_add_distrib] at e
  have r (z : V) := split_d G sub z
  have t : (∑ z ∈ A, d G U z) =
      edges G W + ∑ z ∈ side s (U \ W) (!b), d G A z := by
    simp_rw [r]
    rw [sum_add_distrib,flip G _ A,←oppSum bip (sub.trans us) (sdiff_subset.trans us),
      shore bip (sub.trans us) b,←oppSum bip (sub.trans us) (sub.trans us)]
  have u : (∑ z ∈ side s (U \ W) (!b), d G A z) ≤
      #(side s (U \ W) (!b))*bill (n b) #A :=
    cut fun z hz => bound _ z (mem_sdiff.mp (mem_filter.mp hz).1).1
  change k*#A ≤ edges G W+shortfall G k U+_ * bill (n b) #A
  omega

theorem total (bip : Bip G S s) (us : U ⊆ S) (sub : W ⊆ U)
    (b : Bool) (n : Bool → ℕ)
    (bound : ∀ c z, z ∈ U → d G (side s W c) z ≤ bill (n c) #(side s W c)) :
    let Z := U \ W
    edges G U ≤ edges G W + #(side s Z b)*#(side s Z (!b)) +
      #(side s Z b)*bill (n (!b)) #(side s W (!b)) +
      bill (n b) #(side s W b) * #(side s Z (!b)) := by
  intro Z
  have zs : Z ⊆ S := sdiff_subset.trans us
  have a := cross_bound G (side s Z b) (side s Z (!b))
  rw [←shore bip zs b,Nat.mul_comm] at a
  have t (c : Bool) : (∑ z ∈ side s Z c, d G W z) ≤
      #(side s Z c)*bill (n (!c)) #(side s W (!c)) := by
    rw [oppSum bip zs (sub.trans us)]
    exact cut fun z hz => bound _ z (mem_sdiff.mp (mem_filter.mp hz).1).1
  have l := t b
  have r := t (!b)
  rw [Bool.not_not,Nat.mul_comm] at r
  obtain ⟨d',u⟩ := apart s Z b
  have m := sum_union d' (f:=d G W)
  rw [u,flip G Z W] at m
  have h : edges G U = edges G Z + edges G W + ∑ z ∈ W, d G Z z := split_edges G sub
  omega

private theorem excess (a d k h : ℕ) (cap : a ≤ h) :
    (k+1)*a ≤ (a-1)*(d+1) + (h-1)*(k-d) + (if 0 < a then k+1 else 0) := by
  by_cases hz : a = 0
  · simp [hz]
  rw [if_pos (show 0 < a by omega)]
  have e := Nat.mul_le_mul_left (a-1) (show k+1 ≤ d+1+(k-d) by omega)
  have u := Nat.mul_le_mul_right (k-d) (show a-1 ≤ h-1 by omega)
  rw [Nat.mul_add (a-1) (d+1),Nat.mul_comm (a-1) (k+1),Nat.mul_sub,Nat.mul_one] at e
  omega

omit [DecidableEq V] in
private theorem positive (a : V → ℕ) (k h : ℕ)
    (small : ∀ x ∈ U, a x ≤ h) :
    (k+1)*(∑ x ∈ U, a x) ≤
      (∑ x ∈ U, (a x-1)*(d G U x+1)) + (h-1)*shortfall G k U +
        (k+1)*#(U.filter fun x => 0 < a x) := by
  have t := sum_le_sum (s:=U) (fun x hx => excess (a x) (d G U x) k h (small x hx))
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,sum_const,smul_eq_mul,
    Nat.mul_comm _ (k+1)] at t
  exact t

private theorem pay {L m A D E C T H J X Y : ℕ} (hi : L+2 ≤ 2*k)
    (ht : T = k*L+1-L*L/4)
    (d1 : k*L+D < C+A) (d2 : k*(m+L) < C+A+H)
    (cap : 4*C ≤ L*L)
    (p : J+E+L%2*X ≤ (L-1)/2*m)
    (u : (k+1)*A ≤ J+(L/2+L%2-1)*D+(k+1)*(X+Y)) :
    ∃ F : ℕ, k*m ≤ H+D+F ∧
      (k+1)*T+L%2*X+E+(k+1-L/2-L%2)*D+(k+1)*F ≤ (L-1)/2*m+(k+1)*(X+Y) := by
  have t := Nat.mul_le_mul_right L (show L ≤ 4*k by omega)
  rw [Nat.mul_assoc] at t
  rw [Nat.mul_add] at d2
  let F := A-T-D
  have eq : A=T+D+F := by unfold F;omega
  refine ⟨F,by unfold F;omega,?_⟩
  have d := Nat.mul_le_mul_right D
    (show (L/2+L%2-1)+(k+1-L/2-L%2) ≤ k+1 by omega)
  rw [Nat.add_mul] at d
  rw [eq,Nat.mul_add,Nat.mul_add] at u
  omega

namespace Data
variable (p : Data G S s k x y P)
include p

theorem paid :
    let L := P.length
    let U := S \ P.toFinset
    let W := active G S P.toFinset
    let D := shortfall G k U
    let X := #(side s W (s x))
    let Y := #(side s W (!(s x)))
    ∃ F : ℕ, k*#U ≤ edges G U+D+F ∧
      (k+1)*(k*L+1-L*L/4)+L%2*X+edges G W+(k+1-L/2-L%2)*D+(k+1)*F ≤
         (L-1)/2*#U+(k+1)*(X+Y) := by
  intro L U W D X Y
  have eq : #P.toFinset = L := List.toFinset_card_of_nodup p.stuck.path.1
  have size : #U+L = #S := eq ▸ card_sdiff_add_card_eq_card p.sub
  have cap := OddBlock.mantel G (S:=P.toFinset)
    (Bip.noOdd (s:=s) (fun a ha b hb e => p.bip a (p.sub ha) b (p.sub hb) e))
  rw [eq] at cap
  have l : 4 ≤ L := p.lo
  obtain ⟨d1,d2⟩ := demands G (strict_block G p.st) p.sub (by omega)
  rw [eq,Nat.mul_zero,Nat.add_zero] at d1
  rw [Nat.mul_zero,Nat.add_zero] at d2
  have h : ∀ z ∈ U, d G P.toFinset z ≤ L/2+L%2 := by
    intro z mz
    have a := p.neighbours (mem_sdiff.mp mz).1 (!(s z)) (by simp)
    apply a.trans
    change quota L _ _ ≤ _
    unfold quota;split <;> omega
  have b := positive (G:=G) (d G P.toFinset) k _ h
  have e : X+Y=#W := two W s (s x)
  apply pay (X:=X) (Y:=Y) p.hi rfl d1 (by rw [size];exact d2) cap (price p.stuck p.bip p.lo)
  rw [e]
  exact b

end Data

theorem Data.fail (p : Data G S s k x y P) (hk : 5 ≤ k) (up : k ≤ 9)
    (size : #S ≤ Account.top k P.length) : False := by
  let L := P.length
  let U := S \ P.toFinset
  let W := active G S P.toFinset
  let Z := U \ W
  let b := s x
  let X := #(side s W b)
  let Y := #(side s W (!b))
  let u := #(side s Z b)
  let v := #(side s Z (!b))
  let E := edges G W
  let D := shortfall G k U
  let n := need k L b
  have sub : W ⊆ U := filter_subset ..
  have us : U ⊆ S := sdiff_subset
  have qx : n b = k+1-L/2-L%2 := by simp [n,need,quota,Nat.sub_sub]
  have qy : n (!b) = k+1-L/2 := by cases e : b <;> simp [n,e,need,quota]
  have rx : quota L b b = L/2+L%2 := by simp [quota]
  have ry : quota L b (!b) = L/2 := by cases b <;> simp [quota]
  have xl : n b ≤ X := p.floor b
  have yl : n (!b) ≤ Y := p.floor (!b)
  have xu : X+u+quota L b b ≤ 4*k := by
    change #(side s W b)+#(side s (U \ W) b)+_ ≤ _
    rw [part sub];exact p.room b
  have yu : Y+v+quota L b (!b) ≤ 4*k := by
    change #(side s W (!b))+#(side s (U \ W) (!b))+_ ≤ _
    rw [part sub];exact p.room (!b)
  have eq : X+Y+u+v = #U := by
    have a : X+Y = #W := two W s b
    have d : u+v = #Z := two Z s b
    have z : #Z+#W = #U := card_sdiff_add_card_eq_card sub
    omega
  have e : #U+L = #S := by
    have f := card_sdiff_add_card_eq_card p.sub
    rwa [List.toFinset_card_of_nodup p.stuck.path.1] at f
  have hot (c : Bool) : E ≤ #(side s W (!c))*(#(side s W c)-n c) := by
    unfold E
    rw [shore p.bip (sub.trans us) (!c),Bool.not_not]
    exact cut fun _ hz => p.avoid hz
  have bound : ∀ c z, z ∈ U → d G (side s W c) z ≤ bill (n c) #(side s W c) :=
    fun c _ hz => p.spare hz c
  obtain ⟨F,pay,price⟩ := p.paid
  have left : k*X ≤ E+D+v*bill (n b) X := spread p.bip us sub b n bound k
  have right : k*Y ≤ E+D+u*bill (n (!b)) Y := by
    have a := spread p.bip us sub (!b) n bound k
    rw [Bool.not_not] at a
    exact a
  have all : edges G U ≤ E+u*v+u*bill (n (!b)) Y+bill (n b) X*v :=
    total p.bip us sub b n bound
  apply Account.impossible (L:=L) (X:=X) (Y:=Y) (u:=u) (v:=v) (E:=E) (D:=D) (W:=F)
    hk up p.lo p.hi (by omega) (by omega) (by omega) (by omega)
  · change #S ≤ Account.top k L at size;omega
  · rw [←qx,←qy]
    refine le_min ?_ (hot b)
    have h := hot (!b)
    rw [Bool.not_not] at h
    exact h
  · rw [eq];exact price
  · rw [←qx]
    unfold bill at left;omega
  · rw [←qy]
    unfold bill at right;omega
  · rw [eq,←qx,←qy]
    change k*#U ≤ edges G U + D + F at pay
    unfold bill at all
    omega

end Lift

theorem extend (hk : 5 ≤ k) (up : k ≤ 9)
    (b : Bip G S s) (st : strict G k S)
    (lim : ∀ w, #(S.filter fun z => s z = w) ≤ 4*k)
    (q : PathOn G S x y P) (lo : 4 ≤ P.length) (hi : P.length+2 ≤ 2*k)
    (size : #S ≤ Account.top k P.length) :
    ∃ R : List V, PathOn G S x y R ∧ R.length = P.length+2 := by
  by_contra bad
  exact Lift.Data.fail (G:=G) (S:=S) (s:=s) (P:=P) (x:=x) (y:=y)
    ⟨⟨q,bad⟩,b,st,lo,hi,lim⟩ hk up size

#print axioms Erdos556.OddEarly.extend

private theorem fromSeed (hk : 5 ≤ k) (up : k ≤ 9)
    (b : Bip G S s) (st : strict G k S)
    (lim : ∀ w, #(S.filter fun z => s z = w) ≤ 4*k)
    {n : ℕ} (hi : n ≤ 2*k) (isOdd : s x=s y ↔ n%2=1)
    (p : PathOn G S x y P) (lo : 4 ≤ P.length) (stop : P.length ≤ n+1)
    (ok : #S ≤ 8*k-7 ∧ k ≤ 8 ∨ #S ≤ 6*k ∨ 8 ≤ k ∧ 8 ≤ P.length ∧ #S ≤ 8*k) :
    ∃ R : List V, PathOn G S x y R ∧ R.length=n := by
  have key (Q : List V) (q : PathOn G S x y Q)
      (l : P.length ≤ Q.length) (u : Q.length ≤ n+1) :
      ∃ R : List V, PathOn G S x y R ∧ R.length=n := by
    induction r : n-Q.length using Nat.strong_induction_on generalizing Q with
    | h i ih =>
      by_cases short : Q.length ≤ n-2
      · have size : #S ≤ Account.top k Q.length := by
          unfold Account.top;split_ifs <;> omega
        obtain ⟨R,r,e⟩ := extend hk up b st lim q (by omega) (by omega) size
        exact ih (n-R.length) (by omega) R r (by omega) (by omega) rfl
      refine ⟨Q,q,?_⟩
      obtain ⟨_,sub,ch,f,last⟩ := q
      have pr := parity b sub ch f ⟨Q.length-1,by omega⟩
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at last
      simp only [List.get_eq_getElem,last] at pr
      have iff := pr.symm.trans (eq_comm.trans isOdd)
      clear pr isOdd
      rcases iff with ⟨mp,mpr⟩
      by_cases e : n%2=1
      · have := mpr e;omega
      have := mt mp e
      omega
  exact key P p le_rfl stop

private theorem endLengths (hk : 5 ≤ k) (up : k ≤ 9)
    (b : Bip G S s) (st : strict G k S)
    (lim : ∀ w, #(S.filter fun z => s z = w) ≤ 4*k)
    (size : #S ≤ 8*k)
    (ok : (8 ≤ k ∧ (#S ≤ 7*k+1 ∨ s x ≠ s y)) ∨ (k ≤ 7 ∧ #S ≤ 8*k-7))
    (start : ∃ Q : List V, PathOn G S x y Q ∧ (if 8 ≤ k then 8 else 4) ≤ Q.length)
    {n : ℕ} (lo : 2*k-1 ≤ n) (hi : n ≤ 2*k) (isOdd : s x=s y ↔ n%2=1) :
    ∃ R : List V, PathOn G S x y R ∧ R.length=n := by
  obtain ⟨P,p,l,u⟩ := shortSeed b st (by
    rcases ok with ⟨h,d⟩|⟨h,d⟩
    · exact Or.inl ⟨h,up,if_pos h,d.imp_right fun f => ⟨size,f⟩⟩
    exact Or.inr ⟨hk,up,d,if_neg (by omega)⟩) start
  exact fromSeed hk up b st lim hi isOdd p (by split at l <;> omega) (by omega)
    (by split at l <;> omega)

section Core
variable {m : ℕ} {c : Coloring m} {g : Color} {S : Finset (Vertex m)}
  {s : Vertex m → Bool}

theorem supply (hk : 5 ≤ k) (up : k ≤ 9) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s)
    (ok : 8 ≤ k ∨ #S ≤ 8*k-7) : Supply c g S s k (2*k-1) := by
  let G := c.colourGraph g
  let L := S.filter fun x => s x = false
  let R := S.filter fun x => s x = true
  let X := univ \ S
  have blank (w : Bool) : Blank c g (S.filter fun x => s x = w) := by
    intro x hx y hy ne e
    obtain ⟨a,u⟩ := mem_filter.mp hx
    obtain ⟨d,v⟩ := mem_filter.mp hy
    exact b x a y d ⟨ne,e⟩ (u.trans v.symm)
  have lim (w : Bool) : #(S.filter fun x => s x = w) ≤ 4*k :=
    (blank w).bound (by omega) avoid
  have ls : L ⊆ S := filter_subset ..
  have rs : R ⊆ S := filter_subset ..
  have dis : Disjoint L R := Finset.disjoint_left.mpr (by
    intro x hx hy
    have eq := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    contradiction)
  have uni : L ∪ R = S := by
    ext x
    simp only [L,R,mem_union,mem_filter]
    cases s x <;> simp
  have size : #L + #R = #S := by rw [←card_union_of_disjoint dis,uni]
  have a : #L ≤ 4*k := lim false
  have d : #R ≤ 4*k := lim true
  have cap : #S ≤ 8*k := by omega
  have u : #X + #S = m := (card_sdiff_add_card_eq_card (subset_univ S)).trans (by simp)
  have cross (x) (hx : x ∈ L) (y) (hy : y ∈ R) (good : Good G S k x) :
      route c g S x y (2*k) := by
    have dif : s x ≠ s y := by rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2];decide
    have ne : x ≠ y := fun e => dif (congrArg s e)
    exact endLengths hk up b st lim cap (by by_cases h : 8 ≤ k;exact Or.inl ⟨h,Or.inr dif⟩;exact Or.inr ⟨by omega,ok.resolve_left h⟩) (good _ (rs hy) ne) (by omega)
      le_rfl (iff_of_false dif (by omega))
  have covered := many hk up st b cap
  have size' : #S ≤ 7*k+1 := by
    by_contra! large
    obtain ⟨W,loss,good⟩ : ∃ W : Finset (Vertex m), #(S \ W) ≤ 2 ∧ ∀ x ∈ W, Good G S k x := by
      rcases covered with good|⟨_,W,_,loss,good⟩
      · exact ⟨S,by simp,good⟩
      exact ⟨W,loss,good⟩
    let Y := X.filter fun z => #(hits c g L z) ≤ 2
    let Z := X \ Y
    have ys : Y ⊆ X := filter_subset ..
    have zs : Z ⊆ X := sdiff_subset
    have few (z) (hz : z ∈ Z) : #(hits c g R z) ≤ 2 := by
      obtain ⟨out,notY⟩ := mem_sdiff.mp hz
      have h : #(S \ W) < #(hits c g L z) := by
        by_contra! l
        exact notY (mem_filter.mpr ⟨out,l.trans loss⟩)
      obtain ⟨x,hm,n⟩ := exists_mem_notMem_of_card_lt_card h
      obtain ⟨hx,e⟩ := mem_filter.mp hm
      have inW : x ∈ W := by by_contra no; exact n (mem_sdiff.mpr ⟨ls hx,no⟩)
      by_contra! hi
      obtain ⟨y,mem⟩ := card_pos.mp (show 0 < #(hits c g R z) by omega)
      obtain ⟨hy,f⟩ := mem_filter.mp mem
      exact avoid ((cross _ hx _ hy (good _ inW)).one (mem_sdiff.mp out).2 e f)
    have lsep : Disjoint Y L :=
      Finset.disjoint_left.mpr fun _ hz hx => (mem_sdiff.mp (ys hz)).2 (ls hx)
    have rsep : Disjoint Z R :=
      Finset.disjoint_left.mpr fun _ hz hx => (mem_sdiff.mp (zs hz)).2 (rs hx)
    have lc : #Y + #L ≤ 4*k := (blank false).capacity (by omega) avoid
      (by change _ ≤ #L;omega) lsep (fun _ hz => (mem_filter.mp hz).2)
    have rc : #Z + #R ≤ 4*k := (blank true).capacity (by omega) avoid
      (by change _ ≤ #R;omega) rsep few
    have cover : #Z + #Y = #X := card_sdiff_add_card_eq_card ys
    omega
  have all : ∀ x ∈ S, Good G S k x := covered.elim id (fun h => by have := h.1;omega)
  refine ⟨b,?_⟩
  intro x hx y hy ne n lo hi isOdd
  exact endLengths hk up b st lim cap (by by_cases h : 8 ≤ k;exact Or.inl ⟨h,Or.inl size'⟩;exact Or.inr ⟨by omega,ok.resolve_left h⟩) (all _ hx _ hy ne) lo hi isOdd

theorem bipartitePaths (hk : 5 ≤ k) (up : k ≤ 9) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s)
    (ok : 8 ≤ k ∨ #S ≤ 8*k-7) :
    #S ≤ 6*k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      route c g S x y (if s x = s y then 2*k-1 else 2*k) := by
  have t := supply hk up ord avoid st b ok
  refine ⟨t.cap (by omega) (by omega) ord avoid,?_⟩
  intro x hx y hy ne
  apply t.paths _ hx _ hy ne
  · split <;> omega
  · split <;> omega
  · split
    · rename_i e;exact iff_of_true e (by omega)
    · rename_i e;exact iff_of_false e (by omega)

theorem supply89 (hk : 8 ≤ k) (up : k ≤ 9) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    Supply c g S s k (2*k-5) := by
  obtain ⟨size,h⟩ := bipartitePaths (by omega) up ord avoid st b (Or.inl hk)
  have blank (w : Bool) : Blank c g (S.filter fun x => s x = w) := by
    intro x hx y hy ne e
    obtain ⟨a,u⟩ := mem_filter.mp hx
    obtain ⟨d,v⟩ := mem_filter.mp hy
    exact b x a y d ⟨ne,e⟩ (u.trans v.symm)
  have lim (w : Bool) : #(S.filter fun x => s x = w) ≤ 4*k :=
    (blank w).bound (by omega) avoid
  refine ⟨b,?_⟩
  intro x hx y hy ne n lo hi isOdd
  obtain ⟨T,t,z⟩ := h _ hx _ hy ne
  obtain ⟨P,p,l,u⟩ := shortSeedTight b st hk up size (x:=x) (y:=y)
    ⟨T,t,by split at z <;> omega⟩
  exact fromSeed (by omega) up b st lim hi isOdd p l (by omega) (Or.inr (Or.inl size))

end Core

#print axioms Erdos556.OddEarly.bipartitePaths
#print axioms Erdos556.OddEarly.supply89
end Erdos556.OddEarly
