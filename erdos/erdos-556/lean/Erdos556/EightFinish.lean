import Erdos556.LevelsClosure
import Erdos556.Eight

/-! C8 in K29. Refine the C6-deletion recurrence, using the exact
C6-free quadratic, contact separation and two path lengths in dense cores. -/
namespace Erdos556.Eight
open Finset SimpleGraph Six Levels
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def cap8 (n : ℕ) : ℕ :=
  ([0,0,1,3,6,10,15,21,22,24,27,31,36,43,49,51,54,60,65,71,78,84,88,94,101,107,
    115,122,128,135] : List ℕ)[n]?.getD 0

def small (m : ℕ) : Bool :=
  if m < 8 then decide (pairs m ≤ cap8 m)
  else
    let t := cap8 m + 1
    let u := m-6
    decide (4*m*t + 2*(m-1)*m*m < 4*t*t ∧
      15+cap8 (u-1)+6+u ≤ cap8 m+1) &&
      allTo (fun j => decide (15+cap8 j+2*u ≤ cap8 m+j)) u

theorem small_ok : allTo small 29 = true := by decide +kernel

/-- A hypothetical first failing edge count prescribes lower bounds
for the first four weighted path charges. -/
def test (m u h v t c : ℕ) : Bool :=
  let A := u+h+v+t
  let E := cap8 (m+6)+1-A-c
  let z := m-u
  let B := cap8 z+z*(u-h)
  let L := E-cap8 (m-h)
  let L' := E-cap8 (m-v)
  let L'' := E-cap8 (m-min t 1)
  decide (cap8 m < E) ||
    decide (cap8 (m-v)+m < E) ||
    decide (12 ≤ c ∧ cap8 (m-h)+m < E) ||
    decide (13 ≤ c ∧ cap8 (m-h)+z < E) ||
    decide (6*m < A+L+L'+L''+max L (2*E-(2*B+z*h)))

def lane (m u h v t : ℕ) : Bool :=
  decide ((2 ≤ t ∧ 1 < v) ∨ (3 ≤ t ∧ 1 < h) ∨ (v = 0 ∧ 0 < t)) ||
    (test m u h v t 11 && test m u h v t 12 && test m u h v t 13)

def run (m : ℕ) : Bool :=
  if m < 2 then true else allTo (fun u => allTo (fun h =>
    decide (cap8 m + u + h + h + 3 + 13 ≤ cap8 (m+6)) ||
    allTo (fun v => allTo (lane m u h v) 3) h) u) m

private theorem check_0 : run 0 = true := by decide +kernel
private theorem check_1 : run 1 = true := by decide +kernel
private theorem check_2 : run 2 = true := by decide +kernel
private theorem check_3 : run 3 = true := by decide +kernel
private theorem check_4 : run 4 = true := by decide +kernel
private theorem check_5 : run 5 = true := by decide +kernel
private theorem check_6 : run 6 = true := by decide +kernel
private theorem check_7 : run 7 = true := by decide +kernel
private theorem check_8 : run 8 = true := by decide +kernel
private theorem check_9 : run 9 = true := by decide +kernel
private theorem check_10 : run 10 = true := by decide +kernel
private theorem check_11 : run 11 = true := by decide +kernel
private theorem check_12 : run 12 = true := by decide +kernel
private theorem check_13 : run 13 = true := by decide +kernel
private theorem check_14 : run 14 = true := by decide +kernel
private theorem check_15 : run 15 = true := by decide +kernel
private theorem check_16 : run 16 = true := by decide +kernel
private theorem check_17 : run 17 = true := by decide +kernel
private theorem check_18 : run 18 = true := by decide +kernel
private theorem check_19 : run 19 = true := by decide +kernel
private theorem check_20 : run 20 = true := by decide +kernel
private theorem check_21 : run 21 = true := by decide +kernel
private theorem check_22 : run 22 = true := by decide +kernel
private theorem check_23 : run 23 = true := by decide +kernel

theorem run_ok : allTo run 23 = true := by
  rw [allTo, check_23, Bool.true_and]
  rw [allTo, check_22, Bool.true_and]
  rw [allTo, check_21, Bool.true_and]
  rw [allTo, check_20, Bool.true_and]
  rw [allTo, check_19, Bool.true_and]
  rw [allTo, check_18, Bool.true_and]
  rw [allTo, check_17, Bool.true_and]
  rw [allTo, check_16, Bool.true_and]
  rw [allTo, check_15, Bool.true_and]
  rw [allTo, check_14, Bool.true_and]
  rw [allTo, check_13, Bool.true_and]
  rw [allTo, check_12, Bool.true_and]
  rw [allTo, check_11, Bool.true_and]
  rw [allTo, check_10, Bool.true_and]
  rw [allTo, check_9, Bool.true_and]
  rw [allTo, check_8, Bool.true_and]
  rw [allTo, check_7, Bool.true_and]
  rw [allTo, check_6, Bool.true_and]
  rw [allTo, check_5, Bool.true_and]
  rw [allTo, check_4, Bool.true_and]
  rw [allTo, check_3, Bool.true_and]
  rw [allTo, check_2, Bool.true_and]
  rw [allTo, check_1, Bool.true_and]
  exact check_0

end Erdos556.Eight
namespace Erdos556.Eight
open Finset SimpleGraph Six Levels
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem step {m u h v t c E L R T F : ℕ} (lo : 2 ≤ m) (hi : m ≤ 23)
    (hu : u ≤ m) (hh : h ≤ u) (hv : v ≤ h) (ht : t ≤ 3)
    (tv : 2 ≤ t → v ≤ 1) (th : 3 ≤ t → h ≤ 1) (tz : v = 0 → t = 0)
    (smallC : c ≤ 13)
    (ext : E ≤ cap8 m)
    (one : E ≤ cap8 (m-v)+m)
    (two : 12 ≤ c → E ≤ cap8 (m-h)+m)
    (three : 13 ≤ c → E ≤ cap8 (m-h)+(m-u))
    (load : R ≤ L)
    (twice : 2*E ≤ L + 2*(cap8 (m-u)+(m-u)*(u-h)) + (m-u)*h)
    (l1 : E ≤ R + cap8 (m-h)) (l2 : E ≤ T + cap8 (m-v))
    (l3 : E ≤ F + cap8 (m-min t 1))
    (budget : u+h+v+t + L+R+T+F ≤ 6*m) :
    E + (u+h+v+t) + c ≤ cap8 (m+6) := by
  have g := extract run_ok hi
  rw [run,if_neg (by omega)] at g
  have a := extract g hu
  have a := extract a hh
  simp only [Bool.or_eq_true,decide_eq_true_eq] at a
  rcases a with a|a
  · omega
  have b := extract a hv
  have b := extract b ht
  simp only [lane,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at b
  rcases b with b|⟨⟨p,q⟩,r⟩
  · omega
  let C := max c 11
  have check : test m u h v t C = true := by
    rcases (show C = 11 ∨ C = 12 ∨ C = 13 by unfold C; omega) with z|z|z
    · rwa [z]
    · rwa [z]
    · rwa [z]
  simp only [test,Bool.or_eq_true,decide_eq_true_eq] at check
  unfold C at check
  omega

end Erdos556.Eight
namespace Erdos556.Eight
open Finset SimpleGraph Six Levels
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C U : Finset V} {a : V → ℕ}

theorem noC6 (size : 8 ≤ #S) (bound : #S ≤ 29) (h : ¬ Occurs G S 6) :
    edges G S ≤ cap8 #S := by
  have s := extract small_ok bound
  rw [small,if_neg (by omega)] at s
  simp only [Bool.and_eq_true,decide_eq_true_eq] at s
  have lt := s.1.1
  have nf : NoSix G S := by
    intro a ha b hb c hc d hd e he f hf nd ab bc cd de ef fa
    let p : Fin 6 → V := [a,b,c,d,e,f].get
    apply h
    refine ⟨p,List.nodup_iff_injective_get.mp nd,?_,?_⟩
    · simp only [Fin.forall_fin_succ]
      exact ⟨ha,hb,hc,hd,he,hf,fun i => Fin.elim0 i⟩
    · simp only [Fin.forall_fin_succ]
      exact ⟨ab,bc,cd,de,ef,fa,fun i => Fin.elim0 i⟩
  have he := six_quadratic G nf
  by_contra! big
  let k := cap8 #S + 1
  have u : k ≤ edges G S := big
  change 4*#S*k+2*(#S-1)*#S*#S < 4*k*k at lt
  have z : 4*#S < 4*k := Nat.lt_of_mul_lt_mul_right (show 4*#S*k < 4*k*k by omega)
  have z' := Nat.mul_le_mul_right (edges G S-k) z.le
  rw [Nat.mul_sub,Nat.mul_sub] at z'
  have aa := Nat.mul_le_mul_left (4*#S) u
  have bb := Nat.mul_le_mul_left (4*k) u
  have cc := Nat.mul_le_mul_right (edges G S) (Nat.mul_le_mul_left 4 u)
  omega

theorem step_graph (lo : 2 ≤ #U) (hi : #U ≤ 23) (c : ℕ) (smallC : c ≤ 13)
    (cap : ∀ x ∈ U, a x ≤ 6)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ 7)
    (budget : Budget G U a 6) (ih : ∀ T ⊆ U, edges G T ≤ cap8 #T)
    (one : edges G U ≤ cap8 (#U - #(level U a 2))+#U)
    (two : 12 ≤ c → edges G U ≤ cap8 (#U - #(level U a 1))+#U)
    (three : 13 ≤ c → edges G U ≤ cap8 (#U-#(level U a 1)) + (#U-#(level U a 0))) :
    edges G U + (∑ x ∈ U, a x) + c ≤ cap8 (#U+6) := by
  let H := fun i => #(level U a i)
  let L := charge G U a
  have hu : H 0 ≤ #U := card_le_card (filter_subset ..)
  have hh (i : ℕ) : H (i+1) ≤ H i := card_le_card (levelSub (Nat.le_succ i))
  have uniq (i j : ℕ) (ij : 6 ≤ i+j) (nz : 0 < H i) : H j ≤ 1 := by
    obtain ⟨x,hx⟩ := card_pos.mp nz
    obtain ⟨xu,ax⟩ := mem_filter.mp hx
    have ss : level U a j ⊆ {x} := by
      intro y hy
      obtain ⟨yu,ay⟩ := mem_filter.mp hy
      apply mem_singleton.mpr
      by_contra xy
      have := pair y yu x xu xy
      omega
    exact (card_le_card ss).trans (by simp)
  have u3 : H 3 ≤ 1 := by
    by_cases nz : 0 < H 3
    · exact uniq 3 3 (by decide) nz
    · omega
  let t := H 3+H 4+H 5
  have fmt : (∑ x ∈ U, a x) = H 0 + H 1 + H 2 + t := by
    rw [level_area (by decide : 1 ≤ 6) cap]
    change H 0 + (((((0+H 1)+H 2)+H 3)+H 4)+H 5) = _
    unfold t; omega
  have d3 : H 4 ≤ H 3 := hh 3
  have d4 : H 5 ≤ H 4 := hh 4
  have ht : t ≤ 3 := by unfold t;omega
  have tv (h : 2 ≤ t) : H 2 ≤ 1 := uniq 4 2 (by decide) (by unfold t at h;omega)
  have th (h : 3 ≤ t) : H 1 ≤ 1 := uniq 5 1 (by decide) (by unfold t at h;omega)
  have tz (h : H 2 = 0) : t = 0 := by have : H 3 ≤ H 2 := hh 2;unfold t;omega
  have tt : min t 1 = H 3 := by unfold t;omega
  have load : L 1 ≤ L 0 := sum_le_sum_of_subset (levelSub (by decide : 0 ≤ 1))
  have twice := (low_charge G ih a).2
  change 2*edges G U ≤ L 0 + 2*(cap8 (#U-H 0)+(#U-H 0)*(#U-(#U-H 0)-H 1)) +
    (#U-H 0)*H 1 at twice
  rw [show #U-(#U-H 0) = H 0 by omega] at twice
  have levels (i : ℕ) (hi : 1 ≤ i) : edges G U ≤ L i + cap8 (#U-H i) :=
    high_charge G ih i hi
  have bd : H 0+H 1+H 2+t + L 0+L 1+L 2+L 3 ≤ 6*#U := by
    unfold Budget at budget
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at budget
    rw [level_measure (d (retained G a) U) (by decide : 1 ≤ 6) cap,fmt] at budget
    change L 0 + (((((0+L 1)+L 2)+L 3)+L 4)+L 5) + _ ≤ 6*#U at budget
    omega
  rw [fmt]
  exact step lo hi hu (hh 0) (hh 1) ht tv th tz smallC (ih U (Subset.refl _))
    one two three load twice (levels 1 le_rfl) (levels 2 (by decide))
    (by rw [tt]; exact levels 3 (by decide)) bd

end Erdos556.Eight
namespace Erdos556.Eight
open Finset SimpleGraph Six Levels
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
private theorem bval (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by by_cases hp : p <;> simp [hp]

private theorem cert4 : ∀ (ac ad ae af bc bd be bf cd ce cf de df ef : Bool),
    11 ≤ ac.toNat + ad.toNat + ae.toNat + af.toNat + bc.toNat + bd.toNat + be.toNat + bf.toNat + cd.toNat + ce.toNat + cf.toNat + de.toNat + df.toNat + ef.toNat →
    (ac = true ∧ cd = true ∧ de = true ∧ be = true) ∨
    (ad = true ∧ df = true ∧ cf = true ∧ bc = true) ∨
    (ac = true ∧ ce = true ∧ ef = true ∧ bf = true) ∨
    (ae = true ∧ ce = true ∧ cd = true ∧ bd = true) ∨
    (af = true ∧ ef = true ∧ de = true ∧ bd = true) ∨
    (ae = true ∧ ce = true ∧ cf = true ∧ bf = true) ∨
    (ac = true ∧ cd = true ∧ df = true ∧ bf = true) ∨
    (ad = true ∧ de = true ∧ ce = true ∧ bc = true) ∨
    (ac = true ∧ cf = true ∧ ef = true ∧ be = true) := by decide +kernel
private theorem cert5 : ∀ (ac ad ae af bc bd be bf cd ce cf de df ef : Bool),
    12 ≤ ac.toNat + ad.toNat + ae.toNat + af.toNat + bc.toNat + bd.toNat + be.toNat + bf.toNat + cd.toNat + ce.toNat + cf.toNat + de.toNat + df.toNat + ef.toNat →
    (ac = true ∧ cd = true ∧ de = true ∧ ef = true ∧ bf = true) ∨
    (ad = true ∧ df = true ∧ cf = true ∧ ce = true ∧ be = true) ∨
    (ae = true ∧ de = true ∧ df = true ∧ cf = true ∧ bc = true) ∨
    (af = true ∧ ef = true ∧ ce = true ∧ cd = true ∧ bd = true) ∨
    (ac = true ∧ ce = true ∧ de = true ∧ df = true ∧ bf = true) ∨
    (ad = true ∧ de = true ∧ ce = true ∧ cf = true ∧ bf = true) ∨
    (ac = true ∧ cd = true ∧ df = true ∧ ef = true ∧ be = true) := by decide +kernel

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C : Finset V}
private theorem sixForm (hc : #C = 6) {a b : V} (ca : a ∈ C) (cb : b ∈ C)
    (ab : a ≠ b) :
    ∃ c d e f : V, [a,b,c,d,e,f].Nodup ∧ C = {a,b,c,d,e,f} ∧
      edges G C ≤ 1 + ((if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) + (if G.Adj a e then 1 else 0) + (if G.Adj a f then 1 else 0) + (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) + (if G.Adj b e then 1 else 0) + (if G.Adj b f then 1 else 0) + (if G.Adj c d then 1 else 0) + (if G.Adj c e then 1 else 0) + (if G.Adj c f then 1 else 0) + (if G.Adj d e then 1 else 0) + (if G.Adj d f then 1 else 0) + (if G.Adj e f then 1 else 0)) := by
  have h' : b ∈ C.erase a := mem_erase.mpr ⟨ab.symm,cb⟩
  have rem : #((C.erase a).erase b) = 4 := by
    rw [card_erase_of_mem h',card_erase_of_mem ca,hc]
  obtain ⟨c,d,e,f,cd,ce,cf,de,df,ef,eq⟩ := card_eq_four.mp rem
  have hn : a ∉ ({c,d,e,f} : Finset V) := by rw [← eq];simp
  have hm : b ∉ ({c,d,e,f} : Finset V) := by rw [← eq];simp
  have form : C = {a,b,c,d,e,f} := by rw [← eq,insert_erase h',insert_erase ca]
  refine ⟨c,d,e,f,by simp at hn hm ⊢;grind,form,?_⟩
  have hand' := hand G C
  rw [form] at hand' ⊢
  simp only [mem_insert,mem_singleton,not_or] at hn hm
  obtain ⟨ac,ad,ae,af⟩ := hn
  obtain ⟨bc,bd,be,bf⟩ := hm
  simp [-Finset.sum_boole,Six.d,N,card_filter,ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,
    G.adj_comm b a,G.adj_comm c a,G.adj_comm d a,G.adj_comm e a,G.adj_comm f a,G.adj_comm c b,G.adj_comm d b,G.adj_comm e b,G.adj_comm f b,G.adj_comm d c,G.adj_comm e c,G.adj_comm f c,G.adj_comm e d,G.adj_comm f d,G.adj_comm f e] at hand'
  have z : (if G.Adj a b then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  omega

private theorem path4 (hc : #C = 6) (dense : 12 ≤ edges G C)
    {a b : V} (ca : a ∈ C) (cb : b ∈ C) (ab : a ≠ b) :
    ∃ u q r : V, u ∈ C ∧ q ∈ C ∧ r ∈ C ∧
      [a,u,q,r,b].Nodup ∧ G.Adj a u ∧ G.Adj u q ∧ G.Adj q r ∧ G.Adj r b := by
  obtain ⟨c,d,e,f,nd,eq,bound⟩ := sixForm G hc ca cb ab
  have z := cert4 (decide (G.Adj a c)) (decide (G.Adj a d)) (decide (G.Adj a e)) (decide (G.Adj a f)) (decide (G.Adj b c)) (decide (G.Adj b d)) (decide (G.Adj b e)) (decide (G.Adj b f)) (decide (G.Adj c d)) (decide (G.Adj c e)) (decide (G.Adj c f)) (decide (G.Adj d e)) (decide (G.Adj d f)) (decide (G.Adj e f))
  simp only [decide_eq_true_eq, bval] at z
  specialize z (by omega)
  simp at nd
  rcases z with
      ⟨ac,cd,de,be⟩
    | ⟨ad,df,cf,bc⟩
    | ⟨ac,ce,ef,bf⟩
    | ⟨ae,ce,cd,bd⟩
    | ⟨af,ef,de,bd⟩
    | ⟨ae,ce,cf,bf⟩
    | ⟨ac,cd,df,bf⟩
    | ⟨ad,de,ce,bc⟩
    | ⟨ac,cf,ef,be⟩
  · exact ⟨c,d,e,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,cd,de,be.symm⟩
  · exact ⟨d,f,c,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ad,df,cf.symm,bc.symm⟩
  · exact ⟨c,e,f,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,ce,ef,bf.symm⟩
  · exact ⟨e,c,d,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ae,ce.symm,cd,bd.symm⟩
  · exact ⟨f,e,d,by simp [eq],by simp [eq],by simp [eq],by simp;grind,af,ef.symm,de.symm,bd.symm⟩
  · exact ⟨e,c,f,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ae,ce.symm,cf,bf.symm⟩
  · exact ⟨c,d,f,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,cd,df,bf.symm⟩
  · exact ⟨d,e,c,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ad,de,ce.symm,bc.symm⟩
  · exact ⟨c,f,e,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,cf,ef.symm,be.symm⟩
private theorem path5 (hc : #C = 6) (dense : 13 ≤ edges G C)
    {a b : V} (ca : a ∈ C) (cb : b ∈ C) (ab : a ≠ b) :
    ∃ u q r t : V, u ∈ C ∧ q ∈ C ∧ r ∈ C ∧ t ∈ C ∧
      [a,u,q,r,t,b].Nodup ∧ G.Adj a u ∧ G.Adj u q ∧ G.Adj q r ∧ G.Adj r t ∧ G.Adj t b := by
  obtain ⟨c,d,e,f,nd,eq,bound⟩ := sixForm G hc ca cb ab
  have z := cert5 (decide (G.Adj a c)) (decide (G.Adj a d)) (decide (G.Adj a e)) (decide (G.Adj a f)) (decide (G.Adj b c)) (decide (G.Adj b d)) (decide (G.Adj b e)) (decide (G.Adj b f)) (decide (G.Adj c d)) (decide (G.Adj c e)) (decide (G.Adj c f)) (decide (G.Adj d e)) (decide (G.Adj d f)) (decide (G.Adj e f))
  simp only [decide_eq_true_eq, bval] at z
  specialize z (by omega)
  simp at nd
  rcases z with
      ⟨ac,cd,de,ef,bf⟩
    | ⟨ad,df,cf,ce,be⟩
    | ⟨ae,de,df,cf,bc⟩
    | ⟨af,ef,ce,cd,bd⟩
    | ⟨ac,ce,de,df,bf⟩
    | ⟨ad,de,ce,cf,bf⟩
    | ⟨ac,cd,df,ef,be⟩
  · exact ⟨c,d,e,f,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,cd,de,ef,bf.symm⟩
  · exact ⟨d,f,c,e,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ad,df,cf.symm,ce,be.symm⟩
  · exact ⟨e,d,f,c,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ae,de.symm,df,cf.symm,bc.symm⟩
  · exact ⟨f,e,c,d,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,af,ef.symm,ce.symm,cd,bd.symm⟩
  · exact ⟨c,e,d,f,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,ce,de.symm,df,bf.symm⟩
  · exact ⟨d,e,c,f,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ad,de,ce.symm,cf,bf.symm⟩
  · exact ⟨c,d,f,e,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,cd,df,ef.symm,be.symm⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem witness {a b c d e f g h : V} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S) (hh : h ∈ S)
    (nd : [a,b,c,d,e,f,g,h].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ef : G.Adj e f) (fg : G.Adj f g) (gh : G.Adj g h) (ha' : G.Adj h a) : Occurs G S 8 := by
  let p : Fin 8 → V := [a,b,c,d,e,f,g,h].get
  refine ⟨p,List.nodup_iff_injective_get.mp nd,?_,?_⟩
  · simp only [Fin.forall_fin_succ]
    exact ⟨ha,hb,hc,hd,he,hf,hg,hh,fun i => Fin.elim0 i⟩
  · simp only [Fin.forall_fin_succ]
    exact ⟨ab,bc,cd,de,ef,fg,gh,ha',fun i => Fin.elim0 i⟩

private theorem disjoint12 (hc : #C = 6) (sub : C ⊆ S)
    (free : ¬ Occurs G S 8) (dense : 12 ≤ edges G C) {x y z : V}
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (xz : G.Adj x z) (yz : G.Adj y z)
    (dx : 1 < d G C x) (dy : 1 < d G C y) : False := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(N G C y) from Nat.lt_trans (by decide) dy)
  obtain ⟨a,ha,ab⟩ := exists_mem_ne (s:=N G C x) dx b
  obtain ⟨ca,xa⟩ := mem_filter.mp ha
  obtain ⟨cb,yb⟩ := mem_filter.mp hb
  obtain ⟨r,t,u,hr,ht,hu,nd,ar,rt,tu,ub⟩ := path4 G hc dense ca cb ab
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  obtain ⟨zs,zn⟩ := mem_sdiff.mp hz
  have nx := xz.ne
  have ny := yz.ne
  apply free
  apply witness G (sub ca) (sub hr) (sub ht) (sub hu) (sub cb) ys zs xs _
    ar rt tu ub yb.symm yz xz.symm xa
  simp at nd ⊢
  grind (splits := 60)

private theorem zero13 (hc : #C = 6) (sub : C ⊆ S)
    (free : ¬ Occurs G S 8) (dense : 13 ≤ edges G C) {x y : V}
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (adj : G.Adj x y)
    (dx : 1 < d G C x) : d G C y = 0 := by
  by_contra ne
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero ne : 0 < #(N G C y))
  obtain ⟨a,ha,ab⟩ := exists_mem_ne (s:=N G C x) dx b
  obtain ⟨ca,xa⟩ := mem_filter.mp ha
  obtain ⟨cb,yb⟩ := mem_filter.mp hb
  obtain ⟨r,t,u,w,hr,ht,hu,hw,nd,ar,rt,tu,uw,wb⟩ := path5 G hc dense ca cb ab
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  have xy := adj.ne
  apply free
  apply witness G (sub ca) (sub hr) (sub ht) (sub hu) (sub hw) (sub cb) ys xs _
    ar rt tu uw wb yb.symm adj.symm xa
  simp at nd ⊢
  grind (splits := 60)

theorem edge_cap (hc : #C = 6) (sub : C ⊆ S)
    (free : ¬ Occurs G S 8) (dense : 12 ≤ edges G C) :
    let U := S \ C
    let H := level U (d G C) 1
    edges G U ≤ edges G (U \ H) + #U ∧
    (13 ≤ edges G C → edges G U ≤ edges G (U \ H) + (#U - #(level U (d G C) 0))) := by
  let U := S \ C
  let H := level U (d G C) 1
  let P := level U (d G C) 0
  have hs : H ⊆ U := filter_subset _ _
  have ps : P ⊆ U := filter_subset _ _
  have one (z : V) (hz : z ∈ U) : d G H z ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xt,zx⟩ := mem_filter.mp hx
    obtain ⟨yt,zy⟩ := mem_filter.mp hy
    by_contra xy
    exact disjoint12 G hc sub free dense (hs xt) (hs yt) hz xy zx.symm zy.symm
      (mem_filter.mp xt).2 (mem_filter.mp yt).2
  have t : edges G U ≤ edges G (U \ H) + ∑ y ∈ U, d G H y := by
    have eq : (∑ x ∈ H, d G U x) = ∑ z ∈ U, d G H z := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G H U (fun _ => 1)
    have e := split_edges G hs
    rw [sum_congr rfl (fun x _ => split_d G hs x),sum_add_distrib,hand] at eq
    omega
  constructor
  · exact t.trans (Nat.add_le_add_left (le_trans (sum_le_sum one) (by simp [U])) _)
  intro den
  apply t.trans
  apply Nat.add_le_add_left
  have zero : ∑ y ∈ P, d G H y = 0 := by
    refine sum_eq_zero fun y hy => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro x hx
    obtain ⟨xt,yx⟩ := mem_filter.mp hx
    have := zero13 G hc sub free den (hs xt) (ps hy) yx.symm (mem_filter.mp xt).2
    exact (Nat.ne_of_lt (mem_filter.mp hy).2) this.symm
  rw [← sum_sdiff ps,zero,Nat.add_zero]
  exact le_trans (sum_le_sum (fun z hz => one z (mem_sdiff.mp hz).1))
    (by simp only [sum_const_nat,Nat.mul_one,card_sdiff_of_subset ps]; exact le_rfl)
end Erdos556.Eight

namespace Erdos556.Eight
open Finset SimpleGraph Six Levels
set_option maxHeartbeats 4000000

theorem upper {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (size : #S ≤ 29) (free : ¬ Occurs G S 8) : edges G S ≤ cap8 #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have sm := extract small_ok size
    by_cases little : #S < 8
    · rw [small,if_pos little] at sm
      exact (bound_edges G S).trans (of_decide_eq_true sm)
    by_cases cy : Occurs G S 6
    case neg => exact noC6 G (by omega) size cy
    obtain ⟨f,fi,fm,fe⟩ := cy
    let C := univ.image f
    have sub : C ⊆ S := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact fm i
    have hc : #C = 6 := by simp [C,card_image_of_injective _ fi]
    have cycle : Occurs G C 6 :=
      ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i), fe⟩
    let U := S \ C
    let a := d G C
    have eq : #U = #S-6 := by unfold U;rw [card_sdiff_of_subset sub,hc]
    have us : U ⊆ S := sdiff_subset
    have smallU : #U < #S := by omega
    have ext : ∀ T ⊆ U, edges G T ≤ cap8 #T := by
      intro T hs
      have sz := (card_le_card hs).trans_lt smallU
      refine ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hs.trans us,fun h => by rw [h] at sz;omega⟩)
        (by omega) ?_
      rintro ⟨w,wi,wm,we⟩
      exact free ⟨w,wi,fun i => us (hs (wm i)),we⟩
    have er (i : ℕ) : edges G (U \ level U a i) ≤ cap8 (#U-#(level U a i)) := by
      have ls : level U a i ⊆ U := filter_subset _ _
      rw [← card_sdiff_of_subset ls]
      exact ext _ sdiff_subset
    have edgeeq : edges G S = edges G U + edges G C + ∑ x ∈ U, a x := by
      have r : (∑ x ∈ C, d G U x) = ∑ y ∈ U, a y := by
        simpa only [a,d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
      rw [split_edges G sub,r]
    have cap : ∀ x ∈ U, a x ≤ 6 :=
      fun x _ => (card_le_card (show N G C x ⊆ C from filter_subset ..)).trans hc.le
    by_cases hi : 13 < edges G C
    · have dense : pairs 6 - (6-4) < edges G C := hi
      have shape := near_shape G S C (by decide) sub hc free dense
      have ec := bound_edges G C
      rw [hc,show pairs 6 = 15 by decide] at ec
      rw [small,if_neg little] at sm
      simp only [Bool.and_eq_true,decide_eq_true_eq] at sm
      rw [← eq] at sm
      unfold a at edgeeq
      rcases near_delete G ext shape cap with h|⟨u,h',h⟩
      · have := sm.1.2;omega
      · have := of_decide_eq_true (extract sm.2 h');omega
    have triple : edges G U ≤ cap8 (#U - #(level U a 2)) + #U :=
      le_trans (triple_bound G hc sub cycle free) (Nat.add_le_add_right (er 2) _)
    have two (den : 12 ≤ edges G C) : edges G U ≤ cap8 (#U - #(level U a 1)) + #U :=
      le_trans (edge_cap G hc sub free den).1 (Nat.add_le_add_right (er 1) _)
    have three (den : 13 ≤ edges G C) :
        edges G U ≤ cap8 (#U - #(level U a 1)) + (#U-#(level U a 0)) :=
      le_trans ((edge_cap G hc sub free (by omega)).2 den) (Nat.add_le_add_right (er 1) _)
    have cost := step_graph G (U:=U) (a:=a) (by omega) (by omega) (edges G C)
      (by omega) cap (pair_cap G (by decide) hc sub cycle free)
      (EvenCore.charge G (by decide) (by decide) hc sub cycle free) ext triple two three
    rw [show #U+6 = #S by omega] at cost
    omega

theorem ramsey_eight : RamseyCycle 8 29 := by
  apply ramsey_of_upper (p:=cap8) (by decide) (by decide)
  intro c k S _ free
  exact upper (c.colourGraph k) S (by simpa using card_le_univ S) free

#print axioms Erdos556.Eight.run_ok
#print axioms Erdos556.Eight.edge_cap
#print axioms Erdos556.Eight.upper
#print axioms Erdos556.Eight.ramsey_eight
end Erdos556.Eight
