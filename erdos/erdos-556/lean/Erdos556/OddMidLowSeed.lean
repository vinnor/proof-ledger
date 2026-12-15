import Erdos556.OddEarlyPaths

/-! A short prescribed path in the order-6k regime.
When k=6 the naive path charge leaves lengths nine and ten.
Two disjoint missing rectangles in the bipartite exterior prohibit
both. Each rectangle corresponds to a three-edge shortcut, and a
common vertex of the two row sets would be a two-edge shortcut. -/
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral OddSmall.Low Repair.TwoColour
open private Erdos556.OddEarly.Seed.window Erdos556.OddEarly.Seed.internal
  Erdos556.OddEarly.Seed.charge Erdos556.OddEarly.Seed.limit
  Erdos556.OddEarly.Seed.leastSeed from Erdos556.OddEarlySeed
open private Erdos556.OddSmall.Low.rangeParity from Erdos556.OddSmallRange

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {s : V → Bool} {k : Nat} {P : List V}

open Lift

private theorem rectangles {U A B C D : Finset V} {t : Bool}
    (b : Bip G S s) (us : U ⊆ S)
    (a : A ⊆ side s U t) (e : B ⊆ side s U (!t)) (c : C ⊆ side s U t)
    (f : D ⊆ side s U (!t)) (dis : Disjoint A C)
    (first : ∀ v ∈ A, ∀ w ∈ B, ¬G.Adj v w)
    (second : ∀ v ∈ C, ∀ w ∈ D, ¬G.Adj v w) :
    4*(edges G U + #A*#B + #C*#D) ≤ #U*#U := by
  let L := side s U t
  let R := side s U (!t)
  have short {z : V} {T : Finset V} (h : T ⊆ R)
      (miss : ∀ w ∈ T, ¬G.Adj z w) : d G R z + #T ≤ #R := by
    have sep : Disjoint (N G R z) T :=
      disjoint_left.mpr fun _ hz ht => miss _ ht (mem_filter.mp hz).2
    rw [d,←card_union_of_disjoint sep]
    exact card_le_card (union_subset (filter_subset ..) h)
  have paid : (∑ z ∈ L, (d G R z + (if z ∈ A then #B else 0) +
      (if z ∈ C then #D else 0))) ≤ ∑ _ ∈ L, #R := by
    refine sum_le_sum fun z _ => ?_
    by_cases za : z ∈ A
    · rw [if_pos za,if_neg (disjoint_left.mp dis za),add_zero]
      exact short e (first z za)
    rw [if_neg za,add_zero]
    split
    · next h => exact short f (second z h)
    rw [add_zero];exact card_le_card (filter_subset ..)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr a,inter_eq_right.mpr c,
    sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul] at paid
  have eq : edges G U = ∑ z ∈ L, d G R z := shore b us t
  have sum : #L + #R = #U := Lift.two U s t
  have nonneg : 4*(#L*#R) ≤ #U*#U := by
    rw [←sum]
    have aux (a b : ℕ) (le : a ≤ b) : 2*(a*b) ≤ a*a+b*b := by
      have p := Nat.mul_le_mul_right (b-a) le
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a] at p
      have q := Nat.mul_le_mul_left a le
      have r := Nat.mul_le_mul_left b le
      rw [Nat.mul_comm b a] at r
      rw [Nat.sub_le_iff_le_add] at p
      have t := Nat.sub_add_cancel r
      omega
    have v : 2*(#L*#R) ≤ #L*#L+#R*#R := by
      rcases le_total #L #R with h|h
      · exact aux _ _ h
      rw [Nat.mul_comm #L #R,Nat.add_comm]
      exact aux _ _ h
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm #R #L]
    omega
  omega

private def allowed (L i : ℕ) :=
  (range L).filter fun j => j+1=i ∨ j=i+1 ∨ L+2 ≤ j-i+4 ∨ L+2 ≤ i-j+4

private theorem allowed_size {L i : ℕ} (lo : 8 ≤ L) (up : L ≤ 10)
    (slot : i=0 ∨ i=1 ∨ i=5 ∨ i=6) :
    #(allowed L i) ≤ (if i≤1 then 3 else if L=8 then 3 else 2) := by
  rcases show L=8 ∨ L=9 ∨ L=10 by omega with rfl|rfl|rfl <;>
    rcases slot with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem available (p : Seed G S x y 4 P) (st : strict G k S)
    (lo : 8 ≤ P.length) (up : P.length ≤ 10)
    (i : Fin P.length) (slot : i.val=0 ∨ i.val=1 ∨ i.val=5 ∨ i.val=6) :
    k+1 ≤ d G (S \ P.toFinset) (P.get i) + (if i.val≤1 then 3 else if P.length=8 then 3 else 2) := by
  let g := fun n : ℕ => P[n]?.getD x
  have sub : N G P.toFinset (P.get i) ⊆ (allowed P.length i.val).image g := by
    intro z hz
    obtain ⟨m,e⟩ := mem_filter.mp hz
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp m)
    refine mem_image.mpr ⟨j.val,mem_filter.mpr ⟨mem_range.mpr j.isLt,?_⟩,by simp [g]⟩
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · have c := p.cut h (R:=[]) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (fun _ => e)
      simp only [List.length_nil] at c
      omega
    · exact False.elim (e.ne (congrArg P.get (Fin.ext h)))
    have c := p.cut h (R:=[]) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (fun _ => e.symm)
    simp only [List.length_nil] at c
    omega
  have d1 : d G P.toFinset (P.get i) ≤ _ :=
    (card_le_card sub).trans (card_image_le.trans (allowed_size lo up slot))
  have d2 := strict_degree G st _ (p.path.2.1 _ (P.get_mem i))
  have ps : P.toFinset ⊆ S := fun _ hm => p.path.2.1 _ (List.mem_toFinset.mp hm)
  rw [split_d G ps] at d2
  omega

private theorem sparse (p : Seed G S x y 4 P) (b : Bip G S s) (lo : 8 ≤ P.length)
    {z : V} (hz : z ∈ S \ P.toFinset) : d G P.toFinset z ≤ 2 := by
  let J := univ.filter fun i : Fin P.length => G.Adj z (P.get i)
  have sub : N G P.toFinset z ⊆ J.image P.get := by
    intro x hx
    obtain ⟨m,e⟩ := mem_filter.mp hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp m)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  have close {i j : Fin P.length} (a : i ∈ J) (d : j ∈ J) (lt : i.val < j.val) :
      j.val = i.val+2 ∨ P.length ≤ j.val-i.val+1 := by
    obtain ⟨zs,out⟩ := mem_sdiff.mp hz
    have nz : z ∉ P := fun h => out (List.mem_toFinset.mpr h)
    have za : G.Adj z (P.get i) := (mem_filter.mp a).2
    have zd : G.Adj z (P.get j) := (mem_filter.mp d).2
    have cap := p.cut lt (R:=[z]) (by simp) (by simp [zs]) (by simp [nz]) (by simp)
      (by simpa using za.symm) (by simpa using zd) (by simp)
    have adj : j.val ≠ i.val+1 := by
      intro eq
      obtain ⟨_,ins,ch,_,_⟩ := p.path
      have ed : G.Adj (P.get i) (P.get j) := by
        simpa only [List.get_eq_getElem,←eq] using ch.getElem i.val (by omega)
      have mi := ins _ (P.get_mem i)
      have mj := ins _ (P.get_mem j)
      have u := b _ zs _ mi za
      have v := b _ zs _ mj zd
      have w := b _ mi _ mj ed
      revert u v w
      cases s z <;> cases s (P.get i) <;> cases s (P.get j) <;> simp
    simp only [List.length_cons,List.length_nil] at cap
    omega
  apply (card_le_card sub).trans
  apply card_image_le.trans
  by_cases h : J.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨i,hi,min⟩ := exists_min_image J Fin.val h
  have one : #(J.erase i) ≤ 1 := by
    apply card_le_one.mpr
    intro j hj l hl
    obtain ⟨ji,jm⟩ := mem_erase.mp hj
    obtain ⟨li,lm⟩ := mem_erase.mp hl
    have ij := lt_of_le_of_ne (min j jm) (fun e => ji (Fin.ext e.symm))
    have il := lt_of_le_of_ne (min l lm) (fun e => li (Fin.ext e.symm))
    have a := close hi jm ij
    have v := close hi lm il
    rcases Nat.lt_trichotomy j.val l.val with lt|eq|gt
    · have := close jm lm lt; omega
    · exact Fin.ext eq
    · have := close lm jm gt; omega
  have := card_erase_add_one hi
  omega

private theorem blocked (p : Seed G S x y 4 P) (b : Bip G S s)
    (st : strict G 6 S) (lo : 9 ≤ P.length) (up : P.length ≤ 10) :
    4*(edges G (S \ P.toFinset) + 32) ≤ #(S \ P.toFinset)*#(S \ P.toFinset) := by
  let U := S \ P.toFinset
  let F := fun i => N G U (P.get i)
  let i : Fin P.length := ⟨0,by omega⟩
  let j : Fin P.length := ⟨1,by omega⟩
  let q : Fin P.length := ⟨5,by omega⟩
  let r : Fin P.length := ⟨6,by omega⟩
  have iv : i.val = 0 := rfl
  have jv : j.val = 1 := rfl
  have qv : q.val = 5 := rfl
  have rv : r.val = 6 := rfl
  have us : U ⊆ S := sdiff_subset
  have part (a : Fin P.length) (v : V) (h : v ∈ F a) :
      v ∈ S ∧ v ∉ P ∧ G.Adj (P.get a) v :=
    ⟨us (mem_filter.mp h).1,fun t => (mem_sdiff.mp (mem_filter.mp h).1).2
      (List.mem_toFinset.mpr t),(mem_filter.mp h).2⟩
  have block (a b' : Fin P.length) (diff : a.val+5=b'.val)
      (v) (hv : v ∈ F a) (w) (hw : w ∈ F b') (e : G.Adj v w) : False := by
    obtain ⟨vs,nv,vh⟩ := part a v hv
    obtain ⟨ws,nw,wh⟩ := part b' w hw
    have h := p.cut (i:=a) (j:=b') (by omega) (R:=[v,w])
      (by simp [e.ne]) (by simp [vs,ws]) (by simp [nv,nw]) (by simp [e])
      (by simpa using vh) (by simpa using wh.symm) (by simp)
    simp only [List.length_cons,List.length_nil] at h
    omega
  have sep : Disjoint (F i) (F r) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨vs,nv,vh⟩ := part i v hv
    have e := (part r v hw).2.2
    have h := p.cut (i:=i) (j:=r) (by omega) (R:=[v]) (by simp)
      (by simp [vs]) (by simp [nv]) (by simp)
      (by simpa using vh) (by simpa using e.symm) (by simp)
    simp only [List.length_cons,List.length_nil] at h
    omega
  have lab (a : Fin P.length) : F a ⊆ side s U (if a.val%2=0 then !s x else s x) := by
    intro v hv
    obtain ⟨vs,_,vh⟩ := part a v hv
    have ne := b _ (p.path.2.1 _ (P.get_mem a)) _ vs vh
    have z := Erdos556.OddSmall.Low.rangeParity b p.path.2.1 p.path.2.2.1 p.path.2.2.2.1 a
    refine mem_filter.mpr ⟨(mem_filter.mp hv).1,?_⟩
    revert ne z
    cases s x <;> cases s v <;> cases s (P.get a) <;> simp
  have h := rectangles (t:=!s x) (A:=F i) (B:=F q) (C:=F r) (D:=F j) b us
    (by simpa [iv] using lab i) (by simpa [qv] using lab q)
    (by simpa [rv] using lab r) (by simpa [jv] using lab j) sep
    (block i q (by omega))
    (fun v hv w hw e => block j r (by omega) w hw v hv e.symm)
  have many (a : Fin P.length) (slot : a.val=0 ∨ a.val=1 ∨ a.val=5 ∨ a.val=6) :
      4 ≤ #(F a) := by
    have v := available p st (by omega) up a slot
    change 4 ≤ d G (S \ P.toFinset) (P.get a)
    split_ifs at v <;> omega
  have d1 := Nat.mul_le_mul (many i (by omega)) (many q (by omega))
  have d2 := Nat.mul_le_mul (many r (by omega)) (many j (by omega))
  change 4*(edges G U + 32) ≤ #U*#U
  omega

theorem shortSeed67 (b : Bip G S s) (st : strict G k S)
    (hk : 6 ≤ k) (up : k ≤ 7) (size : #S ≤ 6*k)
    (start : ∃ Q : List V, PathOn G S x y Q ∧ 4 ≤ Q.length) :
    ∃ P : List V, PathOn G S x y P ∧ 4 ≤ P.length ∧ P.length ≤ 2*k-4 := by
  obtain ⟨P,p⟩ := Erdos556.OddEarly.Seed.leastSeed start
  refine ⟨P,p.path,p.long,?_⟩
  by_contra! long
  by_cases big : 11 ≤ P.length
  · have pay := Erdos556.OddEarly.Seed.charge p b st (Or.inl rfl) big
    rw [Erdos556.OddEarly.Seed.limit,if_pos rfl] at pay
    rcases show k=6 ∨ k=7 by omega with rfl|rfl <;> omega
  have kk : k=6 := by omega
  subst k
  let C := P.toFinset
  let U := S \ C
  have cs : C ⊆ S := fun _ h => p.path.2.1 _ (List.mem_toFinset.mp h)
  have len : #C = P.length := List.toFinset_card_of_nodup p.path.1
  have order : #U + #C = #S := card_sdiff_add_card_eq_card cs
  have charge : (∑ z ∈ U, d G C z) ≤ #U * 2 := by
    have h := sum_le_sum (s:=U) (fun z hz => sparse p b (by omega) hz)
    rw [sum_const,smul_eq_mul] at h
    exact h
  have internal := (Erdos556.OddEarly.Seed.internal p b (Or.inl rfl)).1
  rw [Erdos556.OddEarly.Seed.limit,if_pos rfl] at internal
  change edges G C ≤ _ at internal
  have block : 4*(edges G U + 32) ≤ #U*#U := blocked p b st (by omega) (by omega)
  have sq := Nat.mul_le_mul_right #U (show #U ≤ 27 by omega)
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

section Core
open OddSmall
open private Erdos556.OddEarly.fromSeed from Erdos556.OddEarlyPaths
variable {m : ℕ} {c : Coloring m} {g : Color} {S : Finset (Vertex m)}
  {s : Vertex m → Bool}

theorem supply67 (hk : 6 ≤ k) (up : k ≤ 7) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s)
    (sz : #S ≤ 8*k-7) : Supply c g S s k (2*k-5) := by
  obtain ⟨size,h⟩ := Erdos556.OddEarly.bipartitePaths (by omega) (by omega) ord avoid st b (Or.inr sz)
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
  obtain ⟨P,p,l,u⟩ := shortSeed67 b st hk up size (x:=x) (y:=y)
    ⟨T,t,by split at z <;> omega⟩
  exact Erdos556.OddEarly.fromSeed (by omega) (by omega) b st lim hi isOdd p l (by omega)
    (Or.inr (Or.inl size))

end Core
#print axioms Erdos556.OddEarly.shortSeed67
#print axioms Erdos556.OddEarly.supply67
end Erdos556.OddEarly
