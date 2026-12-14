import Erdos556.OddSmallLow
/-! Supply all sufficiently long prescribed paths in the price-optimal bipartite
core. Extend the bipartition and its path supply through growth layers. -/
namespace Erdos556.OddSmall.Low
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {P Q : List V} {s : V → Bool}

variable {k : ℕ}


namespace Initial
theorem windowRange (p : Initial G S x y P) (b : Bip G S s) (long : 17 ≤ P.length)
    {z : V} (hz : z ∈ S \ P.toFinset) :
    d G (P.take (P.length-5)).toFinset z ≤ 2 := by
  let T := P.take (P.length-5)
  let C := N G T.toFinset z
  have pos (v : V) (hv : v ∈ C) : ∃ i : Fin P.length, i.val < P.length-5 ∧ P.get i = v := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (mem_filter.mp hv).1)
    unfold T at hi e
    rw [List.length_take] at hi
    rw [List.getElem_take] at e
    exact ⟨⟨i,by omega⟩,by simp;omega,e⟩
  have space {i j : Fin P.length} (a : P.get i ∈ C) (d : P.get j ∈ C) (lt : i.val < j.val) :
      j.val = i.val+2 ∨ P.length ≤ j.val-i.val+7 := by
    obtain ⟨zs,out⟩ := mem_sdiff.mp hz
    have nz : z ∉ P := fun h => out (List.mem_toFinset.mpr h)
    have za : G.Adj z (P.get i) := (mem_filter.mp a).2
    have zd : G.Adj z (P.get j) := (mem_filter.mp d).2
    have cap := p.cut lt (R:=[z]) (by simp) (by simp [zs]) (by simp [nz]) (by simp)
      (by simpa using za.symm) (by simpa using zd) (by simp)
    have adj : j.val ≠ i.val+1 := by
      intro eq
      obtain ⟨_,sub,ch,_,_⟩ := p.path
      have ed : G.Adj (P.get i) (P.get j) := by
        simpa only [List.get_eq_getElem,←eq] using ch.getElem i.val (by omega)
      have mi := sub _ (P.get_mem i)
      have mj := sub _ (P.get_mem j)
      have u := b _ zs _ mi za
      have v := b _ zs _ mj zd
      have w := b _ mi _ mj ed
      revert u v w
      cases s z <;> cases s (P.get i) <;> cases s (P.get j) <;> simp
    simp only [List.length_cons,List.length_nil] at cap
    omega
  change #C ≤ 2
  by_cases h : C.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  let J := univ.filter fun i : Fin P.length => P.get i ∈ C ∧ i.val < P.length-5
  have hj : J.Nonempty := by
    obtain ⟨u,m⟩ := h
    obtain ⟨i,hi,rfl⟩ := pos _ m
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,m,hi⟩⟩
  obtain ⟨i,mi,min⟩ := exists_min_image J Fin.val hj
  have ci := (mem_filter.mp mi).2.1
  have rest : #(C.erase (P.get i)) ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨vj,vp⟩ := mem_erase.mp hv
    obtain ⟨wj,wp⟩ := mem_erase.mp hw
    obtain ⟨j,jb,rfl⟩ := pos _ vp
    obtain ⟨k,kb,rfl⟩ := pos _ wp
    have ij : i.val < j.val := lt_of_le_of_ne (min j (mem_filter.mpr ⟨mem_univ _,vp,jb⟩))
      (fun e => vj (congrArg P.get (Fin.ext e.symm)))
    have ik : i.val < k.val := lt_of_le_of_ne (min k (mem_filter.mpr ⟨mem_univ _,wp,kb⟩))
      (fun e => wj (congrArg P.get (Fin.ext e.symm)))
    have a := space ci vp ij
    have d := space ci wp ik
    rcases Nat.lt_trichotomy j.val k.val with lt|e|gt
    · have := space vp wp lt; omega
    · exact congrArg P.get (Fin.ext e)
    · have := space wp vp gt; omega
  have := card_erase_add_one ci
  omega

private theorem costRange {C W : Finset V} (st : strict G k S)
    (sub : C ⊆ S) (ws : W ⊆ C) (nz : 0 < #W) :
    k * #W + edges G (C \ W) < edges G C + ∑ z ∈ S \ C, d G W z := by
  have inside := ws.trans sub
  have low := st (S \ W) (Finset.ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset,fun e => by have := card_sdiff_add_card_eq_card inside; rw [e] at this;omega⟩)
  have sub' : C \ W ⊆ S \ W := sdiff_subset_sdiff sub (Subset.refl _)
  have eq : (S \ W) \ (C \ W) = S \ C := by
    ext z
    simp only [mem_sdiff]
    have := fun h : z ∈ W => ws h
    tauto
  let U := S \ C
  have shift (A : Finset V) : (∑ x ∈ A, d G U x) = ∑ x ∈ U, d G A x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G A U (fun _ => 1)
  have split : (∑ x ∈ U, d G C x) = (∑ x ∈ U, d G W x) + ∑ x ∈ U, d G (C \ W) x := by
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun x _ => split_d G ws x)
  rw [split_edges G sub',eq,split_edges G sub,shift,shift,split,
    ←card_sdiff_add_card_eq_card inside,Nat.mul_add] at low
  change k*#W + edges G (C \ W) < edges G C + ∑ x ∈ U, d G W x
  omega

theorem shortRange (p : Initial G S x y P) (b : Bip G S s) (st : strict G k S)
    (cap : #S ≤ 6*k) : P.length ≤ 16 := by
  by_contra! bad
  have big : 17 ≤ P.length := by omega
  let C := P.toFinset
  let W := (P.take (P.length-5)).toFinset
  have cs : C ⊆ S := fun z hz => p.path.2.1 _ (List.mem_toFinset.mp hz)
  have wc : W ⊆ C := fun z hz =>
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hz))
  have ws : #W = P.length-5 := by
    unfold W
    rw [List.toFinset_card_of_nodup (p.path.1.sublist (List.take_sublist _ _)),List.length_take]
    omega
  have ext : (∑ z ∈ S \ C, d G W z) ≤ 2*(#S-P.length) := by
    have h := sum_le_sum (s:=S \ C) fun z hz => p.windowRange b big hz
    have eq : #C = P.length := List.toFinset_card_of_nodup p.path.1
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset cs,eq,Nat.mul_comm] at h
    exact h
  have a := costRange st cs wc (by omega)
  have e : edges G C ≤ P.length+20 := p.internal b
  have le : P.length ≤ #S := (List.toFinset_card_of_nodup p.path.1).symm.le.trans (card_le_card cs)
  let D := P.drop (P.length-5)
  have nd : ((P.take (P.length-5)) ++ D).Nodup := by
    simpa [D] using p.path.1
  have dc : D.toFinset ⊆ C \ W := by
    intro x hx
    have m := List.mem_toFinset.mp hx
    exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_of_mem_drop m),
      fun h => (List.nodup_append.mp nd).2.2 x (List.mem_toFinset.mp h) x m rfl⟩
  have cnt : #D.toFinset = 5 := by
    rw [List.toFinset_card_of_nodup (List.nodup_append.mp nd).2.1]
    unfold D
    rw [List.length_drop]
    omega
  have ch : D.IsChain G.Adj := p.path.2.2.1.drop _
  have j : 1 < D.length := by unfold D;rw [List.length_drop];omega
  have low : ∀ z ∈ D.toFinset, 1 ≤ d G (C \ W) z := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    apply card_pos.mpr
    cases i with
    | zero => exact ⟨D[1],mem_filter.mpr ⟨dc (List.mem_toFinset.mpr (List.getElem_mem _)),ch.getElem 0 j⟩⟩
    | succ i => exact ⟨D[i],mem_filter.mpr ⟨dc (List.mem_toFinset.mpr (List.getElem_mem _)),(ch.getElem i hi).symm⟩⟩
  have tail := (sum_le_sum low).trans (sum_le_sum_of_subset dc)
  rw [sum_const,smul_eq_mul,Nat.mul_one,cnt,hand] at tail
  have t := Nat.mul_le_mul_left k (show 12 ≤ #W by omega)
  omega

end Initial

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem rangeParity (b : Bip G S s) (sub : ∀ z ∈ P, z ∈ S) (ch : P.IsChain G.Adj)
    {v : V} (hd : P.head? = some v) (i : Fin P.length) :
    s (P.get i) = s v ↔ i.val%2 = 0 := by
  obtain ⟨i,hi⟩ := i
  rw [List.get_eq_getElem]
  change s P[i] = s v ↔ i%2 = 0
  induction i with
  | zero =>
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at hd
    rw [Option.some.inj hd]
    simp
  | succ i ih =>
    have e := b _ (sub _ (List.getElem_mem _)) _ (sub _ (List.getElem_mem _)) (ch.getElem i hi)
    specialize ih (by omega)
    revert e ih
    cases s P[i] <;> cases s P[i+1] <;> cases s v <;> simp <;> omega


section Core
variable {m : ℕ} {c : Coloring m} {g : Color} {S : Finset (Vertex m)}
  {s : Vertex m → Bool}

/-- Every compatible path length between l and 2k, counting vertices. -/
structure Supply (c : Coloring m) (g : Color) (S : Finset (Vertex m))
    (s : Vertex m → Bool) (k l : ℕ) : Prop where
  bip : Bip (c.colourGraph g) S s
  paths : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ q, l ≤ q → q ≤ 2*k →
      (s x = s y ↔ q%2=1) → route c g S x y q

theorem range15 (hk : 10 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    Supply c g S s k 15 := by
  obtain ⟨size,h⟩ := bipartitePaths hk up ord avoid st b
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
  obtain ⟨P,p⟩ := initial (G:=c.colourGraph g) (S:=S) (x:=x) (y:=y)
    ⟨T,t,by split at z <;> omega⟩
  have key (Q : List (Vertex m)) (q : PathOn (c.colourGraph g) S x y Q)
      (l : 10 ≤ Q.length) (u : Q.length ≤ n+1) : route c g S x y n := by
    induction r : n-Q.length using Nat.strong_induction_on generalizing Q with
    | h i ih =>
      by_cases short : Q.length ≤ n-2
      · obtain ⟨R,r,e⟩ := extend10 hk up b st lim q l (by omega)
        exact ih (n-R.length) (by omega) R r (by omega) (by omega) rfl
      refine ⟨Q,q,?_⟩
      obtain ⟨_,sub,ch,f,last⟩ := q
      have pr := rangeParity b sub ch f ⟨Q.length-1,by omega⟩
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at last
      simp only [List.get_eq_getElem,last] at pr
      have iff := pr.symm.trans (eq_comm.trans isOdd)
      clear pr isOdd
      rcases iff with ⟨mp,mpr⟩
      by_cases e : n%2=1
      · have := mpr e;omega
      have := mt mp e
      omega
  exact key P p.path p.long (by have := p.shortRange b st size;omega)

#print axioms Erdos556.OddSmall.Low.range15

theorem range17 (hk : 10 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    Supply c g S s k 17 := by
  have p := range15 hk up ord avoid st b
  exact ⟨b,fun x hx y hy ne q lo => p.paths x hx y hy ne q (by omega)⟩
end Core
end Erdos556.OddSmall.Low
namespace Erdos556.OddSmall.Low
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour

def raise {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) :=
  T ∪ ((univ \ T).filter fun x => 2 ≤ d G T x)

variable {m k l q : ℕ} {c : Coloring m} {g : Color} {S T : Finset (Vertex m)}
  {x y z : Vertex m} {s : Vertex m → Bool}

private theorem backwards (p : route c g S x y q) : route c g S y x q := by
  obtain ⟨P,⟨nd,sub,ch,f,last⟩,e⟩ := p
  exact ⟨P.reverse,⟨by simpa,by simpa,by simpa [List.isChain_reverse,adj_comm] using ch,
    by simpa,by simpa⟩,by simpa⟩

private theorem prepend (p : route c g S x y q) (az : z ∉ S)
    (a : (c.colourGraph g).Adj z x) : route c g (insert z S) z y (q+1) := by
  obtain ⟨P,⟨nd,sub,ch,f,last⟩,e⟩ := p
  refine ⟨z :: P,⟨List.nodup_cons.mpr ⟨fun h => az (sub _ h),nd⟩,?_,
    ch.cons (by simpa [f] using a),rfl,by simp [List.getLast?_cons,last]⟩,by simp [e]⟩
  intro a ha
  exact mem_insert.mpr ((List.mem_cons.mp ha).imp_right (sub a))

private theorem bigger (p : route c g S x y q) (sub : S ⊆ T) : route c g T x y q := by
  obtain ⟨P,⟨nd,inside,ch,f,last⟩,e⟩ := p
  exact ⟨P,⟨nd,fun a h => sub (inside a h),ch,f,last⟩,e⟩

theorem Supply.grow (p : Supply c g S s k l) (room : l+1 ≤ 2*k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) :
    ∃ t, Supply c g (raise (c.colourGraph g) S) t k (l+2) := by
  let G := c.colourGraph g
  let R := raise G S
  have sub : S ⊆ R := subset_union_left
  have contacts (x) (hx : x ∈ R) (nx : x ∉ S) (y : Vertex m) :
      ∃ a ∈ S, G.Adj x a ∧ a ≠ y := by
    have h : 2 ≤ #(N G S x) := (mem_filter.mp ((mem_union.mp hx).resolve_left nx)).2
    have lt : #({y} : Finset (Vertex m)) < #(N G S x) := by simp;omega
    obtain ⟨a,ma,na⟩ := exists_mem_notMem_of_card_lt_card lt
    exact ⟨a,(mem_filter.mp ma).1,(mem_filter.mp ma).2,by simpa using na⟩
  have colour (x : Vertex m) :
      ∃ b : Bool, (x ∈ S → b = s x) ∧ (x ∈ R → ∀ a ∈ S, G.Adj x a → b ≠ s a) := by
    by_cases hx : x ∈ S
    · exact ⟨s x,fun _ => rfl,fun _ => p.bip _ hx⟩
    by_cases rx : x ∈ R
    case neg => exact ⟨false,by tauto,by tauto⟩
    obtain ⟨a,ha,ea,_⟩ := contacts x rx hx x
    refine ⟨!s a,by tauto,?_⟩
    intro _ b hb eb eq
    have diff : s a ≠ s b := by rw [←eq];simp
    have ne : a ≠ b := fun h => diff (congrArg s h)
    have r := p.paths _ ha _ hb ne (2*k) (by omega) le_rfl (by simp [diff])
    exact avoid (r.one hx ea.2 eb.2)
  choose t ht using colour
  have old (x) (hx : x ∈ S) := (ht x).1 hx
  have new (x) (hx : x ∈ R) := (ht x).2 hx
  have lift (x) (hx : x ∈ R) (nx : x ∉ S) (y) (hy : y ∈ S)
      (q : ℕ) (lo : l+2 ≤ q) (hi : q ≤ 2*k) (odd : t x = t y ↔ q%2=1) :
      route c g R x y q := by
    obtain ⟨a,ha,e,ne⟩ := contacts _ hx nx y
    have parity : s a = s y ↔ (q-1)%2=1 := by
      rw [old y hy] at odd
      have h := new x hx a ha e
      revert h odd
      cases t x <;> cases s a <;> cases s y <;> simp <;> omega
    have r := p.paths _ ha _ hy ne (q-1) (by omega) (by omega) parity
    have v := bigger (prepend r nx e) (insert_subset hx sub)
    rwa [show q-1+1=q by omega] at v
  refine ⟨t,?_,?_⟩
  · intro x hx y hy e eq
    by_cases ax : x ∈ S
    · rw [old x ax] at eq
      exact new _ hy _ ax e.symm eq.symm
    by_cases ay : y ∈ S
    · rw [old y ay] at eq
      exact new _ hx _ ay e eq
    obtain ⟨a,ha,ea,_⟩ := contacts _ hx ax x
    obtain ⟨b,hb,eb,ne⟩ := contacts _ hy ay a
    have same : s a = s b := by
      have l := new _ hx _ ha ea
      have r := new _ hy _ hb eb
      rw [eq] at l
      revert l r
      cases t y <;> cases s a <;> cases s b <;> simp
    have v := p.paths _ ha _ hb ne.symm (2*k-1) (by omega) (by omega) (iff_of_true same (by omega))
    exact avoid (v.two (by omega) ax ay e.ne ea.2 eb.2 e.2)
  intro x hx y hy ne q lo hi odd
  by_cases ax : x ∈ S
  · by_cases ay : y ∈ S
    · rw [old x ax,old y ay] at odd
      exact bigger (p.paths _ ax _ ay ne _ (by omega) hi odd) sub
    exact backwards (lift _ hy ay _ ax q lo hi (eq_comm.trans odd))
  by_cases ay : y ∈ S
  · exact lift _ hx ax _ ay q lo hi odd
  obtain ⟨a,ha,ea,_⟩ := contacts _ hx ax x
  obtain ⟨b,hb,eb,bne⟩ := contacts _ hy ay a
  have parity : s a = s b ↔ (q-2)%2=1 := by
    have l := new _ hx _ ha ea
    have r := new _ hy _ hb eb
    revert l r odd
    cases t x <;> cases t y <;> cases s a <;> cases s b <;> simp <;> omega
  have r := p.paths _ ha _ hb bne.symm (q-2) (by omega) (by omega) parity
  have np : y ∉ insert x S := by simp [Ne.symm ne,ay]
  have z := prepend (backwards (prepend r ax ea)) np eb
  have v := bigger (backwards z) (insert_subset hy (insert_subset hx sub))
  rwa [show q-2+1+1=q by omega] at v

#print axioms Erdos556.OddSmall.Low.Supply.grow

theorem Supply.cap (p : Supply c g S s k l) (hk : 4 ≤ k) (room : l+1 ≤ 2*k)
    (ord : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1)) : #S ≤ 6*k := by
  let L := S.filter fun x => s x = false
  let R := S.filter fun x => s x = true
  have blank (w : Bool) : Blank c g (S.filter fun x => s x = w) := by
    intro x hx y hy ne e
    obtain ⟨a,u⟩ := mem_filter.mp hx
    obtain ⟨d,v⟩ := mem_filter.mp hy
    exact p.bip x a y d ⟨ne,e⟩ (u.trans v.symm)
  have dis : Disjoint L R := disjoint_left.mpr (by
    intro x hx hy
    have eq := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    contradiction)
  have uni : L ∪ R = S := by
    ext x
    simp only [L,R,mem_union,mem_filter]
    cases s x <;> simp
  have floor := pathFloor hk ord avoid (blank false) (blank true) dis
    (by
      intro x hx y hy
      rw [uni]
      have ne : x ≠ y := fun h => disjoint_left.mp dis hx (h.symm ▸ hy)
      exact p.paths _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne _ (by omega) le_rfl
        (by simp [(mem_filter.mp hx).2,(mem_filter.mp hy).2]))
    (by
      intro x hx y hy ne
      rw [uni]
      exact p.paths _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne _ (by omega) (by omega)
        (iff_of_true ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (by omega)))
    (by
      intro x hx y hy ne
      rw [uni]
      exact p.paths _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne _ (by omega) (by omega)
        (iff_of_true ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (by omega)))
  rw [uni,card_sdiff_of_subset (subset_univ _)] at floor
  simp only [card_univ,Fintype.card_fin,Vertex] at floor
  omega

theorem two (hk : 10 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    let G := c.colourGraph g
    let A := raise G S
    (∃ u, Bip G A u) ∧ #(raise G A) ≤ 6*k := by
  have r := range15 hk up ord avoid st b
  obtain ⟨u,t⟩ := r.grow (by omega) avoid
  obtain ⟨_,h⟩ := t.grow (by omega) avoid
  exact ⟨⟨u,t.bip⟩,h.cap (by omega) (by omega) ord avoid⟩
#print axioms Erdos556.OddSmall.Low.two

theorem three (hk : 11 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    let G := c.colourGraph g
    let A := raise G S
    let B := raise G A
    (∃ u, Bip G A u) ∧ (∃ v, Bip G B v) ∧ #(raise G B) ≤ 6*k := by
  have r := range15 (by omega) up ord avoid st b
  obtain ⟨u,t⟩ := r.grow (by omega) avoid
  obtain ⟨v,z⟩ := t.grow (by omega) avoid
  obtain ⟨_,h⟩ := z.grow (by omega) avoid
  exact ⟨⟨u,t.bip⟩,⟨v,z.bip⟩,h.cap (by omega) (by omega) ord avoid⟩
#print axioms Erdos556.OddSmall.Low.three
end Erdos556.OddSmall.Low
