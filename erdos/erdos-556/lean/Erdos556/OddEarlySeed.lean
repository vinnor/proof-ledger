import Erdos556.OddSmallRange

/-! Shortest prescribed paths subject to a lower cutoff. We use
the endpoint-preserving splice of OddSmall.Low.Initial with smaller
cutoffs and a longer charged prefix of the path. -/
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral OddSmall.Low Repair.TwoColour
open private Erdos556.OddSmall.Low.Initial.costRange
  Erdos556.OddSmall.Low.rangeParity from Erdos556.OddSmallRange

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {s : V → Bool} {k ℓ : Nat} {P : List V}

structure Seed (G : SimpleGraph V) (S : Finset V) (x y : V) (ℓ : Nat) (P : List V) : Prop where
  path : PathOn G S x y P
  long : ℓ ≤ P.length
  least : ∀ R : List V, PathOn G S x y R → ℓ ≤ R.length → P.length ≤ R.length

namespace Seed
omit [DecidableRel G.Adj] [DecidableEq V] in
theorem cut (p : Seed G S x y ℓ P) {i j : Fin P.length} (lt : i.val < j.val)
    {R : List V} (nd : R.Nodup) (sub : ∀ z ∈ R, z ∈ S)
    (out : ∀ z ∈ R, z ∉ P) (ch : R.IsChain G.Adj)
    (a : ∀ z ∈ R.head?, G.Adj (P.get i) z) (b : ∀ z ∈ R.getLast?, G.Adj z (P.get j))
    (direct : R = [] → G.Adj (P.get i) (P.get j)) :
    j.val ≤ i.val+1+R.length ∨ P.length+R.length+2 ≤ j.val-i.val+ℓ := by
  obtain ⟨np,ins,path,head,last⟩ := p.path
  let A := P.take (i.val+1)
  let B := P.drop j.val
  have ma : A ⊆ P := fun _ t => List.mem_of_mem_take t
  have mb : B ⊆ P := fun _ t => List.mem_of_mem_drop t
  have dis : A.Disjoint B := by
    intro z h k
    obtain ⟨u,hu,e⟩ := List.mem_iff_getElem.mp h
    obtain ⟨v,hv,f⟩ := List.mem_iff_getElem.mp k
    unfold A at hu e
    unfold B at hv f
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at f
    have t := (List.getElem_inj np).mp (e.trans f.symm)
    rw [List.length_take] at hu
    omega
  have na : A.Nodup := np.sublist (List.take_sublist _ _)
  have nb : B.Nodup := np.sublist (List.drop_sublist _ _)
  have la : A.getLast? = some (P.get i) := by simp [A,List.getLast?_take]
  have fb : B.head? = some (P.get j) := by simp [B,List.head?_drop]
  have link : (A ++ R).IsChain G.Adj :=
    List.isChain_append.mpr ⟨path.take _,ch,by simpa [la] using a⟩
  have way : PathOn G S x y (A ++ R ++ B) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · apply (na.append nd (fun _ h k => out _ k (ma h))).append nb
      intro z h k
      rcases List.mem_append.mp h with t|t
      · exact dis t k
      · exact out _ t (mb k)
    · intro z hz
      rcases List.mem_append.mp hz with t|t
      · rcases List.mem_append.mp t with h|h
        · exact ins _ (ma h)
        · exact sub _ h
      · exact ins _ (mb t)
    · refine List.isChain_append.mpr ⟨link,path.drop _,?_⟩
      by_cases h : R = []
      · simpa [h,la,fb] using direct h
      simpa [List.getLast?_append_of_ne_nil _ h,fb] using b
    · simp [List.head?_append,A,List.head?_take,head]
    · simp [List.getLast?_append,B,List.getLast?_drop,last,show ¬P.length ≤ j.val by omega]
  have l := p.least _ way
  simp only [A,B,List.length_append,List.length_take,List.length_drop] at l
  omega

private def slots (ℓ b : ℕ) :=
  ((range (ℓ-2)) ×ˢ (range (ℓ-2))).filter fun z => z.1 + z.2 + 3 ≤ ℓ ∧ (z.1 + z.2) % 2 = b

private def limit (ℓ L : ℕ) :=
  if ℓ=4 then 2 else if L%2=0 then 9 else 12

private theorem slotsBound {L : ℕ} (cut : ℓ=4 ∨ ℓ=8) : #(slots ℓ (L%2)) ≤ limit ℓ L := by
  have r : L%2 = 0 ∨ L%2 = 1 := by omega
  unfold limit
  rcases cut with rfl|rfl <;> rcases r with h|h <;> rw [h] <;> decide +kernel

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem odd (p : Seed G S x y ℓ P) (b : Bip G S s)
    {i j : Fin P.length} (e : G.Adj (P.get i) (P.get j)) : i.val%2 ≠ j.val%2 := by
  obtain ⟨_,sub,ch,f,_⟩ := p.path
  have u := Erdos556.OddSmall.Low.rangeParity b sub ch f i
  have v := Erdos556.OddSmall.Low.rangeParity b sub ch f j
  have h := b _ (sub _ (P.get_mem _)) _ (sub _ (P.get_mem _)) e
  revert h u v
  cases s (P.get i) <;> cases s (P.get j) <;> cases s x <;> simp <;> omega

private theorem internal (p : Seed G S x y ℓ P) (b : Bip G S s) (cut : ℓ=4 ∨ ℓ=8) :
    edges G P.toFinset ≤ P.length-1+limit ℓ P.length ∧
    (ℓ=4 → P.length=11 → edges G P.toFinset=12 →
      ∀ i j : Fin P.length, i.val=1 → j.val=10 → G.Adj (P.get i) (P.get j)) := by
  let f := fun i : ℕ => P[i]?.getD x
  have fv (i : Fin P.length) : f i.val = P.get i := by simp [f]
  let A := (range (P.length-1)).image fun i => (f i, f (i+1))
  let B := (slots ℓ (P.length%2)).image fun z => (f z.1,f (P.length-1-z.2))
  let D := A ∪ B
  have front {i j : Fin P.length} (lt : i.val < j.val) (e : G.Adj (P.get i) (P.get j)) :
      (P.get i,P.get j) ∈ D := by
    have cap := p.cut lt (R:=[]) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (fun _ => e)
    simp only [List.length_nil,Nat.add_zero] at cap
    rcases cap with le|far
    · apply mem_union_left
      exact mem_image.mpr ⟨i.val,mem_range.mpr (by omega),by simp only [show i.val+1=j.val by omega,fv]⟩
    have o := p.odd b e
    apply mem_union_right
    refine mem_image.mpr ⟨(i.val,P.length-1-j.val),?_,?_⟩
    · simp only [slots,mem_filter,mem_product,mem_range]
      omega
    · simp only [show P.length-1-(P.length-1-j.val) = j.val by omega,fv]
  let C := P.toFinset
  let E := (C ×ˢ C).filter fun z => G.Adj z.1 z.2
  have count : #E = 2*edges G C := by
    rw [←hand]
    unfold E
    rw [card_filter,sum_product]
    simp only [d,N,card_filter]
  have sub : E ⊆ D ∪ D.image Prod.swap := by
    rintro ⟨u,v⟩ h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨l,r⟩ := mem_product.mp m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp l)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp r)
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · exact mem_union_left _ (front lt e)
    · have := Fin.ext eq
      subst i
      exact absurd rfl e.ne
    exact mem_union_right _ (mem_image.mpr ⟨_,front gt e.symm,rfl⟩)
  have ac : #A ≤ P.length-1 := card_image_le.trans (card_range _).le
  have bc : #B ≤ limit ℓ P.length := card_image_le.trans (slotsBound cut)
  have dc : #D ≤ #A + #B := card_union_le ..
  have ec := (card_le_card sub).trans (card_union_le ..)
  have ic : #(D.image Prod.swap) ≤ #D := card_image_le
  constructor
  · change edges G C ≤ _
    omega
  intro e v s i j hi hj
  change edges G C = 12 at s
  have eq : E = D ∪ D.image Prod.swap := by
    apply eq_of_subset_of_card_le sub
    have z := card_union_le D (D.image Prod.swap)
    rw [limit,if_pos e] at bc
    omega
  have m : (P.get i,P.get j) ∈ E := by
    rw [eq]
    refine mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(i.val,0),?_,?_⟩))
    · simp [slots,e,v,hi]
    simp only [fv,show P.length-1-0=j.val by omega]
  exact (mem_filter.mp m).2

private theorem window (p : Seed G S x y ℓ P) (b : Bip G S s) (cut : ℓ=4 ∨ ℓ=8) (long : 11 ≤ P.length)
    {z : V} (hz : z ∈ S \ P.toFinset) :
    d G (P.take (P.length-(ℓ-5))).toFinset z ≤ 2 := by
  let T := P.take (P.length-(ℓ-5))
  let C := N G T.toFinset z
  have pos (v : V) (hv : v ∈ C) : ∃ i : Fin P.length, i.val < P.length-(ℓ-5) ∧ P.get i = v := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (mem_filter.mp hv).1)
    unfold T at hi e
    rw [List.length_take] at hi
    rw [List.getElem_take] at e
    exact ⟨⟨i,by omega⟩,by simp;omega,e⟩
  have space {i j : Fin P.length} (a : P.get i ∈ C) (d : P.get j ∈ C) (lt : i.val < j.val) :
      j.val = i.val+2 ∨ P.length+3 ≤ j.val-i.val+ℓ := by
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
  let J := univ.filter fun i : Fin P.length => P.get i ∈ C ∧ i.val < P.length-(ℓ-5)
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

private theorem charge (p : Seed G S x y ℓ P) (b : Bip G S s) (st : strict G k S)
    (cut : ℓ=4 ∨ ℓ=8) (long : 11 ≤ P.length) :
    k*(P.length-(ℓ-5)) < P.length-1+limit ℓ P.length + 2*(#S-P.length) := by
  let C := P.toFinset
  let W := (P.take (P.length-(ℓ-5))).toFinset
  have cs : C ⊆ S := fun z hz => p.path.2.1 _ (List.mem_toFinset.mp hz)
  have wc : W ⊆ C := fun z hz =>
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hz))
  have ws : #W = P.length-(ℓ-5) := by
    unfold W
    rw [List.toFinset_card_of_nodup (p.path.1.sublist (List.take_sublist _ _)),List.length_take]
    omega
  have ext : (∑ z ∈ S \ C, d G W z) ≤ 2*(#S-P.length) := by
    have h := sum_le_sum (s:=S \ C) fun z hz => p.window b cut long hz
    have eq : #C = P.length := List.toFinset_card_of_nodup p.path.1
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset cs,eq,Nat.mul_comm] at h
    exact h
  have a := Erdos556.OddSmall.Low.Initial.costRange st cs wc (by omega)
  have e : edges G C ≤ _ := (p.internal b cut).1
  rw [ws] at a
  omega

private theorem saturate (p : Seed G S x y 4 P) (b : Bip G S s)
    (st : strict G 5 S) (n : #S ≤ 33) (l : P.length=11) :
    edges G P.toFinset = 12 ∧ ∀ z ∈ S \ P.toFinset, d G P.toFinset z = 2 := by
  let C := P.toFinset
  let U := S \ C
  have cs : C ⊆ S := fun z hz => p.path.2.1 _ (List.mem_toFinset.mp hz)
  have eq : #C = 11 := (List.toFinset_card_of_nodup p.path.1).trans l
  have us : #U ≤ 22 := by
    unfold U;rw [card_sdiff_of_subset cs,eq];omega
  have low (z : V) (hz : z ∈ U) : d G C z ≤ 2 := by
    simpa only [show 4-5=0 by decide,Nat.sub_zero,List.take_length] using
      p.window b (Or.inl rfl) l.ge hz
  have ext := sum_le_sum low
  rw [sum_const,smul_eq_mul] at ext
  have a := Erdos556.OddSmall.Low.Initial.costRange st cs (Subset.refl C) (by omega)
  have e : edges G C ≤ 12 := by
    have t := (p.internal b (Or.inl rfl)).1
    rw [l] at t
    exact t
  change edges G C = 12 ∧ ∀ z ∈ U, d G C z = 2
  change 5 * #C + _ < _ + ∑ z ∈ U, d G C z at a
  refine ⟨by omega,?_⟩
  intro z hz
  have x := low z hz
  have t := sum_le_sum (s:=U.erase z) fun w hw => low w (mem_erase.mp hw).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem hz] at t
  have r := sum_erase_add _ (d G C) hz
  omega


/-- Equality at cutoff four would force both end chords and exactly
two contacts per outsider. An outsider joining positions 0 and 2
then makes a five-vertex route via the far chord. An outsider joining
the two endpoints cannot have any neighbour off the path. -/
private theorem eleven (p : Seed G S x y 4 P) (b : Bip G S s)
    (st : strict G 5 S) (n : #S ≤ 33) (l : P.length=11) : False := by
  let i : Fin P.length := ⟨0,by omega⟩
  let j : Fin P.length := ⟨1,by omega⟩
  let r : Fin P.length := ⟨2,by omega⟩
  let t : Fin P.length := ⟨10,by omega⟩
  have iv : i.val = 0 := rfl
  have jv : j.val = 1 := rfl
  have rv : r.val = 2 := rfl
  have tv : t.val = 10 := rfl
  have ins (a : Fin P.length) : P.get a ∈ S := p.path.2.1 _ (P.get_mem a)
  have inj : Function.Injective P.get := fun _ _ => p.path.1.get_inj_iff.mp
  obtain ⟨e,all⟩ := p.saturate b st n l
  have chord := (p.internal b (Or.inl rfl)).2 rfl l e j t jv tv
  let C := P.toFinset
  let U := S \ C
  have cs : C ⊆ S := fun z hz => p.path.2.1 _ (List.mem_toFinset.mp hz)
  have off (z) (hz : z ∈ U) : z ∉ P := fun m => (mem_sdiff.mp hz).2 (List.mem_toFinset.mpr m)
  have ext (a) (ha : a ∈ S) (lo : d G C a ≤ 5) : ∃ z ∈ U, G.Adj a z := by
    have h := strict_degree G st a ha
    rw [split_d G cs] at h
    have pos : 0 < #(N G U a) := by change 0 < d G (S \ C) a;omega
    obtain ⟨z,hz⟩ := card_pos.mp pos
    exact ⟨z,mem_filter.mp hz⟩
  have few : d G C (P.get i) ≤ 5 := by
    let u : Fin P.length := ⟨9,by omega⟩
    have uv : u.val=9 := rfl
    have sub : N G C (P.get i) ⊆ {P.get j,P.get u,P.get t} := by
      intro v hv
      obtain ⟨m,ed⟩ := mem_filter.mp hv
      obtain ⟨a,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp m)
      have ne := ed.ne
      have lt : i.val < a.val := by
        by_contra! h; exact ne (congrArg P.get (Fin.ext (by omega)))
      have ch := p.cut lt (R:=[]) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (fun _ => ed)
      simp only [List.length_nil] at ch
      rcases show a=j ∨ a=u ∨ a=t by
        have : a.val=j.val ∨ a.val=u.val ∨ a.val=t.val := by omega
        exact this.imp Fin.ext (fun h => h.imp Fin.ext Fin.ext) with rfl|rfl|rfl <;> simp
    have z := card_insert_le (P.get j) {P.get u,P.get t}
    have h := card_insert_le (P.get u) {P.get t}
    rw [card_singleton] at h
    exact (card_le_card sub).trans (by omega)
  obtain ⟨z,hz,iz⟩ := ext _ (ins i) few
  have nz := off z hz
  have zs := (mem_sdiff.mp hz).1
  have two : #({P.get i} : Finset V) < #(N G C z) := by
    rw [card_singleton];change 1 < d G P.toFinset z;rw [all z hz];decide
  obtain ⟨a,ha,miss⟩ := exists_mem_notMem_of_card_lt_card two
  obtain ⟨ma,za⟩ := mem_filter.mp ha
  obtain ⟨h,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp ma)
  have lt : i.val < h.val := by
    by_contra! small
    exact miss (mem_singleton.mpr (congrArg P.get (Fin.ext (by omega))))
  have cap := p.cut lt (R:=[z]) (by simp) (by simp [zs]) (by simp [nz]) (by simp)
    (by simpa using iz) (by simpa using za) (by simp)
  simp only [List.length_cons,List.length_nil] at cap
  have same : s (P.get h) = s (P.get i) := by
    have x := b _ zs _ (ins i) iz.symm
    have y := b _ zs _ (ins h) za
    revert x y
    cases s z <;> cases s (P.get h) <;> cases s (P.get i) <;> simp
  have ev : h.val%2 = 0 := by
    have a := Erdos556.OddSmall.Low.rangeParity b p.path.2.1 p.path.2.2.1 p.path.2.2.2.1
    exact (a h).mp (same.trans ((a i).mpr (by omega)))
  by_cases close : h.val = 2
  · have hr : h = r := Fin.ext close
    subst h
    have e₁ : G.Adj (P.get j) (P.get r) := p.path.2.2.1.getElem 1 (by omega)
    have hd : P.get i = x := by
      have a := p.path.2.2.2.1
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at a
      exact Option.some.inj a
    have tl : P.get t = y := by
      have a := p.path.2.2.2.2
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at a
      exact (congrArg P.get (show t=⟨P.length-1,by omega⟩ from Fin.ext (by simp;omega))).trans
        (Option.some.inj a)
    have out (a : Fin P.length) : z ≠ P.get a := fun e => nz (e ▸ P.get_mem a)
    have nd : [P.get i,z,P.get r,P.get j,P.get t].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
        inj.eq_iff,not_false_eq_true]
      have ne (a b : Fin P.length) (h : a.val ≠ b.val) : a ≠ b := fun e => h (congrArg Fin.val e)
      grind
    have small := p.least [P.get i,z,P.get r,P.get j,P.get t]
      ⟨nd,by
        intro u hu
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
        rcases hu with rfl|rfl|rfl|rfl|rfl <;> first | exact zs | exact ins _
      ,by
        simp only [List.isChain_cons_cons]
        exact ⟨iz,za,e₁.symm,chord,by simp⟩
      ,congrArg some hd,congrArg some tl⟩ (by simp)
    simp [l] at small
  have ht : h = t := Fin.ext (by omega)
  subst h
  obtain ⟨w,hw,zw⟩ := ext z zs (by change d G P.toFinset z ≤ 5;rw [all z hz];decide)
  have nw := off w hw
  have ws := (mem_sdiff.mp hw).1
  have ww : 0 < #(N G P.toFinset w) := by change 0 < d G P.toFinset w;rw [all w hw];decide
  obtain ⟨v,m⟩ := card_pos.mp ww
  obtain ⟨mv,wv⟩ := mem_filter.mp m
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp mv)
  by_cases far : 4 ≤ a.val
  · have f := p.cut (i:=i) (j:=a) (by omega) (R:=[z,w]) (by simp [zw.ne])
      (by simp [zs,ws]) (by simp [nz,nw]) (by simp [zw])
      (by simpa using iz) (by simpa using wv) (by simp)
    simp only [List.length_cons,List.length_nil] at f
    omega
  have f := p.cut (i:=a) (j:=t) (by omega) (R:=[w,z]) (by simp [zw.ne.symm])
    (by simp [zs,ws]) (by simp [nz,nw]) (by simp [zw.symm])
    (by simpa using wv.symm) (by simpa using za) (by simp)
  simp only [List.length_cons,List.length_nil] at f
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem even (p : Seed G S x y ℓ P) (b : Bip G S s) (d : s x ≠ s y) :
    P.length % 2 = 0 := by
  obtain ⟨_,sub,ch,hd,last⟩ := p.path
  have pos : 0 < P.length := by
    cases P with
    | nil => simp at hd
    | cons => simp
  have pr := Erdos556.OddSmall.Low.rangeParity b sub ch hd ⟨P.length-1,by omega⟩
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at last
  simp only [List.get_eq_getElem,last] at pr
  have t := mt pr.mpr (Ne.symm d)
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem leastSeed (start : ∃ Q : List V, PathOn G S x y Q ∧ ℓ ≤ Q.length) :
    ∃ P, Seed G S x y ℓ P := by
  classical
  let good := fun n => ∃ P, PathOn G S x y P ∧ ℓ ≤ P.length ∧ P.length=n
  have ex : ∃ n, good n := by obtain ⟨Q,q,l⟩ := start; exact ⟨_,Q,q,l,rfl⟩
  obtain ⟨P,pp,len,e⟩ := Nat.find_spec ex
  refine ⟨P,pp,len,?_⟩
  intro R path large
  rw [e]
  exact Nat.find_min' ex ⟨R,path,large,rfl⟩

end Seed

theorem shortSeed (b : Bip G S s) (st : strict G k S)
    (cases : (8 ≤ k ∧ k ≤ 9 ∧ ℓ=8 ∧ (#S ≤ 7*k+1 ∨ #S ≤ 8*k ∧ s x ≠ s y)) ∨
      (5 ≤ k ∧ k ≤ 9 ∧ #S ≤ 8*k-7 ∧ ℓ=4))
    (start : ∃ Q : List V, PathOn G S x y Q ∧ ℓ ≤ Q.length) :
    ∃ P : List V, PathOn G S x y P ∧ ℓ ≤ P.length ∧ P.length ≤ 2*k := by
  obtain ⟨P,p⟩ := Seed.leastSeed start
  refine ⟨P,p.path,p.long,?_⟩
  by_contra! long
  have pay := p.charge b st (by omega) (by omega)
  unfold Seed.limit at pay
  rcases cases with ⟨lo,hi,rfl,h⟩|⟨lo,hi,sz,rfl⟩
  · have par : #S ≤ 7*k+1 ∨ #S ≤ 8*k ∧ P.length%2=0 :=
      h.imp_right (fun d => ⟨d.1,p.even b d.2⟩)
    rcases show k=8 ∨ k=9 by omega with rfl|rfl <;>
      simp only [show ¬8=4 by decide,ite_false] at pay <;> split at pay <;> omega
  rw [if_pos rfl] at pay
  rcases show k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 by omega with rfl|rfl|rfl|rfl|rfl
  · exact p.eleven b st (by omega) (by omega)
  all_goals omega

theorem shortSeedTight (b : Bip G S s) (st : strict G k S)
    (hk : 8 ≤ k) (up : k ≤ 9) (size : #S ≤ 6*k)
    (start : ∃ Q : List V, PathOn G S x y Q ∧ 4 ≤ Q.length) :
    ∃ P : List V, PathOn G S x y P ∧ 4 ≤ P.length ∧ P.length ≤ 2*k-4 := by
  obtain ⟨P,p⟩ := Seed.leastSeed start
  refine ⟨P,p.path,p.long,?_⟩
  by_contra! long
  have pay := p.charge b st (Or.inl rfl) (by omega)
  rw [Seed.limit,if_pos rfl] at pay
  rcases show k=8 ∨ k=9 by omega with rfl|rfl <;> omega

#print axioms Erdos556.OddEarly.shortSeed
#print axioms Erdos556.OddEarly.shortSeedTight
end Erdos556.OddEarly
