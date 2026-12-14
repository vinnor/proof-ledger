import Erdos556.NineEarCount

/-! Supplement H. The missing core edges forced by complementary
paths of lengths 1, 2, 3. Long prescribed paths and existence of a
parity-wrong ear are separate obligations. -/
namespace Erdos556.Nine.Ear

open Core Repair

variable {c : Coloring 33} {g : Color} {B H L R Z : Mask 33}
variable {n q : Nat} {v : Nat → Vertex 33} {x a d : Vertex 33}

theorem flipPath (p : PathOn c g B a d q) : PathOn c g B d a q := by
  obtain ⟨T,nd,sub,len,h,t,e⟩ := p
  refine ⟨T.reverse,by simpa using nd,fun _ m => sub (List.mem_reverse.mp m),by simpa using len,
    by simpa using t,by simpa using h,List.isChain_reverse.mpr ?_⟩
  exact e.imp (fun i j a => (c.symmetric j i).trans a)

theorem flipSetup (s : Setup c g B L R) : Setup c g B R L := by
  refine ⟨s.dense,s.target,s.opt,?_,?_,s.fr,s.fl,?_,?_,?_,s.strict,s.degree,?_⟩
  · intro i m
    exact Bool.eq_false_iff.mpr (fun k => Bool.false_ne_true ((s.ap _ k).symm.trans m))
  · rw [←s.union]
    funext i
    simp [join,Bool.or_comm]
  · rw [s.el]
    apply List.countP_congr
    intro i _
    simp [across,Bool.or_comm]
  · rw [Nat.add_comm,s.split]
  · rw [Nat.mul_comm]
    exact s.bound
  · exact s.range.imp_right (fun h => ⟨h.1,h.2.2,h.2.1⟩)

theorem balanced (s : Setup c g B L R) :
    size L * size R ≤ size B * size B / 4 := by
  rw [s.split]
  generalize size L = a
  generalize size R = b
  rcases Nat.le_total a b with t|t
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w a]
    omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w b]
    omega

private theorem badCount (s : Setup c g B L R)
    {T : List (Vertex 33 × Vertex 33)} (nd : T.Nodup)
    (bad : ∀ i j, (i,j) ∈ T → i ∈ verts L ∧ j ∈ verts R ∧ c.color i j ≠ g) :
    e c g B + T.length ≤ size B * size B / 4 := by
  let U := verts L ×ˢ verts R
  let p := fun q : Vertex 33 × Vertex 33 => decide (c.color q.1 q.2 = g)
  have sub : T ⊆ U.filter (fun q => !p q) := by
    rintro ⟨i,j⟩ m
    obtain ⟨u,w,t⟩ := bad _ _ m
    exact List.mem_filter.mpr ⟨List.mem_product.mpr ⟨u,w⟩,by simp [p,t]⟩
  apply le_trans _ (balanced s)
  rw [s.el,cutProduct c g s.ap,List.countP_eq_length_filter]
  have len := (List.filter_append_perm p U).length_eq
  rw [List.length_append] at len
  have total : U.length = size L * size R := by unfold U; rw [List.length_product,verts_length,verts_length]
  rw [←total,←len]
  exact Nat.add_le_add_left (nd.length_le_of_subset sub) _

private def nbr (c : Coloring 33) (g : Color) (a : Vertex 33)
    (U : List (Vertex 33)) := U.filter (fun y => decide (c.color a y = g))

private theorem degree (s : Setup c g B L R) (ha : a ∈ verts L) :
    5 ≤ (nbr c g a (verts R)).length := by
  have m : a ∈ verts B := by rw [←s.union]; simp [join,mem_verts.mp ha]
  have d := s.degree _ m
  rw [contacts,List.countP_eq_length_filter] at d
  apply le_trans d
  apply ((distinctVerts (dropOne B a)).filter _).length_le_of_subset
  intro i hi
  obtain ⟨u,w⟩ := List.mem_filter.mp hi
  have t := mem_verts.mp u
  simp only [dropOne,Bool.and_eq_true,decide_eq_true_eq] at t
  have h := t.1
  rw [←s.union] at h
  simp only [join,Bool.or_eq_true] at h
  exact List.mem_filter.mpr ⟨mem_verts.mpr (h.resolve_left (fun l =>
    s.fl _ ha _ (mem_verts.mpr l) (Ne.symm t.2) (of_decide_eq_true w))),w⟩

private theorem sep (s : Setup c g B L R) (ha : a ∈ verts L) (hd : d ∈ verts R) :
    a ≠ d := by
  rintro rfl
  exact Bool.false_ne_true ((s.ap _ (mem_verts.mp ha)).symm.trans (mem_verts.mp hd))

private theorem inB (s : Setup c g B L R) (ha : a ∈ verts L) : a ∈ verts B := by
  rw [←s.union]
  simp [join,mem_verts.mp ha]


theorem lossOne (s : Setup c g B L R) (ha : a ∈ verts L) (hd : d ∈ verts R)
    (no : ¬ PathOn c g B a d 2) : e c g B + 1 ≤ size B * size B / 4 := by
  have miss : c.color a d ≠ g := by
    intro m
    refine no ⟨[a,d],by simp [sep s ha hd],?_,rfl,rfl,rfl,by simp [m]⟩
    simp [List.cons_subset,inB s ha,inB (flipSetup s) hd]
  apply badCount s (T := [(a,d)]) (by simp)
  rintro i j m
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
  exact ⟨ha,hd,miss⟩

theorem lossTwo (s : Setup c g B L R) (ha : a ∈ verts L) (hd : d ∈ verts L)
    (ne : a ≠ d) (no : ¬ PathOn c g B a d 3) :
    e c g B + 10 ≤ size B * size B / 4 := by
  let A := nbr c g a (verts R)
  let D := nbr c g d (verts R)
  have m : ∀ y ∈ verts R, c.color a y = g → c.color d y = g → False := by
    intro y hy u w
    have e := (c.symmetric _ _).trans w
    refine no ⟨[a,y,d],by simp [sep s ha hy,ne,(sep s hd hy).symm],?_,rfl,rfl,rfl,by simp [u,e]⟩
    simp [List.cons_subset,inB s ha,inB s hd,inB (flipSetup s) hy]
  let T := ([d] ×ˢ A) ++ ([a] ×ˢ D)
  have nd : T.Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_singleton _).product ((distinctVerts _).filter _),
      (List.nodup_singleton _).product ((distinctVerts _).filter _),?_⟩
    rintro ⟨i,j⟩ u z w rfl
    exact ne ((List.mem_singleton.mp (List.mem_product.mp w).1).symm.trans
      (List.mem_singleton.mp (List.mem_product.mp u).1))
  have len : 10 ≤ T.length := by
    rw [show T.length = A.length + D.length by
      simp only [T,List.length_append,List.length_product,List.length_singleton,Nat.one_mul]]
    exact Nat.add_le_add (degree s ha) (degree s hd)
  apply le_trans (Nat.add_le_add_left len _)
  apply badCount s nd
  intro i j t
  rcases List.mem_append.mp t with u|w
  · obtain ⟨l,r⟩ := List.mem_product.mp u
    obtain rfl := List.mem_singleton.mp l
    obtain ⟨jR,e⟩ := List.mem_filter.mp r
    exact ⟨hd,jR,m j jR (of_decide_eq_true e)⟩
  · obtain ⟨l,r⟩ := List.mem_product.mp w
    obtain rfl := List.mem_singleton.mp l
    obtain ⟨jR,e⟩ := List.mem_filter.mp r
    exact ⟨ha,jR,fun f => m j jR f (of_decide_eq_true e)⟩


private def miss (c : Coloring 33) (g : Color) (a : Vertex 33)
    (U : List (Vertex 33)) := U.filter (fun y => !decide (c.color a y = g))

private theorem trim (s : Setup c g B L R) (ha : a ∈ verts L) (hd : d ∈ verts R) :
    let X := (verts R).erase d
    4 ≤ (nbr c g a X).length ∧
    (nbr c g a X).length + (miss c g a X).length + 1 = size R := by
  intro X
  have big := degree s ha
  have sub : (nbr c g a (verts R)).erase d ⊆ nbr c g a X := by
    intro y m
    obtain ⟨ne,z⟩ := (((distinctVerts R).filter _).mem_erase_iff.mp m)
    obtain ⟨t,e⟩ := List.mem_filter.mp z
    exact List.mem_filter.mpr ⟨(List.mem_erase_of_ne ne).mpr t,e⟩
  have high := (((distinctVerts R).filter _).erase _).length_le_of_subset sub
  change ((nbr c g a (verts R)).erase d).length ≤ (nbr c g a X).length at high
  have len := (List.filter_append_perm (fun y => decide (c.color a y = g)) X).length_eq
  rw [List.length_append] at len
  change (nbr c g a X).length + (miss c g a X).length = X.length at len
  refine ⟨?_,?_⟩
  · by_cases m : d ∈ nbr c g a (verts R)
    · rw [List.length_erase_of_mem m] at high
      omega
    · rw [List.erase_of_not_mem m] at high
      omega
  · rw [len,List.length_erase_of_mem hd,verts_length]
    have pos := List.length_pos_of_mem hd
    rw [verts_length] at pos
    omega

theorem lossThree (s : Setup c g B L R) (ha : a ∈ verts L) (hd : d ∈ verts R)
    (no : ¬ PathOn c g B a d 4) : e c g B + (size B+6) ≤ size B * size B / 4 := by
  let X := (verts R).erase d
  let Y := (verts L).erase a
  let A := nbr c g a X
  let D := nbr c g d Y
  let M := miss c g a X
  let N := miss c g d Y
  let T := ([a] ×ˢ M) ++ ((N ×ˢ [d]) ++ (D ×ˢ A))
  have xy : ∀ j ∈ X, j ≠ d ∧ j ∈ verts R := fun _ t => (distinctVerts R).mem_erase_iff.mp t
  have yx : ∀ i ∈ Y, i ≠ a ∧ i ∈ verts L := fun _ t => (distinctVerts L).mem_erase_iff.mp t
  have nx : X.Nodup := (distinctVerts _).erase _
  have ny : Y.Nodup := (distinctVerts _).erase _
  have nd : T.Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_singleton _).product (nx.filter _),
      List.nodup_append.mpr ⟨(ny.filter _).product (List.nodup_singleton _),
        (ny.filter _).product (nx.filter _),?_⟩,?_⟩
    · rintro ⟨i,j⟩ u z w rfl
      exact (xy _ (List.mem_filter.mp (List.mem_product.mp w).2).1).1
        (List.mem_singleton.mp (List.mem_product.mp u).2)
    · rintro ⟨i,j⟩ u z w rfl
      have ia := List.mem_singleton.mp (List.mem_product.mp u).1
      rcases List.mem_append.mp w with t|t
      · exact (yx _ (List.mem_filter.mp (List.mem_product.mp t).1).1).1 ia
      · exact (yx _ (List.mem_filter.mp (List.mem_product.mp t).1).1).1 ia
  have len : size B + 6 ≤ T.length := by
    obtain ⟨a4,ar⟩ : 4 ≤ A.length ∧ A.length + M.length + 1 = size R := trim s ha hd
    obtain ⟨d4,dl⟩ : 4 ≤ D.length ∧ D.length + N.length + 1 = size L :=
      trim (flipSetup s) hd ha
    have e := Nat.mul_le_mul_right A.length d4
    have f := Nat.mul_le_mul_left 4 a4
    have k : D.length + A.length + 8 ≤ D.length * A.length := by
      have b := Nat.mul_le_mul_left D.length a4
      omega
    simp only [s.split,T,List.length_append,List.length_product,List.length_singleton,
      Nat.one_mul,Nat.mul_one]
    omega
  apply le_trans (Nat.add_le_add_left len _)
  apply badCount s nd
  intro i j t
  rcases List.mem_append.mp t with t|t
  · obtain ⟨l,r⟩ := List.mem_product.mp t
    obtain rfl := List.mem_singleton.mp l
    obtain ⟨m,e⟩ := List.mem_filter.mp r
    exact ⟨ha,(xy _ m).2,by simpa using e⟩
  rcases List.mem_append.mp t with t|t
  · obtain ⟨l,r⟩ := List.mem_product.mp t
    obtain rfl := List.mem_singleton.mp r
    obtain ⟨m,e⟩ := List.mem_filter.mp l
    exact ⟨(yx _ m).2,hd,by rw [c.symmetric]; simpa using e⟩
  obtain ⟨l,r⟩ := List.mem_product.mp t
  obtain ⟨u,e⟩ := List.mem_filter.mp l
  obtain ⟨w,f⟩ := List.mem_filter.mp r
  obtain ⟨ia,iL⟩ := yx _ u
  obtain ⟨jd,jR⟩ := xy _ w
  refine ⟨iL,jR,?_⟩
  intro ij
  have ji := (c.symmetric _ _).trans ij
  have aj : c.color a j = g := of_decide_eq_true f
  have id : c.color i d = g := (c.symmetric _ _).trans (of_decide_eq_true e)
  refine no ⟨[a,j,i,d],?_,?_,rfl,rfl,rfl,by simp [aj,ji,id]⟩
  · simp [sep s ha jR,ia.symm,sep s ha hd,(sep s iL jR).symm,jd,sep s iL hd]
  · simp [List.cons_subset,inB s ha,inB (flipSetup s) jR,inB s iL,inB (flipSetup s) hd]


/-- A core path closing a parity-wrong ear would give exactly C9. -/
theorem Shortest.noComplement (h : Shortest c g B H L n v)
    (avoid : ¬HasMonoCycle c 9) (lo : 2 ≤ n) (total : q+n = 10) :
    ¬PathOn c g B (v 0) (v n) q := by
  intro path
  let W := interiorList n v
  have len : W.length = n-1 := by simp [W,interiorList]
  have elem : ∀ i (hi : i < W.length), W[i] = v (i+1) := by
    intro i hi
    simp [W,interiorList]
  have nd : W.Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j eq
    have k := h.inj (i.val+1) (j.val+1) (by omega) (by omega) eq
    exact Fin.ext (by omega)
  have fst : W.head? = some (v 1) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),elem]
  have lst : W.getLast? = some (v (n-1)) := by
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),elem,
      show W.length-1+1 = n-1 by omega]
  have last : c.color (v (n-1)) (v n) = g := by
    have e := h.edge (n-1) (by omega)
    rwa [Nat.sub_add_cancel h.pos] at e
  refine avoid (closeEar (flipPath path) nd ?_ (by omega) fst lst ?_ (h.edge 0 h.pos) last)
  · intro i m
    exact h.regionApart i (decide_eq_true m)
  · rw [List.isChain_iff_getElem]
    intro i hi
    rw [elem,elem]
    exact h.edge (i+1) (by omega)

private theorem shore (s : Setup c g B L R) (m : B x = true) :
    (x ∈ verts L ∧ L x = true) ∨ (x ∈ verts R ∧ L x = false) := by
  by_cases l : L x = true
  · exact .inl ⟨mem_verts.mpr l,l⟩
  rw [←s.union] at m
  simp only [join,Bool.or_eq_true] at m
  exact .inr ⟨mem_verts.mpr (m.resolve_left l),Bool.eq_false_iff.mpr l⟩

private theorem Shortest.ends (h : Shortest c g B H L n v) (s : Setup c g B L R) :
    ((v 0 ∈ verts L ∧ v n ∈ verts L ∨ v 0 ∈ verts R ∧ v n ∈ verts R) ∧ n%2 = 1) ∨
    ((v 0 ∈ verts L ∧ v n ∈ verts R ∨ v 0 ∈ verts R ∧ v n ∈ verts L) ∧ n%2 = 0) := by
  rcases shore s h.start with ⟨a,l⟩|⟨a,l⟩ <;> rcases shore s h.stop with ⟨d,r⟩|⟨d,r⟩
  · exact .inl ⟨.inl ⟨a,d⟩,h.parity.mp (l.trans r.symm)⟩
  · have e : n%2 ≠ 1 := fun t => Ne.symm Bool.false_ne_true (l.symm.trans ((h.parity.mpr t).trans r))
    exact .inr ⟨.inl ⟨a,d⟩,by omega⟩
  · have e : n%2 ≠ 1 := fun t => Bool.false_ne_true (l.symm.trans ((h.parity.mpr t).trans r))
    exact .inr ⟨.inr ⟨a,d⟩,by omega⟩
  · exact .inl ⟨.inr ⟨a,d⟩,h.parity.mp (l.trans r.symm)⟩

theorem Shortest.loss (h : Shortest c g B H L n v) (s : Setup c g B L R)
    (avoid : ¬HasMonoCycle c 9) :
    e c g B + h₀ (size B) (n-1) ≤ size B * size B / 4 := by
  have ne : v 0 ≠ v n := fun e => Nat.ne_of_lt h.pos (h.inj 0 n (by omega) le_rfl e)
  unfold h₀
  split
  · have no := h.noComplement (q := 4) avoid (by omega) (by omega)
    rcases h.ends s with ⟨_,k⟩|⟨⟨a,d⟩|⟨a,d⟩,_⟩
    · omega
    · exact lossThree s a d no
    · exact lossThree (flipSetup s) a d no
  split
  · have no := h.noComplement (q := 3) avoid (by omega) (by omega)
    rcases h.ends s with ⟨⟨a,d⟩|⟨a,d⟩,_⟩|⟨_,k⟩
    · exact lossTwo s a d ne no
    · exact lossTwo (flipSetup s) a d ne no
    · omega
  split
  · have no := h.noComplement (q := 2) avoid (by omega) (by omega)
    rcases h.ends s with ⟨_,k⟩|⟨⟨a,d⟩|⟨a,d⟩,_⟩
    · omega
    · exact lossOne s a d no
    · exact lossOne (flipSetup s) a d no
  exact s.bound.trans (balanced s)


/-- The four exact lengths required in Supplement H, measured in edges. -/
structure Paths (c : Coloring 33) (g : Color) (B L R : Mask 33) : Prop where
  seven : Opposite c g B L R
  sixL : Same c g B L
  sixR : Same c g B R
  five : ∀ a ∈ verts L, ∀ d ∈ verts R, PathOn c g B a d 6
  fourL : ∀ a ∈ verts L, ∀ d ∈ verts L, a ≠ d → PathOn c g B a d 5
  fourR : ∀ a ∈ verts R, ∀ d ∈ verts R, a ≠ d → PathOn c g B a d 5

theorem Shortest.long (h : Shortest c g B H L n v) (s : Setup c g B L R)
    (avoid : ¬HasMonoCycle c 9) (p : Paths c g B L R) : 6 ≤ n := by
  by_contra! short
  have pos := h.pos
  have ne : v 0 ≠ v n := fun e => Nat.ne_of_lt h.pos (h.inj 0 n (by omega) le_rfl e)
  have no1 : n ≠ 1 := by
    intro e
    have f : c.color (v 0) (v n) = g := by rw [e]; exact h.edge 0 pos
    rcases h.ends s with ⟨⟨a,d⟩|⟨a,d⟩,_⟩|⟨_,k⟩
    · exact s.fl _ a _ d ne f
    · exact s.fr _ a _ d ne f
    · omega
  rcases h.ends s with ⟨same,k⟩|⟨opp,k⟩
  · by_cases t : n = 3
    · apply h.noComplement (q := 7) avoid (by omega) (by omega)
      rcases same with ⟨a,d⟩|⟨a,d⟩
      · exact p.sixL _ a _ d ne
      · exact p.sixR _ a _ d ne
    · apply h.noComplement (q := 5) avoid (by omega) (by omega)
      rcases same with ⟨a,d⟩|⟨a,d⟩
      · exact p.fourL _ a _ d ne
      · exact p.fourR _ a _ d ne
  · by_cases t : n = 2
    · apply h.noComplement (q := 8) avoid (by omega) (by omega)
      rcases opp with ⟨a,d⟩|⟨a,d⟩
      · exact p.seven _ a _ d
      · exact flipPath (p.seven _ d _ a)
    · apply h.noComplement (q := 6) avoid (by omega) (by omega)
      rcases opp with ⟨a,d⟩|⟨a,d⟩
      · exact p.five _ a _ d
      · exact flipPath (p.five _ d _ a)

/-- Every induced superset that contains such an ear has small profit.
There is no maximality or connectivity assumption on that superset. -/
theorem withEar (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (lo : 17 ≤ size B) (hi : size B ≤ 23) (p : Paths c g B L R)
    (sub : ∀ x, B x = true → H x = true) (ear : ∃ n v, Wrong c g B H L n v) :
    phi c g 4 H ≤ 42 := by
  classical
  let n := Nat.find ear
  obtain ⟨v,w⟩ := Nat.find_spec ear
  have h : Shortest c g B H L n v :=
    ⟨w,fun _ lt u t => Nat.find_min ear lt ⟨u,t⟩⟩
  let P := join (region n v) B
  let Z : Mask 33 := fun x => H x && !P x
  have incl : ∀ x, P x = true → H x = true := by
    intro x m
    rcases Bool.or_eq_true _ _ |>.mp m with t|t
    · obtain ⟨l,r,e⟩ := atPos t
      exact e ▸ (h.inside _ l r).2
    · exact sub _ t
  have ap : Apart Z P := by
    intro x m
    simp [Z] at m
    exact m.2
  have eq : join Z P = H := by
    funext x
    by_cases m : P x = true
    · simp [join,m,incl x m]
    · simp [join,Z,m]
  have bd := h.budget s avoid p.seven p.sixL p.sixR lo hi (h.long s avoid p) ap
    (fun x m => (Bool.and_eq_true _ _ |>.mp (mem_verts.mp m)).1) (h.loss s avoid)
  rw [←eq]
  exact bd

/-- In the counterexample setting it suffices to obtain a wrong ear
anywhere in the whole graph; it need not be found in a fixed maximizer. -/
theorem noEar (s : Setup c g B L R) (avoid : ¬HasMonoCycle c 9)
    (lo : 17 ≤ size B) (hi : size B ≤ 23) (p : Paths c g B L R) :
    ¬ ∃ n v, Wrong c g B (whole 33) L n v := by
  intro ear
  have bd := withEar (H := whole 33) s avoid lo hi p (fun _ _ => rfl) ear
  have t := s.target
  omega

#print axioms Erdos556.Nine.Ear.lossOne
#print axioms Erdos556.Nine.Ear.lossTwo
#print axioms Erdos556.Nine.Ear.lossThree
#print axioms Erdos556.Nine.Ear.Shortest.loss
#print axioms Erdos556.Nine.Ear.Shortest.long
#print axioms Erdos556.Nine.Ear.withEar
#print axioms Erdos556.Nine.Ear.noEar

end Erdos556.Nine.Ear
