import Erdos556.SevenChords

/-! Rigidity on twelve vertices. Below the Hamilton threshold, deletion
of a degree-five point is tight. The eleven-point residue must be K5,6:
both a Hamiltonian residue and an articulation are incompatible with
the external point. The last point then sees only one shore. -/
namespace Erdos556.SevenExtremal
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T A B : Finset V} {x z : V}

def Free (A : Finset V) := ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b

structure Shores (S A B : Finset V) : Prop where
  eq : A ∪ B=S
  sep : Disjoint A B
  left : Free G A
  right : Free G B
  all : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

omit [DecidableRel G.Adj] in
theorem swap (p : Shores G S A B) : Shores G S B A :=
  ⟨(union_comm _ _).trans p.eq,p.sep.symm,p.right,p.left,fun _ hb _ ha => (p.all _ ha _ hb).symm⟩

theorem zero (h : Free G A) : edges G A=0 := by
  have e : (∑ x ∈ A, d G A x) = 0 := sum_eq_zero fun x hx =>
    card_eq_zero.mpr (eq_empty_of_forall_notMem fun y hy =>
      h _ hx _ (mem_filter.mp hy).1 (mem_filter.mp hy).2)
  rw [hand] at e;omega

theorem balanced (size : #S=10) (dense : 25 ≤ edges G S) (s : CompleteSides G S) :
    ∃ A B, Shores G S A B ∧ #A=5 ∧ #B=5 := by
  obtain ⟨f,law⟩ := s
  let A := S.filter fun x => f x=true
  let B := S.filter fun x => f x=false
  have eq : A ∪ B=S := by ext x;cases e : f x <;> simp [A,B,e]
  have sep : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact Bool.noConfusion ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have sides : Shores G S A B := by
    refine ⟨eq,sep,?_,?_,?_⟩
    · intro a ha b hb e
      obtain ⟨u,v⟩ := mem_filter.mp ha
      obtain ⟨w,q⟩ := mem_filter.mp hb
      exact (law _ u _ w).mp e (v.trans q.symm)
    · intro a ha b hb e
      obtain ⟨u,v⟩ := mem_filter.mp ha
      obtain ⟨w,q⟩ := mem_filter.mp hb
      exact (law _ u _ w).mp e (v.trans q.symm)
    intro a ha b hb
    obtain ⟨u,v⟩ := mem_filter.mp ha
    obtain ⟨w,q⟩ := mem_filter.mp hb
    exact (law _ u _ w).mpr (by rw [v,q];decide)
  have sb : #A+#B=10 := by rw [← card_union_of_disjoint sep,eq,size]
  have cost := split_edges G (show A ⊆ S from filter_subset ..)
  have be : S \ A = B := by rw [← eq]; exact union_sdiff_cancel_left sep
  rw [be,zero G sides.left,zero G sides.right] at cost
  have m := cross_bound G A B
  have b : #B * #A ≥ 25 := by omega
  have c : #A=0 ∨ #A=1 ∨ #A=2 ∨ #A=3 ∨ #A=4 ∨ #A=5 ∨ #A=6 ∨ #A=7 ∨
      #A=8 ∨ #A=9 ∨ #A=10 := by omega
  refine ⟨A,B,sides,?_⟩
  rcases c with h|h|h|h|h|h|h|h|h|h|h <;> rw [h] at b <;> omega

omit [DecidableRel G.Adj] in
theorem mixed (p : Shores G T A B) (la : 3 ≤ #A) (lb : 3 ≤ #B)
    (st : T ⊆ S) (xs : x ∈ S) (xn : x ∉ T) (avoid : ¬ Occurs G S 7)
    {a b : V} (aa : a ∈ A) (bb : b ∈ B) (xa : G.Adj x a) (xb : G.Adj x b) : False := by
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < #(A.erase a) by rw [card_erase_of_mem aa];omega)
  obtain ⟨r,hr,s,hs,rs⟩ := one_lt_card.mp (show 1 < #(B.erase b) by rw [card_erase_of_mem bb];omega)
  obtain ⟨ua,um⟩ := mem_erase.mp hu
  obtain ⟨va,vm⟩ := mem_erase.mp hv
  obtain ⟨rb,rm⟩ := mem_erase.mp hr
  obtain ⟨sb,sm⟩ := mem_erase.mp hs
  have L : A ⊆ T := p.eq ▸ subset_union_left
  have R : B ⊆ T := p.eq ▸ subset_union_right
  have xf (y) (hy : y ∈ T) : x ≠ y := fun e => xn (e ▸ hy)
  have ab (y) (hy : y ∈ A) (z) (hz : z ∈ B) : y ≠ z :=
    fun e => Finset.disjoint_left.mp p.sep hy (e.symm ▸ hz)
  let W := [x,a,r,u,s,v,b]
  have nd : W.Nodup := by
    simp only [W,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
      not_or,not_false_eq_true,and_true]
    exact ⟨⟨xf _ (L aa),xf _ (R rm),xf _ (L um),xf _ (R sm),xf _ (L vm),xf _ (R bb)⟩,
      ⟨ab _ aa _ rm,ua.symm,ab _ aa _ sm,va.symm,ab _ aa _ bb⟩,
      ⟨(ab _ um _ rm).symm,rs,(ab _ vm _ rm).symm,rb⟩,⟨ab _ um _ sm,uv,ab _ um _ bb⟩,
      ⟨(ab _ vm _ sm).symm,sb⟩,ab _ vm _ bb⟩
  have ch : W.IsChain G.Adj := by
    simp [W,xa,p.all _ aa _ rm,(p.all _ um _ rm).symm,p.all _ um _ sm,
      (p.all _ vm _ sm).symm,p.all _ vm _ bb]
  have inside : ∀ w ∈ W, w ∈ S := by
    simp [W,xs,st (L aa),st (R rm),st (L um),st (R sm),st (L vm),st (R bb)]
  apply avoid
  let w := fun i : Nat => W[i]?.getD x
  have val (i) (hi : i < 7) : w i=W[i]'hi := by
    simp [w,List.getElem?_eq_getElem (show i < W.length from hi)]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ xb.symm
  · intro i hi;rw [val _ hi];exact inside _ (List.getElem_mem _)
  · intro i j hi hj e;rw [val _ hi,val _ hj] at e;exact nd.getElem_inj_iff.mp e
  · intro i hi;rw [val _ (by omega),val _ hi];exact ch.getElem i hi

theorem orient (p : Shores G (S.erase x) A B) (la : 3 ≤ #A) (lb : 3 ≤ #B)
    (xs : x ∈ S) (avoid : ¬ Occurs G S 7) :
    N G S x ⊆ A ∨ N G S x ⊆ B := by
  by_cases left : N G S x ⊆ A
  · exact .inl left
  obtain ⟨b,bx,bn⟩ := not_subset.mp left
  have shore (v) (hv : v ∈ N G S x) : v ∈ A ∪ B := by
    obtain ⟨vs,adj⟩ := mem_filter.mp hv
    rw [p.eq]
    exact mem_erase.mpr ⟨adj.ne.symm,vs⟩
  have bb := (mem_union.mp (shore b bx)).resolve_left bn
  right
  intro a ax
  exact (mem_union.mp (shore a ax)).resolve_left fun aa => mixed G p la lb
    (erase_subset ..) xs (notMem_erase _ _) avoid aa bb (mem_filter.mp ax).2 (mem_filter.mp bx).2

theorem enlarge (p : Shores G (S.erase x) A B) (xs : x ∈ S)
    (cap : N G S x ⊆ A) (deg : #A ≤ d G S x) : Shores G S A (insert x B) := by
  have eq := eq_of_subset_of_card_le cap deg
  have as' : A ⊆ S.erase x := p.eq ▸ subset_union_left
  have bs : B ⊆ S.erase x := p.eq ▸ subset_union_right
  have bad (y) (hy : y ∈ B) : ¬ G.Adj x y := fun e =>
    Finset.disjoint_left.mp p.sep (cap (mem_filter.mpr ⟨(mem_erase.mp (bs hy)).2,e⟩)) hy
  refine ⟨by rw [union_insert,p.eq,insert_erase xs],?_,p.left,?_,?_⟩
  · rw [Finset.disjoint_left]
    intro u hu hb
    rcases mem_insert.mp hb with rfl|h
    · exact notMem_erase _ _ (as' hu)
    exact Finset.disjoint_left.mp p.sep hu h
  · intro u hu v hv
    rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv
    · exact fun e => e.ne rfl
    · exact bad _ hv
    · exact fun e => bad _ hu' e.symm
    · exact p.right _ hu' _ hv
  · intro u hu v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact (mem_filter.mp (show u ∈ N G S v by rwa [eq])).2.symm
    exact p.all _ hu _ hv

theorem finishSides (p : Shores G (S.erase x) A B) (xs : x ∈ S)
    (cap : N G S x ⊆ A) : ∃ f : V → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v := by
  have other (u) (hu : u ∈ S) (out : u ∉ A) : u=x ∨ u ∈ B := by
    by_cases e : u=x
    · exact .inl e
    have m : u ∈ A ∪ B := p.eq.symm ▸ mem_erase.mpr ⟨e,hu⟩
    exact .inr ((mem_union.mp m).resolve_left out)
  refine ⟨fun u => decide (u ∈ A),?_⟩
  intro u hu v hv e q
  simp only [decide_eq_decide] at q
  by_cases m : u ∈ A
  · exact p.left _ m _ (q.mp m) e
  have n := mt q.mpr m
  rcases other _ hu m with rfl|a
  · exact n (cap (mem_filter.mpr ⟨hv,e⟩))
  rcases other _ hv n with rfl|b
  · exact m (cap (mem_filter.mpr ⟨hu,e.symm⟩))
  exact p.right _ a _ b e

theorem contactClique (size : #A=6) (sub : A ⊆ S) (xs : x ∈ S) (xn : x ∉ A)
    (full : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v) (avoid : ¬ Occurs G S 7) :
    d G A x ≤ 1 := by
  by_contra! bad
  obtain ⟨a,ah,b,bh,ne⟩ := one_lt_card.mp (show 1 < #(N G A x) from bad)
  obtain ⟨aa,xa⟩ := mem_filter.mp ah
  obtain ⟨ba,xb⟩ := mem_filter.mp bh
  have ore : Ore G A (insert x A) :=
    fun _ hu _ hv uv e => False.elim (e (full _ hu _ hv uv))
  have sz : #(insert x A)=7 := by rw [card_insert_of_notMem xn,size]
  have path : [a,x,b].IsChain (joins G A) :=
    List.IsChain.cons_cons (Or.inl xa.symm) (List.IsChain.cons_cons (Or.inl xb) (by simp))
  have support : A ∪ [a,x,b].toFinset = insert x A := by
    ext w
    simp only [mem_union,mem_insert,List.mem_toFinset,List.mem_cons,List.not_mem_nil]
    grind
  exact noSub G avoid (insert_subset xs sub) (close_loose G sz (subset_insert ..) ore
    (by decide) (loose_of_prefix G _ (by simp [xa.ne.symm,xb.ne,ne]) (by simp) path aa ba support sz))

theorem armCap (xs : x ∈ S) (zt : z ∈ S.erase x)
    (deg : ∀ y ∈ S.erase x, 5 ≤ d G (S.erase x) y)
    (avoid : ¬ Occurs G S 7) (ca : #A=5)
    (eq : A ∪ B = (S.erase x).erase z) (none : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    d G (insert z A) x ≤ 1 := by
  have sub : A ⊆ (S.erase x).erase z := eq ▸ subset_union_left
  have small : insert z A ⊆ S.erase x := insert_subset zt (sub.trans (erase_subset ..))
  have nz : z ∉ A := fun h => notMem_erase _ _ (sub h)
  have cz : #(insert z A)=6 := by rw [card_insert_of_notMem nz,ca]
  have all (u) (hu : u ∈ A) (v) (hv : v ∈ insert z A) (ne : u ≠ v) : G.Adj u v := by
    have inc : N G (S.erase x) u ⊆ (insert z A).erase u := by
      intro w hw
      obtain ⟨ws,uw⟩ := mem_filter.mp hw
      refine mem_erase.mpr ⟨uw.ne.symm,?_⟩
      by_cases e : w=z
      · exact mem_insert.mpr (.inl e)
      have b : w ∈ A ∪ B := eq.symm ▸ mem_erase.mpr ⟨e,ws⟩
      exact mem_insert_of_mem ((mem_union.mp b).resolve_right (fun h => none u hu w h uw))
    have same := eq_of_subset_of_card_le inc (by
      rw [card_erase_of_mem (mem_insert_of_mem hu),cz]
      exact deg u (mem_erase.mp (sub hu)).2)
    have m : v ∈ N G (S.erase x) u := same.symm ▸ mem_erase.mpr ⟨ne.symm,hv⟩
    exact (mem_filter.mp m).2
  apply contactClique G cz (small.trans (erase_subset ..)) xs
    (fun m => notMem_erase _ _ (small m)) _ avoid
  intro u hu v hv ne
  rcases mem_insert.mp hu with rfl|m
  · exact (all _ ((mem_insert.mp hv).resolve_left ne.symm) _ hu ne.symm).symm
  exact all _ m _ hv ne

theorem elevenCore (xs : x ∈ S) (size : #(S.erase x)=11) (high : 5 ≤ d G S x)
    (dense : 30 ≤ edges G (S.erase x)) (avoid : ¬ Occurs G S 7) :
    ∃ A B, Shores G (S.erase x) A B ∧ #A=5 ∧ #B=6 := by
  let T := S.erase x
  have no := noSub G avoid (erase_subset x S)
  have deg := elevenDeg G size no dense
  have no11 : ¬ Occurs G T 11 := by
    rintro ⟨v,vi,vm,va⟩
    have := elevenGap (G:=G) (v:=v) ⟨size,vi,vm,va,no⟩
    omega
  have ring : Occurs G T 10 := by
    by_contra no10
    obtain ⟨z,zt,A,B,ca,cb,_,eq,none⟩ := nearHam G (k:=5) (by decide) size deg no11 no10
    have l := armCap G xs zt deg avoid ca eq none
    have r := armCap G xs zt deg avoid cb ((union_comm _ _).trans eq)
      (fun _ hb _ ha e => none _ ha _ hb e.symm)
    have sub : N G S x ⊆ N G (insert z A) x ∪ N G (insert z B) x := by
      intro y hy
      obtain ⟨ys,e⟩ := mem_filter.mp hy
      by_cases u : y=z
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_insert.mpr (.inl u),e⟩)
      have m : y ∈ A ∪ B := eq.symm ▸ mem_erase.mpr ⟨u,mem_erase.mpr ⟨e.ne.symm,ys⟩⟩
      exact mem_union.mpr ((mem_union.mp m).imp
        (fun h => mem_filter.mpr ⟨mem_insert_of_mem h,e⟩)
        (fun h => mem_filter.mpr ⟨mem_insert_of_mem h,e⟩))
    have cost : d G S x ≤ d G (insert z A) x + d G (insert z B) x :=
      (card_le_card sub).trans (card_union_le ..)
    omega
  obtain ⟨z,zt,cyc⟩ := oneOff G size ring
  have cap := ringContact G (k:=5) (by decide) size zt cyc no11
  have cut := edge_remove G zt
  have sz : #((S.erase x).erase z)=10 := by rw [card_erase_of_mem zt,size]
  have e : 25 ≤ edges G ((S.erase x).erase z) := by omega
  obtain ⟨A,B,p,ca,cb⟩ := balanced G sz e (tenSides sz cyc (noSub G no (erase_subset ..)) e)
  rcases orient G p (by omega) (by omega) zt no with h|h
  · have nz : z ∉ B := fun h => notMem_erase _ _ (p.eq ▸ mem_union_right A h)
    exact ⟨A,insert z B,enlarge G p zt h (ca.trans_le (deg _ zt)),ca,
      by rw [card_insert_of_notMem nz,cb]⟩
  · have nz : z ∉ A := fun h => notMem_erase _ _ (p.eq ▸ mem_union_left B h)
    exact ⟨B,insert z A,enlarge G (swap G p) zt h (cb.trans_le (deg _ zt)),cb,
      by rw [card_insert_of_notMem nz,ca]⟩

theorem terminal (size : #S=12) (dense : 35 ≤ edges G S) (avoid : ¬ Occurs G S 7) :
    ∃ f : V → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v := by
  by_cases high : ∀ x ∈ S, 6 ≤ d G S x
  · have ring := ham G (by decide) size (by
      intro u hu v hv _ _
      have := high u hu
      have := high v hv
      omega)
    have tot := sum_le_sum (s:=S) high
    rw [sum_const,Nat.nsmul_eq_mul,size,hand] at tot
    obtain ⟨f,law⟩ := twelveSides size ring avoid (by omega)
    exact ⟨f,fun _ hu _ hv => (law _ hu _ hv).mp⟩
  push Not at high
  obtain ⟨x,hx,lo⟩ := high
  have size' : #(S.erase x)=11 := by rw [card_erase_of_mem hx,size]
  have cut := edge_remove G hx
  have cap := eleven G size' (noSub G avoid (erase_subset ..))
  obtain ⟨A,B,p,ca,cb⟩ := elevenCore G hx size' (by omega) (by omega) avoid
  rcases orient G p (by omega) (by omega) hx avoid with a|b
  · exact finishSides G p hx a
  · exact finishSides G (swap G p) hx b

theorem nonbipartite (size : #S=12) (avoid : ¬ Occurs G S 7)
    (bad : ¬ ∃ f : V → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v) :
    edges G S ≤ 34 := by
  by_contra! many
  exact bad (terminal G size many avoid)
end Erdos556.SevenExtremal

#print axioms Erdos556.SevenExtremal.terminal
#print axioms Erdos556.SevenExtremal.nonbipartite
