import Erdos556.OddFamilies

/-!
Nikiforov–Schelp, Cycles and Stability, §4.1: expand the two parity
cliques obtained from their Lemma 14. The even Ramsey theorem and that
lemma are separate inputs; no use of either as an axiom is made here.
-/
namespace Erdos556.Repair

variable {m k : Nat} {c : Coloring m} {r b g : Color}
variable {S A B V W : List (Vertex m)} {u x y z t : Vertex m}

/-- The seed required from the auxiliary even cycle: a k/(k+1)
complete join, with one extra vertex u in the first red clique. -/
def Seed (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m)) : Prop :=
  ∃ (r b : Color) (u : Vertex m) (A B : List (Vertex m)),
    r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ (u :: (A ++ B)).Nodup ∧ (u :: (A ++ B)) ⊆ S ∧
    A.length = k ∧ B.length = k+1 ∧ Clique c r (u :: A) ∧ Clique c r B ∧
    ∀ i ∈ A, ∀ j ∈ B, c.color i j = b

/-- Every vertex of V sees every distinct member of A in red. -/
def Sees (c : Coloring m) (r : Color) (V A : List (Vertex m)) : Prop :=
  ∀ x ∈ V, ∀ a ∈ A, x ≠ a → c.color x a = r

private theorem lengthErase (A : List (Vertex m)) (x : Vertex m) :
    A.length ≤ (A.erase x).length + 1 := by
  by_cases h : x ∈ A
  · rw [List.length_erase_of_mem h]; omega
  · simp [List.erase_of_not_mem h]

/-- In a part complete to a red core, join two prescribed vertices by a
path of exactly q vertices, using only core vertices in its interior. -/
theorem corePath {q : Nat}
    (lo : 3 ≤ q) (hi : q ≤ A.length) (nd : A.Nodup) (sub : A ⊆ V)
    (sees : Sees c r V A) (hx : x ∈ V) (hy : y ∈ V) (ne : x ≠ y) :
    ∃ P : List (Vertex m), P.Nodup ∧ P ⊆ V ∧ P.length = q ∧
      P.head? = some x ∧ P.getLast? = some y ∧
      P.IsChain (fun a z => c.color a z = r) := by
  let L := ((A.erase x).erase y).take (q-2)
  have len : L.length = q-2 := by
    have h1 := lengthErase A x
    have h2 := lengthErase (A.erase x) y
    simp only [L,List.length_take]
    omega
  have d : L.Nodup := ((nd.erase x).erase y).sublist (List.take_sublist _ _)
  have sm : L ⊆ A :=
    fun _ h => List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_take h))
  have nx : x ∉ L :=
    fun h => nd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_take h))
  have ny : y ∉ L :=
    fun h => (nd.erase x).not_mem_erase (List.mem_of_mem_take h)
  have dl := List.nodup_cons.mpr ⟨nx,d⟩
  have df : ((x :: L) ++ [y]).Nodup := by
    refine List.nodup_append.mpr ⟨dl,by simp,?_⟩
    intro a ha z hz
    obtain rfl := List.mem_singleton.mp hz
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ne
    · exact fun e => ny (e ▸ ha)
  have sl : x :: L ⊆ V := by
    intro a ha
    exact (List.mem_cons.mp ha).elim (fun e => e ▸ hx) (fun h => sub (sm h))
  have path : (x :: L).IsChain (fun a z => c.color a z = r) := by
    apply List.Pairwise.isChain
    rw [List.pairwise_cons]
    exact ⟨fun a ha => sees x hx a (sm ha) (fun e => nx (e.symm ▸ ha)),
      d.pairwise_of_forall_ne (fun a ha z hz => sees a (sub (sm ha)) z (sm hz))⟩
  refine ⟨(x :: L) ++ [y],df,List.append_subset.mpr ⟨sl,by simpa⟩,
    by simp only [List.length_append,List.length_cons,List.length_nil]; omega,
    by simp,List.getLast?_concat, List.isChain_append.mpr ⟨path,by simp,?_⟩⟩
  have nl : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have ml := List.getLast_mem nl
  have e := (c.symmetric (L.getLast nl) y).trans
    (sees y hy _ (sm ml) (fun h => ny (h.symm ▸ ml)))
  simpa [List.getLast?_eq_some_getLast (show x :: L ≠ [] by simp),List.getLast_cons nl]
    using e

/-- Two vertex-disjoint red edges between the parts close a cycle
via paths with k and k+1 vertices. -/
theorem independentCrossings (hk : 3 ≤ k)
    (da : A.Nodup) (db : B.Nodup)
    (sa : k ≤ A.length) (sb : k+1 ≤ B.length)
    (va : A ⊆ V) (wb : B ⊆ W) (sep : ∀ i ∈ V, ∀ j ∈ W, i ≠ j)
    (ra : Sees c r V A) (rb : Sees c r W B)
    (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ W) (ht : t ∈ W)
    (ne : x ≠ y) (ne' : z ≠ t)
    (xz : c.color x z = r) (yt : c.color y t = r) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨P,dp,pv,lp,hp,tp,cp⟩ := corePath hk sa da va ra hx hy ne
  obtain ⟨Q,dq,qw,lq,hq,tq,cq⟩ := corePath (by omega) sb db wb rb ht hz ne'.symm
  have nd := List.nodup_append.mpr
    ⟨dp,dq,fun i hi j hj => sep i (pv hi) j (qw hj)⟩
  have len : (P ++ Q).length = 2*k+1 := by rw [List.length_append,lp,lq]; omega
  have chain : (P ++ Q).IsChain (fun a z => c.color a z = r) :=
    List.isChain_append.mpr ⟨cp,cq,by simpa [tp,hq] using yt⟩
  have pn : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have qn : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have cl : Clique c r [x,z] := by
    intro a ha u hu h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hu
    rcases ha with rfl|rfl <;> rcases hu with rfl|rfl
    · contradiction
    · exact xz
    · exact (c.symmetric _ _).trans xz
    · contradiction
  rw [List.head?_eq_some_head pn,Option.some.injEq] at hp
  rw [List.getLast?_eq_some_getLast qn,Option.some.injEq] at tq
  rw [←len]
  exact closeChunk cl nd (by omega)
    ⟨by simp [pn],by rw [List.head_append_of_ne_nil pn,hp]; simp,
      by rw [List.getLast_append_of_ne_nil _ qn,tq]; simp,chain⟩

/-- Assign all vertices missing blue to A to V, ignoring diagonals. The
extra seed vertex goes into V, ensuring both parts have size at least k+1. -/
theorem growParts (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (free : Free c g S) (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (unlike : r ≠ b)
    (nd : (u :: (A ++ B)).Nodup) (sub : (u :: (A ++ B)) ⊆ S)
    (sa : A.length = k) (sb : B.length = k+1)
    (ca : Clique c r (u :: A)) (cb : Clique c r B)
    (join : ∀ i ∈ A, ∀ j ∈ B, c.color i j = b) :
    ∃ V W : List (Vertex m), S.Perm (V ++ W) ∧ A ⊆ V ∧ B ⊆ W ∧
      k+1 ≤ V.length ∧ k+1 ≤ W.length ∧ Sees c r V A ∧ Sees c r W B := by
  classical
  have da : (u :: A).Nodup := by
    rw [← List.cons_append,List.nodup_append] at nd
    exact nd.1
  rw [List.nodup_cons,List.nodup_append] at nd
  let blueA := fun x => ∃ a ∈ A, x ≠ a ∧ c.color x a = b
  let p := fun x => decide (¬blueA x)
  let V := S.filter p
  let W := S.filter (fun x => !p x)
  have v (x) : x ∈ V ↔ x ∈ S ∧ ¬blueA x := by simp [V,p]
  have w (x) : x ∈ W ↔ x ∈ S ∧ blueA x := by simp [W,p]
  have va : u :: A ⊆ V := by
    intro x hx
    refine (v x).mpr ⟨sub ?_,?_⟩
    · rw [← List.cons_append]; exact List.mem_append_left _ hx
    · rintro ⟨a,ha,ne,blue⟩
      exact unlike ((ca _ hx _ (List.mem_cons_of_mem _ ha) ne).symm.trans blue)
  have wb : B ⊆ W := by
    intro x hx
    have pos : 0 < A.length := by omega
    have h0 := List.getElem_mem pos
    refine (w x).mpr ⟨sub (List.mem_cons_of_mem _ (List.mem_append_right _ hx)),?_⟩
    exact ⟨_,h0,(nd.2.2.2 _ h0 _ hx).symm,(c.symmetric _ _).trans (join _ h0 _ hx)⟩
  have aV : A ⊆ V := fun _ h => va (List.mem_cons_of_mem _ h)
  have lv := da.length_le_of_subset va
  have lw := nd.2.2.1.length_le_of_subset wb
  rw [List.length_cons] at lv
  refine ⟨V,W,(List.filter_append_perm p S).symm,aV,wb,by omega,by omega,?_,?_⟩
  · intro i hi j hj ne
    obtain ⟨si,miss⟩ := (v i).mp hi
    rcases palette (c.color i j) with h|h|h
    · exact h
    · exact False.elim (miss ⟨j,hj,ne,h⟩)
    · exact False.elim (free _ si _ ((v _).mp (aV hj)).1 ne h)
  · intro i hi j hj ne
    obtain ⟨si,blue⟩ := (w i).mp hi
    by_cases ib : i ∈ B
    · exact cb _ ib _ hj ne
    have ia : i ∉ A := fun h => ((v _).mp (aV h)).2 blue
    rcases palette (c.color i j) with h|h|h
    · exact h
    · obtain ⟨a,ha,_,e⟩ := blue
      exact False.elim (avoid (bothBlue hk nd.2.1 nd.2.2.1 (by omega) (by omega)
        (fun s hs t ht => ⟨nd.2.2.2 _ hs _ ht,join _ hs _ ht⟩)
        ia ib ⟨a,ha,e⟩ ⟨j,hj,h⟩))
    · exact False.elim (free _ si _ ((w _).mp (wb hj)).1 ne h)

/-- Any nonempty bipartite relation with matching number at most one
has a common endpoint. For an empty relation either nonempty side works. -/
theorem crossingStar (pos : 0 < V.length)
    (meet : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ W, ∀ t ∈ W,
      c.color x z = r → c.color y t = r → x = y ∨ z = t) :
    (∃ u ∈ V, ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → i = u) ∨
    (∃ u ∈ W, ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → j = u) := by
  by_cases e : ∃ x ∈ V, ∃ z ∈ W, c.color x z = r
  · obtain ⟨x,hx,z,hz,xz⟩ := e
    by_cases h : ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → i = x
    · exact .inl ⟨x,hx,h⟩
    push Not at h
    obtain ⟨y,hy,t,ht,yt,ne⟩ := h
    have tz := (meet y hy x hx t ht z hz yt xz).resolve_left ne
    subst t
    refine .inr ⟨z,hz,?_⟩
    intro i hi j hj ij
    rcases meet i hi x hx j hj z hz ij xz with e|e
    · subst i
      exact (meet x hx y hy j hj z hz ij yt).resolve_left ne.symm
    · exact e
  · exact .inl ⟨V[0],List.getElem_mem pos,
      fun i hi j hj h => False.elim (e ⟨i,hi,j,hj,h⟩)⟩

/-- If the join is blue then the larger side cannot contain a single
blue edge: the two endpoints close an alternating blue cycle. -/
theorem completeJoinClique (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (free : Free c g V) (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (nd : (V ++ W).Nodup) (lv : k+1 ≤ V.length) (lw : k ≤ W.length)
    (cross : ∀ i ∈ V, ∀ j ∈ W, c.color i j = b) :
    Clique c r V := by
  obtain ⟨dv,dw,sep⟩ := List.nodup_append.mp nd
  intro x hx y hy ne
  rcases palette (c.color x y) with h|h|h
  · exact h
  · let L := (V.erase x).erase y
    have d : L.Nodup := (dv.erase x).erase y
    have sub : L ⊆ V := fun _ hz => List.mem_of_mem_erase (List.mem_of_mem_erase hz)
    have len : k-1 ≤ L.length := by
      have h1 := lengthErase V x
      have h2 := lengthErase (V.erase x) y
      unfold L
      omega
    have h0 : 0 < W.length := by omega
    have h1 : 1 < W.length := by omega
    have m0 := List.getElem_mem h0
    have m1 := List.getElem_mem h1
    have neq : W[0] ≠ W[1] := fun e => Nat.zero_ne_one ((List.getElem_inj dw).mp e)
    refine False.elim (avoid (equalityObstruction hk d dw len lw
      (fun i hi j hj => ⟨sep i (sub hi) j hj,cross _ (sub hi) _ hj⟩) ?_
      (fun j hj => ⟨(sep _ hx _ hj).symm,(sep _ hy _ hj).symm⟩)
      ne h m0 m1 neq (cross _ hy _ m0) ((c.symmetric _ _).trans (cross _ hx _ m1))))
    intro i hi
    exact ⟨fun e => dv.not_mem_erase (List.mem_of_mem_erase (e ▸ hi)),
      fun e => (dv.erase x).not_mem_erase (e ▸ hi)⟩
  · exact False.elim (free _ hx _ hy ne h)

private theorem removeCenter (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (free : Free c g S) (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (rg : r ≠ g) (bg : b ≠ g) (rb : r ≠ b)
    (nd : S.Nodup) (size : 3*k+2 ≤ S.length) (p : S.Perm (V ++ W))
    (lv : k+1 ≤ V.length) (lw : k+1 ≤ W.length)
    (hu : u ∈ V) (star : ∀ i ∈ V, ∀ j ∈ W, c.color i j = r → i = u) :
    SideSplit c g S := by
  let U := V.erase u
  have order : S.Perm (u :: (U ++ W)) := p.trans ((List.perm_cons_erase hu).append_right W)
  have duw := (List.nodup_cons.mp (order.nodup nd)).2
  have ndv := (List.nodup_append.mp (p.nodup nd)).1
  have sep := (List.nodup_append.mp duw).2.2
  have us : U ⊆ S := fun _ h => order.mem_iff.mpr
    (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have ws : W ⊆ S := fun _ h => p.mem_iff.mpr (List.mem_append_right _ h)
  have cross : ∀ i ∈ U, ∀ j ∈ W, c.color i j = b := by
    intro i hi j hj
    rcases palette (c.color i j) with h|h|h
    · have e := star i (List.mem_of_mem_erase hi) j hj h
      exact False.elim (ndv.not_mem_erase (e ▸ hi))
    · exact h
    · exact False.elim (free _ (us hi) _ (ws hj) (sep _ hi _ hj) h)
  have lu : k ≤ U.length := by unfold U; rw [List.length_erase_of_mem hu]; omega
  have clw := completeJoinClique hk avoid
    (fun i hi j hj => free i (ws hi) j (ws hj)) palette
    (List.perm_append_comm.nodup duw) lw lu
    (fun j hj i hi => (c.symmetric _ _).trans (cross _ hi _ hj))
  have bound : W.length ≤ 2*k := by
    by_contra! h
    exact avoid (cliqueCycle clw (List.nodup_append.mp duw).2.1 (by omega) h)
  have len := order.length_eq
  rw [List.length_cons,List.length_append] at len
  have clu := completeJoinClique hk avoid
    (fun i hi j hj => free i (us hi) j (us hj)) palette duw (by omega) (by omega) cross
  exact ⟨r,b,u,U,W,rg,bg,rb,order,clu,clw,cross⟩

/-- The whole expansion from the parity-clique seed, with no upper
bound on side order and no hypothesis on colours outside the side. -/
theorem expandSeed (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S) (size : 3*k+2 ≤ S.length)
    (seed : Seed c g k S) : SideSplit c g S := by
  obtain ⟨r,b,u,A,B,rg,bg,rb,d,sub,sa,sb,ca,cb,join⟩ := seed
  have palette : ∀ e : Color, e = r ∨ e = b ∨ e = g := by
    have all : ∀ x y z : Color, x ≠ z → y ≠ z → x ≠ y →
        ∀ e : Color, e = x ∨ e = y ∨ e = z := by decide
    exact all r b g rg bg rb
  obtain ⟨V,W,p,va,wb,lv,lw,ra,rw⟩ :=
    growParts (by omega : 2 ≤ k) avoid free palette rb d sub sa sb ca cb join
  have sep := (List.nodup_append.mp (p.nodup nd)).2.2
  rw [List.nodup_cons,List.nodup_append] at d
  have meet : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ W, ∀ t ∈ W,
      c.color x z = r → c.color y t = r → x = y ∨ z = t := by
    intro x hx y hy z hz t ht xz yt
    by_contra! bad
    exact avoid (independentCrossings hk d.2.1 d.2.2.1
      (by omega) (by omega) va wb sep ra rw hx hy hz ht bad.1 bad.2 xz yt)
  rcases crossingStar (by omega) meet with ⟨v,hv,h⟩|⟨v,hv,h⟩
  · exact removeCenter (by omega) avoid free palette rg bg rb nd size p lv lw hv h
  · exact removeCenter (by omega) avoid free palette rg bg rb nd size
      (p.trans List.perm_append_comm) lw lv hv
      (fun i hi j hj e => h j hj i hi ((c.symmetric _ _).trans e))

theorem sideLawOfSeed (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (h : ∀ S : List (Vertex m), S.Nodup → Free c g S →
      3*k+2 ≤ S.length → S.length ≤ 4*k+1 → Seed c g k S) :
    SideLaw c g k :=
  fun S nd free size bound => expandSeed hk avoid nd free size (h S nd free size bound)

#print axioms Erdos556.Repair.corePath
#print axioms Erdos556.Repair.independentCrossings
#print axioms Erdos556.Repair.growParts
#print axioms Erdos556.Repair.crossingStar
#print axioms Erdos556.Repair.completeJoinClique
#print axioms Erdos556.Repair.expandSeed
#print axioms Erdos556.Repair.sideLawOfSeed
end Erdos556.Repair
