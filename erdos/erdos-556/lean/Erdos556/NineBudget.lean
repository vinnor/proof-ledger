import Erdos556.Nine
import Erdos556.OddTwoColourRamsey

/-! Supplement H: whole-graph edge budgets when the core has 24 vertices. -/
namespace Erdos556.Nine

open Core Repair

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
variable {x y z a : Vertex 33} {X Y W T : List (Vertex 33)}

/-- At most two specified outsiders have fewer than three contacts to
any given free 14-set. -/
theorem sparse14 (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (nd : (X ++ T).Nodup) (sz : T.length = 14) (ft : Free c g T)
    (low : ∀ x ∈ X, contacts c x g T ≤ 2) : X.length ≤ 2 := by
  have cap := sideCapacity (by decide : 2 ≤ 4) avoid nd
    (sideBound (by decide) avoid law (List.nodup_append.mp nd).2.1 ft).2
  have full : X.countP (demand c g 4 T) = X.length := by
    apply List.countP_eq_length.mpr
    intro i hi
    have u := low i hi
    simp only [demand,decide_eq_true_eq,sz]
    omega
  omega

private theorem except14 (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (nx : X.Nodup) (nt : T.Nodup) (sz : T.length = 14) (ft : Free c g T)
    (out : ∀ x ∈ X, x ∉ W → x ∉ T)
    (low : ∀ x ∈ X, x ∉ W → contacts c x g T ≤ 2) :
    X.length ≤ W.length + 2 := by
  let p := fun i => decide (i ∈ W)
  let U := X.filter (fun i => !p i)
  have sub : ∀ i ∈ U, i ∈ X ∧ i ∉ W := by
    intro i hi
    simpa [U,p] using hi
  have sep : (U ++ T).Nodup := by
    refine List.nodup_append.mpr ⟨nx.filter _,nt,?_⟩
    intro i hi j hj e
    exact out i (sub i hi).1 (sub i hi).2 (e.symm ▸ hj)
  have cap := sparse14 avoid law sep sz ft (fun i hi => low i (sub i hi).1 (sub i hi).2)
  have inside : X.filter p ⊆ W :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have bd := (nx.filter p).length_le_of_subset inside
  have eq : (X.filter p).length + U.length = X.length := by
    simpa only [List.length_append] using (List.filter_append_perm p X).length_eq
  omega

private theorem prependFree (f : Free c g T) (miss : ∀ y ∈ T, c.color x y ≠ g) :
    Free c g (x :: T) := by
  intro i hi j hj e
  rcases List.mem_cons.mp hi with a|hi' <;> rcases List.mem_cons.mp hj with b|hj'
  · exact False.elim (e (a.trans b.symm))
  · rw [a]; exact miss _ hj'
  · rw [b,c.symmetric]; exact miss _ hi'
  · exact f _ hi' _ hj' e

/-- The asymmetric case, with all nine outsiders seeing the 13-shore
and missing the 11-shore. -/
structure Long (c : Coloring 33) (g : Color) (L R : Mask 33) (X : List (Vertex 33)) : Prop where
  avoid : ¬ HasMonoCycle c 9
  law : SideLaw c g 4
  nx : X.Nodup
  sz : X.length = 9
  fl : Free c g (verts L)
  fr : Free c g (verts R)
  l : size L = 13
  r : size R = 11
  disL : ∀ x ∈ X, x ∉ verts L
  disR : ∀ x ∈ X, x ∉ verts R
  hit : ∀ x ∈ X, ∃ a ∈ verts L, c.color x a = g
  miss : ∀ x ∈ X, Miss c g x R
  separate : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    ∀ a ∈ verts L, ∀ d ∈ verts L, a ≠ d →
      c.color x a = g → c.color y d = g → c.color x y ≠ g

namespace Long

private theorem triple (h : Long c g L R X)
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (p : c.color x y ≠ g) (q : c.color x z ≠ g) (t : c.color y z ≠ g) :
    ∃ i ∈ X, i ∉ [x,y,z] ∧ c.color i x = g ∧ c.color i y = g ∧ c.color i z = g := by
  let T := x :: y :: z :: verts R
  have d : T.Nodup := by
    simp only [T,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨xy,xz,h.disR _ hx⟩,⟨yz,h.disR _ hy⟩,h.disR _ hz,distinctVerts _⟩
  have f : Free c g T :=
    prependFree (prependFree (prependFree h.fr (h.miss _ hz))
      (List.forall_mem_cons.mpr ⟨t,h.miss _ hy⟩))
      (List.forall_mem_cons.mpr ⟨p,List.forall_mem_cons.mpr ⟨q,h.miss _ hx⟩⟩)
  by_contra! bad
  have bound : X.length ≤ [x,y,z].length + 2 := by
    refine except14 h.avoid h.law h.nx d (by simp [T,h.r]) f ?_ ?_
    · intro i hi ni
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ni
      intro m; simp [T,ni.1,ni.2.1,ni.2.2,h.disR _ hi] at m
    · intro i hi ni
      have no := bad i hi ni
      have m : contacts c i g (verts R) = 0 :=
        List.countP_eq_zero.mpr fun j hj e => h.miss i hi j hj (of_decide_eq_true e)
      unfold contacts at m
      simp only [T,contacts,List.countP_cons,m,decide_eq_true_eq]
      split_ifs <;> first | omega | solve_by_elim
  have := h.sz
  simp at bound
  omega

private theorem commonAnchor (h : Long c g L R X)
    (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y)
    (edge : c.color x y = g) {a d : Vertex 33}
    (ha : a ∈ verts L) (hd : d ∈ verts L)
    (xa : c.color x a = g) (yd : c.color y d = g) : a = d :=
  by_contra fun n => h.separate x hx y hy ne a ha d hd n xa yd edge

/-- An isolated outsider forces the other eight to form a clique by
the 14-set test; their shared anchor then closes a C9. -/
theorem neighbor (h : Long c g L R X) (hx : x ∈ X) :
    ∃ y ∈ X, x ≠ y ∧ c.color x y = g := by
  by_contra! bad
  let U := X.erase x
  have n : U.Nodup := h.nx.erase x
  have len : U.length = 8 := by simp [U,List.length_erase_of_mem hx,h.sz]
  have sub : U ⊆ X := List.erase_subset
  have dif : ∀ y ∈ U, x ≠ y := fun y hy eq => h.nx.not_mem_erase (eq.symm ▸ hy)
  have cl : Clique c g U := by
    intro y hy z hz ne
    by_contra no
    obtain ⟨i,hi,di,e,_⟩ := h.triple hx (sub hy) (sub hz) (dif _ hy) (dif _ hz) ne
      (bad y (sub hy) (dif _ hy)) (bad z (sub hz) (dif _ hz)) no
    exact bad i hi (fun eq => di (by simp [eq])) ((c.symmetric _ _).trans e)
  obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (show 0 < U.length by omega)
  obtain ⟨a,ha,ya⟩ := h.hit _ (sub hy)
  have all : ∀ z ∈ U, c.color z a = g := by
    intro z hz
    by_cases e : y = z
    · exact e ▸ ya
    obtain ⟨d,hd,zd⟩ := h.hit _ (sub hz)
    have ad := h.commonAnchor (sub hy) (sub hz) e (cl y hy z hz e) ha hd ya zd
    exact ad.symm ▸ zd
  have na : a ∉ U := fun m => h.disL _ (sub m) ha
  have ca : Clique c g (a :: U) := by
    intro i hi j hj ne
    rcases List.mem_cons.mp hi with rfl|hi' <;> rcases List.mem_cons.mp hj with rfl|hj'
    · contradiction
    · rw [c.symmetric]; exact all _ hj'
    · exact all _ hi'
    · exact cl _ hi' _ hj' ne
  exact h.avoid (cliqueCycle ca (List.nodup_cons.mpr ⟨na,n⟩) (by decide)
    (by rw [List.length_cons,len]))

theorem uniqueContact (h : Long c g L R X) (hx : x ∈ X)
    {a d : Vertex 33} (ha : a ∈ verts L) (hd : d ∈ verts L)
    (xa : c.color x a = g) (xd : c.color x d = g) : a = d := by
  obtain ⟨y,hy,ne,e⟩ := h.neighbor hx
  obtain ⟨t,ht,yt⟩ := h.hit _ hy
  exact (h.commonAnchor hx hy ne e ha ht xa yt).trans
    (h.commonAnchor hx hy ne e hd ht xd yt).symm

theorem priceOne (h : Long c g L R X) (hx : x ∈ X) : contacts c x g (verts L) = 1 := by
  obtain ⟨a,ha,e⟩ := h.hit _ hx
  let p := fun i => decide (c.color x i = g)
  have singleton : ((verts L).filter p).Perm [a] := by
    apply (List.perm_ext_iff_of_nodup ((distinctVerts L).filter p) (by simp)).mpr
    intro i
    rw [List.mem_filter,List.mem_singleton]
    exact ⟨fun t => h.uniqueContact hx t.1 ha (of_decide_eq_true t.2) e,
      by intro eq; subst i; simp [p,ha,e]⟩
  rw [contacts,List.countP_eq_length_filter]
  exact singleton.length_eq

/-- Distinct outsiders with the same anchor are adjacent. Otherwise
substitute them for the anchor in the long shore. -/
theorem sameAnchor (h : Long c g L R X) (hx : x ∈ X) (hy : y ∈ X)
    (ne : x ≠ y) (ha : a ∈ verts L) (xa : c.color x a = g)
    (ya : c.color y a = g) : c.color x y = g := by
  by_contra bad
  let U := (verts L).erase a
  let T := x :: y :: U
  have u : U ⊆ verts L := List.erase_subset
  have nx : x ∉ U := fun m => h.disL _ hx (u m)
  have ny : y ∉ U := fun m => h.disL _ hy (u m)
  have miss : ∀ i ∈ X, c.color i a = g → ∀ z ∈ U, c.color i z ≠ g := by
    intro i hi e z hz t
    have eq := h.uniqueContact hi ha (u hz) e t
    exact (distinctVerts L).not_mem_erase (eq.symm ▸ hz)
  have nt : T.Nodup := List.nodup_cons.mpr ⟨by simp [ne,nx],
    List.nodup_cons.mpr ⟨ny,(distinctVerts L).erase a⟩⟩
  have fu : Free c g U := fun i hi j hj => h.fl _ (u hi) _ (u hj)
  have ft : Free c g T :=
    prependFree (prependFree fu (miss _ hy ya))
      (List.forall_mem_cons.mpr ⟨bad,miss _ hx xa⟩)
  have sz : T.length = 14 := by simp [T,U,List.length_erase_of_mem ha,h.l]
  have bound : X.length ≤ [x,y].length + 2 := by
    refine except14 h.avoid h.law h.nx nt sz ft ?_ ?_
    · intro i hi ni
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ni
      intro mem
      have no : i ∉ U := fun m => h.disL _ hi (u m)
      simp [T,ni.1,ni.2,no] at mem
    · intro i hi ni
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ni
      by_cases t : c.color i a = g
      · have z : contacts c i g U = 0 :=
          List.countP_eq_zero.mpr (fun j hj e => miss _ hi t _ hj (of_decide_eq_true e))
        unfold contacts at z
        simp only [T,contacts,List.countP_cons,z]
        split_ifs <;> omega
      · obtain ⟨d,hd,e⟩ := h.hit _ hi
        have dif : d ≠ a := fun eq => t (eq ▸ e)
        have ix := h.separate _ hi _ hx ni.1 _ hd _ ha dif e xa
        have iy := h.separate _ hi _ hy ni.2 _ hd _ ha dif e ya
        have p := h.priceOne hi
        unfold contacts at p
        simp [T,U,contacts,ix,iy,t,List.countP_erase,p]
  have := h.sz
  simp at bound
  omega

/-- There are at most two distinct anchors. Each additional vertex
would need to be adjacent to all three representatives, which would
force them to share its anchor. -/
theorem twoClasses (h : Long c g L R X)
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (p : c.color x y ≠ g) (q : c.color x z ≠ g) : c.color y z = g := by
  by_contra t
  obtain ⟨i,hi,no,ix,iy,_⟩ := h.triple hx hy hz xy xz yz p q t
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
  obtain ⟨a,ha,e⟩ := h.hit _ hi
  obtain ⟨d,hd,j⟩ := h.hit _ hx
  obtain ⟨b,hb,l⟩ := h.hit _ hy
  have ad := h.commonAnchor hi hx no.1 ix ha hd e j
  have ab := h.commonAnchor hi hy no.2.1 iy ha hb e l
  exact p (h.sameAnchor hx hy xy ha (ad.symm ▸ j) (ab.symm ▸ l))

private theorem smallClass (h : Long c g L R X) (sub : Y ⊆ X)
    (nd : Y.Nodup) (cl : Clique c g Y) : Y.length ≤ 7 := by
  by_contra! big
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (show 0 < Y.length by omega)
  obtain ⟨a,ha,e⟩ := h.hit _ (sub hi)
  have all : ∀ y ∈ Y, c.color y a = g := by
    intro y hy
    by_cases n : i = y
    · exact n ▸ e
    obtain ⟨d,hd,t⟩ := h.hit _ (sub hy)
    have eq := h.commonAnchor (sub hi) (sub hy) n (cl i hi y hy n) ha hd e t
    exact eq.symm ▸ t
  have no : a ∉ Y := fun m => h.disL _ (sub m) ha
  have ca : Clique c g (a :: Y) := by
    intro i hi j hj ne
    rcases List.mem_cons.mp hi with rfl|hi' <;> rcases List.mem_cons.mp hj with rfl|hj'
    · contradiction
    · rw [c.symmetric]; exact all _ hj'
    · exact all _ hi'
    · exact cl _ hi' _ hj' ne
  exact h.avoid (cliqueCycle ca (List.nodup_cons.mpr ⟨no,nd⟩)
    (by decide) (by rw [List.length_cons]; omega))

theorem partition (h : Long c g L R (verts (outside B))) :
    ∃ P Q : Mask 33, Apart P Q ∧ join P Q = outside B ∧
      size P ≤ 7 ∧ size Q ≤ 7 ∧ cut c g P Q = 0 := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos
    (show 0 < (verts (outside B)).length by rw [h.sz]; decide)
  obtain ⟨a,ha,e⟩ := h.hit _ hi
  let P : Mask 33 := fun x => outside B x && decide (c.color x a = g)
  let Q : Mask 33 := fun x => outside B x && !decide (c.color x a = g)
  have pm (j) : j ∈ verts P ↔ j ∈ verts (outside B) ∧ c.color j a = g := by simp [P]
  have qm (j) : j ∈ verts Q ↔ j ∈ verts (outside B) ∧ c.color j a ≠ g := by simp [Q]
  have ap : Apart P Q := by
    intro j hj
    simp [P] at hj
    simp [Q,hj]
  have un : join P Q = outside B := by
    funext j
    by_cases t : c.color j a = g <;> simp [join,P,Q,t]
  have no : ∀ x ∈ verts P, ∀ y ∈ verts Q, c.color x y ≠ g := by
    intro x hx y hy ey
    obtain ⟨sx,ex⟩ := (pm _).mp hx
    obtain ⟨sy,ny⟩ := (qm _).mp hy
    have n : x ≠ y := fun eq => ny (eq ▸ ex)
    obtain ⟨d,hd,dy⟩ := h.hit _ sy
    have eq := h.commonAnchor sx sy n ey ha hd ex dy
    exact ny (eq.symm ▸ dy)
  refine ⟨P,Q,ap,un,?_,?_,?_⟩
  · rw [← verts_length]
    refine h.smallClass (fun _ t => ((pm _).mp t).1) (distinctVerts _) ?_
    intro x hx y hy ne
    obtain ⟨sx,ex⟩ := (pm _).mp hx
    obtain ⟨sy,ey⟩ := (pm _).mp hy
    exact h.sameAnchor sx sy ne ha ex ey
  · rw [← verts_length]
    refine h.smallClass (fun _ t => ((qm _).mp t).1) (distinctVerts _) ?_
    intro x hx y hy ne
    obtain ⟨sx,ex⟩ := (qm _).mp hx
    obtain ⟨sy,ey⟩ := (qm _).mp hy
    have ip := (pm _).mpr ⟨hi,e⟩
    exact h.twoClasses hi sx sy (fun t => ex (t ▸ e)) (fun t => ey (t ▸ e))
      ne (no _ ip _ hx) (no _ ip _ hy)
  · rw [cutProduct c g ap]
    apply List.countP_eq_zero.mpr
    rintro ⟨x,y⟩ hx t
    rw [List.mem_product] at hx
    exact no _ hx.1 _ hx.2 (of_decide_eq_true t)

end Long

/-- Upper bound for the number of edges within any mask. -/
theorem completeCap (c : Coloring 33) (g : Color) (A : Mask 33) :
    2*e c g A + size A ≤ size A * size A := by
  generalize h : size A = n
  induction n generalizing A with
  | zero =>
    have no : Free c g (verts A) := by
      have empty : verts A = [] := List.eq_nil_of_length_eq_zero (by rw [verts_length,h])
      simp [empty,Free]
    rw [freeEdges no]
  | succ n ih =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos
      (show 0 < (verts A).length by rw [verts_length,h]; omega)
    have mem := mem_verts.mp hx
    have ap : Apart (dropOne A x) (one x) := addOne (by simp [dropOne])
    have eq : join (dropOne A x) (one x) = A := by
      funext i
      by_cases t : i = x
      · simp [join,dropOne,one,t,mem]
      · simp [join,dropOne,one,t]
    have len := size_join ap
    rw [eq,h,size_one] at len
    have lower := ih _ (show size (dropOne A x) = n by omega)
    have cap := cutBound c g ap
    rw [size_one,Nat.mul_one] at cap
    have no : Free c g (verts (one x)) := by
      rw [verts_one]
      intro i hi j hj ne
      exact False.elim (ne ((List.mem_singleton.mp hi).trans (List.mem_singleton.mp hj).symm))
    have ed := e_join c g ap
    rw [eq,freeEdges no] at ed
    rw [Nat.succ_mul n (n+1),Nat.mul_succ n n]
    omega

theorem cutSum (c : Coloring 33) (g : Color) (ap : Apart L R) :
    cut c g L R = ((verts L).map (fun x => contacts c x g (verts R))).sum := by
  rw [cutProduct c g ap]
  generalize verts L = U
  induction U with
  | nil => simp
  | cons i U ih =>
    simp [List.product_cons,List.countP_append,List.countP_map,ih,contacts,Function.comp_def]

theorem Long.budget (h : Long c g L R (verts (outside B))) (union : join L R = B) (lr : Apart L R) :
    e c g (outside B) + cut c g (outside B) B ≤ 31 := by
  obtain ⟨P,Q,ap,un,p,q,zero⟩ := h.partition
  have len := h.sz
  rw [verts_length] at len
  have sum := size_join ap
  rw [un,len] at sum
  have ed := e_join c g ap
  rw [un,zero] at ed
  have cp := completeCap c g P
  have cq := completeCap c g Q
  have a : Apart (outside B) B := by simp [Apart,outside]
  have cross := cutSum c g a
  have costs : ∀ x ∈ verts (outside B), contacts c x g (verts B) = 1 := by
    intro x hx
    have price := h.priceOne hx
    have miss : contacts c x g (verts R) = 0 := List.countP_eq_zero.mpr
      (fun y hy e => h.miss _ hx _ hy (of_decide_eq_true e))
    have perm : (verts B).Perm (verts L ++ verts R) := union ▸ verts_join lr
    unfold contacts at *
    rw [perm.countP_eq,List.countP_append,price,miss]
  rw [List.map_congr_left costs] at cross
  simp [len] at cross
  have cases : size P = 2 ∨ size P = 3 ∨ size P = 4 ∨ size P = 5 ∨ size P = 6 ∨ size P = 7 := by omega
  rcases cases with t|t|t|t|t|t <;> rw [t] at cp sum <;>
    have v : size Q = 9-size P := by omega
  all_goals rw [v,t] at cq; omega


theorem decompose (c : Coloring 33) (g : Color) (B : Mask 33) :
    e c g (whole 33) = e c g (outside B) + e c g B + cut c g (outside B) B := by
  have ap : Apart (outside B) B := by simp [Apart,outside]
  have eq : join (outside B) B = whole 33 := by
    funext i
    cases h : B i <;> simp [join,whole,outside,h]
  exact eq ▸ e_join c g ap

private theorem asymmetric (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fl : Free c g (verts L)) (fr : Free c g (verts R))
    (l : size L = 13) (r : size R = 11) (sz : size B = 24)
    (ap : Apart L R) (un : join L R = B)
    (single : ∀ x, B x = false → Miss c g x L ∨ Miss c g x R)
    (all : ∀ x, B x = false → ¬Miss c g x L)
    (same : Same c g B L) :
    e c g (outside B) + cut c g (outside B) B ≤ 31 := by
  have out : ∀ i ∈ verts (outside B), B i = false := by simp [outside]
  have prop : Long c g L R (verts (outside B)) := by
    refine ⟨avoid,law,distinctVerts _,?_,fl,fr,l,r,?_,?_,?_,
      fun i hi => (single i (out i hi)).resolve_left (all i (out i hi)),?_⟩
    · rw [verts_length]
      have := outside_count B
      omega
    · intro i hi t
      have li := mem_verts.mp t
      have bi : B i = true := by rw [←un]; simp [join,li]
      exact Bool.false_ne_true ((out i hi).symm.trans bi)
    · intro i hi t
      have ri := mem_verts.mp t
      have bi : B i = true := by rw [←un]; simp [join,ri]
      exact Bool.false_ne_true ((out i hi).symm.trans bi)
    · intro i hi
      have e := all i (out i hi)
      unfold Miss at e
      push Not at e
      exact e
    · intro i hi j hj n a ha d hd ne
      exact separated avoid same (out i hi) (out j hj) n ha hd ne
  exact prop.budget un ap

/-- The asymmetric (13,11) and (11,13) cases both contradict density.
Thus a strict 24-core in the chosen dense colour must be balanced. -/
theorem Setup.balanced (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (even : Even14 c g) (opp : Opposite c g B L R)
    (left : Same c g B L) (right : Same c g B R) (sz : size B = 24) :
    size L = 12 ∧ size R = 12 := by
  obtain ⟨_,l,r,hl,hr⟩ := h.enhanced avoid even opp left right
  have law := sideLawOfEven (by decide : 3 ≤ 4) avoid even
  have side := fun i hi => oneSide (x := i) avoid opp hi
  have sum := h.split
  have dec := decompose c g B
  have dense := h.dense
  have bd := h.bound
  by_cases t : size L = 13
  · have s : size R = 11 := by omega
    have cap := asymmetric avoid law h.fl h.fr t s sz h.ap h.union side (hl t) left
    rw [t,s] at bd
    omega
  by_cases q : size R = 13
  · have s : size L = 11 := by omega
    have sep : Apart R L := by
      intro i ri
      by_cases l : L i = true
      · exact False.elim (Bool.false_ne_true ((h.ap i l).symm.trans ri))
      · exact Bool.eq_false_iff.mpr l
    have un : join R L = B := by
      rw [← h.union]
      funext i
      simp [join,Bool.or_comm]
    have cap := asymmetric avoid law h.fr h.fl q s sz sep un
      (fun i hi => (side i hi).symm) (hr q) right
    rw [q,s] at bd
    omega
  omega


/-- Five outsiders all missing a 12-shore must already be a clique. -/
theorem missingClique (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fr : Free c g (verts R)) (r : size R = 12) (nx : X.Nodup)
    (out : ∀ i ∈ X, i ∉ verts R) (many : 5 ≤ X.length)
    (miss : ∀ i ∈ X, Miss c g i R) : Clique c g X := by
  intro x hx y hy ne
  by_contra bad
  let T := x :: y :: verts R
  have d : T.Nodup := List.nodup_cons.mpr ⟨by simp only [List.mem_cons,not_or]; exact ⟨ne,out _ hx⟩,
    List.nodup_cons.mpr ⟨out _ hy,distinctVerts _⟩⟩
  have f : Free c g T := prependFree (prependFree fr (miss _ hy))
    (List.forall_mem_cons.mpr ⟨bad,miss _ hx⟩)
  have bound : X.length ≤ [x,y].length + 2 := by
    refine except14 avoid law nx d (by simp [T,r]) f ?_ ?_
    · intro i hi ni
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ni
      intro mem
      simp [T,ni.1,ni.2,out _ hi] at mem
    · intro i hi _
      have z : contacts c i g (verts R) = 0 := List.countP_eq_zero.mpr
        (fun j hj t => miss i hi j hj (of_decide_eq_true t))
      unfold contacts at z
      simp only [T,contacts,List.countP_cons,z]
      split_ifs <;> omega
  simp at bound
  omega

/-- If two outsiders in V have no green edge, the repaired side
test on their union with the missed shore forces five outsiders of
U to have three contacts there. -/
private theorem fiveRich (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fr : Free c g (verts R)) (r : size R = 12)
    (n : (X ++ Y).Nodup) (sz : X.length + Y.length = 9)
    (out : ∀ i ∈ X ++ Y, i ∉ verts R)
    (miss : ∀ i ∈ Y, Miss c g i R) (hx : x ∈ Y) (hy : y ∈ Y)
    (ne : x ≠ y) (bad : c.color x y ≠ g) :
    ∃ H : List (Vertex 33), H.Nodup ∧ H ⊆ X ∧ 5 ≤ H.length ∧
      ∀ i ∈ H, 3 ≤ contacts c i g (x :: y :: verts R) := by
  let T := x :: y :: verts R
  have mx := List.mem_append_right X hx
  have my := List.mem_append_right X hy
  have d : T.Nodup := List.nodup_cons.mpr
    ⟨by simp only [List.mem_cons,not_or]; exact ⟨ne,out _ mx⟩,
      List.nodup_cons.mpr ⟨out _ my,distinctVerts _⟩⟩
  have f : Free c g T := prependFree (prependFree fr (miss _ hy))
    (List.forall_mem_cons.mpr ⟨bad,miss _ hx⟩)
  let p := fun i => decide (3 ≤ contacts c i g T)
  let H := X.filter p
  have sub : H ⊆ X := fun _ h => (List.mem_filter.mp h).1
  refine ⟨H,(List.nodup_append.mp n).1.filter _,sub,?_,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩
  have b : (X ++ Y).length ≤ (x :: y :: H).length + 2 := by
    refine except14 avoid law n d (by simp [T,r]) f ?_ ?_
    · intro i hi ni
      simp only [List.mem_cons,not_or] at ni
      intro mem
      simp [T,ni.1,ni.2.1,out _ hi] at mem
    · intro i hi ni
      rcases List.mem_append.mp hi with xx|yy
      · by_contra! e
        exact ni (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_filter.mpr ⟨xx,decide_eq_true e⟩)))
      · have z : contacts c i g (verts R) = 0 :=
          List.countP_eq_zero.mpr (fun j hj t => miss _ yy _ hj (of_decide_eq_true t))
        unfold contacts at z
        simp only [T,contacts,List.countP_cons,z]
        split_ifs <;> omega
  simp only [List.length_cons,List.length_append] at b
  omega

/-- A useful insertion variant: a sufficiently large supply of
outsiders with at least five contacts to the clique. -/
private theorem insertFive (avoid : ¬ HasMonoCycle c 9)
    (cl : Clique c g X) (d : (Y ++ X).Nodup) (s : 5 ≤ X.length)
    (big : 9 ≤ X.length + Y.length)
    (rich : ∀ i ∈ Y, ∃ H : List (Vertex 33), H.Nodup ∧ H ⊆ X ∧
      5 ≤ H.length ∧ ∀ j ∈ H, c.color i j = g) : False := by
  obtain ⟨dy,dx,sep⟩ := List.nodup_append.mp d
  have u : X.length ≤ 8 := by
    by_contra! t
    exact avoid (cliqueCycle cl dx (by decide) t)
  let W := Y.take (9-X.length)
  have n : (W ++ X).Nodup := List.nodup_append.mpr
    ⟨dy.sublist (List.take_sublist _ _),dx,fun i hi => sep _ (List.mem_of_mem_take hi)⟩
  refine avoid (repairedInsertion (k := 4) (d := 8-X.length) (by decide) (by omega)
    (by simp only [W,List.length_take]; omega) n cl ?_)
  intro i hi
  obtain ⟨H,dh,sh,lh,r⟩ := rich i (List.mem_of_mem_take hi)
  exact ⟨H,dh,sh,by omega,r⟩

/-- Five strong outsiders in one clique share a single anchor on
the missed shore of x,y and must also see both x and y. -/
private theorem anchors (avoid : ¬ HasMonoCycle c 9) (same : Same c g B R)
    (out : ∀ i ∈ X, B i = false) (cl : Clique c g X)
    (n : W.Nodup) (sub : W ⊆ X) (many : 5 ≤ W.length)
    (rich : ∀ i ∈ W, 3 ≤ contacts c i g (x :: y :: verts R)) :
    ∃ a ∈ verts R, ∀ i ∈ W, c.color x i = g ∧ c.color y i = g ∧ c.color a i = g := by
  have hit : ∀ i ∈ W, ∃ a ∈ verts R, c.color i a = g := by
    intro i hi
    have bound := rich _ hi
    have pos : 0 < contacts c i g (verts R) := by
      unfold contacts at *
      simp only [List.countP_cons] at bound
      split_ifs at bound <;> omega
    obtain ⟨a,ha,e⟩ := List.countP_pos_iff.mp pos
    exact ⟨a,ha,of_decide_eq_true e⟩
  have equal : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ∀ a ∈ verts R, ∀ d ∈ verts R,
      c.color i a = g → c.color j d = g → a = d := by
    intro i hi j hj ne a ha d hd e t
    by_contra dif
    exact separated avoid same (out _ (sub hi)) (out _ (sub hj)) ne ha hd dif e t
      (cl _ (sub hi) _ (sub hj) ne)
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (show 0 < W.length by omega)
  obtain ⟨a,ha,e⟩ := hit i hi
  have common : ∀ j ∈ W, c.color j a = g := by
    intro j hj
    by_cases ne : i = j
    · exact ne ▸ e
    obtain ⟨d,hd,t⟩ := hit j hj
    exact (equal _ hi _ hj ne _ ha _ hd e t).symm ▸ t
  refine ⟨a,ha,?_⟩
  intro j hj
  have t : 0 < (W.erase j).length := by rw [List.length_erase_of_mem hj]; omega
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos t
  have zw := List.mem_of_mem_erase hz
  have zj : z ≠ j := fun eq => n.not_mem_erase (eq ▸ hz)
  let p := fun v => decide (c.color j v = g)
  have s : (verts R).filter p ⊆ [a] := by
    intro v hv
    obtain ⟨mv,jv⟩ := List.mem_filter.mp hv
    exact List.mem_singleton.mpr (equal _ zw _ hj zj _ ha _ mv (common _ zw)
      (of_decide_eq_true jv)).symm
  have u : contacts c j g (verts R) ≤ 1 := by
    rw [contacts,List.countP_eq_length_filter]
    exact ((distinctVerts R).filter p).length_le_of_subset s
  have t := rich j hj
  unfold contacts at u t
  simp only [List.countP_cons,decide_eq_true_eq] at t
  rw [c.symmetric x j,c.symmetric y j,c.symmetric a j]
  split_ifs at t <;> first | omega | exact ⟨by assumption,by assumption,common j hj⟩

private def Rich (c : Coloring 33) (g : Color) (X : List (Vertex 33)) (i : Vertex 33) :=
  ∃ H : List (Vertex 33), H.Nodup ∧ H ⊆ X ∧ 5 ≤ H.length ∧ ∀ j ∈ H, c.color i j = g

private theorem completeRich (sz : X.length = 5) (r : Rich c g X x) :
    ∀ i ∈ X, c.color x i = g := by
  obtain ⟨H,d,s,l,t⟩ := r
  intro i hi
  by_cases m : i ∈ H
  · exact t i m
  · have sub : i :: H ⊆ X := by
      intro j hj
      rcases List.mem_cons.mp hj with e|u
      · exact e.symm ▸ hi
      · exact s u
    have h := (List.nodup_cons.mpr ⟨m,d⟩).length_le_of_subset sub
    rw [List.length_cons] at h
    omega

private theorem pathFour (avoid : ¬ HasMonoCycle c 9)
    (n : (X ++ Y).Nodup) (sz : X.length = 5) (sy : Y.length = 4)
    (cl : Clique c g X) (hx : x ∈ Y) (hy : y ∈ Y) (ne : x ≠ y)
    (rx : Rich c g X x) (ry : Rich c g X y)
    (all : ∀ z ∈ Y, z ≠ x → z ≠ y → ∀ i ∈ Y, z ≠ i → c.color z i = g) :
    False := by
  obtain ⟨nx,ny,sep⟩ := List.nodup_append.mp n
  have hy' : y ∈ Y.erase x := (List.mem_erase_of_ne ne.symm).mpr hy
  have eq : ((Y.erase x).erase y).length = 2 := by
    rw [List.length_erase_of_mem hy',List.length_erase_of_mem hx,sy]
  obtain ⟨z,w,e⟩ : ∃ z w, (Y.erase x).erase y = [z,w] := by
    generalize (Y.erase x).erase y = L at *
    cases L with
    | nil => simp at eq
    | cons z L =>
      cases L with
      | nil => simp at eq
      | cons w L =>
        simp at eq
        exact ⟨z,w,by simp [eq]⟩
  have p : Y.Perm [x,y,z,w] := by
    have t := (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x)
    rwa [e] at t
  have d := p.nodup ny
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at d
  have hz : z ∈ Y := p.mem_iff.mpr (by simp)
  have hw : w ∈ Y := p.mem_iff.mpr (by simp)
  have az := all z hz (Ne.symm d.1.2.1) (Ne.symm d.2.1.1)
  have aw := all w hw (Ne.symm d.1.2.2) (Ne.symm d.2.1.2)
  let C : Mask 33 := fun i => decide (i ∈ X)
  have nc : X ≠ [] := List.ne_nil_of_length_pos (by omega)
  have path : PathOn c g C (X.head nc) (X.getLast nc) 5 :=
    ⟨X,nx,fun _ h => mem_verts.mpr (decide_eq_true h),sz,
      List.head?_eq_some_head nc,List.getLast?_eq_some_getLast nc,
      (nx.pairwise_of_forall_ne cl).isChain⟩
  have sub : [x,z,w,y] ⊆ Y := by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> assumption
  have chain : [x,z,w,y].IsChain (fun i j => c.color i j = g) := by
    simp only [List.isChain_cons_cons]
    exact ⟨(c.symmetric _ _).trans (az _ hx (Ne.symm d.1.2.1)),
      az _ hw d.2.2.1,aw _ hy (Ne.symm d.2.1.2),by simp⟩
  apply avoid
  refine closeEar (W := [x,z,w,y]) (x := x) (y := y) path ?_ ?_ rfl rfl rfl chain
    ((c.symmetric _ _).trans (completeRich sz rx _ (List.getLast_mem nc)))
    (completeRich sz ry _ (List.head_mem nc))
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨⟨d.1.2.1,d.1.2.2,ne⟩,⟨d.2.2.1,(Ne.symm d.2.1.1)⟩,(Ne.symm d.2.1.2),by simp⟩
  · intro i hi
    exact decide_eq_false (fun m => sep i m i (sub hi) rfl)

theorem secondClique (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fr : Free c g (verts R)) (r : size R = 12)
    (n : (X ++ Y).Nodup) (sz : X.length + Y.length = 9)
    (out : ∀ i ∈ X ++ Y, i ∉ verts R)
    (miss : ∀ i ∈ Y, Miss c g i R)
    (same : Same c g B R) (ox : ∀ i ∈ X, B i = false)
    (cl : Clique c g X) (big : 5 ≤ X.length) :
    Clique c g Y := by
  obtain ⟨nx,_,sep⟩ := List.nodup_append.mp n
  have rich : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → c.color x y ≠ g →
      Rich c g X x ∧ Rich c g X y ∧ ∃ a ∈ verts R, Rich c g X a := by
    intro x hx y hy ne bad
    obtain ⟨H,d,s,l,t⟩ := fiveRich avoid law fr r n sz out miss hx hy ne bad
    obtain ⟨a,ha,h⟩ := anchors avoid same ox cl d s l t
    exact ⟨⟨H,d,s,l,fun i hi => (h i hi).1⟩,⟨H,d,s,l,fun i hi => (h i hi).2.1⟩,
      a,ha,⟨H,d,s,l,fun i hi => (h i hi).2.2⟩⟩
  intro x hx y hy ne
  by_contra bad
  obtain ⟨rx,ry,a,ha,ra⟩ := rich x hx y hy ne bad
  have ax : a ∉ X := fun m => out a (List.mem_append_left _ m) ha
  have ay : a ∉ Y := fun m => out a (List.mem_append_right _ m) ha
  have pre : ([a,x,y] ++ X).Nodup := by
    have na : a ≠ x := fun e => ay (e.symm ▸ hx)
    have nb : a ≠ y := fun e => ay (e.symm ▸ hy)
    have xx : x ∉ X := fun m => sep x m x hx rfl
    have yy : y ∉ X := fun m => sep y m y hy rfl
    simp [na,nb,ax,ne,xx,yy,nx]
  have all : ∀ i ∈ [a,x,y], Rich c g X i := by
    simp only [List.forall_mem_cons]
    exact ⟨ra,rx,ry,by simp⟩
  have len : X.length = 5 := by
    by_contra t
    exact insertFive avoid cl pre big (by simp; omega) all
  apply pathFour avoid n len (by omega) cl hx hy ne rx ry
  intro z hz zx zy i hi zi
  by_contra t
  have rz := (rich z hz i hi zi t).1
  have za : z ≠ a := fun e => ay (e ▸ hz)
  have zz : z ∉ X := fun m => sep z m z hz rfl
  have plus : ([z,a,x,y] ++ X).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,pre⟩
    simp [za,zx,zy,zz]
  exact insertFive avoid cl plus big (by simp [len])
    (List.forall_mem_cons.mpr ⟨rz,all⟩)


/-- In the balanced case write X for outsiders missing L (the larger
class), and Y for the remaining outsiders. Both see at most one shore.
Each member of Y sees L. The X members may see neither shore. -/
structure Balanced (c : Coloring 33) (g : Color) (B L R : Mask 33)
    (X Y : List (Vertex 33)) : Prop where
  avoid : ¬ HasMonoCycle c 9
  law : SideLaw c g 4
  l : size L = 12
  r : size R = 12
  union : join L R = B
  ap : Apart L R
  fr : Free c g (verts R)
  n : (X ++ Y).Nodup
  sz : X.length + Y.length = 9
  big : 5 ≤ X.length
  out : ∀ i ∈ X ++ Y, B i = false
  missL : ∀ i ∈ X, Miss c g i L
  missR : ∀ i ∈ Y, Miss c g i R
  see : ∀ i ∈ Y, ∃ a ∈ verts L, c.color i a = g
  clX : Clique c g X
  clY : Clique c g Y
  left : Same c g B L
  right : Same c g B R

namespace Balanced

private theorem outsideR (h : Balanced c g B L R X Y) :
    ∀ i ∈ X ++ Y, i ∉ verts R := by
  intro i hi ri
  have b : B i = true := by rw [←h.union]; simp [join,mem_verts.mp ri]
  exact Bool.false_ne_true ((h.out _ hi).symm.trans b)

/-- At least two distinct members of X see the opposite shore; with
at most one exception the other eight outsiders would form a clique. -/
theorem witnesses (h : Balanced c g B L R X Y) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ¬Miss c g x R ∧ ¬Miss c g y R := by
  have many := h.big
  have len : (X ++ Y).length = 9 := by rw [List.length_append,h.sz]
  have existsHit : ∃ x ∈ X, ¬ Miss c g x R := by
    by_contra! bad
    have miss : ∀ i ∈ X ++ Y, Miss c g i R :=
      fun i hi => (List.mem_append.mp hi).elim (bad i) (h.missR i)
    have cl := missingClique h.avoid h.law h.fr h.r h.n h.outsideR (by omega) miss
    exact h.avoid (cliqueCycle cl h.n (by decide) len.ge)
  obtain ⟨x,hx,hit⟩ := existsHit
  by_contra! bad
  let W := (X.erase x) ++ Y
  have p : (X ++ Y).Perm (x :: W) := (List.perm_cons_erase hx).append_right Y
  have d := p.nodup h.n
  have nw := (List.nodup_cons.mp d).2
  have sub : W ⊆ X ++ Y := fun _ hi => p.mem_iff.mpr (List.mem_cons_of_mem _ hi)
  have l := p.length_eq
  rw [List.length_cons] at l
  have miss : ∀ i ∈ W, Miss c g i R := by
    intro i hi
    have ne : x ≠ i := fun e => (List.nodup_cons.mp d).1 (e.symm ▸ hi)
    exact (List.mem_append.mp (sub hi)).elim (fun t => bad x hx i t ne hit) (h.missR i)
  have cl := missingClique h.avoid h.law h.fr h.r nw
    (fun i hi => h.outsideR _ (sub hi)) (by omega) miss
  refine h.avoid (repairedInsertion (k := 4) (d := 0) (X := [x]) (C := W) (by decide)
    (by omega) rfl d cl ?_)
  intro i hi
  obtain rfl := List.mem_singleton.mp hi
  have dx := (List.nodup_append.mp h.n).1
  exact ⟨_,dx.erase _,List.subset_append_left _ _,by rw [List.length_erase_of_mem hx]; omega,
    fun j hj => h.clX _ hx _ (List.mem_of_mem_erase hj)
      (fun e => dx.not_mem_erase (e.symm ▸ hj))⟩

def Anchored (c : Coloring 33) (g : Color) (X : List (Vertex 33))
    (R : Mask 33) (a : Vertex 33) : Prop :=
  a ∈ verts R ∧ (∀ i ∈ X, ∀ d ∈ verts R, c.color i d = g → d = a) ∧
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ c.color x a = g ∧ c.color y a = g

private theorem anchor (avoid : ¬ HasMonoCycle c 9) (same : Same c g B R)
    (out : ∀ i ∈ X, B i = false) (cl : Clique c g X)
    (see : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ¬Miss c g x R ∧ ¬Miss c g y R) :
    ∃ a, Anchored c g X R a := by
  obtain ⟨x,hx,y,hy,ne,s,t⟩ := see
  unfold Miss at s t
  push Not at s t
  obtain ⟨a,ha,xa⟩ := s
  obtain ⟨d,hd,yd⟩ := t
  have eq : a = d := by
    by_contra dif
    exact separated avoid same (out _ hx) (out _ hy) ne ha hd dif xa yd (cl _ hx _ hy ne)
  subst d
  refine ⟨a,ha,?_,x,hx,y,hy,ne,xa,yd⟩
  intro z hz d hd zd
  by_contra dif
  by_cases zx : z = x
  · exact separated avoid same (out _ hz) (out _ hy) (by rw [zx]; exact ne)
      hd ha dif zd yd (cl _ hz _ hy (by rw [zx]; exact ne))
  · exact separated avoid same (out _ hz) (out _ hx) zx
      hd ha dif zd xa (cl _ hz _ hx zx)

theorem anchorsBoth (h : Balanced c g B L R X Y) :
    X.length ≤ 7 ∧ 2 ≤ Y.length ∧
      (∃ a, Anchored c g X R a) ∧ (∃ d, Anchored c g Y L d) := by
  obtain ⟨a,sa⟩ := anchor h.avoid h.right (fun i hi => h.out i (List.mem_append_left _ hi))
    h.clX h.witnesses
  obtain ⟨dx,dy,_⟩ := List.nodup_append.mp h.n
  have bound : X.length ≤ 7 := by
    by_contra! large
    have hi : X.length ≤ 8 := by
      by_contra! big
      exact h.avoid (cliqueCycle h.clX dx (by decide) big)
    obtain ⟨x,hx,y,hy,ne,xa,ya⟩ := sa.2.2
    have ax : a ∉ X := fun t => h.outsideR a (List.mem_append_left _ t) sa.1
    refine h.avoid (repairedInsertion (k := 4) (d := 0) (X := [a]) (C := X) (by decide)
      (by omega) rfl (List.nodup_cons.mpr ⟨ax,dx⟩) h.clX ?_)
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    refine ⟨[x,y],by simp [ne],?_,by simp,?_⟩
    · intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl <;> assumption
    · simp only [List.forall_mem_cons]
      exact ⟨(c.symmetric _ _).trans xa,(c.symmetric _ _).trans ya,by simp⟩
  have sz := h.sz
  have see : ∀ i ∈ Y, ¬Miss c g i L := by
    intro i hi bad
    obtain ⟨d,hd,e⟩ := h.see i hi
    exact bad _ hd e
  refine ⟨bound,by omega,⟨a,sa⟩,anchor h.avoid h.left
    (fun i hi => h.out i (List.mem_append_right _ hi)) h.clY ?_⟩
  have g0 : 0 < Y.length := by omega
  have g1 : 1 < Y.length := by omega
  exact ⟨_,List.getElem_mem g0,_,List.getElem_mem g1,
    fun e => Nat.zero_ne_one ((List.getElem_inj dy).mp e),see _ (List.getElem_mem g0),
    see _ (List.getElem_mem g1)⟩

end Balanced
private theorem cliqueWalk (cl : Clique c g X) (dx : X.Nodup)
    (s : 2 ≤ X.length) (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y) :
    ∃ P : List (Vertex 33), P.Nodup ∧ P ⊆ X ∧ P.length = X.length ∧
      P.head? = some x ∧ P.getLast? = some y ∧
      P.IsChain (fun i j => c.color i j = g) := by
  by_cases t : X.length = 2
  · refine ⟨[x,y],by simp [ne],?_,by simp [t],rfl,rfl,by simp [List.isChain_cons_cons,cl _ hx _ hy ne]⟩
    intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> assumption
  exact corePath (by omega) le_rfl dx (List.Subset.refl _) cl hx hy ne

theorem exteriorStar (avoid : ¬ HasMonoCycle c 9) (dx : (X ++ Y).Nodup)
    (sz : X.length + Y.length = 9) (a : 2 ≤ X.length) (b : 2 ≤ Y.length)
    (cx : Clique c g X) (cy : Clique c g Y) :
    (∃ u ∈ X, ∀ i ∈ X, ∀ j ∈ Y, c.color i j = g → i = u) ∨
    (∃ u ∈ Y, ∀ i ∈ X, ∀ j ∈ Y, c.color i j = g → j = u) := by
  apply crossingStar (by omega)
  intro i hi j hj v hv w hw iv jw
  by_contra! bad
  obtain ⟨n,n',sep⟩ := List.nodup_append.mp dx
  obtain ⟨P,np,sp,lp,hp,tp,cp⟩ := cliqueWalk cx n a hi hj bad.1
  obtain ⟨Q,nq,sq,lq,hq,tq,cq⟩ := cliqueWalk cy n' b hw hv bad.2.symm
  let D : Mask 33 := fun k => decide (k ∈ X)
  have path : PathOn c g D i j X.length :=
    ⟨P,np,fun k hk => mem_verts.mpr (decide_eq_true (sp hk)),lp,hp,tp,cp⟩
  exact avoid (closeEar path nq
    (fun k hk => decide_eq_false (fun e => sep k e k (sq hk) rfl))
    (by omega) hq tq cq jw ((c.symmetric _ _).trans iv))

variable {P Q : Mask 33}

private theorem starCost (ap : Apart P Q)
    (sp : size P ≤ 7) (sq : size Q ≤ 7)
    (star : (∃ u ∈ verts P, ∀ i ∈ verts P, ∀ j ∈ verts Q, c.color i j = g → i = u) ∨
      (∃ u ∈ verts Q, ∀ i ∈ verts P, ∀ j ∈ verts Q, c.color i j = g → j = u)) :
    cut c g P Q ≤ 7 := by
  rw [cutProduct c g ap,List.countP_eq_length_filter]
  have nd : (verts P ×ˢ verts Q).Nodup := by
    change ((verts P).flatMap (fun i => (verts Q).map (fun j => (i,j)))).Nodup
    apply List.nodup_flatMap.mpr
    constructor
    · intro i _
      exact (distinctVerts Q).map (fun _ _ h => (Prod.mk.inj h).2)
    · apply (distinctVerts P).pairwise_of_forall_ne
      intro i _ j _ ne p hi hj
      obtain ⟨x,_,eq⟩ := List.mem_map.mp hi
      obtain ⟨y,_,e⟩ := List.mem_map.mp hj
      exact ne (Prod.mk.inj (eq.trans e.symm)).1
  let f := fun q : Vertex 33 × Vertex 33 => decide (c.color q.1 q.2 = g)
  rcases star with ⟨u,_,h⟩|⟨u,_,h⟩
  · have sub : (verts P ×ˢ verts Q).filter f ⊆ ([u] ×ˢ verts Q) := by
      rintro ⟨i,j⟩ hi
      obtain ⟨m,e⟩ := List.mem_filter.mp hi
      rw [List.mem_product] at m ⊢
      exact ⟨List.mem_singleton.mpr (h _ m.1 _ m.2 (of_decide_eq_true e)),m.2⟩
    exact ((nd.filter f).length_le_of_subset sub).trans (by simp [sq])
  · have sub : (verts P ×ˢ verts Q).filter f ⊆ (verts P ×ˢ [u]) := by
      rintro ⟨i,j⟩ hi
      obtain ⟨m,e⟩ := List.mem_filter.mp hi
      rw [List.mem_product] at m ⊢
      exact ⟨m.1,List.mem_singleton.mpr (h _ m.1 _ m.2 (of_decide_eq_true e))⟩
    exact ((nd.filter f).length_le_of_subset sub).trans (by rw [List.length_product,verts_length,List.length_singleton,Nat.mul_one]; exact sp)

private theorem fullPair (l : size L = 12) (r : size R = 12)
    (ap : Apart L R) (high : 138 ≤ cut c g L R) (a : Vertex 33) :
    ∃ i ∈ verts L, ∃ j ∈ verts L, i ≠ j ∧ i ≠ a ∧ j ≠ a ∧
      (∀ y ∈ verts R, c.color i y = g) ∧ (∀ y ∈ verts R, c.color j y = g) := by
  let p := fun i => decide (contacts c i g (verts R) = 12)
  have sum (U : List (Vertex 33)) :
      (U.map (fun i => contacts c i g (verts R))).sum ≤ 11*U.length + U.countP p := by
    induction U with
    | nil => simp
    | cons i U ih =>
      have bd : contacts c i g (verts R) ≤ 12 :=
        List.countP_le_length.trans (by rw [verts_length,r])
      rw [List.map_cons,List.sum_cons,List.length_cons,List.countP_cons]
      by_cases e : contacts c i g (verts R) = 12
      · rw [if_pos (show p i = true from decide_eq_true e)]
        omega
      · omega
  have h := sum (verts L)
  rw [←cutSum c g ap,verts_length,l,List.countP_eq_length_filter] at h
  let U := ((verts L).filter p).erase a
  have length : 2 ≤ U.length := by
    by_cases m : a ∈ (verts L).filter p
    · unfold U; rw [List.length_erase_of_mem m]; omega
    · unfold U; rw [List.erase_of_not_mem m]; omega
  have f : ∀ x ∈ U, x ∈ verts L ∧ x ≠ a ∧ ∀ y ∈ verts R, c.color x y = g := by
    intro x hx
    obtain ⟨mx,e⟩ := List.mem_filter.mp (List.mem_of_mem_erase hx)
    have t : contacts c x g (verts R) = 12 := of_decide_eq_true e
    rw [←r,←verts_length] at t
    exact ⟨mx,fun v => ((distinctVerts L).filter p).not_mem_erase (v ▸ hx),
      fun y hy => of_decide_eq_true (List.countP_eq_length.mp t y hy)⟩
  have d : U.Nodup := ((distinctVerts L).filter p).erase a
  have f0 := f _ (List.getElem_mem (by omega : 0 < U.length))
  have f1 := f _ (List.getElem_mem (by omega : 1 < U.length))
  exact ⟨_,f0.1,_,f1.1,fun e => Nat.zero_ne_one ((List.getElem_inj d).mp e),
    f0.2.1,f1.2.1,f0.2.2,f1.2.2⟩


private theorem swapApart (ap : Apart L R) : Apart R L := by
  intro i ri
  by_cases t : L i = true
  · exact False.elim (Bool.false_ne_true ((ap i t).symm.trans ri))
  · exact Bool.eq_false_iff.mpr t

private theorem swapJoin (L R : Mask 33) : join R L = join L R := by
  funext i
  simp [join,Bool.or_comm]

private theorem swapCut (c : Coloring 33) (g : Color) (L R : Mask 33) :
    cut c g R L = cut c g L R := by
  apply List.countP_congr
  intro i _
  simp [across,Bool.or_comm]

/-- Six missing pairs leave at least six universal vertices on each
shore. Selecting two from each side away from the endpoints gives the
prescribed 5-edge path without an extra degree hypothesis. -/
theorem shortPath (l : size L = 12) (r : size R = 12)
    (ap : Apart L R) (un : join L R = B) (high : 138 ≤ cut c g L R)
    (ha : a ∈ verts R) {d : Vertex 33} (hd : d ∈ verts L) :
    PathOn c g B a d 6 := by
  obtain ⟨i,li,j,lj,ij,id,jd,ic,jc⟩ := fullPair l r ap high d
  have hi : 138 ≤ cut c g R L := by rw [swapCut c g L R]; exact high
  obtain ⟨s,rs,t,rt,st,sa,ta,sc,tc⟩ := fullPair r l (swapApart ap) hi a
  have sep : ∀ x ∈ verts L, ∀ y ∈ verts R, x ≠ y := by
    intro x hx y hy eq
    subst y
    exact Bool.false_ne_true ((ap x (mem_verts.mp hx)).symm.trans (mem_verts.mp hy))
  have ls : ∀ x ∈ verts L, x ∈ verts B := by
    intro x hx
    rw [←un]; simp [join,mem_verts.mp hx]
  have rr : ∀ x ∈ verts R, x ∈ verts B := by
    intro x hx
    rw [←un]; simp [join,mem_verts.mp hx]
  refine ⟨[a,i,s,j,t,d],?_,?_,rfl,rfl,rfl,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨⟨(sep _ li _ ha).symm,sa.symm,(sep _ lj _ ha).symm,ta.symm,(sep _ hd _ ha).symm⟩,
      ⟨sep _ li _ rs,ij,sep _ li _ rt,id⟩,
      ⟨(sep _ lj _ rs).symm,st,(sep _ hd _ rs).symm⟩,
      ⟨sep _ lj _ rt,jd⟩,(sep _ hd _ rt).symm,by simp⟩
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact rr _ ha
    · exact ls _ li
    · exact rr _ rs
    · exact ls _ lj
    · exact rr _ rt
    · exact ls _ hd
  · simp only [List.isChain_cons_cons]
    exact ⟨(c.symmetric _ _).trans (ic _ ha),ic _ rs,sc _ lj,jc _ rt,tc _ hd,by simp⟩

theorem Balanced.noCross (h : Balanced c g B L R X Y)
    (high : 138 ≤ cut c g L R) : ∀ i ∈ X, ∀ j ∈ Y, c.color i j ≠ g := by
  obtain ⟨_,_,⟨a,ha⟩,_⟩ := h.anchorsBoth
  obtain ⟨x,hx,y,hy,n,xa,ya⟩ := ha.2.2
  intro i hi j hj e
  obtain ⟨z,hz,ne,za⟩ : ∃ z ∈ X, z ≠ i ∧ c.color z a = g := by
    by_cases q : x = i
    · exact ⟨y,hy,by rw [←q]; exact n.symm,ya⟩
    · exact ⟨x,hx,q,xa⟩
  obtain ⟨d,hd,jd⟩ := h.see _ hj
  have path := shortPath h.l h.r h.ap h.union high ha.1 hd
  have sep := (List.nodup_append.mp h.n).2.2
  apply h.avoid
  refine closeEar (W := [j,i,z]) (x := j) (y := z) path ?_ ?_ rfl rfl rfl ?_
    ((c.symmetric _ _).trans jd) za
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨⟨(sep _ hi _ hj).symm,(sep _ hz _ hj).symm⟩,ne.symm,by simp⟩
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact h.out _ (List.mem_append_right _ hj)
    · exact h.out _ (List.mem_append_left _ hi)
    · exact h.out _ (List.mem_append_left _ hz)
  · simp only [List.isChain_cons_cons]
    exact ⟨(c.symmetric _ _).trans e,h.clX _ hi _ hz ne.symm,by simp⟩
private theorem onePrice (ap : Apart L R) (un : join L R = B)
    (miss : Miss c g x L) (anchor : Balanced.Anchored c g X R a)
    (hx : x ∈ X) : contacts c x g (verts B) ≤ 1 := by
  let p := fun i => decide (c.color x i = g)
  have perm : (verts B).Perm (verts L ++ verts R) := un ▸ verts_join ap
  have sub : (verts B).filter p ⊆ [a] := by
    intro i hi
    obtain ⟨m,e⟩ := List.mem_filter.mp hi
    rcases List.mem_append.mp (perm.mem_iff.mp m) with t|t
    · exact False.elim (miss i t (of_decide_eq_true e))
    · exact List.mem_singleton.mpr (anchor.2.1 x hx i t (of_decide_eq_true e))
  rw [contacts,List.countP_eq_length_filter]
  exact ((distinctVerts B).filter p).length_le_of_subset sub

theorem Balanced.budget (h : Balanced c g B L R (verts P) (verts Q))
    (ap : Apart P Q) (un : join P Q = outside B)
    (core : e c g B = cut c g L R) : e c g (whole 33) ≤ 175 := by
  obtain ⟨p,q,⟨a,ha⟩,⟨d,hd⟩⟩ := h.anchorsBoth
  have cost : ∀ i ∈ verts (outside B), contacts c i g (verts B) ≤ 1 := by
    intro i hi
    rw [←un] at hi
    rcases List.mem_append.mp ((verts_join ap).mem_iff.mp hi) with m|m
    · exact onePrice h.ap h.union (h.missL i m) ha m
    · exact onePrice (swapApart h.ap) ((swapJoin L R).trans h.union) (h.missR i m) hd m
  have bound : ∀ T : List (Vertex 33), (∀ i ∈ T, contacts c i g (verts B) ≤ 1) →
      (T.map (fun i => contacts c i g (verts B))).sum ≤ T.length := by
    intro T
    induction T with
    | nil => simp
    | cons i T ih =>
      intro t
      have a := ih (fun j hj => t j (List.mem_cons_of_mem _ hj))
      have b := t i (by simp)
      rw [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have cb := bound _ cost
  have sep : Apart (outside B) B := by simp [Apart,outside]
  rw [←cutSum c g sep,verts_length] at cb
  have sz := h.sz
  have big := h.big
  have st := exteriorStar h.avoid h.n sz (by omega) q h.clX h.clY
  rw [verts_length,verts_length] at sz
  rw [verts_length] at big p q
  have star := starCost ap p (by omega) st
  have lo := completeCap c g P
  have hi := completeCap c g Q
  have inter : e c g P + e c g Q ≤ 22 := by
    have cases : size P = 5 ∨ size P = 6 ∨ size P = 7 := by omega
    rcases cases with t|t|t <;> rw [t] at lo sz <;>
      have v : size Q = 9-size P := by omega
    all_goals rw [v,t] at hi; omega
  have outer := e_join c g ap
  rw [un] at outer
  have total := size_join ap
  rw [un,sz] at total
  have cap := cutBound c g h.ap
  rw [h.l,h.r] at cap
  rw [decompose c g B]
  by_cases large : 138 ≤ cut c g L R
  · have no : cut c g P Q = 0 := by
      rw [cutProduct c g ap]
      apply List.countP_eq_zero.mpr
      rintro ⟨i,j⟩ m t
      rw [List.mem_product] at m
      exact h.noCross large i m.1 j m.2 (of_decide_eq_true t)
    omega
  · omega

private noncomputable def misses (c : Coloring 33) (g : Color) (B L : Mask 33) : Mask 33 := by
  classical
  exact fun i => outside B i && decide (Miss c g i L)

private theorem balancedOfMany (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fl : Free c g (verts L)) (fr : Free c g (verts R))
    (l : size L = 12) (r : size R = 12) (sz : size B = 24)
    (ap : Apart L R) (un : join L R = B)
    (single : ∀ x, B x = false → Miss c g x L ∨ Miss c g x R)
    (left : Same c g B L) (right : Same c g B R)
    (core : e c g B = cut c g L R) (many : 5 ≤ size (misses c g B L)) :
    e c g (whole 33) ≤ 175 := by
  classical
  let P := misses c g B L
  let Q : Mask 33 := fun i => outside B i && !decide (Miss c g i L)
  have sep : Apart P Q := by
    intro i hi
    simp [P,misses] at hi
    simp [Q,hi]
  have union : join P Q = outside B := by
    funext i
    by_cases t : Miss c g i L <;> simp [join,P,Q,misses,t]
  have labels : (verts (outside B)).Perm (verts P ++ verts Q) := union ▸ verts_join sep
  have nd := labels.nodup (distinctVerts _)
  have out : ∀ i ∈ verts P ++ verts Q, B i = false := by
    intro i hi
    simpa [outside] using labels.mem_iff.mpr hi
  have missL : ∀ i ∈ verts P, Miss c g i L := by
    intro i hi
    simp [P,misses] at hi
    exact hi.2
  have see : ∀ i ∈ verts Q, ¬ Miss c g i L := by
    intro i hi
    simp [Q] at hi
    exact hi.2
  have missR : ∀ i ∈ verts Q, Miss c g i R := fun i hi =>
    (single i (out _ (List.mem_append_right _ hi))).resolve_left (see _ hi)
  have count : (verts P).length + (verts Q).length = 9 := by
    have t := labels.length_eq
    rw [verts_length,List.length_append] at t
    have := outside_count B
    omega
  have big : 5 ≤ (verts P).length := by rw [verts_length]; exact many
  have ol : ∀ i ∈ verts P, i ∉ verts L := by
    intro i hi li
    have bi : B i = true := by rw [←un]; simp [join,mem_verts.mp li]
    exact Bool.false_ne_true ((out i (List.mem_append_left _ hi)).symm.trans bi)
  have or' : ∀ i ∈ verts P ++ verts Q, i ∉ verts R := by
    intro i hi ri
    have bi : B i = true := by rw [←un]; simp [join,mem_verts.mp ri]
    exact Bool.false_ne_true ((out i hi).symm.trans bi)
  have cl := missingClique avoid law fl l (distinctVerts P) ol big missL
  have other := secondClique avoid law fr r nd count or' missR right
    (fun i hi => out _ (List.mem_append_left _ hi)) cl big
  have h : Balanced c g B L R (verts P) (verts Q) := by
    refine ⟨avoid,law,l,r,un,ap,fr,nd,count,big,out,missL,missR,?_,cl,other,left,right⟩
    intro i hi
    have t := see i hi
    unfold Miss at t
    push Not at t
    exact t
  exact h.budget sep union core

/-- The entire s=24 branch is impossible given the prescribed paths
and the two-colour threshold. No larger-core price hypothesis is used. -/
theorem Setup.not24 (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (even : Even14 c g) (opp : Opposite c g B L R)
    (left : Same c g B L) (right : Same c g B R) :
    size B ≠ 24 := by
  classical
  intro sz
  obtain ⟨l,r⟩ := h.balanced avoid even opp left right sz
  have law := sideLawOfEven (by decide : 3 ≤ 4) avoid even
  have side := fun x hx => oneSide (x := x) avoid opp hx
  have de := h.dense
  by_cases large : 5 ≤ size (misses c g B L)
  · have cap := balancedOfMany avoid law h.fl h.fr l r sz h.ap h.union side left right
      h.el large
    omega
  have many : 5 ≤ size (misses c g B R) := by
    have sub : verts (outside B) ⊆ verts (misses c g B L) ++ verts (misses c g B R) := by
      intro i hi
      have oi : B i = false := by simpa [outside] using hi
      rcases side i oi with t|t <;> simp [outside,misses,oi,t]
    have t := (distinctVerts _).length_le_of_subset sub
    simp only [List.length_append,verts_length] at t
    have := outside_count B
    omega
  have cap := balancedOfMany avoid law h.fr h.fl r l sz (swapApart h.ap)
    ((swapJoin L R).trans h.union) (fun i hi => (side i hi).symm) right left
    (h.el.trans (swapCut c g L R).symm) many
  omega

/-- The two-colour threshold is fully supplied, so from this point
only the prescribed paths are needed to exclude orders 24–26. -/
theorem even14OfAvoid (avoid : ¬ HasMonoCycle c 9) : Even14 c g :=
  evenOfAvoid (by decide : 4 ≤ 4) avoid

theorem Setup.strictRange (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (opp : Opposite c g B L R)
    (left : Same c g B L) (right : Same c g B R) :
    size B ≤ 23 := by
  have even : Even14 c g := even14OfAvoid avoid
  have le := (h.enhanced avoid even opp left right).1
  have ne := h.not24 avoid even opp left right
  omega

#print axioms Erdos556.Nine.even14OfAvoid
#print axioms Erdos556.Nine.Setup.strictRange
#print axioms Erdos556.Nine.sparse14
#print axioms Erdos556.Nine.Long.priceOne
#print axioms Erdos556.Nine.Long.partition
#print axioms Erdos556.Nine.completeCap
#print axioms Erdos556.Nine.cutSum
#print axioms Erdos556.Nine.Long.budget
#print axioms Erdos556.Nine.Setup.balanced
#print axioms Erdos556.Nine.secondClique
#print axioms Erdos556.Nine.Balanced.anchorsBoth
#print axioms Erdos556.Nine.exteriorStar
#print axioms Erdos556.Nine.shortPath
#print axioms Erdos556.Nine.Balanced.budget
#print axioms Erdos556.Nine.Setup.not24
end Erdos556.Nine
