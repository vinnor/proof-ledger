import Erdos556.Density
import Erdos556.OddParitySeed
import Erdos556.OddCoreBridge

/-! Supplement H: the dense colour and its *bipartite-restricted*
minimum-order maximizing core. -/
namespace Erdos556.Nine

private theorem smallSide (a d : Nat) (pos : 4*(a+d) < a*d)
    : 17 ≤ a+d ∧ 5 ≤ a ∧ 5 ≤ d := by
  by_contra! h
  have low : a+d ≤ 16 ∨ a ≤ 4 ∨ d ≤ 4 := by omega
  rcases low with e|e|e
  · have sq : 4*(a*d) ≤ (a+d)*(a+d) := by
      rcases Nat.le_total a d with t|t
      · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w a]
        omega
      · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
        simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w d]
        omega
    have bd := Nat.mul_le_mul_left (a+d) e
    omega
  · have bd := Nat.mul_le_mul_right d e
    omega
  · have bd := Nat.mul_le_mul_left a e
    omega

open Core Repair

variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
variable {x y a d : Vertex 33}

def outside (B : Mask 33) : Mask 33 := fun i => !B i

theorem outside_count (B : Mask 33) : size B + size (outside B) = 33 := by
  have ap : Apart B (outside B) := by intro i h; simp [outside,h]
  have e : join B (outside B) = whole 33 := by
    funext i
    cases h : B i <;> simp [join,whole,outside,h]
  rw [← size_join ap,e]
  unfold whole size
  rw [List.countP_true,List.length_finRange]

/-- Actual structural information on one bipartite-restricted optimum;
the objective lower bound is on V and is not ascribed to the core. -/
structure Setup (c : Coloring 33) (g : Color) (B L R : Mask 33) : Prop where
  dense : 176 ≤ e c g (whole 33)
  target : 44 ≤ phi c g 4 (whole 33)
  opt : Optimal c g 4 (Bip c g) B
  ap : Apart L R
  union : join L R = B
  fl : Free c g (verts L)
  fr : Free c g (verts R)
  el : e c g B = cut c g L R
  split : size B = size L + size R
  bound : e c g B ≤ size L * size R
  strict : 0 < size B → 4 * size B < e c g B
  degree : ∀ i ∈ verts B, 5 ≤ contacts c i g (verts (dropOne B i))
  range : size B = 0 ∨ (17 ≤ size B ∧ 5 ≤ size L ∧ 5 ≤ size R)

theorem setup (c : Coloring 33) : ∃ g B L R, Setup c g B L R := by
  obtain ⟨g,B,de,t,opt,pos⟩ := Core.nine c
  obtain ⟨L,R,ap,u,fl,fr,el,s,bd⟩ := shores opt.ok
  refine ⟨g,B,L,R,de,t,opt,ap,u,fl,fr,el,s,bd,pos,
    fun _ hi => insidePrice opt (mem_verts.mp hi),?_⟩
  by_cases empty : size B = 0
  · exact .inl empty
  · have pr := pos (by omega)
    rw [s] at pr ⊢
    exact .inr (smallSide _ _ (lt_of_lt_of_le pr bd))

/-- Precisely the remaining auxiliary two-colour theorem at k=4. -/
def Even14 (c : Coloring 33) (g : Color) : Prop :=
  ∀ U : List (Vertex 33), U.Nodup → Free c g U → U.length = 14 → EvenSideCycle c g 4 U

theorem Setup.sizeBounds (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (even : Even14 c g) : size L ≤ 16 ∧ size R ≤ 16 ∧ size B ≤ 32 := by
  have law := sideLawOfEven (by decide : 3 ≤ 4) avoid even
  have l := (sideBound (by decide) avoid law (distinctVerts L) h.fl).1
  have r := (sideBound (by decide) avoid law (distinctVerts R) h.fr).1
  rw [verts_length] at l r
  have sum := h.split
  omega

/-- A prescribed path on exactly q vertices, all in the core, with
specified first and last vertices. -/
def PathOn (c : Coloring 33) (g : Color) (B : Mask 33) (a d : Vertex 33)
    (q : Nat) : Prop :=
  ∃ P : List (Vertex 33), P.Nodup ∧ P ⊆ verts B ∧ P.length = q ∧
    P.head? = some a ∧ P.getLast? = some d ∧ P.IsChain (fun i j => c.color i j = g)

/-- Append one or two outside vertices to a prescribed core path.
The outside list W is in order from the terminal to the initial endpoint. -/
theorem closeEar {q : Nat} (path : PathOn c g B a d q)
    {W : List (Vertex 33)} (nd : W.Nodup) (out : ∀ i ∈ W, B i = false)
    (len : q + W.length = 9) (fst : W.head? = some x) (lst : W.getLast? = some y)
    (inside : W.IsChain (fun i j => c.color i j = g))
    (cx : c.color d x = g) (cy : c.color y a = g) : HasMonoCycle c 9 := by
  obtain ⟨P,np,s,lp,hp,tp,cp⟩ := path
  have sep : ∀ i ∈ P, ∀ j ∈ W, i ≠ j := by
    intro i hi j hj e
    subst j
    exact Bool.false_ne_true ((out i hj).symm.trans (mem_verts.mp (s hi)))
  have du := List.nodup_append.mpr ⟨np,nd,sep⟩
  have le : (P ++ W).length = 9 := by rw [List.length_append,lp,len]
  have chain : (P ++ W).IsChain (fun i j => c.color i j = g) :=
    List.isChain_append.mpr ⟨cp,inside,by simpa [tp,fst] using cx⟩
  have pn : P ≠ [] := by intro e; simp [e] at hp
  have wn : W ≠ [] := by intro e; simp [e] at fst
  have cl : Clique c g [y,a] := by
    intro i hi j hj ne
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · contradiction
    · exact cy
    · exact (c.symmetric _ _).trans cy
    · contradiction
  rw [List.head?_eq_some_head pn,Option.some.injEq] at hp
  rw [List.getLast?_eq_some_getLast wn,Option.some.injEq] at lst
  rw [←le]
  exact closeChunk cl du (by omega)
    ⟨by simp [pn],by rw [List.head_append_of_ne_nil pn,hp]; simp,
      by rw [List.getLast_append_of_ne_nil _ wn,lst]; simp,chain⟩

def Opposite (c : Coloring 33) (g : Color) (B L R : Mask 33) : Prop :=
  ∀ a ∈ verts L, ∀ d ∈ verts R, PathOn c g B a d 8

def Same (c : Coloring 33) (g : Color) (B L : Mask 33) : Prop :=
  ∀ a ∈ verts L, ∀ d ∈ verts L, a ≠ d → PathOn c g B a d 7

def Miss (c : Coloring 33) (g : Color) (x : Vertex 33) (L : Mask 33) : Prop :=
  ∀ a ∈ verts L, c.color x a ≠ g

theorem oneSide (avoid : ¬ HasMonoCycle c 9) (opp : Opposite c g B L R)
    (out : B x = false) : Miss c g x L ∨ Miss c g x R := by
  by_contra! bad
  unfold Miss at bad
  push Not at bad
  obtain ⟨⟨a,ha,e⟩,⟨d,hd,t⟩⟩ := bad
  exact avoid (closeEar (W := [x]) (opp a ha d hd) (by simp)
    (by simpa) rfl rfl rfl (by simp) ((c.symmetric _ _).trans t) e)

theorem Setup.price (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (opp : Opposite c g B L R) (out : B x = false) : contacts c x g (verts B) ≤ 4 := by
  rcases oneSide avoid opp out with miss|miss
  · have swap : join R L = B := by
      rw [←h.union]
      funext i
      simp [join,Bool.or_comm]
    rw [←swap] at out ⊢
    exact missedShorePrice (swap.symm ▸ h.opt) h.fr h.fl out miss
  · rw [←h.union] at out ⊢
    exact missedShorePrice (h.union.symm ▸ h.opt) h.fl h.fr out miss

theorem separated (avoid : ¬ HasMonoCycle c 9) (same : Same c g B L)
    (ox : B x = false) (oy : B y = false) (xy : x ≠ y)
    (ha : a ∈ verts L) (hd : d ∈ verts L) (ad : a ≠ d)
    (xa : c.color x a = g) (yd : c.color y d = g) : c.color x y ≠ g := by
  intro eq
  apply avoid
  refine closeEar (W := [y,x]) (x := y) (y := x) (same a ha d hd ad) (by simp [xy.symm])
    ?_ rfl rfl rfl ?_ ((c.symmetric _ _).trans yd) xa
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> assumption
  · simp [List.isChain_cons_cons,(c.symmetric y x).trans eq]


variable {X T : List (Vertex 33)}

private theorem two {x : Vertex 33} (big : 2 ≤ contacts c x g (verts L)) (a : Vertex 33) :
    ∃ d ∈ verts L, a ≠ d ∧ c.color x d = g := by
  let p := fun i => decide (c.color x i = g)
  by_contra! bad
  have sub : (verts L).filter p ⊆ [a] := by
    intro i hi
    obtain ⟨t,e⟩ := List.mem_filter.mp hi
    have eq : a = i := by
      by_contra n
      exact bad i t n (of_decide_eq_true e)
    simp [eq]
  have h := ((distinctVerts L).filter p).length_le_of_subset sub
  simp only [List.length_singleton] at h
  rw [contacts,List.countP_eq_length_filter] at big
  change 2 ≤ (List.filter p (verts L)).length at big
  omega

theorem freeMany (avoid : ¬ HasMonoCycle c 9) (same : Same c g B L)
    (single : ∀ x ∈ X, Miss c g x L ∨ Miss c g x R)
    (fr : Free c g (verts R))
    (outs : ∀ x ∈ X, B x = false)
    (many : ∀ x ∈ X, 2 ≤ contacts c x g (verts L)) :
    Free c g (X ++ verts R) := by
  have sees : ∀ x ∈ X, ∃ a ∈ verts L, c.color x a = g := by
    intro x hx
    have h := many x hx
    obtain ⟨a,ha,e⟩ := List.countP_pos_iff.mp
      (show 0 < contacts c x g (verts L) by omega)
    exact ⟨a,ha,of_decide_eq_true e⟩
  have miss : ∀ x ∈ X, Miss c g x R := by
    intro x hx
    obtain ⟨a,ha,e⟩ := sees x hx
    exact (single _ hx).resolve_left (fun t => t _ ha e)
  intro x hx y hy ne
  rcases List.mem_append.mp hx with xx|xr <;> rcases List.mem_append.mp hy with yx|yr
  · obtain ⟨a,ha,e⟩ := sees x xx
    obtain ⟨d,hd,n,t⟩ := two (many y yx) a
    exact separated avoid same (outs _ xx) (outs _ yx) ne ha hd n e t
  · exact miss x xx y yr
  · rw [c.symmetric]; exact miss y yx x xr
  · exact fr x xr y yr ne

private theorem limit (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (nd : X.Nodup) (free : Free c g X) : X.length ≤ 16 :=
  (sideBound (by decide) avoid law nd free).1

/-- For a free set T on one shore, at most one vertex larger than
that shore, the price test gives at least 17-|R| outsiders with two
representatives on L. These form a larger forbidden free set with R. -/
theorem extendedTest (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (same : Same c g B L) (fr : Free c g (verts R))
    (single : ∀ x ∈ X, Miss c g x L ∨ Miss c g x R)
    (outs : ∀ x ∈ X, B x = false)
    (nr : (X ++ verts R).Nodup)
    (nt : (X ++ T).Nodup) (ft : Free c g T)
    (large : 14 ≤ T.length) (total : T.length + X.length + size R = 33)
    (loss : ∀ x ∈ X, contacts c x g T ≤ contacts c x g (verts L) + 1) :
    False := by
  have maxT := limit avoid law (List.nodup_append.mp nt).2.1 ft
  have structOn := (sideBound (by decide) avoid law (List.nodup_append.mp nt).2.1 ft).2
  have cap := sideCapacity (by decide : 2 ≤ 4) avoid nt structOn
  let p := demand c g 4 T
  let U := X.filter (fun x => !p x)
  have sub : U ⊆ X := fun _ h => (List.mem_filter.mp h).1
  have many : ∀ x ∈ U, 2 ≤ contacts c x g (verts L) := by
    intro x hx
    have h := (List.mem_filter.mp hx).2
    have e := loss x (sub hx)
    simp [p,demand] at h
    omega
  have free := freeMany avoid same (fun x hx => single x (sub hx)) fr
    (fun x hx => outs x (sub hx)) many
  obtain ⟨nx,dr,sep⟩ := List.nodup_append.mp nr
  have nd : (U ++ verts R).Nodup := List.nodup_append.mpr
    ⟨nx.filter _,dr,fun x hx => sep x (sub hx)⟩
  have bound := limit avoid law nd free
  have part : X.countP p + U.length = X.length := by
    rw [List.countP_eq_length_filter]
    simpa only [List.length_append] using (List.filter_append_perm p X).length_eq
  rw [List.length_append,verts_length] at bound
  change X.countP p ≤ 4*4 - T.length at cap
  omega

private theorem outsideDisjoint (sub : ∀ i, L i = true → B i = true) :
    (verts (outside B) ++ verts L).Nodup := by
  refine List.nodup_append.mpr ⟨distinctVerts _,distinctVerts _,?_⟩
  intro i hi j hj e
  subst j
  simp [outside,sub i (mem_verts.mp hj)] at hi

private theorem bound13 (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (same : Same c g B L) (fl : Free c g (verts L)) (fr : Free c g (verts R))
    (sl : ∀ i, L i = true → B i = true) (sr : ∀ i, R i = true → B i = true)
    (sum : size B = size L + size R)
    (single : ∀ x, B x = false → Miss c g x L ∨ Miss c g x R) :
    size L ≤ 13 ∧ (size L = 13 → ∀ x, B x = false → ¬Miss c g x L) := by
  let O := verts (outside B)
  have out : ∀ i ∈ O, B i = false := by simp [O,outside]
  have nr := outsideDisjoint sr
  have nl := outsideDisjoint sl
  have len : O.length + size B = 33 := by
    rw [show O.length = size (outside B) from verts_length _]
    have := outside_count B
    omega
  constructor
  · by_contra! h
    exact extendedTest avoid law same fr (fun i hi => single i (out i hi)) out nr nl fl
      (by rw [verts_length]; omega) (by rw [verts_length]; change size L + O.length + _ = _; omega)
      (by intros; omega)
  · intro h x hx miss
    have mx : x ∈ O := by simp [O,outside,hx]
    have p := List.perm_cons_erase mx
    let X := O.erase x
    have nd : (X ++ (x :: verts L)).Nodup := by
      have t : (x :: (X ++ verts L)).Nodup := (p.append_right (verts L)).nodup nl
      exact List.perm_middle.symm.nodup t
    have sub : X ⊆ O := List.erase_subset
    obtain ⟨no,dr,sep⟩ := List.nodup_append.mp nr
    have nR : (X ++ verts R).Nodup := List.nodup_append.mpr
      ⟨no.erase x,dr,fun i hi => sep i (sub hi)⟩
    have free : Free c g (x :: verts L) := by
      intro a ha d hd ne
      rcases List.mem_cons.mp ha with e|ha' <;> rcases List.mem_cons.mp hd with t|hd'
      · exact False.elim (ne (e.trans t.symm))
      · rw [e]; exact miss _ hd'
      · rw [t,c.symmetric]; exact miss _ ha'
      · exact fl _ ha' _ hd' ne
    refine extendedTest avoid law same fr (fun i hi => single i (out i (sub hi)))
      (fun i hi => out i (sub hi)) nR nd free (by simp [h]) ?_ ?_
    · simp only [List.length_cons,verts_length,X,List.length_erase_of_mem mx]
      have := List.length_pos_of_mem mx
      omega
    · intro i _
      unfold contacts
      rw [List.countP_cons]
      split <;> omega

/-- At (13,12), all eight outsiders see L and miss R. Two mutually
nonadjacent outsiders would enlarge R to 14, forcing too many
assignments from the remaining six. -/
private theorem cliqueOfMiss (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (fr : Free c g (verts R)) (r : size R = 12)
    (nd : (X ++ verts R).Nodup) (sz : X.length = 8)
    (miss : ∀ x ∈ X, Miss c g x R) : Clique c g X := by
  intro x hx y hy ne
  by_contra bad
  have hy' : y ∈ X.erase x := (List.mem_erase_of_ne ne.symm).mpr hy
  let U := (X.erase x).erase y
  let W := x :: y :: verts R
  have sub : U ⊆ X := fun _ h => List.mem_of_mem_erase (List.mem_of_mem_erase h)
  have p : X.Perm (x :: y :: U) :=
    (List.perm_cons_erase hx).trans ((List.perm_cons_erase hy').cons x)
  have n : (U ++ W).Nodup := by
    have t : (x :: y :: (U ++ verts R)).Nodup := (p.append_right _).nodup nd
    exact List.perm_middle.symm.nodup ((List.perm_middle.symm.cons x).nodup t)
  have free : Free c g W := by
    intro i hi j hj e
    simp only [W,List.mem_cons] at hi hj
    rcases hi with rfl|rfl|hi' <;> rcases hj with rfl|rfl|hj'
    · contradiction
    · exact bad
    · exact miss _ hx _ hj'
    · rw [c.symmetric]; exact bad
    · contradiction
    · exact miss _ hy _ hj'
    · rw [c.symmetric]; exact miss _ hx _ hi'
    · rw [c.symmetric]; exact miss _ hy _ hi'
    · exact fr _ hi' _ hj' e
  have size : W.length = 14 := by simp [W,r]
  have cap := sideCapacity (by decide : 2 ≤ 4) avoid n
    (sideBound (by decide) avoid law (List.nodup_append.mp n).2.1 free).2
  have all : U.countP (demand c g 4 W) = U.length := by
    apply List.countP_eq_length.mpr
    intro i hi
    have z : contacts c i g (verts R) = 0 :=
      List.countP_eq_zero.mpr (fun a ha e => miss i (sub hi) a ha (of_decide_eq_true e))
    have low : contacts c i g W ≤ 2 := by
      unfold contacts at z
      simp only [W,contacts,List.countP_cons,z]
      split_ifs <;> omega
    simp only [demand,decide_eq_true_eq,size]
    omega
  have lu := p.length_eq
  rw [List.length_cons,List.length_cons] at lu
  omega

private theorem impossiblePair (avoid : ¬ HasMonoCycle c 9) (law : SideLaw c g 4)
    (same : Same c g B L) (fr : Free c g (verts R)) (r : size R = 12)
    (sl : ∀ i, L i = true → B i = true) (sr : ∀ i, R i = true → B i = true)
    (count : size B = 25)
    (single : ∀ x, B x = false → Miss c g x L ∨ Miss c g x R)
    (all : ∀ x, B x = false → ¬Miss c g x L) : False := by
  let X := verts (outside B)
  have out : ∀ i ∈ X, B i = false := by simp [X,outside]
  have len : X.length = 8 := by
    rw [show X.length = size (outside B) from verts_length _]
    have := outside_count B
    omega
  have hit : ∀ i ∈ X, ∃ a ∈ verts L, c.color i a = g := by
    intro i hi
    have h := all i (out i hi)
    unfold Miss at h
    push Not at h
    exact h
  have cl := cliqueOfMiss avoid law fr r (outsideDisjoint sr) len
    (fun i hi => (single i (out i hi)).resolve_left (all i (out i hi)))
  let x := X[0]'(by omega)
  have mx : x ∈ X := List.getElem_mem _
  obtain ⟨a,ha,e⟩ := hit x mx
  have common : ∀ y ∈ X, c.color y a = g := by
    intro y hy
    by_cases t : x = y
    · exact t ▸ e
    obtain ⟨d,hd,j⟩ := hit y hy
    by_cases u : a = d
    · exact u.symm ▸ j
    exact False.elim (separated avoid same (out x mx) (out y hy)
      t ha hd u e j (cl x mx y hy t))
  have no : a ∉ X := fun h => Bool.false_ne_true
    ((out a h).symm.trans (sl a (mem_verts.mp ha)))
  have ca : Clique c g (a :: X) := by
    intro i hi j hj ne
    rcases List.mem_cons.mp hi with rfl|hi' <;> rcases List.mem_cons.mp hj with rfl|hj'
    · contradiction
    · rw [c.symmetric]; exact common _ hj'
    · exact common _ hi'
    · exact cl _ hi' _ hj' ne
  exact avoid (cliqueCycle ca (List.nodup_cons.mpr ⟨no,distinctVerts _⟩)
    (by decide) (by rw [List.length_cons,len]))

/-- Supplement H enhanced side test. The only path input here is
opposite 7 and same-side 6, in edge lengths. -/
theorem Setup.enhanced (h : Setup c g B L R) (avoid : ¬ HasMonoCycle c 9)
    (even : Even14 c g) (opp : Opposite c g B L R)
    (left : Same c g B L) (right : Same c g B R) :
    size B ≤ 24 ∧ size L ≤ 13 ∧ size R ≤ 13 ∧
      (size L = 13 → ∀ x, B x = false → ¬Miss c g x L) ∧
      (size R = 13 → ∀ x, B x = false → ¬Miss c g x R) := by
  have law := sideLawOfEven (by decide : 3 ≤ 4) avoid even
  have sl : ∀ i, L i = true → B i = true := by
    intro i hi
    rw [←h.union]
    simp [join,hi]
  have sr : ∀ i, R i = true → B i = true := by
    intro i hi
    rw [←h.union]
    simp [join,hi]
  have single := fun x hx => oneSide (x := x) avoid opp hx
  have flip := fun x hx => (single x hx).symm
  have sum := h.split
  obtain ⟨l,hl⟩ := bound13 avoid law left h.fl h.fr sl sr sum single
  obtain ⟨r,hr⟩ := bound13 avoid law right h.fr h.fl sr sl (by omega) flip
  refine ⟨?_,l,r,hl,hr⟩
  by_contra! bad
  have both : ¬ (size L = 13 ∧ size R = 13) := by
    intro e
    have len := outside_count B
    have pos : 0 < (verts (outside B)).length := by rw [verts_length]; omega
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos pos
    have out : B x = false := by simpa [outside] using hx
    exact (single x out).elim (hl e.1 x out) (hr e.2 x out)
  by_cases e : size L = 13
  · exact impossiblePair avoid law left h.fr (by omega) sl sr (by omega) single (hl e)
  · exact impossiblePair avoid law right h.fl (by omega) sr sl (by omega) flip (hr (by omega))

#print axioms Erdos556.Nine.setup
#print axioms Erdos556.Nine.Setup.sizeBounds
#print axioms Erdos556.Nine.closeEar
#print axioms Erdos556.Nine.oneSide
#print axioms Erdos556.Nine.Setup.price
#print axioms Erdos556.Nine.separated
#print axioms Erdos556.Nine.extendedTest
#print axioms Erdos556.Nine.Setup.enhanced
end Erdos556.Nine
