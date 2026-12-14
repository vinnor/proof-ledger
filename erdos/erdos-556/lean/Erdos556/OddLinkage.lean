import Erdos556.OddBlock

/-! Two disjoint paths from specified vertices to a fixed target.
Grow a set by ears while maintaining disjoint exit routes inside it;
a maximal such set exhausts the entire graph in the absence of a cut. -/
namespace Erdos556.OddLinkage
open Finset SimpleGraph OddBlock
variable {V : Type} (G : SimpleGraph V)

structure Exit (S Y : Finset V) (x : V) (a : List V) : Prop where
  head : a.head? = some x
  nd : a.Nodup
  chain : a.IsChain G.Adj
  inside : ∀ u ∈ a, u ∈ S
  stop : ∀ u ∈ a.getLast?, u ∈ Y
  interior : ∀ u ∈ a, u ∈ Y → a.getLast? = some u

def Linked (S Y : Finset V) (x y : V) :=
  ∃ a b : List V, Exit G S Y x a ∧ Exit G S Y y b ∧ a.Disjoint b

def Good (S Y : Finset V) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Linked G S Y x y

variable {S T U Y : Finset V} {x y u v : V} {a b L : List V}

theorem root (hx : x ∈ Y) : Exit G Y Y x [x] := by
  constructor <;> simp [hx]

theorem symm {G : SimpleGraph V} (e : Linked G S Y x y) : Linked G S Y y x := by
  obtain ⟨a,b,ha,hb,ds⟩ := e
  exact ⟨b,a,hb,ha,ds.symm⟩

variable [DecidableEq V]

structure Arm (T U : Finset V) (x u : V) (a : List V) : Prop where
  head : (a ++ [u]).head? = some x
  nd : a.Nodup
  chain : (a ++ [u]).IsChain G.Adj
  outside : ∀ r ∈ a, r ∈ U \ T

theorem trivialArm (u : V) : Arm G T U u u [] := by constructor <;> simp

theorem arm_away (p : Arm G T U x u a) (e : Exit G T Y y b) : a.Disjoint b :=
  List.disjoint_left.mpr fun _ hr hb => (mem_sdiff.mp (p.outside _ hr)).2 (e.inside _ hb)

theorem join (tu : T ⊆ U) (yt : Y ⊆ T) (p : Arm G T U x u a)
    (e : Exit G T Y u b) : Exit G U Y x (a ++ b) := by
  have ne : b ≠ [] := by intro h;have := e.head;simp [h] at this
  have last : (a ++ b).getLast? = b.getLast? := by
    rw [List.getLast?_append,List.getLast?_eq_getLast_of_ne_nil ne];rfl
  refine ⟨?_,List.nodup_append.mpr ⟨p.nd,e.nd,
    List.disjoint_iff_ne.mp (arm_away G p e)⟩,?_,?_,?_,?_⟩
  · rw [List.head?_append,e.head]
    simpa only [List.head?_append,List.head?_cons] using p.head
  · obtain ⟨pc,_,edge⟩ := List.isChain_append.mp p.chain
    apply pc.append e.chain
    rw [e.head]
    exact edge
  · intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact (mem_sdiff.mp (p.outside _ h)).1
    · exact tu (e.inside _ h)
  · rw [last];exact e.stop
  · intro w hw hwy
    rw [last]
    exact e.interior w ((List.mem_append.mp hw).resolve_left
      (fun h => (mem_sdiff.mp (p.outside _ h)).2 (yt hwy))) hwy

theorem pairArms (good : Good G T Y) (tu : T ⊆ U) (yt : Y ⊆ T)
    (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v)
    (p : Arm G T U x u a) (q : Arm G T U y v b) (ds : a.Disjoint b) :
    Linked G U Y x y := by
  obtain ⟨r,s,hr,hs,sep⟩ := good u hu v hv ne
  exact ⟨_,_,join G tu yt p hr,join G tu yt q hs,List.disjoint_append_left.mpr
    ⟨List.disjoint_append_right.mpr ⟨ds,arm_away G p hs⟩,
      List.disjoint_append_right.mpr ⟨(arm_away G q hr).symm,sep⟩⟩⟩

structure Ear (T U : Finset V) (u v : V) (L : List V) : Prop where
  nd : L.Nodup
  chain : (u :: (L ++ [v])).IsChain G.Adj
  outside : ∀ r ∈ L, r ∈ U \ T

theorem left (h : Ear G T U u v (a ++ x :: b)) : Arm G T U x u (x :: a.reverse) := by
  have e : ((a ++ [x]) ++ b).Nodup := by simpa using h.nd
  have c : ((u :: (a ++ [x])) ++ (b ++ [v])).IsChain G.Adj := by
    simpa using h.chain
  have rev := c.left_of_append
  have r : (u :: (a ++ [x])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (rev.imp (fun _ _ e => e.symm))
  refine ⟨rfl,?_,?_,?_⟩
  · simpa using (List.nodup_reverse.mpr e.of_append_left)
  · simpa using r
  · intro w hw
    apply h.outside
    simp at hw ⊢;tauto

theorem right (h : Ear G T U u v (a ++ x :: b)) : Arm G T U x v (x :: b) := by
  have c : ((u :: a) ++ ((x :: b) ++ [v])).IsChain G.Adj := by simpa using h.chain
  exact ⟨rfl,h.nd.of_append_right,c.right_of_append,
    fun w hw => h.outside _ (List.mem_append_right a hw)⟩

theorem ordered (good : Good G T Y) (tu : T ⊆ U) (yt : Y ⊆ T)
    (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v) {m : List V}
    (h : Ear G T U u v (a ++ x :: (m ++ y :: b))) :
    Linked G U Y x y := by
  have e : Ear G T U u v ((a ++ x :: m) ++ y :: b) := by simpa using h
  have ds : (a ++ [x]).Disjoint (m ++ y :: b) := by
    apply List.disjoint_iff_ne.mpr
    exact (List.nodup_append.mp
      (show ((a ++ [x]) ++ (m ++ y :: b)).Nodup by simpa using h.nd)).2.2
  refine pairArms G good tu yt hu hv ne (left G h) (right G e) ?_
  have d := List.disjoint_reverse_left.mpr ((List.disjoint_append_right.mp ds).2)
  simpa using d

theorem extend (good : Good G T Y) (tu : T ⊆ U) (yt : Y ⊆ T)
    (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v)
    (h : Ear G T U u v L) (cover : ∀ r ∈ U, r ∈ T ∨ r ∈ L) :
    Good G U Y := by
  have one (x y : V) (hx : x ∈ L) (hy : y ∈ T) : Linked G U Y x y := by
    obtain ⟨a,b,e⟩ := List.mem_iff_append.mp hx
    have q := e ▸ h
    by_cases eq : u = y
    · exact pairArms G good tu yt hv hy (by grind) (right G q) (trivialArm G y) (by simp)
    exact pairArms G good tu yt hu hy eq (left G q) (trivialArm G y) (by simp)
  intro x hx y hy xy
  rcases cover x hx with xt|xl <;> rcases cover y hy with yt'|yl
  · exact pairArms G good tu yt xt yt' xy (trivialArm G x) (trivialArm G y) (by simp)
  · exact symm (one _ _ yl xt)
  · exact one _ _ xl yt'
  · obtain ⟨a,b,e⟩ := List.mem_iff_append.mp xl
    rw [e] at yl h
    rcases List.mem_append.mp yl with ya|yb
    · obtain ⟨p,m,rfl⟩ := List.mem_iff_append.mp ya
      exact symm (ordered G good tu yt hu hv ne (a:=p) (m:=m) (b:=b) (by simpa using h))
    · obtain ⟨m,r,rfl⟩ := List.mem_iff_append.mp ((List.mem_cons.mp yb).resolve_left xy.symm)
      exact ordered G good tu yt hu hv ne h

/-- Reach vertices off T, starting at u and represented by a simple
reversed path. This makes single-vertex extensions elementary. -/
def Reach (T S : Finset V) (u x : V) :=
  ∃ a : List V, Arm G T S x u a ∧ a ≠ []

theorem cross (nc : NoCut G S) (ts : T ⊆ S) (big : 2 ≤ #T) (proper : T ≠ S) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ∃ L : List V, L ≠ [] ∧ Ear G T S u v L := by
  classical
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #T by omega)
  have small := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ts,proper⟩)
  have e : T.erase w ∪ (S \ T) = S.erase w := by
    ext x
    simp only [mem_union,mem_erase,mem_sdiff]
    grind
  have dn : (S \ T).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset ts]; omega)
  have sep : Disjoint (T.erase w) (S \ T) := disjoint_sdiff.mono_left (erase_subset ..)
  obtain ⟨u,ut,x,xs,ux⟩ := nc w (ts hw) _ _ (card_pos.mp (by rw [card_erase_of_mem hw];omega)) dn sep e
  have um := (mem_erase.mp ut).2
  let R := (S \ T).filter (Reach G T S u)
  have xr : x ∈ R := mem_filter.mpr ⟨xs,[x],⟨rfl,by simp,by simp [ux.symm],
    by simpa using xs⟩,by simp⟩
  have rs : R ⊆ S.erase u := by
    intro a ha
    have p := mem_sdiff.mp (mem_filter.mp ha).1
    exact mem_erase.mpr ⟨fun e => p.2 (e.symm ▸ um),p.1⟩
  obtain ⟨z,zt,zu⟩ := exists_mem_ne big u
  have zf : z ∈ S.erase u \ R := mem_sdiff.mpr ⟨mem_erase.mpr ⟨zu,ts zt⟩,
    fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 zt⟩
  obtain ⟨a,ar,b,br,ab⟩ := nc u (ts um) _ _ ⟨x,xr⟩ ⟨z,zf⟩ disjoint_sdiff
    (union_sdiff_of_subset rs)
  obtain ⟨L,p,nl⟩ := (mem_filter.mp ar).2
  obtain ⟨be,bn⟩ := mem_sdiff.mp br
  obtain ⟨bu,bs⟩ := mem_erase.mp be
  obtain ⟨r,t,rfl⟩ := List.exists_cons_of_ne_nil nl
  have ra : r = a := Option.some.inj p.head
  subst r
  have bt : b ∈ T := by
    by_contra hn
    have b0 : b ∈ S \ T := mem_sdiff.mpr ⟨bs,hn⟩
    have out (w) (hw : w ∈ a :: t) : w ∈ R := by
      obtain ⟨s,d,e⟩ := List.mem_iff_append.mp hw
      refine mem_filter.mpr ⟨p.outside _ hw,w :: d,⟨rfl,?_,?_,?_⟩,by simp⟩
      · exact (show (s ++ w :: d).Nodup from e ▸ p.nd).of_append_right
      · have q := p.chain
        rw [e,List.append_assoc] at q
        exact q.right_of_append
      · intro v hv;apply p.outside;rw [e];exact List.mem_append_right s hv
    exact bn (mem_filter.mpr ⟨b0,b :: a :: t,
      ⟨rfl,List.nodup_cons.mpr ⟨fun h => bn (out _ h),p.nd⟩,
        List.IsChain.cons_cons ab.symm p.chain,by
          intro z hz; rcases List.mem_cons.mp hz with rfl|h
          · exact b0
          · exact p.outside _ h⟩,by simp⟩)
  refine ⟨u,um,b,bt,bu.symm,(a :: t).reverse,by simp,
    ⟨List.nodup_reverse.mpr p.nd,?_,fun w hw => p.outside _ (List.mem_reverse.mp hw)⟩⟩
  have h : (b :: ((a :: t) ++ [u])).IsChain G.Adj :=
    List.IsChain.cons_cons ab.symm p.chain
  have r : (b :: ((a :: t) ++ [u])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)
  simpa using r

theorem two (nc : NoCut G S) (sub : Y ⊆ S) (size : 2 ≤ #Y) (x y : V)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) : Linked G S Y x y := by
  classical
  let P := fun T => Y ⊆ T ∧ Good G T Y
  have py : P Y := ⟨Subset.refl _,fun u hu v hv uv =>
    ⟨[u],[v],root G hu,root G hv,by simp [uv.symm]⟩⟩
  obtain ⟨T,hT,best⟩ := exists_max_image (S.powerset.filter P) card
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr sub,py⟩⟩
  obtain ⟨ts,yt,good⟩ := mem_filter.mp hT
  have t := mem_powerset.mp ts
  by_cases e : T = S
  · subst T
    exact good _ hx _ hy ne
  obtain ⟨u,ut,v,vt,uv,L,np,h⟩ := cross G nc t (size.trans (card_le_card yt)) e
  let U := T ∪ L.toFinset
  have us : U ⊆ S := union_subset t (fun _ h' =>
    (mem_sdiff.mp (h.outside _ (List.mem_toFinset.mp h'))).1)
  have tu : T ⊆ U := subset_union_left
  have ear : Ear G T U u v L := ⟨h.nd,h.chain,fun w hw =>
    mem_sdiff.mpr ⟨mem_union_right _ (List.mem_toFinset.mpr hw),
      (mem_sdiff.mp (h.outside _ hw)).2⟩⟩
  have gu := extend G good tu yt ut vt uv ear (fun _ hm =>
    (mem_union.mp hm).imp_right List.mem_toFinset.mp)
  have eq := eq_of_subset_of_card_le tu (best U (mem_filter.mpr
    ⟨mem_powerset.mpr us,yt.trans tu,gu⟩))
  obtain ⟨a,b,he⟩ := List.exists_cons_of_ne_nil np
  have al : a ∈ L := by rw [he];simp
  have au : a ∈ U := mem_union_right _ (List.mem_toFinset.mpr al)
  exact False.elim ((mem_sdiff.mp (h.outside _ al)).2 (eq.symm ▸ au))

end Erdos556.OddLinkage
#print axioms Erdos556.OddLinkage.two
