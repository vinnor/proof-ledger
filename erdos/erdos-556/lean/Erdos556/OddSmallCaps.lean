import Erdos556.OddTwoColourRamsey

/-! Sharp side caps under two prescribed path lengths.

This is the assignment and residual-pair part of the low odd cases,
in a form that works for all k ≥ 4.  No claim of path existence is
implicit in the statement.  Assignment is through the corrected d+2
insertion lemma on the restored cliques. -/
namespace Erdos556.OddSmall
open Finset Repair
variable {m k : ℕ} {c : Coloring m} {g : Color} {A B X T : Finset (Vertex m)}

def Blank (c : Coloring m) (g : Color) (A : Finset (Vertex m)) :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → c.color a b ≠ g

def hits (c : Coloring m) (g : Color) (A : Finset (Vertex m)) (x : Vertex m) :=
  A.filter fun a => c.color x a = g

theorem Blank.asList (free : Blank c g A) : Free c g A.toList :=
  fun a ha b hb => free a (mem_toList.mp ha) b (mem_toList.mp hb)

theorem Blank.bound (free : Blank c g A) (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) : #A ≤ 4*k := by
  simpa using (sideBound (by omega : 2 ≤ k) avoid (sideLawExact hk avoid)
    A.nodup_toList free.asList).1

/-- Every vertex of X with at most two green contacts can be assigned
on a usable side. This only uses the weakest demand threshold. -/
theorem Blank.capacity (free : Blank c g A) (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (big : 3*k+2 ≤ #A)
    (sep : Disjoint X A) (few : ∀ x ∈ X, #(hits c g A x) ≤ 2) :
    #X + #A ≤ 4*k := by
  have nd : (X.toList ++ A.toList).Nodup :=
    List.nodup_append.mpr ⟨X.nodup_toList,A.nodup_toList,
      fun x hx y hy e => disjoint_left.mp sep (mem_toList.mp hx) (e ▸ mem_toList.mp hy)⟩
  obtain ⟨cap,rest⟩ := sideBound (by omega : 2 ≤ k) avoid (sideLawExact hk avoid)
    A.nodup_toList free.asList
  have result := sideCapacity (by omega : 2 ≤ k) avoid nd rest
  rw [List.countP_eq_length.mpr] at result
  · rw [length_toList] at cap
    rw [length_toList,length_toList] at result
    omega
  intro x hx
  have cnt : contacts c x g A.toList = #(hits c g A x) := by
    unfold contacts hits
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (A.nodup_toList.filter _),
      List.toFinset_filter,toList_toFinset]
    simp
  have := few x (mem_toList.mp hx)
  simp only [demand,decide_eq_true_eq,cnt,length_toList]
  omega

/-- The exact two local obstructions entailed by paths between prescribed
ends: an outsider cannot join both shores, and a pair of joined outsiders
cannot see distinct representatives on the same shore. -/
structure Guards (c : Coloring m) (g : Color) (A B X : Finset (Vertex m)) : Prop where
  left : Blank c g A
  right : Blank c g B
  sides : Disjoint A B
  away : Disjoint X A
  apart : Disjoint X B
  all : #A + #B + #X = m
  opposite : ∀ x ∈ X, ∀ a ∈ A, ∀ b ∈ B, c.color x a = g → c.color x b ≠ g
  pair : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c.color x y = g →
    ∀ a ∈ A, ∀ b ∈ A, c.color x a = g → c.color y b = g → a = b

namespace Guards

variable (s : Guards c g A B X) (hk : 4 ≤ k) (ord : m = 8*k+1)
  (avoid : ¬ HasMonoCycle c (2*k+1))

include s in
theorem highBlank : Blank c g (B ∪ X.filter fun x => 2 ≤ #(hits c g A x)) := by
  intro x hx y hy ne
  let H := X.filter fun z => 2 ≤ #(hits c g A z)
  have two (z : Vertex m) (hz : z ∈ H) :
      ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ c.color z a = g ∧ c.color z b = g := by
    obtain ⟨a,pa,b,pb,ne⟩ := one_lt_card.mp (mem_filter.mp hz).2
    exact ⟨a,(mem_filter.mp pa).1,b,(mem_filter.mp pb).1,ne,
      (mem_filter.mp pa).2,(mem_filter.mp pb).2⟩
  have cross (z w : Vertex m) (hz : z ∈ H) (hw : w ∈ B) : c.color z w ≠ g := by
    obtain ⟨a,ha,_,_,_,e,_⟩ := two z hz
    exact s.opposite z (mem_filter.mp hz).1 a ha w hw e
  rcases mem_union.mp hx with b|p <;> rcases mem_union.mp hy with d|q
  · exact s.right _ b _ d ne
  · rw [c.symmetric]; exact cross y x q b
  · exact cross x y p d
  intro edge
  obtain ⟨a,ha,b,hb,ab,ea,eb⟩ := two x p
  obtain ⟨u,hu,_,_,_,eu,_⟩ := two y q
  have f := s.pair x (mem_filter.mp p).1 y (mem_filter.mp q).1 ne edge
  exact ab ((f _ ha _ hu ea eu).trans (f _ hb _ hu eb eu).symm)

private theorem supplement {Y : Finset (Vertex m)} {j : ℕ}
    (hk : 4 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (sep : Disjoint Y A) (sub : T ⊆ Y) (low : #T + j ≤ 2)
    (free : Blank c g (A ∪ T)) (big : 3*k+2 ≤ #A + #T)
    (few : ∀ x ∈ Y, #(hits c g A x) ≤ j) :
    #Y + #A ≤ 4*k := by
  have plus : #(A ∪ T) = #A + #T := card_union_of_disjoint (sep.symm.mono_right sub)
  have apart : Disjoint (Y \ T) (A ∪ T) := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    exact (mem_union.mp h).elim (disjoint_left.mp sep h1) h2
  have cap := free.capacity hk avoid (by omega) apart (by
    intro x hx
    have l := few x (mem_sdiff.mp hx).1
    unfold hits at l ⊢
    rw [filter_union]
    exact (card_union_le ..).trans ((Nat.add_le_add l (card_filter_le ..)).trans (by omega)))
  have := card_sdiff_add_card_eq_card sub
  omega

include s hk ord avoid in
/-- A shore remains below the usability threshold, even if enlarged
by one outsider free of contacts on that shore. -/
theorem ceiling (sub : T ⊆ X) (one : #T ≤ 1) (free : Blank c g (A ∪ T)) :
    #A + #T ≤ 3*k+1 := by
  by_contra! big
  let H := X.filter fun x => 2 ≤ #(hits c g A x)
  have high : #(B ∪ H) ≤ 4*k := s.highBlank.bound hk avoid
  rw [card_union_of_disjoint (s.apart.symm.mono_right (filter_subset ..))] at high
  have low : #(X \ H) + #A ≤ 4*k := by
    refine supplement (T:=T) (j:=1) hk avoid (s.away.mono_left sdiff_subset)
      ?_ (by omega) free (by omega) ?_
    · intro x hx
      refine mem_sdiff.mpr ⟨sub hx,fun h => ?_⟩
      obtain ⟨a,pa,_,_,_⟩ := one_lt_card.mp (mem_filter.mp h).2
      obtain ⟨ha,e⟩ := mem_filter.mp pa
      exact free x (mem_union_right _ hx) a (mem_union_left _ ha)
        (fun eq => disjoint_left.mp s.away (sub hx) (eq.symm ▸ ha)) e
    intro x hx
    obtain ⟨hx,no⟩ := mem_sdiff.mp hx
    by_contra! h
    exact no (mem_filter.mpr ⟨hx,h⟩)
  have := card_sdiff_add_card_eq_card (show H ⊆ X from filter_subset ..)
  have n := s.all
  change #B + #H ≤ 4*k at high
  omega

include s hk ord avoid in
theorem small : #A ≤ 3*k+1 := by
  simpa using s.ceiling hk ord avoid (T:=∅) (empty_subset _) (by simp) (by simpa using s.left)

private theorem enlarge (free : Blank c g A) (extra : Blank c g T)
    (miss : ∀ x ∈ T, ∀ a ∈ A, c.color x a ≠ g) : Blank c g (A ∪ T) := by
  intro x hx y hy ne
  rcases mem_union.mp hx with a|u <;> rcases mem_union.mp hy with b|v
  · exact free _ a _ b ne
  · rw [c.symmetric]; exact miss _ v _ a
  · exact miss _ u _ b
  · exact extra _ u _ v ne

include s hk ord avoid in
theorem touches (large : #A = 3*k+1) (x : Vertex m) (hx : x ∈ X) :
    ∃ a ∈ A, c.color x a = g := by
  by_contra! miss
  have free := enlarge (T:={x}) s.left (by simp [Blank]) (by simpa using miss)
  have := s.ceiling hk ord avoid (singleton_subset_iff.mpr hx) (by simp) free
  rw [card_singleton] at this
  omega

include s hk ord avoid in
private theorem joined (large : #A = 3*k+1) (other : #B = 3*k)
    (x : Vertex m) (hx : x ∈ X) (y : Vertex m) (hy : y ∈ X) (ne : x ≠ y) :
    c.color x y = g := by
  have miss (z : Vertex m) (hz : z ∈ X) (b : Vertex m) (hb : b ∈ B) : c.color z b ≠ g := by
    obtain ⟨a,ha,h⟩ := s.touches hk ord avoid large z hz
    exact s.opposite z hz a ha b hb h
  by_contra edge
  have free : Blank c g {x,y} := by
    intro u hu v hv d
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact absurd rfl d
    · exact edge
    · rw [c.symmetric]; exact edge
    · exact absurd rfl d
  have sub : ({x,y} : Finset _) ⊆ X := by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption
  have nt : #({x,y} : Finset _) = 2 := by simp [ne]
  have cap := supplement (j:=0) hk avoid s.apart sub (by omega)
    (enlarge s.right free fun z hz => miss z (sub hz)) (by omega) (by
      intro z hz
      have eq : hits c g B z = ∅ := eq_empty_iff_forall_notMem.mpr fun b h =>
        miss z hz b (mem_filter.mp h).1 (mem_filter.mp h).2
      simp [eq])
  have n := s.all
  omega

include s hk ord avoid in
/-- A shore of order 3k+1 forces the other shore to have order < 3k.
In the borderline case all 2k outsiders form a clique and have a
common contact, giving a simple (2k+1)-cycle. -/
theorem narrow (t : Guards c g B A X) (large : #A = 3*k+1) :
    #B < 3*k := by
  by_contra! bad
  have n := s.all
  have le := t.small hk ord avoid
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #X by omega)
  obtain ⟨a,ha,e⟩ := s.touches hk ord avoid large x hx
  have other : #B = 3*k := by
    by_contra no
    obtain ⟨b,hb,f⟩ := t.touches hk ord avoid (by omega) x hx
    exact s.opposite _ hx _ ha _ hb e f
  have link := s.joined hk ord avoid large other
  have fixed (y : Vertex m) (hy : y ∈ X) : c.color y a = g := by
    by_cases ne : x = y
    · exact ne ▸ e
    obtain ⟨b,hb,f⟩ := s.touches hk ord avoid large y hy
    exact (s.pair x hx y hy ne (link x hx y hy ne) a ha b hb e f).symm ▸ f
  have cl : Clique c g (a :: X.toList) := by
    intro u hu v hv d
    simp only [List.mem_cons,mem_toList] at hu hv
    rcases hu with rfl|hu <;> rcases hv with rfl|hv
    · exact absurd rfl d
    · rw [c.symmetric]; exact fixed _ hv
    · exact fixed _ hu
    · exact link _ hu _ hv d
  have nd : (a :: X.toList).Nodup := List.nodup_cons.mpr
    ⟨fun h => disjoint_left.mp s.away (mem_toList.mp h) ha,X.nodup_toList⟩
  exact avoid (cliqueCycle cl nd (by omega) (by rw [List.length_cons,length_toList]; omega))

include s hk ord avoid in
theorem floor (t : Guards c g B A X) : 2*k+1 ≤ #X := by
  have n := s.all
  have a := s.small hk ord avoid
  have b := t.small hk ord avoid
  have l := s.narrow hk ord avoid t
  have r := t.narrow hk ord avoid s
  omega

end Guards

#print axioms Erdos556.OddSmall.Guards.floor

open Repair.TwoColour

/-- Prescribed path lengths are measured here in *vertices*. -/
def route (c : Coloring m) (g : Color) (S : Finset (Vertex m))
    (a b : Vertex m) (q : ℕ) : Prop :=
  ∃ P : List (Vertex m), PathOn (c.colourGraph g) S a b P ∧ P.length = q

variable {x y a b : Vertex m}

theorem route.one (p : route c g T a b (2*k)) (hx : x ∉ T)
    (xa : c.color x a = g) (xb : c.color x b = g) : HasMonoCycle c (2*k+1) := by
  obtain ⟨P,⟨nd,sub,ch,f,l⟩,len⟩ := p
  have ax : (c.colourGraph g).Adj x a := by
    refine ⟨fun e => hx (e.symm ▸ sub _ (List.mem_of_mem_head? f)),xa⟩
  have bx : (c.colourGraph g).Adj x b := by
    refine ⟨fun e => hx (e.symm ▸ sub _ (List.mem_of_mem_getLast? l)),xb⟩
  have nd' : (x :: P).Nodup := List.nodup_cons.mpr ⟨fun z => hx (sub _ z),nd⟩
  have ch' : (x :: P).IsChain (c.colourGraph g).Adj :=
    ch.cons (by simpa [f] using ax)
  have h := cycleOfList (S:=univ) nd' (fun _ _ => mem_univ _) rfl
    (by simp [List.getLast?_cons,l]) ch' bx.symm
  rw [List.length_cons,len] at h
  obtain ⟨u,i,_,e⟩ := h
  exact ⟨u,g,fun _ _ h => i h,fun t => (e t).2⟩

theorem route.two (p : route c g T a b (2*k-1)) (hk : 1 ≤ k)
    (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (xa : c.color x a = g) (yb : c.color y b = g) (xy : c.color x y = g) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨P,⟨nd,sub,ch,f,l⟩,len⟩ := p
  have ax : (c.colourGraph g).Adj x a :=
    ⟨fun e => hx (e.symm ▸ sub _ (List.mem_of_mem_head? f)),xa⟩
  have by' : (c.colourGraph g).Adj y b :=
    ⟨fun e => hy (e.symm ▸ sub _ (List.mem_of_mem_getLast? l)),yb⟩
  have ex : (c.colourGraph g).Adj x y := ⟨ne,xy⟩
  have nd' : (y :: x :: P).Nodup :=
    List.nodup_cons.mpr ⟨fun z => (List.mem_cons.mp z).elim ne.symm (fun h => hy (sub _ h)),
      List.nodup_cons.mpr ⟨fun z => hx (sub _ z),nd⟩⟩
  have ch' : (x :: P).IsChain (c.colourGraph g).Adj := ch.cons (by simpa [f] using ax)
  have ch'' : (y :: x :: P).IsChain (c.colourGraph g).Adj := ch'.cons (by simpa using ex.symm)
  have h := cycleOfList (S:=univ) nd' (fun _ _ => mem_univ _) rfl
    (by simp [List.getLast?_cons,l]) ch'' by'.symm
  rw [List.length_cons,List.length_cons,len,show 2*k-1+1+1 = 2*k+1 by omega] at h
  obtain ⟨u,i,_,e⟩ := h
  exact ⟨u,g,fun _ _ h => i h,fun t => (e t).2⟩

/-- The F/G outsider floor, without assuming either optimality or
a singleton-degree bound. The two path lengths are explicit premises. -/
theorem pathFloor (hk : 4 ≤ k) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (left : Blank c g A)
    (right : Blank c g B) (sides : Disjoint A B)
    (cross : ∀ a ∈ A, ∀ b ∈ B, route c g (A ∪ B) a b (2*k))
    (sameA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → route c g (A ∪ B) a b (2*k-1))
    (sameB : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → route c g (A ∪ B) a b (2*k-1)) :
    2*k+1 ≤ #(univ \ (A ∪ B)) := by
  let U := univ \ (A ∪ B)
  have away (x : Vertex m) (hx : x ∈ U) : x ∉ A ∪ B := (mem_sdiff.mp hx).2
  have ad := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ U → x ∈ A → False from
    fun _ hx ha => away _ hx (mem_union_left _ ha))
  have bd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ U → x ∈ B → False from
    fun _ hx hb => away _ hx (mem_union_right _ hb))
  have sum : #A + #B + #U = m := by
    have h : #U + #(A ∪ B) = m := (card_sdiff_add_card_eq_card (subset_univ _)).trans (by simp)
    rw [card_union_of_disjoint sides] at h
    omega
  have s : Guards c g A B U := by
    refine ⟨left,right,sides,ad,bd,sum,?_,?_⟩
    · intro x hx a ha b hb xa xb
      exact avoid ((cross a ha b hb).one (away x hx) xa xb)
    · intro x hx y hy ne edge a ha b hb xa yb
      by_contra d
      exact avoid ((sameA a ha b hb d).two (by omega) (away x hx) (away y hy) ne xa yb edge)
  refine s.floor hk ord avoid ⟨right,left,sides.symm,bd,ad,by omega,?_,?_⟩
  · intro x hx b hb a ha xb xa
    exact s.opposite x hx a ha b hb xa xb
  · intro x hx y hy ne edge a ha b hb xa yb
    by_contra d
    exact avoid ((sameB a ha b hb d).two (by omega) (away x hx) (away y hy) ne xa yb edge)

#print axioms Erdos556.OddSmall.pathFloor
end Erdos556.OddSmall
