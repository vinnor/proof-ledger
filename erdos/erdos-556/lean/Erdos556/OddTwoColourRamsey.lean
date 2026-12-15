import Erdos556.OddParitySeed
import Erdos556.EvenCore

/-!
A direct longest-cycle extension for a two-colour side.
Pair off consecutive vertices on a longest red cycle. Each exterior red
component misses at least one endpoint of each pair in red: otherwise a
red path through that component replaces the edge and lengthens the cycle.
Choose h+2 exterior vertices, with h the integer half-length. For a
disconnected exterior, first concatenate paths belonging to one component,
then concatenate any two of three paths seeing a common blue endpoint
of the next pair. This leaves two paths with blue edges across their ends.
-/
namespace Erdos556.Repair.TwoColour
open Finset SimpleGraph Levels
variable {V : Type} {B R : SimpleGraph V} {D : Finset V}

structure Chunk (B : SimpleGraph V) (D : Finset V) where
  p : List V
  a : V
  b : V
  start : p.head? = some a
  finish : p.getLast? = some b
  first : a ∈ D
  last : b ∈ D
  chain : p.IsChain B.Adj

namespace Chunk
variable (X Y : Chunk B D)

theorem ne : X.p ≠ [] := fun e => by have := X.start; simp [e] at this

def join (z : V) (u : B.Adj X.a z) (v : B.Adj Y.a z) : Chunk B D where
  p := X.p.reverse ++ z :: Y.p
  a := X.b
  b := Y.b
  start := by rw [List.head?_append_of_ne_nil _ (by simpa using X.ne),
    List.head?_reverse, X.finish]
  finish := by rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons,
    Y.finish]; rfl
  first := X.last
  last := Y.last
  chain := by
    have a : X.p.reverse.IsChain B.Adj := List.isChain_reverse.mpr
      (X.chain.imp fun {_ _} h => h.symm)
    have b := Y.chain.cons (x:=z) (by simpa [Y.start] using v.symm)
    exact a.append b (by simpa [List.getLast?_reverse,X.start] using u)

def End (x : V) := x = X.a ∨ x = X.b

def Apart (E : V → V → Prop) (X Y : Chunk B D) :=
  ∀ x, X.End x → ∀ y, Y.End y → ¬ E x y

def Pure (E : V → V → Prop) (X : Chunk B D) := E X.a X.b

def flat (L : List (Chunk B D)) := L.flatMap Chunk.p

lemma flat_perm {A L : List (Chunk B D)} (h : A.Perm L) : (flat A).Perm (flat L) :=
  (h.map Chunk.p).flatten

lemma join_perm (z : V) (u : B.Adj X.a z) (v : B.Adj Y.a z)
    (L : List (Chunk B D)) :
    (flat (join X Y z u v :: L)).Perm (z :: flat (X :: Y :: L)) := by
  simp only [flat, List.flatMap_cons,join, List.append_assoc,List.cons_append]
  exact List.perm_middle.trans
    (List.Perm.cons z ((List.reverse_perm X.p).append_right _))

end Chunk

open Chunk

def slots (A : List (V × V)) := A.flatMap (fun t => [t.1,t.2])

def See (B : SimpleGraph V) (e : V × V) (x y : V) :=
  (B.Adj x e.1 ∧ B.Adj y e.1) ∨ (B.Adj x e.2 ∧ B.Adj y e.2)

lemma choice3 {e : V × V} {x y z : V}
    (a : See B e x x) (b : See B e y y) (c : See B e z z) :
    See B e x y ∨ See B e x z ∨ See B e y z := by
  unfold See at *
  grind

variable {E : V → V → Prop}

def mixed (E : V → V → Prop) (L : List (Chunk B D)) :=
  (∀ X ∈ L, Pure E X) ∧ ¬ (∃ x, ∀ X ∈ L, E x X.a)

lemma mixed_perm {L L' : List (Chunk B D)} (p : L.Perm L') (h : mixed E L) : mixed E L' :=
  ⟨fun X hx => h.1 X (p.mem_iff.mpr hx), fun ⟨x,hx⟩ =>
    h.2 ⟨x,fun X hm => hx X (p.mem_iff.mp hm)⟩⟩

lemma mergeMixed (eq : Equivalence E) {X Y : Chunk B D} {L : List (Chunk B D)}
    (h : mixed E (X :: Y :: L)) (rel : E X.a Y.a)
    (z : V) (u : B.Adj X.a z) (v : B.Adj Y.a z) :
    mixed E (X.join Y z u v :: L) := by
  have e : E X.a X.b := h.1 X (by simp)
  have f : E Y.a Y.b := h.1 Y (by simp)
  constructor
  · intro P hp
    rcases List.mem_cons.mp hp with hP|hP
    · subst P
      exact eq.trans (eq.symm e) (eq.trans rel f)
    · exact h.1 _ (by simp [hP])
  · rintro ⟨x,hx⟩
    have a := eq.trans (hx _ (List.mem_cons_self ..)) (eq.symm e)
    apply h.2
    refine ⟨x,?_⟩
    simp only [List.forall_mem_cons]
    exact ⟨a,eq.trans a rel,fun P hm => hx P (List.mem_cons_of_mem _ hm)⟩

lemma mergeApart {X Y : Chunk B D} {L : List (Chunk B D)}
    (h : (X :: Y :: L).Pairwise (Apart E))
    (z : V) (u : B.Adj X.a z) (v : B.Adj Y.a z) :
    (X.join Y z u v :: L).Pairwise (Apart E) := by
  simp only [List.pairwise_cons,List.forall_mem_cons] at h ⊢
  refine ⟨?_,h.2.2⟩
  intro P hp x hx y hy
  rcases hx with rfl|rfl
  · exact h.1.2 P hp _ (Or.inr rfl) _ hy
  · exact h.2.1 P hp _ (Or.inr rfl) _ hy

lemma extract {A : Type} (Q : A → A → Prop) (L : List A) (h : ¬L.Pairwise Q) :
    ∃ X Y T, L.Perm (X :: Y :: T) ∧ ¬ Q X Y := by
  classical
  induction L with
  | nil => simp at h
  | cons X L ih =>
    by_cases hp : L.Pairwise Q
    · have bad : ¬ ∀ Y ∈ L, Q X Y := fun k => h (List.pairwise_cons.mpr ⟨k,hp⟩)
      push Not at bad
      obtain ⟨Y,m,q⟩ := bad
      exact ⟨X,Y,L.erase Y,.cons _ (List.perm_cons_erase m),q⟩
    · obtain ⟨Y,Z,T,p,q⟩ := ih hp
      exact ⟨Y,Z,X::T, (p.cons X).trans ((List.Perm.swap _ _ _).trans
        ((List.Perm.swap _ _ _).cons Y)),q⟩

lemma selectPair (eq : Equivalence E) {L : List (Chunk B D)} (sz : 3 ≤ L.length)
    (inv : mixed E L ∨ L.Pairwise (Apart E)) {e : V × V}
    (see : ∀ x ∈ D, ∀ y ∈ D, E x y → See B e x y) :
    ∃ X Y T, L.Perm (X :: Y :: T) ∧ See B e X.a Y.a ∧
      (∀ z u v, mixed E (X.join Y z u v :: T) ∨
        (X.join Y z u v :: T).Pairwise (Apart E)) := by
  by_cases ap : L.Pairwise (Apart E)
  · match L with
    | X :: Y :: Z :: T =>
      have h (P : Chunk B D) := see P.a P.first P.a P.first (eq.refl _)
      have takePair (A F : Chunk B D) (W : List (Chunk B D))
          (p : (X :: Y :: Z :: T).Perm (A :: F :: W)) (s : See B e A.a F.a) :
          ∀ z u v, mixed E (A.join F z u v :: W) ∨
            (A.join F z u v :: W).Pairwise (Apart E) := by
        have sym : ∀ {P Q : Chunk B D}, Apart E P Q → Apart E Q P :=
          fun {_ _} k x hx y hy z => k y hy x hx (eq.symm z)
        exact fun z u v => Or.inr (mergeApart ((p.pairwise_iff sym).mp ap) z u v)
      rcases choice3 (h X) (h Y) (h Z) with a|a|a
      · exact ⟨X,Y,Z::T,.refl _,a,takePair X Y _ (.refl _) a⟩
      · have p := (List.Perm.swap Z Y T).cons X
        exact ⟨X,Z,Y::T,p,a,takePair X Z _ p a⟩
      · have p := (List.Perm.swap Y X (Z::T)).trans ((List.Perm.swap Z X T).cons Y)
        exact ⟨Y,Z,X::T,p,a,takePair Y Z _ p a⟩
    | [] | [_] | [_,_] => simp at sz
  obtain ⟨X,Y,T,p,h⟩ := extract _ _ ap
  have m := mixed_perm p (inv.resolve_right ap)
  have ex : E X.a X.b := m.1 _ (by simp)
  have ey : E Y.a Y.b := m.1 _ (by simp)
  have rel : E X.a Y.a := by
    by_contra n
    apply h
    intro a ha b hb hab
    have ax : E X.a a := ha.elim (fun e => e ▸ eq.refl _) (fun e => e.symm ▸ ex)
    have byy : E Y.a b := hb.elim (fun e => e ▸ eq.refl _) (fun e => e.symm ▸ ey)
    exact n (eq.trans ax (eq.trans hab (eq.symm byy)))
  exact ⟨X,Y,T,p,see _ X.first _ Y.first rel,fun z u v => Or.inl (mergeMixed eq m rel z u v)⟩

lemma finalApart (eq : Equivalence E) (X Y : Chunk B D)
    (inv : mixed E [X,Y] ∨ [X,Y].Pairwise (Apart E)) : Apart E X Y := by
  rcases inv with h|h
  · have ex : E X.a X.b := h.1 _ (by simp)
    have ey : E Y.a Y.b := h.1 _ (by simp)
    intro x hx y hy e
    have ax : E X.a x := hx.elim (fun e => e ▸ eq.refl _) (fun e => e.symm ▸ ex)
    have byy : E Y.a y := hy.elim (fun e => e ▸ eq.refl _) (fun e => e.symm ▸ ey)
    apply h.2
    refine ⟨X.a,?_⟩
    simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨eq.refl _,eq.trans ax (eq.trans e (eq.symm byy))⟩
  · exact (List.pairwise_cons.mp h).1 Y (by simp)

lemma cycleOfList {L : List V} {S : Finset V} {x y : V} (nd : L.Nodup)
    (sub : ∀ z ∈ L, z ∈ S) (a : L.head? = some x) (b : L.getLast? = some y)
    (ch : L.IsChain B.Adj) (e : B.Adj y x) : Occurs B S L.length := by
  have pos : 0 < L.length := by cases L <;> simp_all
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem pos] at a
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at b
  refine ⟨L.get,List.nodup_iff_injective_get.mp nd,
    fun i => sub _ (List.get_mem ..),?_⟩
  intro i
  change B.Adj L[i.val] L[(next i).val]
  by_cases h : i.val+1 < L.length
  · simpa only [next_val_of_lt h] using ch.getElem i.val h
  · have r : (next i).val = 0 := next_val_of_last (by omega)
    have s : i.val = L.length - 1 := by omega
    simpa only [s,r,Option.some.inj a,Option.some.inj b] using e

lemma complete (eq : Equivalence E) {L : List (Chunk B D)} {A : List (V × V)}
    {S : Finset V} (sz : L.length = A.length + 2)
    (nd : (slots A ++ flat L).Nodup) (sub : ∀ z ∈ slots A ++ flat L, z ∈ S)
    (inv : mixed E L ∨ L.Pairwise (Apart E))
    (see : ∀ e ∈ A, ∀ x ∈ D, ∀ y ∈ D, E x y → See B e x y)
    (cross : ∀ x ∈ D, ∀ y ∈ D, ¬ E x y → B.Adj x y) :
    Occurs B S ((flat L).length + A.length) := by
  induction A generalizing L with
  | nil =>
    match L with
    | [X,Y] =>
      have ap := finalApart eq X Y inv
      have u := cross X.b X.last Y.a Y.first (ap _ (.inr rfl) _ (.inl rfl))
      have v := cross Y.b Y.last X.a X.first
        (fun r => ap _ (.inl rfl) _ (.inr rfl) (eq.symm r))
      simp only [slots,List.flatMap_nil,List.nil_append,flat,List.flatMap_cons,
        List.append_nil,List.length_nil,Nat.add_zero] at nd sub ⊢
      exact cycleOfList nd sub (by rw [List.head?_append_of_ne_nil _ X.ne,X.start])
        (by rw [List.getLast?_append_of_ne_nil _ Y.ne,Y.finish])
        (X.chain.append Y.chain (by simpa [X.finish,Y.start] using u)) v
    | [] | [_] | _ :: _ :: _ :: _ => simp at sz
  | cons e A ih =>
    obtain ⟨X,Y,T,p,h,next⟩ := selectPair eq (L:=L) (by simp at sz; omega)
      inv (see e (by simp))
    obtain ⟨z,hz,u,v⟩ : ∃ z ∈ [e.1,e.2], B.Adj X.a z ∧ B.Adj Y.a z := by
      rcases h with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨_,by simp,a,b⟩
      · exact ⟨_,by simp,a,b⟩
    let M := X.join Y z u v :: T
    have pm : (flat M).Perm (z :: flat L) :=
      (join_perm X Y z u v T).trans ((flat_perm p.symm).cons z)
    have pm' := (pm.append_left (slots A)).trans List.perm_middle
    have ss : (z :: (slots A ++ flat L)).Sublist (slots (e :: A) ++ flat L) := by
      simp only [slots,List.flatMap_cons,List.append_assoc]
      exact (List.singleton_sublist.mpr hz).append (List.Sublist.refl _)
    have q : M.length = A.length+2 := by
      have := p.length_eq
      simp only [M,List.length_cons] at this sz ⊢; omega
    have t := ih q (pm'.nodup_iff.mpr (nd.sublist ss))
      (fun x hx => sub x (ss.subset (pm'.mem_iff.mp hx))) (next z u v)
      (fun x hx => see x (List.mem_cons_of_mem _ hx))
    have len := pm.length_eq
    rw [List.length_cons] at len
    rwa [List.length_cons,show (flat L).length + (A.length+1) = (flat M).length + A.length by omega]

variable {S : Finset V} {h : ℕ}

def Chunk.single (B : SimpleGraph V) (D : Finset V) (x : ↥D) : Chunk B D :=
  ⟨[x.val],x.val,x.val,rfl,rfl,x.property,x.property,by simp⟩

lemma detached (eq : Equivalence E) {A : List (V × V)} (len : A.length = h)
    (nd : (slots A).Nodup) (sub : ∀ z ∈ slots A, z ∈ S ∧ z ∉ D)
    (inc : D ⊆ S) (big : h+2 ≤ #D)
    (sep : ∃ x ∈ D, ∃ y ∈ D, ¬ E x y)
    (see : ∀ e ∈ A, ∀ x ∈ D, ∀ y ∈ D, E x y → See B e x y)
    (cross : ∀ x ∈ D, ∀ y ∈ D, ¬ E x y → B.Adj x y) :
    Occurs B S (2*h+2) := by
  classical
  obtain ⟨x,hx,y,hy,no⟩ := sep
  have mk : ({x,y} : Finset V) ⊆ D := insert_subset hx (singleton_subset_iff.mpr hy)
  have lim : #({x,y} : Finset V) ≤ h+2 :=
    (card_insert_le x {y}).trans (by simp)
  obtain ⟨U,xy,ud,cu⟩ := exists_subsuperset_card_eq mk lim big
  let f : ↥U → ↥D := fun z => ⟨z.val,ud z.property⟩
  let L := U.attach.toList.map (fun z => Chunk.single B D (f z))
  have flatEq : flat L = U.attach.toList.map (fun z => z.val) := by
    simp [L,flat,Chunk.single,f,List.flatMap_map]
  have cp : (flat L).length = h+2 := by simp [flatEq,cu]
  have md (z : V) : z ∈ flat L ↔ z ∈ U := by simp [flatEq]
  have dL : (flat L).Nodup := by
    rw [flatEq]
    exact (nodup_toList _).map (fun {_ _} e => Subtype.ext e)
  have dz := nd.append dL (fun z hz hm => (sub z hz).2 (ud ((md z).mp hm)))
  have sl : ∀ z ∈ slots A ++ flat L, z ∈ S := by
    intro z hz
    exact (List.mem_append.mp hz).elim (fun e => (sub z e).1)
      (fun e => inc (ud ((md z).mp e)))
  have mix : mixed E L := by
    constructor
    · intro X hm
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
      exact eq.refl _
    · rintro ⟨z,hz⟩
      have aux (u : V) (hu : u ∈ U) : E z u :=
        hz (Chunk.single B D (f ⟨u,hu⟩))
          (List.mem_map.mpr ⟨⟨u,hu⟩,by simp,rfl⟩)
      exact no (eq.trans (eq.symm (aux x (xy (by simp)))) (aux y (xy (by simp))))
  have result := complete eq (L:=L) (A:=A) (by simp [L,len,cu]) dz sl (.inl mix) see cross
  rwa [cp,len,show h+2+h = 2*h+2 by omega] at result

/-- The ring can be sampled as any h disjoint consecutive pairs. -/
lemma matching {n : ℕ} {f : Fin n → V} (fi : Function.Injective f)
    (le : 2*h ≤ n) :
    ∃ A : List (V × V), A.length = h ∧ (slots A).Nodup ∧
      (∀ e ∈ A, ∃ i : Fin n, e = (f i, f (next i))) := by
  induction h with
  | zero => exact ⟨[],rfl,by simp [slots],by simp⟩
  | succ h ih =>
    -- Work instead with an explicit prefix, to avoid wrapping in a shorter cycle.
    clear ih
    let q : ℕ → V := fun i => f ⟨i%n,Nat.mod_lt _ (by omega)⟩
    have aux (k : ℕ) (hk : 2*k ≤ n) :
        ∃ A : List (V × V), A.length = k ∧ (slots A).Nodup ∧
          (∀ z ∈ slots A, ∃ i < 2*k, z = q i) ∧
          (∀ e ∈ A, ∃ i : Fin n, e = (f i, f (next i))) := by
      induction k with
      | zero => exact ⟨[],rfl,by simp [slots],by simp [slots],by simp⟩
      | succ k ih =>
        obtain ⟨A,l,d,s,t⟩ := ih (by omega)
        have qi (i j : ℕ) (hi : i < n) (hj : j < n) (e : q i = q j) : i = j := by
          have r := congrArg Fin.val (fi e)
          change i%n = j%n at r
          simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using r
        have fr (i : ℕ) (lo : 2*k ≤ i) (hi : i < n) : q i ∉ slots A := by
          intro m
          obtain ⟨j,hj,e⟩ := s _ m
          have := qi i j hi (by omega) e
          omega
        refine ⟨(q (2*k),q (2*k+1)) :: A,by simp [l],?_,?_,?_⟩
        · have ne : q (2*k) ≠ q (2*k+1) :=
            fun e => Nat.ne_of_lt (Nat.lt_succ_self _) (qi _ _ (by omega) (by omega) e)
          exact List.nodup_cons.mpr ⟨fun t => (List.mem_cons.mp t).elim ne (fr _ le_rfl (by omega)),
            List.nodup_cons.mpr ⟨fr _ (by omega) (by omega),d⟩⟩
        · intro z hz
          change z ∈ q (2*k) :: q (2*k+1) :: slots A at hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl|rfl|m
          · exact ⟨_,by omega,rfl⟩
          · exact ⟨_,by omega,rfl⟩
          obtain ⟨i,hi,e⟩ := s _ m
          exact ⟨i,by omega,e⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl|m
          · refine ⟨⟨2*k,by omega⟩,?_⟩
            have u : q (2*k) = f ⟨2*k,by omega⟩ :=
              congrArg f (Fin.ext (Nat.mod_eq_of_lt (by omega)))
            rw [u]; rfl
          exact t e m
    obtain ⟨A,a,b,_,d⟩ := aux _ le
    exact ⟨A,a,b,d⟩

def PathOn (R : SimpleGraph V) (D : Finset V) (x y : V) (P : List V) :=
  P.Nodup ∧ (∀ z ∈ P, z ∈ D) ∧ P.IsChain R.Adj ∧ P.head? = some x ∧ P.getLast? = some y

def restricted (R : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj x y := R.Adj x y ∧ x ∈ D ∧ y ∈ D
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma connectedPath {x y : V} (hx : x ∈ D) (h : (restricted R D).Reachable x y) :
    ∃ P, PathOn R D x y P := by
  obtain ⟨p,hp⟩ := h.exists_isPath
  refine ⟨p.support,hp.support_nodup,?_,p.isChain_adj_support.imp (fun {_ _} e => e.1),
    by rw [List.head?_eq_some_head p.support_ne_nil,p.head_support],
    by rw [List.getLast?_eq_some_getLast p.support_ne_nil,p.getLast_support]⟩
  clear hp h
  induction p with
  | nil => simpa
  | cons e p ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact hx
    · exact ih e.2.2 z m

structure Ring (R : SimpleGraph V) (S D : Finset V) (n : ℕ) (f : Fin n → V) : Prop where
  low : 2 ≤ n
  inj : Function.Injective f
  mem : ∀ i, f i ∈ S
  out : ∀ i, f i ∉ D
  sub : D ⊆ S
  step : ∀ i, R.Adj (f i) (f (next i))
  longest : ∀ t, Occurs R S t → t ≤ n

variable {n : ℕ} {f : Fin n → V}

lemma arc [NeZero n] (F : Ring R S D n f) (a : Fin n) (q : ℕ) (le : q < n)
    {P : List V} {x y : V} (p : PathOn R D x y P)
    (start : R.Adj (f (a + Fin.ofNat n q)) x) (endp : R.Adj y (f a)) :
    q+1+P.length ≤ n := by
  let g := fun i : Fin (q+1) => f (a+Fin.ofNat n i.val)
  let L := List.ofFn g
  have nl : L.length = q+1 := List.length_ofFn
  have iL : L.Nodup := by
    refine List.nodup_ofFn.mpr (fun i j eq => Fin.ext ?_)
    have e := congrArg Fin.val (add_left_cancel (F.inj eq))
    change i.val % n = j.val % n at e
    simpa [Nat.mod_eq_of_lt (show i.val < n by omega),
      Nat.mod_eq_of_lt (show j.val < n by omega)] using e
  have lmem : ∀ z ∈ L, z ∈ S ∧ z ∉ D := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨F.mem _,F.out _⟩
  have cL : L.IsChain R.Adj := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    rw [List.getElem_ofFn, List.getElem_ofFn]
    have e := F.step (a+Fin.ofNat n i)
    rw [next_eq_add_one F.low,add_assoc, ← EvenCore.ofSucc F.low] at e
    exact e
  have hL : L.head? = some (f a) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega), List.getElem_ofFn]
    change some (f (a+0)) = _
    simp
  have tL : L.getLast? = some (f (a+Fin.ofNat n q)) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),List.getElem_ofFn]
    change some (f (a+Fin.ofNat n (L.length-1))) = _
    simp [nl]
  have non : P ≠ [] := fun e => by have := p.2.2.2.1; simp [e] at this
  have path := cL.append p.2.2.1 (by simpa [tL,p.2.2.2.1] using start)
  have nd := iL.append p.1 (fun z hz hm => (lmem z hz).2 (p.2.1 z hm))
  have e := cycleOfList (S:=S) nd (fun z hz =>
      (List.mem_append.mp hz).elim (fun m => (lmem z m).1) (fun m => F.sub (p.2.1 z m)))
      (by rw [List.head?_append_of_ne_nil _ (by intro a; simp [a] at nl),hL])
      (by rw [List.getLast?_append_of_ne_nil _ non,p.2.2.2.2]) path endp
  simpa only [List.length_append,nl] using F.longest _ e

lemma noBridge (F : Ring R S D n f) (i : Fin n) {x y : V} (hx : x ∈ D)
    (h : (restricted R D).Reachable x y)
    (a : R.Adj (f i) x) (b : R.Adj (f (next i)) y) : False := by
  have low := F.low
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨P,p⟩ := connectedPath hx h
  have e : next i + Fin.ofNat n (n-1) = i := by
    rw [next_eq_add_one low, add_assoc, add_comm (1 : Fin n), ← EvenCore.ofSucc low,
      Nat.sub_add_cancel (by omega),Fin.ofNat_self,add_zero]
  have t := arc F (next i) (n-1) (by omega) p (by rw [e]; exact a) b.symm
  have l : P ≠ [] := fun eq => by have := p.2.2.2.1; simp [eq] at this
  have := List.length_pos_of_ne_nil l
  omega

lemma common (F : Ring R S D n f)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (i : Fin n) (x : V) (hx : x ∈ D) (y : V) (hy : y ∈ D)
    (h : (restricted R D).Reachable x y) : See B (f i, f (next i)) x y := by
  have col (j : Fin n) (z : V) (hz : z ∈ D) :=
    pal _ (F.sub hz) _ (F.mem j) (fun e => F.out j (e ▸ hz))
  have u := noBridge F i hx h
  have v := noBridge F i hy h.symm
  have w := noBridge F i hx (.refl _)
  have t := noBridge F i hy (.refl _)
  rcases col i x hx with rx | bx
  · exact Or.inr ⟨(col _ x hx).resolve_left (fun a => w rx.symm a.symm),
      (col _ y hy).resolve_left (fun a => u rx.symm a.symm)⟩
  rcases col i y hy with ry | byy
  · exact Or.inr ⟨(col _ x hx).resolve_left (fun a => v ry.symm a.symm),
      (col _ y hy).resolve_left (fun a => t ry.symm a.symm)⟩
  exact Or.inl ⟨bx,byy⟩

theorem disconnected (F : Ring R S D n f)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (big : n/2 + 2 ≤ #D)
    (sep : ∃ x ∈ D, ∃ y ∈ D, ¬(restricted R D).Reachable x y) :
    Occurs B S (2*(n/2)+2) := by
  let H := restricted R D
  obtain ⟨A,len,nd,ed⟩ := matching F.inj (show 2*(n/2) ≤ n by omega)
  have eq : Equivalence H.Reachable := ⟨fun _ => .rfl, fun h => h.symm, fun h t => h.trans t⟩
  refine detached eq len nd ?_ F.sub big sep ?_ ?_
  · intro z hz
    obtain ⟨e,he,m⟩ := List.mem_flatMap.mp hz
    obtain ⟨i,rfl⟩ := ed e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> exact ⟨F.mem _,F.out _⟩
  · intro e he
    obtain ⟨i,rfl⟩ := ed e he
    exact common F pal i
  · intro x hx y hy ne
    have xy : x ≠ y := fun e => ne (e ▸ .rfl)
    exact (pal _ (F.sub hx) _ (F.sub hy) xy).resolve_left
      (fun r => ne (SimpleGraph.Adj.reachable (G:=H) (show H.Adj x y from ⟨r,hx,hy⟩)))

#print axioms Erdos556.Repair.TwoColour.disconnected

variable [DecidableEq V]

lemma alternating {A : Finset V} (sub : A ⊆ S) (ds : D ⊆ S) (dis : Disjoint A D)
    (complete : ∀ x ∈ D, ∀ y ∈ A, B.Adj x y)
    {P : List V} {x y : V} (nd : P.Nodup)
    (mem : ∀ z ∈ P, z ∈ S) (start : P.head? = some x) (finish : P.getLast? = some y)
    (chain : P.IsChain B.Adj) (xd : x ∈ D) (yd : y ∈ D)
    (t : ℕ) (ha : t+1 ≤ #(A \ P.toFinset)) (hd : t ≤ #(D \ P.toFinset)) :
    Occurs B S (P.length + 2*t + 1) := by
  induction t generalizing P y with
  | zero =>
    obtain ⟨a,am⟩ := Finset.card_pos.mp ha
    obtain ⟨a1,a2⟩ := mem_sdiff.mp am
    have ne : P ≠ [] := fun e => by simp [e] at start
    have f : a ∉ P := by simpa using a2
    have path : (a :: P).IsChain B.Adj := chain.cons (by
      simpa [start] using (complete _ xd _ a1).symm)
    have last : (a :: P).getLast? = some y := by simp [List.getLast?_cons,finish]
    have h := cycleOfList (S:=S) (List.nodup_cons.mpr ⟨f,nd⟩)
      (fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ sub a1) (fun m => mem _ m))
      rfl last path (complete _ yd _ a1)
    simpa using h
  | succ t ih =>
    obtain ⟨a,am⟩ := card_pos.mp (show 0 < #(A \ P.toFinset) by omega)
    obtain ⟨z,zm⟩ := card_pos.mp (show 0 < #(D \ P.toFinset) by omega)
    obtain ⟨a1,a2⟩ := mem_sdiff.mp am
    obtain ⟨z1,z2⟩ := mem_sdiff.mp zm
    have za : z ≠ a := (complete _ z1 _ a1).ne
    let Q := P ++ [a,z]
    have nq : Q.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨nd,by simp [Ne.symm za],?_⟩
      simp only [List.mem_toFinset] at a2 z2
      simp; grind
    have mq : ∀ v ∈ Q, v ∈ S := by
      intro v m
      rcases List.mem_append.mp m with m | m
      · exact mem _ m
      simp at m; rcases m with rfl|rfl
      · exact sub a1
      · exact ds z1
    have bq : Q.head? = some x := by simp [Q,List.head?_append,start]
    have eq : Q.getLast? = some z := by simp [Q]
    have cq : Q.IsChain B.Adj := chain.append
      (by simp [(complete _ z1 _ a1).symm]) (by simpa [finish] using complete _ yd _ a1)
    have ua : A \ Q.toFinset = (A \ P.toFinset).erase a := by
      have dz := Finset.disjoint_left.mp dis
      ext v; simp only [Q,mem_sdiff,List.mem_toFinset,List.mem_append,List.mem_cons,
        List.not_mem_nil,mem_erase]; grind
    have uz : D \ Q.toFinset = (D \ P.toFinset).erase z := by
      have dz := Finset.disjoint_left.mp dis
      ext v; simp only [Q,mem_sdiff,List.mem_toFinset,List.mem_append,List.mem_cons,
        List.not_mem_nil,mem_erase]; grind
    have h := ih nq mq bq eq cq z1 (by rw [ua,card_erase_of_mem am]; omega)
      (by rw [uz,card_erase_of_mem zm]; omega)
    rwa [show P.length + 2*(t+1) + 1 = Q.length + 2*t + 1 by simp [Q]; omega]

lemma biclique {A : Finset V} (sub : A ⊆ S) (ds : D ⊆ S) (dis : Disjoint A D)
    (complete : ∀ x ∈ D, ∀ y ∈ A, B.Adj x y) (ha : h+1 ≤ #A) (hd : h+1 ≤ #D) :
    Occurs B S (2*h+2) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #D by omega)
  have out : x ∉ A := fun m => Finset.disjoint_left.mp dis m hx
  have e := alternating sub ds dis complete (P:=[x]) (by simp)
    (by simpa using ds hx) rfl rfl (by simp) hx hx h
    (by simpa [sdiff_singleton_eq_erase,erase_eq_of_notMem out] using ha)
    (by simp [sdiff_singleton_eq_erase,card_erase_of_mem hx]; omega)
  rwa [show 2*h+2 = [x].length+2*h+1 by simp; omega]

lemma twoBlue {A : Finset V} (sub : A ⊆ S) (ds : D ⊆ S) (dis : Disjoint A D)
    (complete : ∀ x ∈ D, ∀ y ∈ A, B.Adj x y) (ha : h ≤ #A) (hd : h+2 ≤ #D) (hp : 1 ≤ h)
    {x y z : V} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (ne : x ≠ z) (u : B.Adj x y) (v : B.Adj y z) :
    Occurs B S (2*h+2) := by
  let P := [x,y,z]
  have nd : P.Nodup := by simp [P,u.ne,v.ne,ne]
  have pd : P.toFinset ⊆ D := by simp [P];exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have pa : A \ P.toFinset = A := sdiff_eq_self_of_disjoint (dis.mono_right pd)
  have e := alternating sub ds dis complete nd
    (fun _ m => ds (pd (List.mem_toFinset.mpr m))) rfl rfl (by simp [P,u,v]) hx hz (h-1)
    (by rw [pa];omega)
    (by rw [card_sdiff_of_subset pd,List.toFinset_card_of_nodup nd]; simp [P];omega)
  rwa [show 2*h+2 = P.length+2*(h-1)+1 by simp [P]; omega]

def Thin (R : SimpleGraph V) (D : Finset V) :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → ¬ R.Adj x y → ¬ R.Adj x z → y = z

lemma redPath {D : Finset V} {h : ℕ} (th : Thin R D) (len : 3 ≤ h) (big : h+2 ≤ #D)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y) :
    ∃ P, PathOn R D x y P ∧ P.length = h := by
  classical
  have step : ∃ z ∈ D, z ≠ x ∧ z ≠ y ∧ R.Adj x z ∧ R.Adj y z := by
    let W := (D.erase x).erase y
    have wy : y ∈ D.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
    have low : 3 ≤ #W := by unfold W; rw [card_erase_of_mem wy,card_erase_of_mem hx]; omega
    let A := W.filter (fun z => ¬ R.Adj x z)
    let B := W.filter (fun z => ¬ R.Adj y z)
    have ex (z : V) (hz : z ∈ W) : z ∈ D ∧ z ≠ x ∧ z ≠ y := by
      simp only [W,mem_erase] at hz; exact ⟨hz.2.2,hz.2.1,hz.1⟩
    have one (v : V) (hv : v ∈ D) (a : ∀ z ∈ W, z ≠ v) :
        #(W.filter fun z => ¬ R.Adj v z) ≤ 1 := by
      apply card_le_one.mpr
      intro r hr s hs
      obtain ⟨ar,nr⟩ := mem_filter.mp hr
      obtain ⟨as',ns⟩ := mem_filter.mp hs
      exact th v hv _ (ex _ ar).1 _ (ex _ as').1 (a _ ar).symm (a _ as').symm nr ns
    have a : #A ≤ 1 := one _ hx (fun _ u => (ex _ u).2.1)
    have b : #B ≤ 1 := one _ hy (fun _ u => (ex _ u).2.2)
    have c := card_union_le A B
    obtain ⟨z,hz,no⟩ := exists_mem_notMem_of_card_lt_card (show #(A ∪ B) < #W by omega)
    have m := ex _ hz
    simp [A,B,hz] at no
    exact ⟨z,m.1,m.2.1,m.2.2,no⟩
  obtain ⟨z,hz,nx,ny,xz,yz⟩ := step
  by_cases e : h = 3
  · exact ⟨[x,z,y],⟨by simp [nx.symm,ne,ny],by simp [hx,hz,hy],by simp [xz,yz.symm],
      rfl,rfl⟩,e.symm⟩
  have th' : Thin R (D.erase x) := fun a ha b hb c hc =>
    th a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
  obtain ⟨P,⟨dp,mp,cp,s,t⟩,sz⟩ :=
    redPath (D:=D.erase x) (h:=h-1) th' (by omega) (by rw [card_erase_of_mem hx];omega)
      (mem_erase.mpr ⟨nx,hz⟩) (mem_erase.mpr ⟨ne.symm,hy⟩) ny
  have np : x ∉ P := fun m => notMem_erase _ _ (mp x m)
  refine ⟨x::P,⟨List.nodup_cons.mpr ⟨np,dp⟩,?_,cp.cons (by simpa [s] using xz),rfl,
    by simp [List.getLast?_cons,t]⟩,by simp [sz];omega⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl|m
  · exact hx
  · exact mem_of_mem_erase (mp _ m)
termination_by h

lemma oppositeArcs (F : Ring R S D n f) (th : Thin R D) (big : n/2+2 ≤ #D)
    (extra : 5 ≤ #D) (ev : n % 2 = 0) {i j : Fin n} (ij : i ≠ j)
    {x y : V} (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y)
    (a : R.Adj (f i) x) (b : R.Adj (f j) y) : False := by
  have low := F.low
  let _ : NeZero n := ⟨by omega⟩
  have bound (u v : Fin n) (_uv : u ≠ v) {z w : V} (zm : z ∈ D) (wm : w ∈ D)
      (zw : z ≠ w) (uz : R.Adj (f u) z) (vw : R.Adj (f v) w) :
      (u-v).val < n/2 := by
    obtain ⟨P,p,s⟩ := redPath (h:=max 3 (n/2)) th (by omega) (by omega) zm wm zw
    have r : v + Fin.ofNat n (u-v).val = u := by
      have e : Fin.ofNat n (u-v).val = u-v :=
        Fin.ext (Nat.mod_eq_of_lt (u-v).isLt)
      rw [e, add_comm,sub_add_cancel]
    have e := arc F v (u-v).val (u-v).isLt p (by rw [r];exact uz) vw.symm
    omega
  have p := bound i j ij hx hy ne a b
  have q := bound j i ij.symm hy hx ne.symm b a
  have e : i-j+(j-i) = 0 := by rw [add_comm,← add_sub_assoc,sub_add_cancel,sub_self]
  have t := congrArg Fin.val e
  rw [Fin.val_add_eq_of_add_lt (by omega)] at t
  have z : (i-j).val = 0 := Nat.eq_zero_of_add_eq_zero_right t
  exact ij (sub_eq_zero.mp (Fin.ext z))

lemma extend (F : Ring R S D n f)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (big : n/2+2 ≤ #D) (extra : 5 ≤ #D) (low : 3 ≤ n) :
    Occurs B S (2*(n/2)+2) := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  by_cases sep : ∃ x ∈ D, ∃ y ∈ D, ¬(restricted R D).Reachable x y
  · exact disconnected F pal big sep
  have linked (x : V) (hx : x ∈ D) (y : V) (hy : y ∈ D) :
      (restricted R D).Reachable x y := Classical.byContradiction
        (fun h => sep ⟨x,hx,y,hy,h⟩)
  let J := univ.filter (fun i => ∀ x ∈ D, B.Adj x (f i))
  have nextJ (i : Fin n) (hi : i ∉ J) : next i ∈ J := by
    simp only [J,mem_filter,mem_univ,true_and] at hi ⊢
    push Not at hi
    obtain ⟨x,hx,nb⟩ := hi
    intro y hy
    exact (common F pal i x hx y hy (linked x hx y hy)).elim
      (fun h => False.elim (nb h.1)) (fun h => h.2)
  have size : n ≤ 2 * #J := by
    have step : (univ \ J).image next ⊆ J := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact nextJ _ (mem_sdiff.mp hi).2
    have inj : Function.Injective (@next n) := by
      intro i j e
      rw [next_eq_add_one F.low,next_eq_add_one F.low] at e
      exact add_right_cancel e
    have a := card_le_card step
    rw [card_image_of_injective _ inj] at a
    have b := card_sdiff_add_card_eq_card (subset_univ J)
    rw [card_univ,Fintype.card_fin] at b
    omega
  let A := J.image f
  have sub : A ⊆ S := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact F.mem i
  have dis : Disjoint A D := by
    apply Finset.disjoint_left.mpr
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact F.out i
  have see : ∀ x ∈ D, ∀ y ∈ A, B.Adj x y := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hi).2 x hx
  have ca : #A = #J := card_image_of_injective _ F.inj
  by_cases high : n/2 + 1 ≤ #A
  · exact biclique sub F.sub dis see high (by omega)
  have ev : n % 2 = 0 := by omega
  by_cases thin : Thin R D
  · obtain ⟨i,x,hx,red⟩ : ∃ i, ∃ x ∈ D, R.Adj (f i) x := by
      by_contra! absent
      have eq : J = univ := by
        ext i; simp only [J,mem_filter,mem_univ,true_and,iff_true]
        intro x hx
        exact (pal _ (F.sub hx) _ (F.mem i) (fun e => F.out i (e ▸ hx))).resolve_left
          (fun e => absent i x hx e.symm)
      rw [eq,card_univ,Fintype.card_fin] at ca; omega
    let A' := (univ.erase i).image f
    have inc : A' ⊆ S := by
      intro v hv
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact F.mem j
    have dis' : Disjoint A' (D.erase x) := by
      apply Finset.disjoint_left.mpr
      intro v hv hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact F.out j (mem_of_mem_erase hz)
    have ha : n/2+1 ≤ #A' := by
      unfold A'; rw [card_image_of_injective _ F.inj,card_erase_of_mem (mem_univ i),
        card_univ,Fintype.card_fin]; omega
    refine biclique inc ((erase_subset ..).trans F.sub) dis' ?_ ha
      (by rw [card_erase_of_mem hx];omega)
    intro y hy z hz
    obtain ⟨yne,ym⟩ := mem_erase.mp hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact (pal _ (F.sub ym) _ (F.mem j) (fun e => F.out j (e ▸ ym))).resolve_left
      (fun e => oppositeArcs F thin big extra ev (mem_erase.mp hj).1.symm hx ym yne.symm red e.symm)
  unfold Thin at thin
  push Not at thin
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,nr,ns,yz⟩ := thin
  exact twoBlue sub F.sub dis see (by omega) big (by omega) hy hx hz yz
    ((pal _ (F.sub hx) _ (F.sub hy) xy).resolve_left nr).symm
    ((pal _ (F.sub hx) _ (F.sub hz) xz).resolve_left ns)

#print axioms Erdos556.Repair.TwoColour.extend
end Erdos556.Repair.TwoColour

namespace Erdos556.Repair.TwoColour
open Finset SimpleGraph Levels
variable {V : Type} {R B : SimpleGraph V} {n : ℕ} {S : Finset V}

def Tour (R : SimpleGraph V) (S : Finset V) (n : ℕ) (f : Fin n → V) :=
  Function.Injective f ∧ (∀ i, f i ∈ S) ∧ ∀ i, R.Adj (f i) (f (next i))

variable {f : Fin n → V}

lemma rotated [NeZero n] (hl : 2 ≤ n) (t : Tour R S n f) (a : Fin n) :
    Tour R S n (fun i => f (a+i)) := by
  refine ⟨fun _ _ e => add_left_cancel (t.1 e),fun i => t.2.1 _,fun i => ?_⟩
  have h := t.2.2 (a+i)
  rw [next_eq_add_one hl, add_assoc, ← next_eq_add_one hl] at h
  exact h

lemma indexed [NeZero n] (t : Tour R S n f)
    (w : ℕ → ℕ) {m : ℕ} (inside : ∀ i, i < m → w i < n)
    (inj : ∀ i j, i < m → j < m → w i = w j → i = j)
    (step : ∀ i, i+1 < m → B.Adj (f (Fin.ofNat n (w i))) (f (Fin.ofNat n (w (i+1)))))
    (close : B.Adj (f (Fin.ofNat n (w (m-1)))) (f (Fin.ofNat n (w 0)))) :
    Occurs B S m := by
  refine occurs_nat B (w:=fun i => f (Fin.ofNat n (w i))) (fun _ _ => t.2.1 _) ?_ step close
  intro i j hi hj e
  have a := congrArg Fin.val (t.1 e)
  change w i % n = w j % n at a
  rw [Nat.mod_eq_of_lt (inside i hi),Nat.mod_eq_of_lt (inside j hj)] at a
  exact inj _ _ hi hj a

lemma unit [NeZero n] (hl : 2 ≤ n) (t : Tour R S n f) (i : ℕ) :
    R.Adj (f (Fin.ofNat n i)) (f (Fin.ofNat n (i+1))) := by
  rw [EvenCore.ofSucc hl,← next_eq_add_one hl]
  exact t.2.2 _

lemma forced [NeZero n] {d : ℕ} (t : Tour R S n f)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (lo : 2 ≤ d) (hi : d < n)
    (no : ¬ Occurs R S (n-d+1)) (a : Fin n) : B.Adj (f a) (f (a+Fin.ofNat n d)) := by
  have nz : a ≠ a+Fin.ofNat n d := by
    intro e
    have k := congrArg Fin.val (add_left_cancel ((add_zero a).trans e))
    change 0 = d % n at k
    rw [Nat.mod_eq_of_lt hi] at k
    omega
  refine (pal _ (t.2.1 _) _ (t.2.1 _) (t.1.ne nz)).resolve_left ?_
  intro bad
  have h := rotated (by omega) t (a+Fin.ofNat n d)
  apply no
  refine indexed h (fun i => i) (fun i hi => by omega)
    (fun _ _ _ _ e => e) (fun i _ => unit (by omega) h i) ?_
  have e' : a + Fin.ofNat n d + Fin.ofNat n (n-d) = a := by
    rw [add_assoc,← EvenCore.ofAdd,show d+(n-d)=n by omega,Fin.ofNat_self,add_zero]
  change R.Adj (f (a + Fin.ofNat n d + Fin.ofNat n (n-d+1-1)))
    (f (a+Fin.ofNat n d + 0))
  rw [Nat.add_sub_cancel,e',add_zero]
  exact bad
lemma doubled [NeZero n] (t : Tour R S n f) (odd : n%2 = 1)
    (two : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 2))) (a : Fin n) :
    Tour B S n (fun i => f (a + Fin.ofNat n (2*i.val))) := by
  have mod2 (i : Fin n) : (2*i.val)%n = if 2*i.val < n then 2*i.val else 2*i.val-n := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_,fun _ => t.2.1 _,?_⟩
  · intro i j eq
    have e := congrArg Fin.val (add_left_cancel (t.1 eq))
    change (2*i.val)%n = (2*j.val)%n at e
    rw [mod2, mod2] at e
    apply Fin.ext
    split_ifs at e <;> omega
  · intro i
    have u := two (a+Fin.ofNat n (2*i.val))
    rw [add_assoc, ← EvenCore.ofAdd,show 2*i.val+2=2*(i.val+1) by omega] at u
    dsimp only
    by_cases h : i.val+1 < n
    · rw [next_val_of_lt h];exact u
    · rw [next_val_of_last (by omega)]
      rw [show i.val+1=n by omega,show 2*n=n+n by omega,EvenCore.ofAdd,
        Fin.ofNat_self,add_zero] at u
      exact u

lemma reroute [NeZero n] (hl : 7 ≤ n) (t : Tour R S n f)
    (three : R.Adj (f 0) (f (Fin.ofNat n 3)))
    (four : R.Adj (f (Fin.ofNat n 1)) (f (Fin.ofNat n 5))) :
    Occurs R S (n-1) := by
  let w := fun i : ℕ => if i = 0 then 0 else if i < 4 then 4-i else i+1
  refine indexed t w (fun i hi => by unfold w; split_ifs <;> omega)
    (fun i j hi hj e => by unfold w at e; split_ifs at e <;> omega) ?_ ?_
  · intro i hi
    by_cases e : i = 0
    · subst i; exact three
    by_cases d : i < 3
    · have u := (unit (by omega) t (4-(i+1))).symm
      rw [show 4-(i+1)+1=4-i by omega] at u
      simpa [w,e,show i<4 by omega, show i+1<4 by omega] using u
    by_cases a : i = 3
    · subst i; exact four
    have u := unit (by omega) t (i+1)
    simpa [w,e,show ¬i<4 by omega, show ¬i+1<4 by omega] using u
  · have u := unit (by omega) t (n-1)
    rw [Nat.sub_add_cancel (by omega),Fin.ofNat_self] at u
    have z : w (n-1-1) = n-1 := by unfold w; split_ifs <;> omega
    rw [z];exact u

lemma threeForced [NeZero n] (hl : 7 ≤ n) (t : Tour R S n f)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (two : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 2)))
    (nor : ¬ Occurs R S (n-1)) (nob : ¬ Occurs B S (n-1))
    (even : n % 2 = 0 → ¬ Occurs R S (n-2))
    (a : Fin n) : B.Adj (f a) (f (a+Fin.ofNat n 3)) := by
  by_cases e : n%2 = 0
  · exact forced t pal (by decide : 2 ≤ 3) (by omega)
      (by rw [show n-3+1=n-2 by omega];exact even e) _
  have d := doubled t (by omega) two (a+Fin.ofNat n 1)
  have four := forced d (B:=R) (fun x hx y hy e => (pal x hx y hy e).symm)
    (by decide : 2 ≤ 2) (by omega) (by rw [show n-2+1=n-1 by omega];exact nob) 0
  have fm : (Fin.ofNat n 2).val = 2 := Nat.mod_eq_of_lt (by omega)
  simp only [Fin.val_zero,Nat.mul_zero,zero_add,fm] at four
  have four' : R.Adj (f (a+Fin.ofNat n 1)) (f (a+Fin.ofNat n 5)) := by
    change R.Adj (f (a+Fin.ofNat n 1+0)) (f (a+Fin.ofNat n 1+Fin.ofNat n 4)) at four
    rw [add_zero,add_assoc,← EvenCore.ofAdd] at four
    exact four
  have ne : a ≠ a+Fin.ofNat n 3 := by
    intro q
    have u := congrArg Fin.val (add_left_cancel ((add_zero a).trans q))
    change 0 = 3 % n at u
    rw [Nat.mod_eq_of_lt (by omega)] at u
    contradiction
  refine (pal _ (t.2.1 _) _ (t.2.1 _) (t.1.ne ne)).resolve_left (fun q => nor ?_)
  apply reroute hl (rotated (by omega) t a) _ four'
  simpa using q

def Close (n i j : ℕ) :=
  i+2=j ∨ i+2=j+n ∨ i+3=j ∨ i+3=j+n ∨
  j+2=i ∨ j+2=i+n ∨ j+3=i ∨ j+3=i+n

lemma viaChord [NeZero n]
    (two : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 2)))
    (three : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 3)))
    {i j : ℕ} (h : Close n i j) :
    B.Adj (f (Fin.ofNat n i)) (f (Fin.ofNat n j)) := by
  have edge (s t d : ℕ) (hd : d = 2 ∨ d = 3) (st : s+d = t ∨ s+d = t+n) :
      B.Adj (f (Fin.ofNat n s)) (f (Fin.ofNat n t)) := by
    have e : Fin.ofNat n s + Fin.ofNat n d = Fin.ofNat n t := by
      rw [← EvenCore.ofAdd]
      rcases st with e|e
      · rw [e]
      · rw [e,EvenCore.ofAdd,Fin.ofNat_self,add_zero]
    rw [←e]
    rcases hd with rfl|rfl
    · exact two _
    · exact three _
  rcases h with a|a|a|a|a|a|a|a
  · exact edge i j 2 (.inl rfl) (.inl a)
  · exact edge i j 2 (.inl rfl) (.inr a)
  · exact edge i j 3 (.inr rfl) (.inl a)
  · exact edge i j 3 (.inr rfl) (.inr a)
  · exact (edge j i 2 (.inl rfl) (.inl a)).symm
  · exact (edge j i 2 (.inl rfl) (.inr a)).symm
  · exact (edge j i 3 (.inr rfl) (.inl a)).symm
  · exact (edge j i 3 (.inr rfl) (.inr a)).symm

set_option maxHeartbeats 1500000 in
lemma chordsCycle [NeZero n] (hl : 7 ≤ n) (t : Tour R S n f)
    (two : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 2)))
    (three : ∀ i : Fin n, B.Adj (f i) (f (i+Fin.ofNat n 3))) :
    Occurs B S (n-1) := by
  by_cases e : n % 2 = 0
  · let w := fun i : ℕ => if i=0 then 0 else if 2*i < n then n-2*i else 2*n-1-2*i
    refine indexed t w (fun i hi => by unfold w; split_ifs <;> omega)
      (fun i j hi hj eq => by unfold w at eq; split_ifs at eq <;> omega) ?_ ?_
    · intro i hi; apply viaChord two three
      unfold Close w; split_ifs <;> first | contradiction | omega
    · apply viaChord two three
      unfold Close w; split_ifs <;> omega
  · let w := fun i : ℕ => if i=0 then 0 else if i = 1 then 3 else
      if 2*i+1 < n then 2*i+2 else if 2*i+1 = n then 1 else if i = n-2 then 2 else 2*n-1-2*i
    refine indexed t w (fun i hi => by unfold w; split_ifs <;> omega)
      (fun i j hi hj eq => by unfold w at eq; split_ifs at eq <;> omega) ?_ ?_
    · intro i hi; apply viaChord two three
      unfold Close w; split_ifs <;> first | contradiction | omega
    · apply viaChord two three
      unfold Close w; split_ifs <;> omega

/-- Cycle shortening, via the 2- and 3-chord argument of Bondy–Erdős
as presented by Károlyi–Rosta (2001), Lemma 2.1. -/
theorem shorten (hl : 7 ≤ n) (cycle : Occurs R S n)
    (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y) :
    Occurs R S (n-1) ∨ Occurs B S (n-1) ∨ (n%2 = 0 ∧ Occurs R S (n-2)) := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨u,ui,um,us⟩ := cycle
  have t : Tour R S n u := ⟨ui,um,us⟩
  by_contra! bad
  have two := forced t pal (by decide : 2 ≤ 2) (by omega)
    (by rw [show n-2+1=n-1 by omega]; exact bad.1)
  exact bad.2.1 (chordsCycle hl t two (threeForced hl t pal two bad.1 bad.2.1 bad.2.2))

#print axioms Erdos556.Repair.TwoColour.shorten
end Erdos556.Repair.TwoColour

namespace Erdos556.Repair.TwoColour
open Finset SimpleGraph Levels
variable {V : Type} {R B : SimpleGraph V} {k n : ℕ} {S : Finset V}

lemma triangle {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xy : R.Adj x y) (yz : R.Adj y z) (zx : R.Adj z x) :
    Occurs R S 3 := by
  exact cycleOfList (L:=[x,y,z]) (by simp [xy.ne,yz.ne,zx.ne.symm]) (by simp [hx,hy,hz])
    rfl rfl (by simp [xy,yz]) zx

lemma starTriangle (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    {x : V} (hx : x ∈ S) {D : Finset V} (sub : D ⊆ S) (size : 2 < #D)
    (star : ∀ z ∈ D, R.Adj x z) : Occurs R S 3 ∨ Occurs B S 3 := by
  obtain ⟨u,hu,v,hv,w,hw,uv,uw,vw⟩ := two_lt_card.mp size
  rcases pal _ (sub hu) _ (sub hv) uv with a | a
  · exact Or.inl (triangle hx (sub hu) (sub hv) (star _ hu) a (star _ hv).symm)
  rcases pal _ (sub hv) _ (sub hw) vw with b | b
  · exact Or.inl (triangle hx (sub hv) (sub hw) (star _ hv) b (star _ hw).symm)
  rcases pal _ (sub hw) _ (sub hu) uw.symm with c | c
  · exact Or.inl (triangle hx (sub hw) (sub hu) (star _ hw) c (star _ hu).symm)
  exact Or.inr (triangle (sub hu) (sub hv) (sub hw) a b c)

lemma r33 (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y) (lo : 6 ≤ #S) :
    Occurs R S 3 ∨ Occurs B S 3 := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #S by omega)
  let U := S.erase x
  let A := U.filter (R.Adj x)
  have au : A ⊆ U := filter_subset ..
  by_cases h : 2 < #A
  · exact starTriangle pal hx (au.trans (erase_subset ..)) h (fun _ m => (mem_filter.mp m).2)
  have q : 2 < #(U \ A) := by
    rw [card_sdiff_of_subset au]
    unfold U; rw [card_erase_of_mem hx]; omega
  refine Or.symm (starTriangle (fun x hx y hy ne => (pal x hx y hy ne).symm)
    hx (sdiff_subset.trans (erase_subset ..)) q ?_)
  intro y hy
  obtain ⟨a,b⟩ := mem_sdiff.mp hy
  obtain ⟨ne,m⟩ := mem_erase.mp a
  exact (pal _ hx _ m ne.symm).resolve_left (fun t => b (mem_filter.mpr ⟨a,t⟩))

def Either (R B : SimpleGraph V) (S : Finset V) (n : ℕ) :=
  Occurs R S n ∨ Occurs B S n

lemma descend (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (hk : 4 ≤ k) (lo : 2*k+2 ≤ n) (cy : Either R B S n) :
    Either R B S (2*k+2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases en : 2*k+2 = n
    · rwa [en]
    have geom (A F : SimpleGraph V)
        (c : Occurs A S n)
        (p : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → A.Adj x y ∨ F.Adj x y)
        (a : ∀ m, Occurs A S m → Either R B S m)
        (b : ∀ m, Occurs F S m → Either R B S m) : Either R B S (2*k+2) := by
      rcases shorten (by omega) c p with h|h|⟨par,h⟩
      · exact ih _ (by omega : n-1 < n) (by omega) (a _ h)
      · exact ih _ (by omega : n-1 < n) (by omega) (b _ h)
      · exact ih _ (by omega : n-2 < n) (by omega) (a _ h)
    rcases cy with h|h
    · exact geom R B h pal (fun _ => Or.inl) (fun _ => Or.inr)
    · exact geom B R h (fun x hx y hy ne => (pal x hx y hy ne).symm)
        (fun _ => Or.inr) (fun _ => Or.inl)

lemma occ_le (cy : Occurs R S n) : n ≤ #S := by
  obtain ⟨f,fi,fm,_⟩ := cy
  have h := Fintype.card_le_of_injective (fun i => (⟨f i,fm i⟩ : ↥S))
    (fun _ _ e => fi (congrArg Subtype.val e))
  simpa using h

lemma maximal (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (hk : 4 ≤ k) (sz : #S = 3*k+2) (hn : 3 ≤ n) (cy : Occurs R S n)
    (top : ∀ q, Either R B S q → q ≤ n) (ban : n ≠ 2*k+1) : 2*k+2 ≤ n := by
  classical
  by_contra! small
  obtain ⟨f,fi,fm,fe⟩ := cy
  let C := univ.image f
  have sub : C ⊆ S := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact fm _
  have card : #(S \ C) + n = 3*k+2 := by
    have h := card_sdiff_add_card_eq_card sub
    simpa only [C,card_image_of_injective _ fi,card_univ,Fintype.card_fin,sz] using h
  have F : Ring R S (S \ C) n f :=
    ⟨by omega,fi,fm,fun i h => (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ i)),
      sdiff_subset,fe,fun _ h => top _ (.inl h)⟩
  have u := top _ (.inr (extend F pal (by omega) (by omega) hn))
  omega

theorem twoColours (pal : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (hk : 4 ≤ k) (sz : #S = 3*k+2) (ban : ¬ Either R B S (2*k+1)) :
    Either R B S (2*k+2) := by
  classical
  let L := Nat.findGreatest (Either R B S) #S
  have tri : Either R B S 3 := r33 pal (by omega)
  have top (q : ℕ) (h : Either R B S q) : q ≤ L := by
    by_contra! e
    exact Nat.findGreatest_is_greatest e (h.elim occ_le occ_le) h
  have low := top 3 tri
  have cy : Either R B S L := Nat.findGreatest_spec (by omega : 3 ≤ #S) tri
  have ne : L ≠ 2*k+1 := fun e => ban (e ▸ cy)
  apply descend pal hk _ cy
  rcases cy with h|h
  · exact maximal pal hk sz low h top ne
  · exact maximal (fun x hx y hy t => (pal x hx y hy t).symm)
      hk sz low h (fun q h => top q h.symm) ne

end Erdos556.Repair.TwoColour

namespace Erdos556.Repair
open TwoColour Levels
theorem evenOfAvoid {m k : ℕ} {c : Coloring m} {g : Color}
    (hk : 4 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (U : List (Vertex m)) (nd : U.Nodup) (free : Free c g U) (size : U.length = 3*k+2) :
    EvenSideCycle c g k U := by
  have palette : ∀ g : Color, ∃ r b : Color, r ≠ g ∧ b ≠ g ∧
      ∀ t : Color, t ≠ g → t = r ∨ t = b := by decide
  obtain ⟨r,b,rg,bg,cols⟩ := palette g
  let R := c.colourGraph r
  let B := c.colourGraph b
  let S := U.toFinset
  have split (x : Vertex m) (hx : x ∈ S) (y : Vertex m) (hy : y ∈ S) (ne : x ≠ y) :
      R.Adj x y ∨ B.Adj x y := by
    rcases cols _ (free x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) ne) with e|e
    · exact .inl ⟨ne,e⟩
    · exact .inr ⟨ne,e⟩
  have sz : S.card = 3*k+2 := (List.toFinset_card_of_nodup nd).trans size
  have no (t : Color) : ¬ Occurs (c.colourGraph t) S (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,t,fun _ _ e => fi e,fun i => (fe i).2⟩
  have ok (t : Color) (ng : t ≠ g) (p : Occurs (c.colourGraph t) S (2*k+2)) :
      EvenSideCycle c g k U := by
    obtain ⟨f,fi,fm,fe⟩ := p
    exact ⟨t,f,ng,fi,fun i => List.mem_toFinset.mp (fm i),fun i => (fe i).2⟩
  exact (twoColours split hk sz (fun h => h.elim (no r) (no b))).elim (ok r rg) (ok b bg)

theorem sideLawExact {m k : ℕ} {c : Coloring m} {g : Color}
    (hk : 4 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1)) : SideLaw c g k :=
  sideLawOfEven (by omega) avoid (evenOfAvoid hk avoid)

#print axioms Erdos556.Repair.evenOfAvoid
#print axioms Erdos556.Repair.sideLawExact
end Erdos556.Repair
