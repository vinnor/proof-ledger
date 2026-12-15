import Erdos556.OddSide

/-! Nikiforov–Schelp Lemma 14: parity classes of an even cycle
in a two-colour side avoiding a cycle one vertex shorter. -/
namespace Erdos556.Repair

variable {m k d : Nat} {c : Coloring m} {b r g : Color} {f : Nat → Vertex m}
variable {S A B : List (Vertex m)}

/-- A simple blue (2k+2)-cycle, with natural indices on its support. -/
structure EvenRing (c : Coloring m) (b : Color) (k : Nat)
    (f : Nat → Vertex m) : Prop where
  inj : ∀ i j, i ≤ 2*k+1 → j ≤ 2*k+1 → f i = f j → i = j
  step : ∀ i, i ≤ 2*k → c.color (f i) (f (i+1)) = b
  wrap : c.color (f (2*k+1)) (f 0) = b

namespace EvenRing

private theorem shorten (h : EvenRing c b k f)
    (p : Nat → Nat) (hp : ∀ i, i ≤ 2*k → p i ≤ 2*k+1)
    (hin : ∀ i j, i ≤ 2*k → j ≤ 2*k → p i = p j → i = j)
    (step : ∀ i, i < 2*k → c.color (f (p i)) (f (p (i+1))) = r)
    (wrap : c.color (f (p (2*k))) (f (p 0)) = r) : HasMonoCycle c (2*k+1) := by
  refine ⟨fun i => f (p i.val),r,fun i j e =>
    Fin.ext (hin i j (by omega) (by omega)
      (h.inj _ _ (hp i (by omega)) (hp j (by omega)) e)),?_⟩
  intro i
  change c.color (f (p i.val)) (f (p (next i).val)) = r
  by_cases t : i.val < 2*k
  · rw [next_val_of_lt (by omega)]
    exact step _ t
  · rw [next_val_of_last (by omega),show i.val = 2*k by omega]
    exact wrap

/-- If 0--d is blue, 2--(d+1) cannot be blue: otherwise use the
order 2,3,...,d,0,2k+1,...,d+1. -/
theorem forcedChord (h : EvenRing c b k f)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (lo : 2 ≤ d) (hi : d ≤ 2*k)
    (edge : c.color (f 0) (f d) = b) :
    c.color (f 2) (f (d+1)) ≠ b := by
  intro bad
  let p := fun i : Nat => if i+1 < d then i+2 else
    if i+1 = d then 0 else 2*k+1+d-i
  apply avoid
  refine h.shorten (r := b) p ?_ ?_ ?_ ?_
  · intro i hi
    unfold p
    split_ifs <;> omega
  · intro i j hi hj he
    unfold p at he
    split_ifs at he <;> omega
  · intro i hi'
    by_cases a : i+2 < d
    · simp only [p,if_pos a,if_pos (show i+1 < d by omega)]
      exact h.step (i+2) (by omega)
    by_cases q : i+2 = d
    · simp only [p,if_pos (show i+1 < d by omega),if_neg a,q]
      exact (c.symmetric _ _).trans edge
    by_cases e : i+1 = d
    · simp only [p,if_neg (show ¬ i+1 < d by omega),if_pos e,if_neg a,if_neg q,
        show 2*k+1+d-(i+1) = 2*k+1 by omega]
      exact (c.symmetric _ _).trans h.wrap
    simp only [p,if_neg (show ¬ i+1 < d by omega),if_neg e,if_neg a,if_neg q]
    rw [c.symmetric,show 2*k+1+d-i = (2*k+1+d-(i+1))+1 by omega]
    exact h.step _ (by omega)
  · have first : p 0 = 2 := by simp [p,show 1 < d by omega]
    have last : p (2*k) = d+1 := by unfold p; split_ifs <;> omega
    rw [first,last,c.symmetric]
    exact bad

private def rot (k a i : Nat) : Nat :=
  if a+i ≤ 2*k+1 then a+i else a+i-(2*k+2)

private theorem rotBound {a i : Nat} (ha : a ≤ 2*k+1) (hi : i ≤ 2*k+1) :
    rot k a i ≤ 2*k+1 := by unfold rot; split <;> omega

private theorem rotate (h : EvenRing c b k f) {a : Nat} (ha : a ≤ 2*k+1) :
    EvenRing c b k (fun i => f (rot k a i)) := by
  constructor
  · intro i j hi hj he
    have t := h.inj _ _ (rotBound ha hi) (rotBound ha hj) he
    unfold rot at t
    split_ifs at t <;> omega
  · intro i hi
    by_cases p : a+i = 2*k+1
    · have x : rot k a i = 2*k+1 := by unfold rot; split <;> omega
      have y : rot k a (i+1) = 0 := by unfold rot; split <;> omega
      rw [x,y]
      exact h.wrap
    have e : rot k a (i+1) = rot k a i + 1 := by unfold rot; split_ifs <;> omega
    rw [e]
    exact h.step _ (by unfold rot; split <;> omega)
  · by_cases a0 : a = 0
    · simpa [rot,a0] using h.wrap
    have e : rot k a 0 = rot k a (2*k+1) + 1 := by unfold rot; split_ifs <;> omega
    rw [e]
    exact h.step _ (by unfold rot; split <;> omega)

private theorem flip (h : EvenRing c b k f) :
    EvenRing c b k (fun i => f (if i = 0 then 0 else 2*k+2-i)) := by
  constructor
  · intro i j hi hj he
    have e := h.inj _ _ (by split <;> omega) (by split <;> omega) he
    split_ifs at e <;> omega
  · intro i hi
    by_cases e : i = 0
    · simp only [e,if_neg (by decide : ¬0+1=0),
        show 2*k+2-(0+1) = 2*k+1 by omega]
      exact (c.symmetric _ _).trans h.wrap
    rw [if_neg e,if_neg (by omega : i+1 ≠ 0),c.symmetric,
      show 2*k+2-i = 2*k+2-(i+1)+1 by omega]
    exact h.step _ (by omega)
  · simp only [if_neg (by omega : 2*k+1 ≠ 0),
      show 2*k+2-(2*k+1) = 1 by omega]
    exact (c.symmetric _ _).trans (h.step 0 (by omega))

private theorem skip (h : EvenRing c b k f) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) {i : Nat} (hi : i ≤ 2*k+1) :
    c.color (f i) (f (rot k i 2)) ≠ b := by
  have hd := h.rotate hi
  intro bad
  have e : rot k i 0 = i := by simp [rot,hi]
  exact hd.forcedChord avoid (show 2 ≤ 2 from le_rfl) (by omega)
    (by rw [e]; exact bad) (hd.step 2 (by omega))

/-- The odd-index portion of the complementary cycle, traversed backwards
from d-1, passing from 1 to 2k+1, and terminating at d+1. -/
private def oddRun (k d i : Nat) : Nat :=
  if 2*i < d then d-1-2*i else 2*k+1+d-2*i

private theorem oddBounds (lo : 2 ≤ d) (hi : d ≤ 2*k) (even : d%2 = 0)
    {i : Nat} (a : i ≤ k) :
    oddRun k d i ≤ 2*k+1 ∧ oddRun k d i % 2 = 1 := by
  unfold oddRun
  split <;> omega

private theorem oddStep (lo : 2 ≤ d) (hi : d ≤ 2*k) (even : d%2 = 0)
    {i : Nat} (a : i < k) :
    rot k (oddRun k d (i+1)) 2 = oddRun k d i := by
  unfold rot oddRun
  split_ifs <;> omega

/-- Every same-parity chord is red. In the blue-chord contradiction
we traverse the even indices except 0 forward, then all odd indices
backward. Both joins are forced red by the two blue shortcuts. -/
private theorem originParity (h : EvenRing c b k f) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (dual : ∀ i j, i ≤ 2*k+1 → j ≤ 2*k+1 → i ≠ j →
      c.color (f i) (f j) = r ∨ c.color (f i) (f j) = b)
    (lo : 2 ≤ d) (hi : d ≤ 2*k) (even : d%2 = 0) :
    c.color (f 0) (f d) = r := by
  rcases dual 0 d (by omega) (by omega) (by omega) with e|e
  · exact e
  have last := (dual 2 (d+1) (by omega) (by omega) (by omega)).resolve_right
    (h.forcedChord avoid lo hi e)
  have first : c.color (f (2*k)) (f (d-1)) = r := by
    have t := h.flip.forcedChord avoid (d := 2*k+2-d) (by omega) (by omega) (by
      simpa only [if_true, if_neg (show 2*k+2-d ≠ 0 by omega),
        show 2*k+2-(2*k+2-d) = d by omega] using e)
    apply (dual _ _ (by omega) (by omega) (by omega)).resolve_right
    simpa only [if_neg (by decide : 2 ≠ 0), if_neg (by omega : 2*k+2-d+1 ≠ 0),
      show 2*k+2-2 = 2*k by omega,show 2*k+2-(2*k+2-d+1) = d-1 by omega] using t
  let p := fun i : Nat => if i < k then 2*i+2 else oddRun k d (i-k)
  apply False.elim
  apply avoid
  refine h.shorten (r := r) p ?_ ?_ ?_ ?_
  · intro i hi
    unfold p
    split
    · omega
    · exact (oddBounds lo (by omega) even (by omega : i-k ≤ k)).1
  · intro i j ti tj he
    have ai := oddBounds lo hi even (by omega : i-k ≤ k)
    have aj := oddBounds lo hi even (by omega : j-k ≤ k)
    unfold p at he
    split_ifs at he
    · omega
    · omega
    · omega
    · unfold oddRun at he
      split_ifs at he <;> omega
  · intro i ti
    by_cases e1 : i+1 < k
    · have eq : p (i+1) = rot k (p i) 2 := by unfold p rot; split_ifs <;> omega
      have bound : p i ≤ 2*k+1 := by unfold p; rw [if_pos (by omega : i < k)]; omega
      apply (dual _ _ bound (by unfold p; rw [if_pos e1]; omega)
        (by unfold p; rw [if_pos e1,if_pos (by omega : i < k)]; omega)).resolve_right
      rw [eq]
      exact h.skip hk avoid bound
    by_cases e2 : i+1 = k
    · have a : p i = 2*k := by unfold p; rw [if_pos (by omega : i < k)]; omega
      have z : p (i+1) = d-1 := by unfold p oddRun; split_ifs <;> omega
      rw [a,z]
      exact first
    have a : p i = oddRun k d (i-k) := by unfold p; rw [if_neg (by omega : ¬i < k)]
    have z : p (i+1) = oddRun k d (i-k+1) := by
      unfold p
      rw [if_neg e1,show i+1-k = i-k+1 by omega]
    have pi := (oddBounds lo hi even (by omega : i-k ≤ k)).1
    have qi := (oddBounds lo hi even (by omega : i-k+1 ≤ k)).1
    rw [a,z,c.symmetric]
    apply (dual _ _ qi pi (by unfold oddRun; split_ifs <;> omega)).resolve_right
    have t := h.skip hk avoid qi
    rw [oddStep lo hi even (by omega : i-k < k)] at t
    exact t
  · have a : p 0 = 2 := by unfold p; rw [if_pos (by omega : 0 < k)]
    have z : p (2*k) = d+1 := by unfold p oddRun; split_ifs <;> omega
    rw [a,z,c.symmetric]
    exact last

theorem parity (h : EvenRing c b k f) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (dual : ∀ i j, i ≤ 2*k+1 → j ≤ 2*k+1 → i ≠ j →
      c.color (f i) (f j) = r ∨ c.color (f i) (f j) = b)
    {i j : Nat} (hi : i ≤ 2*k+1) (hj : j ≤ 2*k+1)
    (ne : i ≠ j) (same : i%2 = j%2) : c.color (f i) (f j) = r := by
  let d := if i < j then j-i else 2*k+2+j-i
  have e : rot k i d = j := by unfold rot d; split_ifs <;> omega
  have z : rot k i 0 = i := by simp [rot,hi]
  have a : 2 ≤ d := by unfold d; split <;> omega
  have t : d ≤ 2*k := by unfold d; split <;> omega
  have ev : d%2 = 0 := by unfold d; split <;> omega
  have rd : ∀ u v, u ≤ 2*k+1 → v ≤ 2*k+1 → u ≠ v →
      c.color (f (rot k i u)) (f (rot k i v)) = r ∨
      c.color (f (rot k i u)) (f (rot k i v)) = b := by
    intro u v hu hv uv
    exact dual _ _ (rotBound hi hu) (rotBound hi hv)
      (by unfold rot; split_ifs <;> omega)
  have p := (h.rotate hi).originParity hk avoid rd a t ev
  rw [e,z] at p
  exact p

theorem parts (h : EvenRing c b k f) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (sub : ∀ i, i ≤ 2*k+1 → f i ∈ S)
    (dual : ∀ i j, i ≤ 2*k+1 → j ≤ 2*k+1 → i ≠ j →
      c.color (f i) (f j) = r ∨ c.color (f i) (f j) = b) :
    ∃ A B : List (Vertex m), (A ++ B).Nodup ∧ (A ++ B) ⊆ S ∧
      A.length = k+1 ∧ B.length = k+1 ∧ Clique c r A ∧ Clique c r B := by
  let L := fun a : Nat => (List.range (k+1)).map (fun i => f (2*i+a))
  have d (a : Nat) (ha : a ≤ 1) : (L a).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj e
    rw [List.mem_range] at hi hj
    have t := h.inj (2*i+a) (2*j+a) (by omega) (by omega) e
    omega
  have s (a : Nat) (ha : a ≤ 1) : L a ⊆ S := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi
    exact sub _ (by omega)
  have cl (a : Nat) (ha : a ≤ 1) : Clique c r (L a) := by
    intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    rw [List.mem_range] at hi hj
    exact h.parity hk avoid dual (by omega) (by omega)
      (fun e => ne (congrArg f e)) (by omega)
  refine ⟨L 0,L 1,List.nodup_append.mpr ⟨d 0 (by decide),d 1 (by decide),?_⟩,
    List.append_subset.mpr ⟨s 0 (by decide),s 1 (by decide)⟩,by simp [L],by simp [L],
    cl 0 (by decide),cl 1 (by decide)⟩
  intro x hx y hy eq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  rw [List.mem_range] at hi hj
  have t := h.inj (2*i+0) (2*j+1) (by omega) (by omega) eq
  omega

end EvenRing

private theorem seedOfStar (rg : r ≠ g) (bg : b ≠ g) (rb : r ≠ b)
    (dual : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c.color i j = r ∨ c.color i j = b)
    (nd : (A ++ B).Nodup) (sub : (A ++ B) ⊆ S)
    (a : A.length = k+1) (z : B.length = k+1)
    (ca : Clique c r A) (cb : Clique c r B)
    {u : Vertex m} (hu : u ∈ A)
    (star : ∀ i ∈ A, ∀ j ∈ B, c.color i j = r → i = u) :
    Seed c g k S := by
  have p := List.perm_cons_erase hu
  have q : (A ++ B).Perm (u :: (A.erase u ++ B)) := p.append_right B
  refine ⟨r,b,u,A.erase u,B,rg,bg,rb,q.nodup nd,
    fun _ h => sub (q.mem_iff.mpr h),by rw [List.length_erase_of_mem hu,a]; omega,z,
    fun i hi j hj => ca i (p.mem_iff.mpr hi) j (p.mem_iff.mpr hj),cb,?_⟩
  intro i hi j hj
  have ia := List.mem_of_mem_erase hi
  have d := List.nodup_append.mp nd
  exact (dual i (sub (List.mem_append_left _ ia)) j (sub (List.mem_append_right _ hj))
    (d.2.2 i ia j hj)).resolve_left (fun e =>
      d.1.not_mem_erase ((star i ia j hj e) ▸ hi))

theorem seedOfCliques (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (rg : r ≠ g) (bg : b ≠ g) (rb : r ≠ b)
    (dual : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c.color i j = r ∨ c.color i j = b)
    (nd : (A ++ B).Nodup) (sub : (A ++ B) ⊆ S)
    (a : A.length = k+1) (z : B.length = k+1)
    (ca : Clique c r A) (cb : Clique c r B) :
    Seed c g k S := by
  obtain ⟨da,db,sep⟩ := List.nodup_append.mp nd
  have meet : ∀ x ∈ A, ∀ y ∈ A, ∀ w ∈ B, ∀ t ∈ B,
      c.color x w = r → c.color y t = r → x = y ∨ w = t := by
    intro x hx y hy w hw t ht e e'
    by_contra! bad
    exact avoid (independentCrossings hk da db (by omega) (by omega)
      (List.Subset.refl _) (List.Subset.refl _) sep ca cb
      hx hy hw ht bad.1 bad.2 e e')
  rcases crossingStar (by omega) meet with ⟨u,hu,h⟩|⟨u,hu,h⟩
  · exact seedOfStar rg bg rb dual nd sub a z ca cb hu h
  · have p : (A ++ B).Perm (B ++ A) := List.perm_append_comm
    exact seedOfStar rg bg rb dual (p.nodup nd) (fun _ h => sub (p.mem_iff.mpr h))
      z a cb ca hu (fun i hi j hj e => h j hj i hi ((c.symmetric _ _).trans e))

/-- A monochromatic simple even cycle entirely in S. -/
def EvenSideCycle (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m)) : Prop :=
  ∃ (b : Color) (f : Fin (2*k+2) → Vertex m),
    b ≠ g ∧ Function.Injective f ∧ (∀ i, f i ∈ S) ∧
    ∀ i, c.color (f i) (f (next i)) = b

/-- Lemma 14 in the form used by the odd-cycle proof. -/
theorem seedOfEven (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (free : Free c g S) (cycle : EvenSideCycle c g k S) :
    Seed c g k S := by
  obtain ⟨b,v,bg,inj,sub,blue⟩ := cycle
  have third : ∀ b g : Color, b ≠ g → ∃ r : Color,
      r ≠ g ∧ r ≠ b ∧ ∀ e : Color, e ≠ g → e = r ∨ e = b := by decide
  obtain ⟨r,rg,rb,palette⟩ := third b g bg
  have dual : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c.color i j = r ∨ c.color i j = b :=
    fun i hi j hj ne => palette _ (free i hi j hj ne)
  let f : Nat → Vertex m := fun i => if h : i < 2*k+2 then v ⟨i,h⟩ else v ⟨0,by omega⟩
  have atI (i : Nat) (hi : i ≤ 2*k+1) : f i = v ⟨i,by omega⟩ :=
    dif_pos (by omega)
  have ring : EvenRing c b k f := by
    constructor
    · intro i j hi hj e
      rw [atI i hi,atI j hj] at e
      exact congrArg Fin.val (inj e)
    · intro i hi
      rw [atI _ (by omega),atI _ (by omega)]
      have h : next (⟨i,by omega⟩ : Fin (2*k+2)) = ⟨i+1,by omega⟩ :=
        Fin.ext (next_val_of_lt (by change i+1 < 2*k+2; omega))
      rw [← h]
      exact blue _
    · rw [atI _ (by omega),atI _ (by omega)]
      have h : next (⟨2*k+1,by omega⟩ : Fin (2*k+2)) = ⟨0,by omega⟩ :=
        Fin.ext (next_val_of_last (by simp))
      rw [← h]
      exact blue _
  have s : ∀ i, i ≤ 2*k+1 → f i ∈ S := fun i hi => by rw [atI _ hi]; exact sub _
  obtain ⟨A,B,d,t,a,z,ca,cb⟩ := ring.parts (r := r) (by omega) avoid s
    (fun i j hi hj ne => dual _ (s _ hi) _ (s _ hj)
      (fun e => ne (ring.inj i j hi hj e)))
  exact seedOfCliques hk avoid rg bg rb dual d t a z ca cb

/-- Discharge the entire structural side law given just the auxiliary
two-colour even-cycle theorem at its threshold 3k+2. -/
theorem sideLawOfEven (hk : 3 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (aux : ∀ U : List (Vertex m), U.Nodup → Free c g U →
      U.length = 3*k+2 → EvenSideCycle c g k U) :
    SideLaw c g k := by
  apply sideLawOfSeed hk avoid
  intro S nd free lo _
  let U := S.take (3*k+2)
  have d : U.Nodup := nd.sublist (List.take_sublist _ _)
  have s : U ⊆ S := List.take_subset _ _
  have len : U.length = 3*k+2 := by simp only [U,List.length_take]; omega
  obtain ⟨b,v,bg,inj,sub,blue⟩ := aux U d
    (fun i hi j hj => free i (s hi) j (s hj)) len
  exact seedOfEven hk avoid free ⟨b,v,bg,inj,fun i => s (sub i),blue⟩

#print axioms Erdos556.Repair.EvenRing.parity
#print axioms Erdos556.Repair.EvenRing.parts
#print axioms Erdos556.Repair.seedOfCliques
#print axioms Erdos556.Repair.seedOfEven
#print axioms Erdos556.Repair.sideLawOfEven
end Erdos556.Repair
