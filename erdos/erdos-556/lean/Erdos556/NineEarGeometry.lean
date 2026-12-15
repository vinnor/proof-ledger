import Erdos556.NineEar

/-!
Geometric restrictions on a shortest parity-wrong ear. Indices include
both ends (0 and n), so the number p of interior positions is n-1.
Minimality is among simple wrong ears, never among arbitrary walks.
-/
namespace Erdos556.Nine.Ear

open Core Repair

variable {c : Coloring 33} {g : Color} {B H L : Mask 33}
variable {n i j t : Nat} {v : Nat → Vertex 33} {x a : Vertex 33}

structure Wrong (c : Coloring 33) (g : Color) (B H L : Mask 33)
    (n : Nat) (v : Nat → Vertex 33) : Prop where
  pos : 0 < n
  start : B (v 0) = true
  stop : B (v n) = true
  parity : L (v 0) = L (v n) ↔ n % 2 = 1
  inside : ∀ i, 0 < i → i < n → B (v i) = false ∧ H (v i) = true
  inj : ∀ i j, i ≤ n → j ≤ n → v i = v j → i = j
  edge : ∀ i, i < n → c.color (v i) (v (i+1)) = g

structure Shortest (c : Coloring 33) (g : Color) (B H L : Mask 33)
    (n : Nat) (v : Nat → Vertex 33) : Prop extends Wrong c g B H L n v where
  minimal : ∀ q, q < n → ∀ w, ¬ Wrong c g B H L q w

namespace Shortest

private theorem detour (h : Shortest c g B H L n v) {q : Nat}
    (short : q < n) (par : q%2 = n%2) (p : Nat → Nat)
    (start : p 0 = 0) (stop : p q = n)
    (range : ∀ i, i ≤ q → p i ≤ n)
    (inj : ∀ i j, i ≤ q → j ≤ q → p i = p j → i = j)
    (edge : ∀ i, i < q → c.color (v (p i)) (v (p (i+1))) = g) :
    False := by
  have pos : 0 < q := by
    by_contra! a
    have p0 : q = 0 := by omega
    rw [p0,start] at stop
    omega
  apply h.minimal q short (fun i => v (p i))
  refine ⟨pos,by rw [start]; exact h.start,by rw [stop]; exact h.stop,
    by rw [start,stop,par]; exact h.parity,?_,?_,edge⟩
  · intro i lo hi
    have r := range i hi.le
    have a : p i ≠ 0 := fun e => (Nat.ne_of_gt lo) (inj i 0 hi.le (by omega) (e.trans start.symm))
    have b : p i ≠ n := fun e => (Nat.ne_of_lt hi) (inj i q hi.le le_rfl (e.trans stop.symm))
    exact h.inside _ (by omega) (by omega)
  · intro i j hi hj e
    exact inj i j hi hj (h.inj _ _ (range i hi) (range j hj) e)

/-- No chord can bypass a positive even number of positions. -/
theorem noOddChord (h : Shortest c g B H L n v)
    (gap : i+2 ≤ j) (bound : j ≤ n) (odd : (j-i)%2 = 1) :
    c.color (v i) (v j) ≠ g := by
  intro chord
  let p := fun a : Nat => if a ≤ i then a else j+(a-i-1)
  refine h.detour (q := n-j+i+1) (by omega) (by omega) p ?_ ?_ ?_ ?_ ?_
  · simp [p]
  · unfold p; split <;> omega
  · intro a ha; unfold p; split <;> omega
  · intro a b ha hb e; unfold p at e; split_ifs at e <;> omega
  · intro a ha
    by_cases m : a = i
    · subst a; simpa [p] using chord
    have step : p (a+1) = p a + 1 := by unfold p; split_ifs <;> omega
    rw [step]
    apply h.edge
    unfold p; split <;> omega

/-- Two chords of the same span cannot have starts separated by at
least two. If they cross, reverse the interval between inner endpoints;
if they touch or are disjoint, bypass both intervals directly. -/
theorem noDouble (h : Shortest c g B H L n v)
    (gap : i+2 ≤ j) (span : 2 ≤ t) (bound : j+t ≤ n)
    (a : c.color (v i) (v (i+t)) = g) (b : c.color (v j) (v (j+t)) = g) :
    False := by
  by_cases side : i+t ≤ j
  · let p := fun z : Nat => if z ≤ i then z else
      if z ≤ j-t+1 then z+t-1 else z+2*t-2
    refine h.detour (q := n-2*t+2) (by omega) (by omega) p ?_ ?_ ?_ ?_ ?_
    · simp [p]
    · unfold p; split_ifs <;> omega
    · intro z hz; unfold p; split_ifs <;> omega
    · intro u w hu hw e; unfold p at e; split_ifs at e <;> omega
    · intro z hz
      by_cases l : z = i
      · rw [show p z = i by unfold p; split_ifs <;> omega,
          show p (z+1) = i+t by unfold p; split_ifs <;> omega]
        exact a
      by_cases r : z = j-t+1
      · rw [show p z = j by unfold p; split_ifs <;> omega,
          show p (z+1) = j+t by unfold p; split_ifs <;> omega]
        exact b
      rw [show p (z+1) = p z+1 by unfold p; split_ifs <;> omega]
      apply h.edge
      unfold p; split_ifs <;> omega
  · let u := i+1+(i+t-j)
    let p := fun z : Nat => if z ≤ i then z else
      if z ≤ u then i+t-(z-i-1) else z+2*(j-i)-2
    have l : i+1 ≤ u := by unfold u; omega
    have r : u+1 + 2*(j-i) = j+t+2 := by unfold u; omega
    refine h.detour (q := n-2*(j-i)+2) (by omega) (by omega) p ?_ ?_ ?_ ?_ ?_
    · simp [p]
    · unfold p; split_ifs <;> omega
    · intro z hz; unfold p; split_ifs <;> omega
    · intro x y hx hy e; unfold p at e; split_ifs at e <;> omega
    · intro z hz
      by_cases f : z = i
      · rw [show p z = i by unfold p; split_ifs <;> omega,
          show p (z+1) = i+t by unfold p; split_ifs <;> omega]
        exact a
      by_cases e : z = u
      · rw [show p z = j by unfold p; split_ifs <;> omega,
          show p (z+1) = j+t by unfold p; split_ifs <;> omega]
        exact b
      by_cases mid : i < z ∧ z < u
      · rw [c.symmetric,show p z = p (z+1)+1 by unfold p; split_ifs <;> omega]
        apply h.edge
        unfold p; split_ifs <;> omega
      rw [show p (z+1) = p z+1 by unfold p; split_ifs <;> omega]
      apply h.edge
      unfold p; split_ifs <;> omega


/-- A residual vertex cannot see two positions at an even distance
of four or more. This includes distances measured from either end. -/
theorem noShortcut (h : Shortest c g B H L n v)
    (ox : B x = false) (hx : H x = true) (ext : ∀ s, s ≤ n → v s ≠ x)
    (gap : i+4 ≤ j) (bound : j ≤ n) (even : (j-i)%2 = 0)
    (a : c.color x (v i) = g) (b : c.color x (v j) = g) : False := by
  let q := n-j+i+2
  let p := fun u : Nat => if u ≤ i then u else j+(u-i-2)
  let w := fun u : Nat => if u = i+1 then x else v (p u)
  have l : w 0 = v 0 := by simp [w,p]
  have r : w q = v n := by
    rw [show w q = v (p q) by unfold w; rw [if_neg (by unfold q; omega)]]
    congr 1
    unfold p q
    split <;> omega
  have range : ∀ u, u ≤ q → p u ≤ n := by
    intro u hu
    unfold q at hu
    unfold p
    split <;> omega
  unfold q at *
  apply h.minimal (n-j+i+2) (by omega) w
  refine ⟨by omega,by rw [l]; exact h.start,by rw [r]; exact h.stop,?_,?_,?_,?_⟩
  · rw [l,r,h.parity]; omega
  · intro u s e
    unfold w
    split
    · exact ⟨ox,hx⟩
    · apply h.inside <;> unfold p <;> split <;> omega
  · intro u z hu hz eq
    unfold w at eq
    split_ifs at eq
    · omega
    · exact False.elim (ext _ (range z hz) eq.symm)
    · exact False.elim (ext _ (range u hu) eq)
    · have t := h.inj _ _ (range u hu) (range z hz) eq
      unfold p at t
      split_ifs at t <;> omega
  · intro u hu
    by_cases a1 : u = i
    · subst u
      simpa [w,p] using (c.symmetric (v i) x).trans a
    by_cases a2 : u = i+1
    · subst u
      simpa [w,p,show i+1+1-i-2=0 by omega,show ¬ i+1+1 ≤ i by omega] using b
    simp only [w,if_neg a2,if_neg (show u+1 ≠ i+1 by omega)]
    rw [show p (u+1) = p u + 1 by unfold p; split_ifs <;> omega]
    exact h.edge _ (by unfold p; split <;> omega)

theorem reverse (h : Shortest c g B H L n v) :
    Shortest c g B H L n (fun i => v (n-i)) := by
  refine ⟨⟨h.pos,by simpa using h.stop,by simpa using h.start,?_,?_,?_,?_⟩,h.minimal⟩
  · simp only [Nat.sub_zero,Nat.sub_self,eq_comm (a := L (v n)),h.parity]
  · intro i l r
    exact h.inside _ (by omega) (by omega)
  · intro i j hi hj eq
    have e := h.inj _ _ (by omega) (by omega) eq
    omega
  · intro i hi
    rw [c.symmetric,show n-i = n-(i+1)+1 by omega]
    exact h.edge _ (by omega)

/-- A shortcut from position i to another core vertex a, directly
(t=1) or via an exterior vertex (t=2), has the correct parity when
strictly shorter and based at a different end. -/
private theorem prefixParity (h : Shortest c g B H L n v)
    (ia : 0 < i) (short : i+t < n) (ma : B a = true) (ne : v 0 ≠ a)
    (link : (t = 1 ∧ c.color (v i) a = g) ∨
      (t = 2 ∧ B x = false ∧ H x = true ∧ (∀ j, j ≤ n → v j ≠ x) ∧
        c.color x (v i) = g ∧ c.color x a = g)) :
    (L (v 0) = L a ↔ (i+t)%2 = 0) := by
  have small : t = 1 ∨ t = 2 := link.elim (fun l => .inl l.1) (fun r => .inr r.1)
  have fresh : ∀ j, j ≤ i → v j ≠ a := by
    intro j hj
    by_cases e : j = 0
    · exact e.symm ▸ ne
    · intro q
      have miss := (h.inside j (by omega) (by omega)).1
      rw [q,ma] at miss
      contradiction
  let w := fun j : Nat => if j ≤ i then v j else if j = i+t then a else x
  have s : w 0 = v 0 := by simp [w]
  have e : w (i+t) = a := by simp [w,show ¬ i+t ≤ i by omega]
  by_contra bad
  apply h.minimal (i+t) short w
  refine ⟨by omega,by rw [s]; exact h.start,by rw [e]; exact ma,?_,?_,?_,?_⟩
  · rw [s,e]
    by_cases b : L (v 0) = L a <;> simp [b] at bad ⊢ <;> omega
  · intro j l r
    unfold w
    split_ifs
    · exact h.inside j l (by omega)
    · omega
    · exact ⟨(link.resolve_left (by rintro ⟨q,_⟩; omega)).2.1,
        (link.resolve_left (by rintro ⟨q,_⟩; omega)).2.2.1⟩
  · intro j k hj hk eq
    have nx : t = 2 → ∀ z, z ≤ n → v z ≠ x :=
      fun u => (link.resolve_left (by rintro ⟨q,_⟩; omega)).2.2.2.1
    have ax : t = 2 → a ≠ x := by
      intro u eq
      have miss := (link.resolve_left (by rintro ⟨q,_⟩; omega)).2.1
      rw [←eq,ma] at miss
      contradiction
    unfold w at eq
    split_ifs at eq
    · exact h.inj _ _ (by omega) (by omega) eq
    · exact False.elim (fresh _ (by omega) eq)
    · exact False.elim (nx (by omega) _ (by omega) eq)
    · exact False.elim (fresh _ (by omega) eq.symm)
    · omega
    · exact False.elim (ax (by omega) eq)
    · exact False.elim (nx (by omega) _ (by omega) eq.symm)
    · exact False.elim (ax (by omega) eq.symm)
    · omega
  · intro j hj
    by_cases l : j < i
    · simp only [w,if_pos l.le,if_pos (show j+1 ≤ i by omega)]
      exact h.edge _ (by omega)
    rcases link with ⟨rfl,d⟩|⟨rfl,_,_,_,d,f⟩
    · have q : j = i := by omega
      subst j
      simpa [w] using d
    · by_cases q : j = i
      · subst j; simpa [w] using (c.symmetric _ _).trans d
      · have r : j = i+1 := by omega
        subst j; simpa [w,show ¬i+1+1 ≤ i by omega] using f

private theorem twoPrefixes (h : Shortest c g B H L n v)
    (il : t < i) (ir : i+t < n) (ma : B a = true)
    (link : (t = 1 ∧ c.color (v i) a = g) ∨
      (t = 2 ∧ B x = false ∧ H x = true ∧ (∀ j, j ≤ n → v j ≠ x) ∧
        c.color x (v i) = g ∧ c.color x a = g)) : a = v 0 ∨ a = v n := by
  by_contra! ne
  have l := h.prefixParity (by omega) ir ma ne.1.symm link
  have link' : (t = 1 ∧ c.color (v (n-(n-i))) a = g) ∨
      (t = 2 ∧ B x = false ∧ H x = true ∧ (∀ j, j ≤ n → v (n-j) ≠ x) ∧
        c.color x (v (n-(n-i))) = g ∧ c.color x a = g) := by
    rw [show n-(n-i) = i by omega]
    rcases link with l|⟨q,e,f,ext,b,d⟩
    · exact .inl l
    · exact .inr ⟨q,e,f,fun j _ => ext _ (by omega),b,d⟩
  have r := h.reverse.prefixParity (by omega : 0 < n-i) (by omega : n-i+t < n) ma
    (by simpa using ne.2.symm) link'
  rw [Nat.sub_zero] at r
  have par := h.parity
  cases u : L (v 0) <;> cases z : L (v n) <;> cases b : L a <;>
    simp [u,z,b] at l r par <;> omega

/-- Nonterminal contacts have only the two original endpoints as possible
targets, and the relevant distance from the endpoint is even. -/
theorem interior (h : Shortest c g B H L n v)
    (il : 1 < i) (ir : i+1 < n) (ma : B a = true)
    (link : c.color (v i) a = g) :
    (a = v 0 ∧ i%2 = 0) ∨ (a = v n ∧ (n-i)%2 = 0) := by
  rcases h.twoPrefixes (x := a) il ir ma (.inl ⟨rfl,link⟩) with t|t
  · subst a
    refine .inl ⟨rfl,?_⟩
    by_contra! e
    exact h.noOddChord (i := 0) (j := i) (by omega) (by omega) (by omega)
      ((c.symmetric _ _).trans link)
  · subst a
    refine .inr ⟨rfl,?_⟩
    by_contra! e
    exact h.noOddChord (i := i) (j := n) (by omega) (by omega) (by omega) link

/-- Interior contacts cannot use both ends, even at the same position. -/
theorem commonEnd (h : Shortest c g B H L n v)
    (il : 1 < i) (ir : i+1 < n) (jl : 1 < j) (jr : j+1 < n)
    (a : c.color (v i) (v 0) = g) (b : c.color (v j) (v n) = g) : False := by
  have ne : v 0 ≠ v n := fun e => Nat.ne_of_lt h.pos (h.inj 0 n (by omega) le_rfl e)
  have ev := ((h.interior il ir h.start a).resolve_right (fun e => ne e.1)).2
  have ew := ((h.interior jl jr h.stop b).resolve_left (fun e => ne e.1.symm)).2
  let q := if i ≤ j then j-i+2 else i-j+2
  let p := fun s => if s = 0 then 0 else if s = q then n else
    if i ≤ j then i+s-1 else i-(s-1)
  have bounds : 2 ≤ q ∧ q < n ∧ q%2 = n%2 := by unfold q; split <;> omega
  have config : (i ≤ j ∧ q = j-i+2) ∨ (j < i ∧ q = i-j+2) := by unfold q; split <;> omega
  have range : ∀ s, 0 < s → s < q → 0 < p s ∧ p s < n := by
    intro s hl hr
    unfold p
    split_ifs <;> omega
  have fst : p 0 = 0 := by simp [p]
  have lst : p q = n := by simp [p,show q ≠ 0 by omega]
  refine h.detour bounds.2.1 bounds.2.2 p fst lst ?_ ?_ ?_
  · intro s hs
    by_cases a : s = 0
    · rw [a,fst]; omega
    by_cases e : s = q
    · rw [e,lst]
    exact (range s (by omega) (by omega)).2.le
  · intro s t hs ht eq
    have rs := range s
    have rt := range t
    unfold p at eq
    split_ifs at eq <;> omega
  · intro s hs
    by_cases e : s = 0
    · subst s
      have f : p 1 = i := by
        unfold p
        rw [if_neg (by decide : ¬ (1:Nat) = 0),if_neg (by omega : 1 ≠ q)]
        split <;> simp
      rw [fst,f]
      exact (c.symmetric _ _).trans a
    by_cases z : s+1 = q
    · have l : p s = j := by unfold p; split_ifs <;> omega
      rw [z,lst,l]
      exact b
    have r := range s (by omega) hs
    have t := range (s+1) (by omega) (by omega)
    by_cases m : i ≤ j
    · rw [show p (s+1) = p s + 1 by unfold p; split_ifs <;> omega]
      exact h.edge _ r.2
    · have dec : p s = p (s+1)+1 := by
        unfold p
        simp only [if_neg e,if_neg (Nat.ne_of_lt hs), if_neg (by omega : s+1 ≠ 0),if_neg z,if_neg m]
        have le : s ≤ i := by omega
        omega
      rw [c.symmetric,dec]
      exact h.edge _ t.2

/-- A residual vertex with two distinct contacts to the core cannot
meet any central position. The single-shore fact is used exactly where
both contacts could be the original ends. -/
theorem highFar (h : Shortest c g B H L n v)
    (ox : B x = false) (hx : H x = true) (ext : ∀ s, s ≤ n → v s ≠ x)
    (il : 2 < i) (ir : i+2 < n) (xi : c.color x (v i) = g)
    (ma : B a = true) (md : B d = true) (ne : a ≠ d)
    (xa : c.color x a = g) (xd : c.color x d = g)
    (same : L a = L d) : False := by
  have ea := h.twoPrefixes il ir ma (.inr ⟨rfl,ox,hx,ext,xi,xa⟩)
  have ed := h.twoPrefixes il ir md (.inr ⟨rfl,ox,hx,ext,xi,xd⟩)
  have ends : L (v 0) = L (v n) ∧ c.color x (v 0) = g ∧ c.color x (v n) = g := by
    rcases ea with rfl|rfl <;> rcases ed with rfl|rfl
    · contradiction
    · exact ⟨same,xa,xd⟩
    · exact ⟨same.symm,xd,xa⟩
    · contradiction
  have odd := h.parity.mp ends.1
  by_cases e : i%2 = 0
  · exact h.noShortcut ox hx ext (i := 0) (j := i) (by omega) (by omega)
      (by omega) ends.2.1 xi
  · exact h.noShortcut ox hx ext (i := i) (j := n) (by omega) le_rfl
      (by omega) xi ends.2.2

end Shortest
#print axioms Erdos556.Nine.Ear.Shortest.noOddChord
#print axioms Erdos556.Nine.Ear.Shortest.noDouble
#print axioms Erdos556.Nine.Ear.Shortest.noShortcut
#print axioms Erdos556.Nine.Ear.Shortest.interior
#print axioms Erdos556.Nine.Ear.Shortest.commonEnd
#print axioms Erdos556.Nine.Ear.Shortest.highFar
end Erdos556.Nine.Ear
