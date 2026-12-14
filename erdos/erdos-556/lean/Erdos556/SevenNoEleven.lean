import Erdos556.SevenEleven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {D W X Y : Finset (Vertex 25)} {r k t : Color} {q : ℕ}

def both (c : Coloring 25) (r : Color) (D : Finset (Vertex 25)) (x y : Vertex 25) :=
  D.filter fun d => c.color x d = r ∧ c.color y d = r

structure Panel (c : Coloring 25) (r : Color) (D X : Finset (Vertex 25)) (q : ℕ) : Prop where
  level : 3 ≤ q
  sep : Disjoint D X
  rows : ∀ x ∈ X, q ≤ #(touch c r D x)
  shared : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → q ≤ #(both c r D x y) + 1
  outer : 4 ≤ #X → Missing c r X

theorem Panel.pick (p : Panel c r D X q) {x y : Vertex 25} (hx : x ∈ X) (hy : y ∈ X)
    (ne : x ≠ y) (a b : Vertex 25) (good : a = b ∨ 4 ≤ q) :
    ∃ d ∈ D, c.color x d = r ∧ c.color y d = r ∧ d ≠ a ∧ d ≠ b := by
  have num := p.shared _ hx _ hy ne
  have lev := p.level
  have lt : #({a,b} : Finset (Vertex 25)) < #(both c r D x y) := by
    by_cases eq : a = b
    · simp [eq];omega
    · have := good.resolve_left eq; simp [eq];omega
  obtain ⟨d,hd,out⟩ := exists_mem_notMem_of_card_lt_card lt
  simp at out
  exact ⟨d,(mem_filter.mp hd).1,(mem_filter.mp hd).2.1,(mem_filter.mp hd).2.2,out⟩

theorem all_three (sep : Disjoint D X) (avoid : ¬ HasMonoCycle c 7)
    (shared : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 3 ≤ #(both c r D x y))
    (size : 4 ≤ #X) : Missing c r X := by
  intro x hx y hy xy col
  have h : 1 < #((X.erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm xy,hy⟩),card_erase_of_mem hx];omega
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp h
  simp only [mem_erase] at hu hv
  have pick {a b : Vertex 25} (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b) (j k : Vertex 25) :
      ∃ d ∈ D, c.color a d = r ∧ c.color d b = r ∧ d ≠ j ∧ d ≠ k := by
    have lt : #({j,k} : Finset (Vertex 25)) < #(both c r D a b) := by
      have := shared _ ha _ hb ne
      by_cases eq : j = k <;> simp [eq] <;> omega
    obtain ⟨d,hd,out⟩ := exists_mem_notMem_of_card_lt_card lt
    simp at out
    obtain ⟨dm,da,db⟩ := mem_filter.mp hd
    exact ⟨d,dm,da,(c.symmetric _ _).trans db,out⟩
  obtain ⟨p,hp,yp,pu,_,_⟩ := pick hy hu.2.2 hu.1.symm x x
  obtain ⟨q,hq,uq,qv,qp,_⟩ := pick hu.2.2 hv.2.2 uv p p
  obtain ⟨d,hd,vd,dx,dp,dq⟩ := pick hv.2.2 hx hv.2.1 p q
  have := disjoint_left.mp sep hp
  have := disjoint_left.mp sep hq
  have := disjoint_left.mp sep hd
  apply avoid
  apply cycle _ col yp pu uq qv vd dx
  simp;grind (splits := 60)

theorem panel_six (n : #D = 6) (sw : #W = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (rich : ∀ u ∈ W, Rich c t D u) (fd : Full c k D)
    (tri : ∀ j : Color, j = r ∨ j = k ∨ j = t)
    (dx : Disjoint D X) (wx : Disjoint W X)
    (hit : ∀ x ∈ X, ∃ w ∈ W, c.color x w = t) (lo : 3 ≤ q) (hi : q ≤ 4) :
    Panel c r D X q := by
  let E := D.filter fun d => #(touch c t W d) ≤ 1
  have small : #E ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨da,ta⟩ := mem_filter.mp ha
    obtain ⟨db,tb⟩ := mem_filter.mp hb
    obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card
      (show #(touch c t W a ∪ touch c t W b) < #W by
        have := card_union_le (touch c t W a) (touch c t W b)
        omega)
    simp [touch,hu] at out
    exact card_le_one.mp (rich _ hu) _ (mem_filter.mpr ⟨da,fun h =>
      out.1 ((c.symmetric _ _).trans h)⟩) _ (mem_filter.mpr ⟨db,fun h =>
        out.2 ((c.symmetric _ _).trans h)⟩)
  have reds {x : Vertex 25} (hx : x ∈ X) {d : Vertex 25} (hd : d ∈ D)
      (de : d ∉ E) (dk : d ∉ touch c k D x) : c.color x d = r := by
    apply (tri _).resolve_right
    rintro (h|h)
    · exact dk (mem_filter.mpr ⟨hd,h⟩)
    obtain ⟨w,hw,xw⟩ := hit _ hx
    have many : 1 < #(touch c t W d) := lt_of_not_ge (fun cap => de (mem_filter.mpr ⟨hd,cap⟩))
    obtain ⟨u,hu,uw⟩ := exists_mem_notMem_of_card_lt_card
      (show #({w} : Finset (Vertex 25)) < #(touch c t W d) by simpa using many)
    simp at uw
    exact bend n sw avoid sep rich (disjoint_left.mp dx.symm hx) (disjoint_left.mp wx.symm hx)
      hd (mem_filter.mp hu).1 (disjoint_left.mp sep.symm hw)
      (fun e => disjoint_left.mp wx hw (e.symm ▸ hx)) uw
      ((rich _ hw).trans (by decide)) h (mem_filter.mp hu).2 xw
  have sk {x : Vertex 25} (hx : x ∈ X) : #(touch c k D x) ≤ 1 :=
    scarce fd n avoid (disjoint_left.mp dx.symm hx)
  have shared (x : Vertex 25) (hx : x ∈ X) (y : Vertex 25) (hy : y ∈ X) :
      3 ≤ #(both c r D x y) := by
    let U := E ∪ touch c k D x ∪ touch c k D y
    have cap : #U ≤ 3 := (card_union_le ..).trans
      (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add small (sk hx))) (sk hy))
    have sub : D ⊆ U ∪ both c r D x y := by
      intro i hi
      by_cases h : i ∈ U
      · exact mem_union_left _ h
      simp only [U,mem_union,not_or] at h
      exact mem_union_right _ (mem_filter.mpr ⟨hi,reds hx hi h.1.1 h.1.2,reds hy hi h.1.1 h.2⟩)
    have := (card_le_card sub).trans (card_union_le ..)
    omega
  refine ⟨lo,dx,?_,fun x hx y hy _ => hi.trans (Nat.add_le_add_right (shared x hx y hy) 1),
    all_three dx avoid (fun x hx y hy _ => shared x hx y hy)⟩
  intro x hx
  have sub : D ⊆ (E ∪ touch c k D x) ∪ touch c r D x := by
    intro i hi
    by_cases h : i ∈ E ∪ touch c k D x
    · exact mem_union_left _ h
    simp only [mem_union,not_or] at h
    exact mem_union_right _ (mem_filter.mpr ⟨hi,reds hx hi h.1 h.2⟩)
  have cap := (card_union_le E (touch c k D x)).trans (Nat.add_le_add small (sk hx))
  have := (card_le_card sub).trans (card_union_le ..)
  omega

theorem panel_five (sw : #W = 5) (avoid : ¬ HasMonoCycle c 7) (fw : Full c k W)
    (wy : Disjoint W Y) (lo : 3 ≤ q) (hi : q ≤ 4)
    (alt : ∀ y ∈ Y, ∀ w ∈ W, c.color y w = k ∨ c.color y w = r)
    (sm : ∀ y ∈ Y, #(touch c k W y) + q ≤ 5) :
    Panel c r W Y q := by
  have small (y : Vertex 25) (hy : y ∈ Y) : #(touch c k W y) ≤ 2 := by
    have := sm _ hy;omega
  refine ⟨lo,wy,?_,?_,fun size => moderate_miss fw sw avoid wy size small alt⟩
  · intro y hy
    have sub : W ⊆ touch c k W y ∪ touch c r W y := by
      intro w hw
      rcases alt _ hy _ hw with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,h⟩)
    have := (card_le_card sub).trans (card_union_le ..)
    have := sm y hy
    omega
  intro a ha b hb ab
  let U := touch c k W a ∪ touch c k W b
  have cap : #U + q ≤ 6 := by
    have num : #U ≤ 3 := (common_three fw sw avoid (disjoint_left.mp wy.symm ha)
      (disjoint_left.mp wy.symm hb) ab (small _ ha) (small _ hb)).1
    have h : #U ≤ #(touch c k W a) + #(touch c k W b) := card_union_le ..
    have := sm _ ha
    have := sm _ hb
    omega
  have sub : W ⊆ U ∪ both c r W a b := by
    intro w hw
    by_cases h : w ∈ U
    · exact mem_union_left _ h
    simp [U,touch,hw] at h
    exact mem_union_right _ (mem_filter.mpr ⟨hw,(alt _ ha _ hw).resolve_left h.1,
      (alt _ hb _ hw).resolve_left h.2⟩)
  have := (card_le_card sub).trans (card_union_le ..)
  omega

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {D W X Y : Finset (Vertex 25)} {r : Color} {q : ℕ}

structure Panels (c : Coloring 25) (r : Color) (D W X Y : Finset (Vertex 25)) (q : ℕ) : Prop where
  x : Panel c r D X q
  y : Panel c r W Y q
  dw : Disjoint D W
  dy : Disjoint D Y
  wx : Disjoint W X
  xy : Disjoint X Y
  m : Missing c r (D ∪ W)
  inner : #D + #W = 11
  outer : #X + #Y + q = 17
  top : q ≤ 4

namespace Panels
variable (s : Panels c r D W X Y q) (avoid : ¬HasMonoCycle c 7)
include s
theorem swap : Panels c r W D Y X q :=
  ⟨s.y,s.x,s.dw.symm,s.wx,s.dy,s.xy.symm,by rw [union_comm];exact s.m,
    by have := s.inner;omega,by have := s.outer;omega,s.top⟩

include avoid
theorem no_self {x u y w : Vertex 25} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hw : w ∈ W) (ux : u ≠ x) (col : c.color x y = r) (yw : c.color y w = r)
    (size : 3 ≤ #X) : c.color u w ≠ r := by
  intro uw
  have h : 0 < #((X.erase x).erase u) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ux,hu⟩),card_erase_of_mem hx];omega
  obtain ⟨v,hv⟩ := card_pos.mp h
  simp only [mem_erase] at hv
  obtain ⟨p,hp,up,vp,_,_⟩ := s.x.pick hu hv.2.2 hv.1.symm x x (.inl rfl)
  obtain ⟨q,hq,vq,xq,qp,_⟩ := s.x.pick hv.2.2 hx hv.2.1 p p (.inl rfl)
  apply avoid
  apply cycle _ col yw ((c.symmetric w u).trans uw) up ((c.symmetric p v).trans vp)
    vq ((c.symmetric q x).trans xq)
  have := disjoint_left.mp s.xy.symm hy
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.y.sep hw
  have := disjoint_left.mp s.x.sep hp
  have := disjoint_left.mp s.x.sep hq
  have := disjoint_left.mp s.dy hp
  have := disjoint_left.mp s.dy hq
  have := disjoint_left.mp s.dw hp
  have := disjoint_left.mp s.dw hq
  simp;grind (splits := 60)

theorem no_other {x u y v w : Vertex 25} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hv : v ∈ Y) (hw : w ∈ W) (vy : v ≠ y) (col : c.color x y = r)
    (vw : c.color v w = r) (size : 3 ≤ #Y) (good : u ≠ x ∨ 4 ≤ q) : c.color u w ≠ r := by
  intro uw
  have := disjoint_left.mp s.xy hx
  have := disjoint_left.mp s.xy hu
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.y.sep hw
  apply avoid
  by_cases ux : u = x
  · subst u
    have h : 0 < #((Y.erase y).erase v) := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨vy,hv⟩),card_erase_of_mem hy];omega
    obtain ⟨z,hz⟩ := card_pos.mp h
    simp only [mem_erase] at hz
    obtain ⟨p,hp,yp,zp,pw,_⟩ := s.y.pick hy hz.2.2 hz.2.1.symm w w (.inl rfl)
    obtain ⟨q,hq,zq,vq,qp,qw⟩ := s.y.pick hz.2.2 hv hz.1 p w (.inr (good.resolve_left (not_not.mpr rfl)))
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.wx hq
    have := disjoint_left.mp s.y.sep hp
    have := disjoint_left.mp s.y.sep hq
    apply cycle _ col yp ((c.symmetric p z).trans zp) zq ((c.symmetric q v).trans vq)
      vw ((c.symmetric w x).trans uw)
    simp;grind (splits := 60)
  · obtain ⟨p,hp,yp,vp,pw,_⟩ := s.y.pick hy hv vy.symm w w (.inl rfl)
    obtain ⟨q,hq,uq,xq,_,_⟩ := s.x.pick hu hx ux w w (.inl rfl)
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.y.sep hp
    have := disjoint_left.mp s.x.sep hq
    have := disjoint_left.mp s.dy hq
    have := disjoint_left.mp s.dw hq
    apply cycle _ col yp ((c.symmetric p v).trans vp) vw ((c.symmetric w u).trans uw)
      uq ((c.symmetric q x).trans xq)
    simp;grind (splits := 60)


theorem edge_large {x y : Vertex 25} (hx : x ∈ X) (hy : y ∈ Y)
    (col : c.color x y = r) (sx : 4 ≤ #X) : 5 ≤ #Y := by
  have mm : Missing c r (X.erase x ∪ touch c r W y) := by
    apply ((s.x.outer sx).sub (erase_subset ..)).join
      (s.m.sub ((filter_subset ..).trans subset_union_right))
    intro u hu w hw
    exact s.no_self avoid hx (mem_erase.mp hu).2 hy (mem_filter.mp hw).1
      (mem_erase.mp hu).1 col (mem_filter.mp hw).2 (by omega)
  have b := no_twelve avoid mm
  have sub : touch c r W y ⊆ W := filter_subset ..
  rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) sub),card_erase_of_mem hx] at b
  have := s.y.rows _ hy
  have := s.outer
  omega

end Panels
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {D W X Y : Finset (Vertex 25)} {r : Color} {q : ℕ}

noncomputable def active (c : Coloring 25) (r : Color) (D X : Finset (Vertex 25)) :=
  D.filter fun d => ∃ x ∈ X, c.color x d = r

theorem active_sub : active c r D X ⊆ D := filter_subset ..

namespace Panels
variable (s : Panels c r D W X Y q) (avoid : ¬HasMonoCycle c 7)
include s avoid

theorem pack {x y : Vertex 25} (hx : x ∈ X) (hy : y ∈ Y)
    (col : c.color x y = r) (sx : 4 ≤ #X) (sy : 4 ≤ #Y) :
    #X + #D + #(active c r W Y) ≤ 12 + #(active c r D X) ∧
    (#X + #D + #(active c r W Y) = 12 + #(active c r D X) →
      2 ≤ #(touch c r W x)) := by
  let U := active c r D X
  let V := active c r W Y
  let B := (D \ U) ∪ V
  let T := X.erase x ∪ B
  have us : U ⊆ D := active_sub
  have vs : V ⊆ W := active_sub
  have bs : B ⊆ D ∪ W := union_subset_union sdiff_subset vs
  have xb : Disjoint X B := disjoint_union_right.mpr
    ⟨s.x.sep.symm.mono_right sdiff_subset,s.wx.symm.mono_right vs⟩
  have quiet {a : Vertex 25} (ha : a ∈ X) {d : Vertex 25} (hd : d ∈ D \ U) :
      c.color a d ≠ r := fun h => (mem_sdiff.mp hd).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hd).1,a,ha,h⟩)
  have mi : Missing c r T := by
    apply ((s.x.outer sx).sub (erase_subset ..)).join (s.m.sub bs)
    intro u hu w hw
    obtain ⟨ux,xu⟩ := mem_erase.mp hu
    rcases mem_union.mp hw with hw|hw
    · exact quiet xu hw
    obtain ⟨ww,v,hv,vw⟩ := mem_filter.mp hw
    by_cases vy : v = y
    · subst v;exact s.no_self avoid hx xu hy ww ux col vw (by omega)
    · exact s.no_other avoid hx xu hy hv ww vy col vw (by omega) (.inl ux)
  have sz : #T = (#X - 1) + (#D - #U + #V) := by
    unfold T B
    rw [card_union_of_disjoint (xb.mono_left (erase_subset ..)),
      card_union_of_disjoint (s.dw.mono sdiff_subset vs),
      card_erase_of_mem hx,card_sdiff_of_subset us]
  have cap := no_twelve avoid mi
  have ub := card_le_card us
  change #X + #D + #V ≤ 12 + #U ∧ (#X + #D + #V = 12 + #U → _)
  refine ⟨by omega,?_⟩
  intro eq
  have nx : x ∉ T := by simp [T,disjoint_left.mp xb hx]
  apply le_trans (eleven_contacts avoid mi (by omega) x nx)
  apply card_le_card
  intro z hz
  obtain ⟨zt,xz⟩ := mem_filter.mp hz
  rcases mem_union.mp zt with h|h
  · exact ((s.x.outer sx) _ hx _ (mem_erase.mp h).2 (mem_erase.mp h).1.symm xz).elim
  rcases mem_union.mp h with h|h
  · exact (quiet hx h xz).elim
  · exact mem_filter.mpr ⟨vs h,xz⟩

theorem no_cross (sw : #W = 5) : ∀ x ∈ X, ∀ y ∈ Y, c.color x y ≠ r := by
  intro x hx y hy col
  have top := s.top
  have tot := s.outer
  have inner := s.inner
  have rev := (c.symmetric y x).trans col
  have sx : 4 ≤ #X := by
    by_contra! h
    have := s.swap.edge_large avoid hy hx rev (by omega)
    omega
  have sy := s.edge_large avoid hx hy col sx
  have p := s.pack avoid hx hy col sx (by omega)
  have b := (s.swap.pack avoid hy hx rev (by omega) sx).1
  have lev : 4 ≤ q := by omega
  have many := p.2 (by omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(Y.erase y) by rw [card_erase_of_mem hy];omega)
  obtain ⟨vy,hv⟩ := mem_erase.mp hv
  have sep : Disjoint (touch c r W x) (touch c r W v) := by
    apply disjoint_left.mpr
    intro w wx wv
    exact s.no_other avoid hx hx hy hv (mem_filter.mp wx).1 vy col (mem_filter.mp wv).2
      (by omega) (.inr lev) (mem_filter.mp wx).2
  have sub : touch c r W x ∪ touch c r W v ⊆ W := union_subset (filter_subset ..) (filter_subset ..)
  have cap := card_le_card sub
  rw [card_union_of_disjoint sep] at cap
  have := s.y.rows _ hv
  omega

theorem pair (sx : 14 ≤ #X + q) {y : Vertex 25} (hy : y ∈ Y) (a b : Vertex 25) :
    ∃ x ∈ X, ∃ w ∈ W, x ≠ a ∧ w ≠ b ∧ c.color x w = r ∧ c.color y w = r := by
  let T := touch c r W y
  have sub : T.erase b ⊆ W := (erase_subset ..).trans (filter_subset ..)
  have tn : q ≤ #T := s.y.rows _ hy
  have top := s.top
  by_contra! h
  have mi : Missing c r (X.erase a ∪ T.erase b) := by
    apply ((s.x.outer (by omega)).sub (erase_subset ..)).join
      (s.m.sub (sub.trans subset_union_right))
    intro x hx w hw xw
    exact h x (mem_erase.mp hx).2 w (sub hw) (mem_erase.mp hx).1 (mem_erase.mp hw).1
      xw (mem_filter.mp (mem_erase.mp hw).2).2
  have cap := no_twelve avoid mi
  rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) sub)] at cap
  have xg : #X ≤ #(X.erase a) + 1 := by
    by_cases h : a ∈ X
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  have wg : #T ≤ #(T.erase b) + 1 := by
    by_cases h : b ∈ T
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  omega

theorem impossible (sx : 7 ≤ #X) (nc : ∀ x ∈ X, ∀ y ∈ Y, c.color x y ≠ r) : False := by
  have tot := s.outer
  have top := s.top
  have mx := s.x.outer (by omega)
  have my : Missing c r Y := by
    by_cases sy : 4 ≤ #Y
    · exact s.y.outer sy
    intro y hy z hz yz col
    obtain ⟨x,hx,w,hw,_,_,xw,yw⟩ := s.pair avoid (by omega) hy y z
    obtain ⟨u,hu,v,hv,ux,vw,uv,zv⟩ := s.pair avoid (by omega) hz x w
    obtain ⟨d,hd,ud,xd,_,_⟩ := s.x.pick hu hx ux x x (.inl rfl)
    have := disjoint_left.mp s.xy hx
    have := disjoint_left.mp s.xy hu
    have := disjoint_left.mp s.wx hw
    have := disjoint_left.mp s.wx hv
    have := disjoint_left.mp s.y.sep hw
    have := disjoint_left.mp s.y.sep hv
    have := disjoint_left.mp s.dw hd
    have := disjoint_left.mp s.x.sep hd
    have := disjoint_left.mp s.dy hd
    apply avoid
    apply cycle _ col zv ((c.symmetric v u).trans uv) ud ((c.symmetric d x).trans xd) xw
      ((c.symmetric w y).trans yw)
    simp;grind (splits := 60)
  have h := no_twelve avoid (mx.join my nc)
  rw [card_union_of_disjoint s.xy] at h
  omega

end Panels
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A D W X Y : Finset (Vertex 25)} {r k t : Color}

theorem trim (avoid : ¬HasMonoCycle c 7) (sz : #W = 5) (fw : Full c k W)
    (wy : Disjoint W Y) :
    ∃ T ⊆ Y, ∃ q : ℕ, 3 ≤ q ∧ q ≤ 4 ∧ #T + q = #Y + 3 ∧
      ∀ y ∈ T, #(touch c k W y) + q ≤ 5 := by
  by_cases sm : ∀ y ∈ Y, #(touch c k W y) ≤ 2
  · exact ⟨Y,Subset.refl _,3,by decide,by decide,rfl,fun y hy => Nat.add_le_add_right (sm y hy) 3⟩
  push Not at sm
  obtain ⟨z,hz,dense⟩ := sm
  refine ⟨Y.erase z,erase_subset ..,4,by decide,by decide,?_,?_⟩
  · have := card_pos.mpr ⟨z,hz⟩
    rw [card_erase_of_mem hz]
    omega
  intro y hy
  obtain ⟨yz,hy⟩ := mem_erase.mp hy
  by_contra! bad
  have := (touch_pair fw sz avoid (disjoint_left.mp wy.symm hy)
    (disjoint_left.mp wy.symm hz) yz (by omega) (by omega)).2
  omega

/-- In a C7-free three-colouring of K25, every colour graph has independence
number at most ten. No restriction is imposed on the colouring. -/
theorem no_eleven (avoid : ¬HasMonoCycle c 7) (mis : Missing c r A) : #A ≤ 10 := by
  have cap := no_twelve avoid mis
  by_contra! h
  obtain ⟨D,ds,n,sw,k,t,rk,rt,kt,two,fd,fw,rich⟩ := critical_eleven mis (by omega) avoid
  let W := A \ D
  change #W = 5 at sw
  have sep : Disjoint D W := disjoint_sdiff
  have tri := (show ∀ r k t : Color, r ≠ k → r ≠ t → k ≠ t →
      ∀ j : Color, j = r ∨ j = k ∨ j = t by decide) _ _ _ rk rt kt
  let U := univ \ A
  let X := U.filter fun x => ∃ w ∈ W, c.color x w = t
  let Y := U \ X
  have xu : X ⊆ U := filter_subset ..
  have yu : Y ⊆ U := sdiff_subset
  have nu : #U = 14 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    change 25 - #A = 14
    omega
  have total : #X + #Y = 14 := by
    unfold Y
    rw [card_sdiff_of_subset xu]
    have := card_le_card xu;omega
  have du : Disjoint D U := disjoint_left.mpr fun _ hd hu => (mem_sdiff.mp hu).2 (ds hd)
  have wu : Disjoint W U := disjoint_left.mpr fun _ hw hu =>
    (mem_sdiff.mp hu).2 (mem_sdiff.mp hw).1
  obtain ⟨T,ts,q,lo,hi,tn,tm⟩ := trim avoid sw fw (wu.mono_right yu)
  have left : Panel c r D X q :=
    panel_six n sw avoid sep rich fd tri (du.mono_right xu) (wu.mono_right xu)
      (fun _ hx => (mem_filter.mp hx).2) lo hi
  have right : Panel c r W T q := by
    refine panel_five sw avoid fw (wu.mono_right (ts.trans yu)) lo hi ?_ tm
    intro y hy w hw
    rcases tri (c.color y w) with e|e|e
    · exact .inr e
    · exact .inl e
    · exact ((mem_sdiff.mp (ts hy)).2 (mem_filter.mpr ⟨yu (ts hy),w,hw,e⟩)).elim
  have xy : Disjoint X Y := disjoint_sdiff
  have s : Panels c r D W X T q :=
    ⟨left,right,sep,du.mono_right (ts.trans yu),wu.mono_right xu,xy.mono_right ts,
      mis.sub (union_subset ds sdiff_subset),by omega,by omega,hi⟩
  have cross := s.no_cross avoid sw
  by_cases sx : 7 ≤ #X
  · exact s.impossible avoid sx cross
  · exact s.swap.impossible avoid (by omega) (fun y hy x hx e =>
      cross _ hx _ hy ((c.symmetric _ _).trans e))

#print axioms Erdos556.Seven.no_eleven
end Erdos556.Seven
