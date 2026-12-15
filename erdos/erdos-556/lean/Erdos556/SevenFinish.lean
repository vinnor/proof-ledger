import Erdos556.Seven

namespace Erdos556.Seven.Critical
open Finset
abbrev V := Fin 12
abbrev E := V → V → Bool

def Safe (e : E) := ∀ (p : Fin 7 → V) (k : Bool), Function.Injective p →
  (∀ i, e (p i) (p (next i)) = k) → False

private theorem ban_other (f : Fin 5 → Bool) (k : Bool) (h : ¬ ban f k) :
    ban f (!k) := by
  have cap (r : Bool) (hr : ¬ban f r) :
      3 ≤ #(univ.filter (fun i => f i = r)) := by
    unfold ban at hr
    push Not at hr
    obtain ⟨a,b,c,nd,ha,hb,hc⟩ := hr
    simp at nd
    exact two_lt_card.mpr ⟨a,by simp [ha],b,by simp [hb],c,by simp [hc],nd.1.1,nd.1.2,nd.2⟩
  intro a b c nd ha hb hc
  have h' := cap (!k) (fun u => u a b c nd ha hb hc)
  have m := cap k h
  have q := card_filter_add_card_filter_not (s:=univ) (fun i => f i = k)
  have n (i : Fin 5) : f i ≠ k ↔ f i = (!k) := by cases f i <;> cases k <;> decide
  simp only [n,card_univ,Fintype.card_fin] at q
  omega

private theorem transfer {e : E} (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    {g : I → V} (gi : Function.Injective g) :
    Avoid (fun i j => e (g i) (g j)) := by
  let h : Edge := fun i j => e (g i) (g j)
  have eq (i j : I) : ordered h i j = e (g i) (g j) := by
    unfold ordered h
    split
    · rfl
    · exact sym _ _
  change Avoid h
  intro a b c d f t u k nd ab bc cd df ft tu ua
  rw [eq] at ab bc cd df ft tu ua
  let z : Fin 7 → I := [a,b,c,d,f,t,u].get
  apply safe (g ∘ z) k (gi.comp (List.nodup_iff_injective_get.mp nd))
  simp only [Fin.forall_fin_succ]
  exact ⟨ab,bc,cd,df,ft,tu,ua,fun i => Fin.elim0 i⟩

private theorem from_five (e : E) (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    (f : Fin 5 → V) (inj : Function.Injective f) (k : Bool)
    (red : ∀ i, e (f i) (f (next i)) = k) :
    ∃ T : Finset V, #T = 6 ∧ ∃ j : Bool, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → e x y = j := by
  classical
  let U := (univ : Finset V) \ univ.image f
  have hu : #U = 7 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj]
    simp
  let r := fun x i => e (f i) x
  let L := U.filter fun x => ban (r x) k
  let H := U.filter fun x => ¬ban (r x) k
  have sizes : #L + #H = 7 := by
    exact (card_filter_add_card_filter_not (s:=U) (fun x => ban (r x) k)).trans hu
  let g := fun x y z w t : V => (fun i : Fin 10 =>
    [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t].get i)
  have ok (x y z w t : V) (sub : ∀ a ∈ [x,y,z,w,t], a ∈ U)
      (nd : [x,y,z,w,t].Nodup) :
      Avoid (fun i j => e (g x y z w t i) (g x y z w t j)) := by
    apply transfer sym safe
    refine (List.nodup_iff_injective_get (l := [f 0,f 1,f 2,f 3,f 4,x,y,z,w,t])).mp ?_
    change ([f 0,f 1,f 2,f 3,f 4] ++ [x,y,z,w,t]).Nodup
    rw [List.nodup_append]
    refine ⟨?_,nd,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
        Function.Injective.eq_iff inj]
      decide
    · intro a ha b hb eq
      have q := (mem_sdiff.mp (sub b hb)).2
      apply q
      rw [← eq]
      simp only [List.mem_cons,List.not_mem_nil, or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl <;> exact mem_image_of_mem f (mem_univ _)
  have roweq (x y z w t a : V) (i : I) (hi : g x y z w t i = a) :
      row (fun j l => e (g x y z w t j) (g x y z w t l)) i = r a := by
    funext j
    unfold row r
    change e (g x y z w t (Fin.castAdd 5 j)) (g x y z w t i) = _
    rw [hi]
    fin_cases j <;> rfl
  have last : e (f 0) (f 4) = k := (sym _ _).trans (red 4)
  have hhigh (x : V) (hx : x ∈ H) := ban_other (r x) k (mem_filter.mp hx).2
  have three (T : Finset V) (st : T ⊆ U) (ct : 5 ≤ #T)
      (x y : V) (hx : x ∈ T) (hy : y ∈ T) (xy : x ≠ y) :
      ∃ z ∈ T, ∃ w ∈ T, ∃ t ∈ T, [x,y,z,w,t].Nodup ∧ ∀ a ∈ [x,y,z,w,t], a ∈ U := by
    have ys : y ∈ T.erase x := mem_erase.mpr ⟨Ne.symm xy,hy⟩
    have num : 2 < #((T.erase x).erase y) := by
      rw [card_erase_of_mem ys,card_erase_of_mem hx]; omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    simp only [mem_erase] at hz hw ht
    refine ⟨z,hz.2.2,w,hw.2.2,t,ht.2.2,by simp;grind,?_⟩
    intro a ha; apply st; simp at ha; grind
  have tiny : #H ≤ 1 := by
    by_contra! nh
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp nh
    by_cases many : 5 ≤ #H
    · obtain ⟨z,hz,w,hw,t,ht,nd,s⟩ := three H (filter_subset ..) many x y hx hy xy
      apply cert_high _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last
      all_goals rw [roweq _ _ _ _ _ _ _ rfl]
      · exact hhigh x hx
      · exact hhigh y hy
      · exact hhigh z hz
      · exact hhigh w hw
      · exact hhigh t ht
    have num : 2 < #L := by omega
    obtain ⟨z,hz,w,hw,t,ht,zw,zt,wt⟩ := two_lt_card.mp num
    have dis (a b : V) (ha : a ∈ H) (hb : b ∈ L) : a ≠ b := by
      rintro rfl; exact (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have nd : [x,y,z,w,t].Nodup := by
      simp
      exact ⟨⟨xy,dis _ _ hx hz,dis _ _ hx hw,dis _ _ hx ht⟩,
        ⟨dis _ _ hy hz,dis _ _ hy hw,dis _ _ hy ht⟩,⟨zw,zt⟩,wt⟩
    have s : ∀ a ∈ [x,y,z,w,t], a ∈ U := by
      intro a ha; simp at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · exact (mem_filter.mp hx).1
      · exact (mem_filter.mp hy).1
      · exact (mem_filter.mp hz).1
      · exact (mem_filter.mp hw).1
      · exact (mem_filter.mp ht).1
    apply cert_pos _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact hhigh x hx
    · exact hhigh y hy
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
    · exact (mem_filter.mp ht).2
  have clique (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (xy : x ≠ y) :
      e x y = k := by
    obtain ⟨z,hz,w,hw,t,_,nd,s⟩ := three L (filter_subset ..) (by omega) x y hx hy xy
    by_contra hn
    have blue : e x y = (!k) := by
      exact (show ∀ a b : Bool, a ≠ b → a = (!b) by decide) _ _ hn
    apply cert_light _ (ok x y z w t s nd) k (red 0) (red 1) (red 2) (red 3) last _ _ _ _ blue
    all_goals rw [roweq _ _ _ _ _ _ _ rfl]
    · exact (mem_filter.mp hx).2
    · exact (mem_filter.mp hy).2
    · exact (mem_filter.mp hz).2
    · exact (mem_filter.mp hw).2
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 6 ≤ #L by omega)
  exact ⟨T,sz,k,fun x hx y hy => clique _ (sub hx) _ (sub hy)⟩

theorem six_set (e : E) (sym : ∀ x y, e x y = e y x) (safe : Safe e) :
    ∃ T : Finset V, #T = 6 ∧ ∃ k : Bool, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → e x y = k := by
  let j := fun a : Fin 9 => Fin.castAdd 3 a
  let pair : Five.Edge := fun a b => e (j a) (j b)
  obtain ⟨a,b,c,d,f,h,ab,bc,cd,df⟩ := Five.boolCycle pair (fun _ _ => sym _ _)
  let p : Fin 5 → Fin 9 := [a,b,c,d,f].get
  have pinj : Function.Injective p := List.nodup_iff_injective_get.mp h.1
  have ji : Function.Injective j := fun _ _ eq => Fin.ext (congrArg (@Fin.val 12) eq)
  apply from_five e sym safe (j ∘ p) (ji.comp pinj) (pair a b)
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl,ab.symm,bc.symm,cd.symm,df.symm,fun i => Fin.elim0 i⟩

end Erdos556.Seven.Critical

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}

def Missing (c : Coloring m) (r : Color) (A : Finset (Vertex m)) :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → c.color a b ≠ r

def Full (c : Coloring m) (k : Color) (D : Finset (Vertex m)) :=
  ∀ a ∈ D, ∀ b ∈ D, a ≠ b → c.color a b = k

def Rich (c : Coloring m) (k : Color) (D : Finset (Vertex m)) (x : Vertex m) :=
  #(D.filter (fun y => c.color x y ≠ k)) ≤ 1

theorem six_block (miss : Missing c r A) (n : #A = 12) (avoid : ¬HasMonoCycle c 7) :
    ∃ D ⊆ A, #D = 6 ∧ ∃ k : Color, k ≠ r ∧ Full c k D := by
  let f : Fin 12 → Vertex m := fun i => ((A.equivFinOfCardEq n).symm i).val
  have fi : Function.Injective f :=
    fun _ _ eq => (A.equivFinOfCardEq n).symm.injective (Subtype.ext eq)
  have fm (i : Fin 12) : f i ∈ A := ((A.equivFinOfCardEq n).symm i).property
  have mi (i j : Fin 12) (ne : i ≠ j) : c.color (f i) (f j) ≠ r :=
    miss _ (fm _) _ (fm _) (fun h => ne (fi h))
  let e : Critical.E := fun i j => Five.bit r (c.color (f i) (f j))
  have sf : Critical.Safe e := by
    intro p b pi h
    apply avoid
    have ne (i : Fin 7) : p i ≠ p (next i) := fun eq =>
      next_ne_self (by decide : 2 ≤ 7) i (pi eq).symm
    refine ⟨f ∘ p,c.color (f (p 0)) (f (p (next 0))),fun _ _ eq => pi (fi eq),?_⟩
    intro i
    exact Five.bit_inj r _ _ (mi _ _ (ne i)) (mi _ _ (ne 0)) ((h i).trans (h 0).symm)
  obtain ⟨T,sz,j,co⟩ := Critical.six_set e
    (fun i j => congrArg (Five.bit r) (c.symmetric _ _)) sf
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < #T by omega)
  refine ⟨T.image f,?_,by rw [card_image_of_injective _ fi,sz],_,mi _ _ ab,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact fm i
  intro x hx y hy xy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have ne : i ≠ j := fun eq => xy (congrArg f eq)
  exact Five.bit_inj r _ _ (mi i j ne) (mi a b ab)
    ((co i hi j hj ne).trans (co a ha b hb ab).symm)

theorem cycle {x y z u v w a : Vertex m} (nd : [x,y,z,u,v,w,a].Nodup)
    (xy : c.color x y = k) (yz : c.color y z = k) (zu : c.color z u = k)
    (uv : c.color u v = k) (vw : c.color v w = k) (wa : c.color w a = k)
    (ax : c.color a x = k) : HasMonoCycle c 7 := by
  let f : Fin 7 → Vertex m := [x,y,z,u,v,w,a].get
  refine ⟨f,k,fun _ _ h => nd.get_inj_iff.mp h,?_⟩
  simp only [Fin.forall_fin_succ]
  exact ⟨xy,yz,zu,uv,vw,wa,ax,fun i => Fin.elim0 i⟩

theorem scarce (full : Full c k D) (sz : #D = 6) (avoid : ¬ HasMonoCycle c 7)
    {x : Vertex m} (nx : x ∉ D) :
    #(D.filter (fun y => c.color x y = k)) ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨da,xa⟩ := mem_filter.mp ha
  obtain ⟨db,xb⟩ := mem_filter.mp hb
  by_contra ab
  have db' : b ∈ D.erase a := mem_erase.mpr ⟨Ne.symm ab,db⟩
  have rem : #((D.erase a).erase b) = 4 := by
    rw [card_erase_of_mem db',card_erase_of_mem da,sz]
  obtain ⟨p,q,u,v,pq,pu,pv,qu,qv,uv,eq⟩ := card_eq_four.mp rem
  have dm : p ∈ D ∧ q ∈ D ∧ u ∈ D ∧ v ∈ D ∧ p ≠ a ∧ v ≠ b := by
    have h : ∀ z ∈ ({p,q,u,v} : Finset (Vertex m)), z ≠ b ∧ z ≠ a ∧ z ∈ D := by
      rw [← eq];simp
    exact ⟨(h p (by simp)).2.2,(h q (by simp)).2.2,(h u (by simp)).2.2,
      (h v (by simp)).2.2,(h p (by simp)).2.1,(h v (by simp)).1⟩
  obtain ⟨dp,dq,du,dv,pa,vb⟩ := dm
  have hn : a ∉ ({p,q,u,v} : Finset (Vertex m)) := by rw [← eq];simp
  have hm : b ∉ ({p,q,u,v} : Finset (Vertex m)) := by rw [← eq];simp
  apply avoid
  apply cycle _ xa (full _ da _ dp pa.symm) (full _ dp _ dq pq)
    (full _ dq _ du qu) (full _ du _ dv uv) (full _ dv _ db vb)
    ((c.symmetric b x).trans xb)
  simp at hn hm ⊢; grind (splits := 60)

theorem rich_common (size : #D = 6) {x y : Vertex m} (hx : Rich c k D x)
    (hy : Rich c k D y) (a b d : Vertex m) :
    ∃ z ∈ D, c.color x z = k ∧ c.color y z = k ∧ z ≠ a ∧ z ≠ b ∧ z ≠ d := by
  let B := D.filter fun t => c.color x t ≠ k
  let F := D.filter fun t => c.color y t ≠ k
  have h : #(insert a (insert b (insert d (B ∪ F)))) < #D := by
    have h := card_union_le B F
    have := card_insert_le d (B ∪ F)
    have := card_insert_le b (insert d (B ∪ F))
    have := card_insert_le a (insert b (insert d (B ∪ F)))
    change #B ≤ 1 at hx
    change #F ≤ 1 at hy
    omega
  obtain ⟨z,hz,nh⟩ := exists_mem_notMem_of_card_lt_card h
  simp [B,F,hz] at nh
  exact ⟨z,hz,by grind⟩

theorem rich_miss (size : #D = 6) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (sz : 4 ≤ #W) (rich : ∀ x ∈ W, Rich c k D x) :
    Missing c k W := by
  intro x hx y hy xy col
  have h : 1 < #((W.erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm xy,hy⟩),card_erase_of_mem hx];omega
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp h
  simp only [mem_erase] at hu hv
  obtain ⟨p,hp,yp,up,_,_,_⟩ := rich_common size (rich _ hy) (rich _ hu.2.2) x y u
  obtain ⟨q,hq,uq,vq,qp,_,_⟩ := rich_common size (rich _ hu.2.2) (rich _ hv.2.2) p y x
  obtain ⟨r,hr,vr,xr,rp,rq,_⟩ := rich_common size (rich _ hv.2.2) (rich _ hx) p q x
  have pw := disjoint_left.mp sep hp
  have qw := disjoint_left.mp sep hq
  have rw' := disjoint_left.mp sep hr
  apply avoid
  apply cycle _ col yp ((c.symmetric p u).trans up) uq ((c.symmetric q v).trans vq)
    vr ((c.symmetric r x).trans xr)
  simp;grind (splits := 60)

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}

theorem no_bridge (size : #D = 6) (sw : #W = 6) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (rich : ∀ x ∈ W, Rich c k D x) (opp : ∀ x ∈ D, Rich c k W x)
    {x : Vertex m} (xd : x ∉ D) (xw : x ∉ W) :
    (∀ d ∈ D, c.color x d ≠ k) ∨ (∀ w ∈ W, c.color x w ≠ k) := by
  by_contra! both
  obtain ⟨⟨d,hd,xdc⟩,w,hw,xwc⟩ := both
  obtain ⟨u,hu,du,_,uw,_,_⟩ := rich_common sw (opp _ hd) (opp _ hd) w x d
  obtain ⟨t,ht,_,_,tu,tw,_⟩ := rich_common sw (opp _ hd) (opp _ hd) u w x
  obtain ⟨v,hv,uv,tv,vd,_,_⟩ := rich_common size (rich _ hu) (rich _ ht) d x u
  obtain ⟨s,hs,ts,ws,sd,sv,_⟩ := rich_common size (rich _ ht) (rich _ hw) d v x
  have dv := disjoint_left.mp sep hd
  have vv := disjoint_left.mp sep hv
  have ss := disjoint_left.mp sep hs
  apply avoid
  apply cycle _ xdc du uv ((c.symmetric v t).trans tv) ts ((c.symmetric s w).trans ws)
    ((c.symmetric w x).trans xwc)
  simp;grind (splits := 60)

/-- Every independent twelve-set in one colour of a C7-free colouring
has two complementary six-cliques; any exterior vertex sees almost all
of one of those six-cliques in the omitted colour. -/
theorem critical_twelve (miss : Missing c r A) (n : #A = 12)
    (avoid : ¬HasMonoCycle c 7) :
    ∃ D ⊆ A, #D = 6 ∧ #((A \ D)) = 6 ∧ ∃ k : Color, k ≠ r ∧
      Full c k D ∧ Full c k (A \ D) ∧
      ∀ x ∉ A, Rich c r D x ∨ Rich c r (A \ D) x := by
  obtain ⟨D,sub,sz,k,kr,full⟩ := six_block miss n avoid
  obtain ⟨t,rt,kt,tri⟩ := (show ∀ r k : Color, k ≠ r →
      ∃ t : Color, r ≠ t ∧ k ≠ t ∧ ∀ a : Color, a = r ∨ a = k ∨ a = t by decide) r k kr
  let W := A \ D
  have sw : #W = 6 := by simp [W,card_sdiff_of_subset sub,sz,n]
  have sep : Disjoint D W := disjoint_sdiff
  have ws : W ⊆ A := sdiff_subset
  have rich (x : Vertex m) (hx : x ∈ W) : Rich c t D x := by
    have nx := (mem_sdiff.mp hx).2
    apply le_trans _ (scarce full sz avoid nx)
    apply card_le_card
    intro y hy
    obtain ⟨hy,hc⟩ := mem_filter.mp hy
    have ne : x ≠ y := fun eq => nx (eq.symm ▸ hy)
    have e := miss _ (ws hx) _ (sub hy) ne
    exact mem_filter.mpr ⟨hy,(or_iff_left hc).mp ((or_iff_right e).mp (tri _))⟩
  have fw : Full c k W := by
    have mt := rich_miss sz avoid sep (by omega) rich
    intro x hx y hy xy
    rcases tri (c.color x y) with e|e|e
    · exact False.elim (miss _ (ws hx) _ (ws hy) xy e)
    · exact e
    · exact False.elim (mt x hx y hy xy e)
  have opp (x : Vertex m) (hx : x ∈ D) : Rich c t W x := by
    have nx : x ∉ W := disjoint_left.mp sep hx
    apply le_trans _ (scarce fw sw avoid nx)
    apply card_le_card
    intro y hy
    obtain ⟨hy,hc⟩ := mem_filter.mp hy
    have ne : x ≠ y := fun eq => nx (eq.symm ▸ hy)
    have e := miss _ (sub hx) _ (ws hy) ne
    exact mem_filter.mpr ⟨hy,(or_iff_left hc).mp ((or_iff_right e).mp (tri _))⟩
  refine ⟨D,sub,sz,sw,k,kr,full,fw,?_⟩
  intro x nx
  have aux {B : Finset (Vertex m)} (bs : B ⊆ A) (nb : #B = 6) (fb : Full c k B)
      (mn : ∀ b ∈ B, c.color x b ≠ t) : Rich c r B x := by
    apply le_trans _ (scarce fb nb avoid (x:=x) (fun h => nx (bs h)))
    apply card_le_card
    intro y hy
    obtain ⟨hy,hc⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,(or_iff_left (mn _ hy)).mp ((or_iff_right hc).mp (tri _))⟩
  rcases no_bridge sz sw avoid sep rich opp (x:=x) (fun h => nx (sub h))
      (fun h => nx (ws h)) with h|h
  · exact Or.inl (aux sub sz full h)
  · exact Or.inr (aux ws sw fw h)

theorem twelve_contacts (miss : Missing c r A) (n : #A = 12)
    (avoid : ¬HasMonoCycle c 7) (x : Vertex m) (nx : x ∉ A) :
    5 ≤ #(A.filter (fun y => c.color x y = r)) := by
  obtain ⟨D,sub,sz,sw,_,_,_,_,h⟩ := critical_twelve miss n avoid
  have aux {B : Finset (Vertex m)} (bs : B ⊆ A) (nb : #B = 6) (rb : Rich c r B x) :
      5 ≤ #(A.filter (fun y => c.color x y = r)) := by
    have eq := card_filter_add_card_filter_not (s:=B) (fun y => c.color x y = r)
    have sm := card_le_card (filter_subset_filter (fun y => c.color x y = r) bs)
    simp only [Rich,ne_eq] at rb
    omega
  rcases h x nx with a|a
  · exact aux sub sz a
  · exact aux sdiff_subset sw a

#print axioms Erdos556.Seven.critical_twelve
#print axioms Erdos556.Seven.twelve_contacts
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A B D W X Y : Finset (Vertex m)} {r : Color}

theorem missing_bound (avoid : ¬HasMonoCycle c 7) (miss : Missing c r A) : #A ≤ 12 := by
  by_contra! h
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 13 ≤ #A by omega)
  let p : Fin 13 → Vertex m := fun i => ((T.equivFinOfCardEq sz).symm i).val
  have pi : Function.Injective p := fun _ _ eq =>
    (T.equivFinOfCardEq sz).symm.injective (Subtype.ext eq)
  have pm (i : Fin 13) : p i ∈ A := sub ((T.equivFinOfCardEq sz).symm i).property
  exact avoid (side c r p pi (fun i j ne => miss _ (pm i) _ (pm j) (fun e => ne (pi e))))

theorem Missing.sub (h : Missing c r A) (s : B ⊆ A) : Missing c r B :=
  fun _ ha _ hb => h _ (s ha) _ (s hb)

theorem Missing.join (a : Missing c r A) (b : Missing c r B)
    (ab : ∀ x ∈ A, ∀ y ∈ B, c.color x y ≠ r) : Missing c r (A ∪ B) := by
  intro x hx y hy xy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact a _ hx _ hy xy
  · exact ab _ hx _ hy
  · rw [c.symmetric];exact ab _ hy _ hx
  · exact b _ hx _ hy xy

theorem Missing.add (a : Missing c r A) {x : Vertex m} (ab : ∀ y ∈ A, c.color x y ≠ r) :
    Missing c r (insert x A) := by
  have e : Missing c r {x} := by simp [Missing]
  simpa using e.join a (by simpa using ab)

theorem Rich.many {x : Vertex m} (hr : Rich c r D x) (sz : #D = 6) :
    5 ≤ #(D.filter (fun y => c.color x y = r)) := by
  have eq := card_filter_add_card_filter_not (s:=D) (fun y => c.color x y = r)
  simp only [Rich,ne_eq] at hr
  omega

structure Split (c : Coloring m) (r : Color) (D W X Y : Finset (Vertex m)) : Prop where
  sd : #D = 6
  sw : #W = 6
  dw : Disjoint D W
  dx : Disjoint D X
  dy : Disjoint D Y
  wx : Disjoint W X
  wy : Disjoint W Y
  xy : Disjoint X Y
  mis : Missing c r (D ∪ W)
  xd : ∀ x ∈ X, Rich c r D x
  yw : ∀ y ∈ Y, Rich c r W y

namespace Split
variable (s : Split c r D W X Y) (avoid : ¬HasMonoCycle c 7)
include s
theorem swap : Split c r W D Y X :=
  ⟨s.sw,s.sd,s.dw.symm,s.wy,s.wx,s.dy,s.dx,s.xy.symm,by rw [union_comm];exact s.mis,s.yw,s.xd⟩

include avoid
theorem no_self {x u y w : Vertex m} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hw : w ∈ W) (ux : u ≠ x) (col : c.color x y = r) (yw : c.color y w = r)
    (size : 3 ≤ #X) : c.color u w ≠ r := by
  intro uw
  have h : 0 < #((X.erase x).erase u) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ux,hu⟩),card_erase_of_mem hx];omega
  obtain ⟨v,hv⟩ := card_pos.mp h
  simp only [mem_erase] at hv
  obtain ⟨p,hp,up,vp,_,_,_⟩ := rich_common s.sd (s.xd _ hu) (s.xd _ hv.2.2) x u y
  obtain ⟨q,hq,vq,xq,qp,_,_⟩ := rich_common s.sd (s.xd _ hv.2.2) (s.xd _ hx) p x u
  apply avoid
  apply cycle _ col yw ((c.symmetric w u).trans uw) up ((c.symmetric p v).trans vp)
    vq ((c.symmetric q x).trans xq)
  have := disjoint_left.mp s.xy.symm hy
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.wy hw
  have := disjoint_left.mp s.dx hp
  have := disjoint_left.mp s.dx hq
  have := disjoint_left.mp s.dy hp
  have := disjoint_left.mp s.dy hq
  have := disjoint_left.mp s.dw hp
  have := disjoint_left.mp s.dw hq
  simp;grind (splits := 60)

theorem no_other {x u y v w : Vertex m} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
    (hv : v ∈ Y) (hw : w ∈ W) (vy : v ≠ y) (col : c.color x y = r)
    (vw : c.color v w = r) (size : 3 ≤ #Y) : c.color u w ≠ r := by
  intro uw
  have := disjoint_left.mp s.xy hx
  have := disjoint_left.mp s.xy hu
  have := disjoint_left.mp s.wx hw
  have := disjoint_left.mp s.wy hw
  apply avoid
  by_cases ux : u = x
  · subst u
    have h : 0 < #((Y.erase y).erase v) := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨vy,hv⟩),card_erase_of_mem hy];omega
    obtain ⟨z,hz⟩ := card_pos.mp h
    simp only [mem_erase] at hz
    obtain ⟨p,hp,yp,zp,pw,_,_⟩ := rich_common s.sw (s.yw _ hy) (s.yw _ hz.2.2) w x y
    obtain ⟨q,hq,zq,vq,qp,qw,_⟩ := rich_common s.sw (s.yw _ hz.2.2) (s.yw _ hv) p w y
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.wx hq
    have := disjoint_left.mp s.wy hp
    have := disjoint_left.mp s.wy hq
    apply cycle _ col yp ((c.symmetric p z).trans zp) zq ((c.symmetric q v).trans vq)
      vw ((c.symmetric w x).trans uw)
    simp;grind (splits := 60)
  · obtain ⟨p,hp,yp,vp,pw,_,_⟩ := rich_common s.sw (s.yw _ hy) (s.yw _ hv) w x y
    obtain ⟨q,hq,uq,xq,_,_,_⟩ := rich_common s.sd (s.xd _ hu) (s.xd _ hx) w x y
    have := disjoint_left.mp s.wx hp
    have := disjoint_left.mp s.wy hp
    have := disjoint_left.mp s.dx hq
    have := disjoint_left.mp s.dy hq
    have := disjoint_left.mp s.dw hq
    apply cycle _ col yp ((c.symmetric p v).trans vp) vw ((c.symmetric w u).trans uw)
      uq ((c.symmetric q x).trans xq)
    simp;grind (splits := 60)

end Split
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {B D W X Y : Finset (Vertex m)} {r : Color}

namespace Split
variable (s : Split c r D W X Y) (avoid : ¬HasMonoCycle c 7)
include s avoid

theorem support {x y : Vertex m} (hx : x ∈ X) (hy : y ∈ Y)
    (col : c.color x y = r) (sx : 4 ≤ #X) (sy : 3 ≤ #Y) :
    ∃ T ⊆ W, 5 ≤ #T ∧ Missing c r (X ∪ T) := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(Y.erase y) by rw [card_erase_of_mem hy];omega)
  obtain ⟨vy,hv⟩ := mem_erase.mp hv
  refine ⟨W.filter (fun w => c.color v w = r),filter_subset ..,(s.yw _ hv).many s.sw,?_⟩
  apply (rich_miss s.sd avoid s.dx sx s.xd).join
    (s.mis.sub ((filter_subset ..).trans subset_union_right))
  intro u hu w hw
  exact s.no_other avoid hx hu hy hv (mem_filter.mp hw).1 vy col (mem_filter.mp hw).2 sy

theorem leftover {x y : Vertex m} (hx : x ∈ X) (hy : y ∈ Y)
    (col : c.color x y = r) (sx : 3 ≤ #X) (sy : 3 ≤ #Y)
    (bs : B ⊆ D ∪ W) (size : 12 ≤ #(X ∪ B)) (mi : Missing c r (X ∪ B))
    {w : Vertex m} (hw : w ∈ W) (wb : w ∉ B) : ∀ v ∈ Y, c.color v w ≠ r := by
  have eq := missing_bound avoid mi
  have nw : w ∉ X ∪ B := by simp [disjoint_left.mp s.wx hw,wb]
  have t := twelve_contacts mi (by omega) avoid w nw
  obtain ⟨u,hu⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x} : Finset (Vertex m)) < #((X ∪ B).filter (fun u => c.color w u = r)) by
      rw [card_singleton];omega)
  obtain ⟨mem,ux⟩ := hu
  obtain ⟨mem,wu⟩ := mem_filter.mp mem
  have ux : u ≠ x := by simpa using ux
  have xu : u ∈ X := (mem_union.mp mem).elim id (fun ub => False.elim
    (s.mis _ (mem_union_right _ hw) _ (bs ub) (fun e => wb (e.symm ▸ ub)) wu))
  have uw := (c.symmetric u w).trans wu
  intro v hv vw
  by_cases vy : v = y
  · subst v;exact s.no_self avoid hx xu hy hw ux col vw sx uw
  · exact s.no_other avoid hx xu hy hv hw vy col vw sy uw

theorem no_cross (sx : 7 ≤ #X) (total : #X + #Y = 13) :
    ∀ x ∈ X, ∀ y ∈ Y, c.color x y ≠ r := by
  intro x hx y hy col
  have small : #X ≤ 8 := by
    let T := W.filter fun w => c.color y w = r
    have tm : T ⊆ W := filter_subset ..
    have tn : 5 ≤ #T := (s.yw _ hy).many s.sw
    have mm : Missing c r (X.erase x ∪ T) := by
      apply ((rich_miss s.sd avoid s.dx (by omega) s.xd).sub (erase_subset ..)).join
        (s.mis.sub (tm.trans subset_union_right))
      intro u hu w hw
      exact s.no_self avoid hx (mem_erase.mp hu).2 hy (mem_filter.mp hw).1
        (mem_erase.mp hu).1 col (mem_filter.mp hw).2 (by omega)
    have b := missing_bound avoid mm
    rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) tm),
      card_erase_of_mem hx] at b
    omega
  obtain ⟨T,ts,tn,mi⟩ := s.support avoid hx hy col (by omega) (by omega)
  have b := missing_bound avoid mi
  have e := card_union_of_disjoint (s.wx.symm.mono_right ts)
  have sw := s.sw
  obtain ⟨w,hw,wt⟩ := exists_mem_notMem_of_card_lt_card (show #T < #W by omega)
  have wm := s.leftover avoid hx hy col (by omega) (by omega)
    (ts.trans subset_union_right) (by omega) mi hw wt
  obtain ⟨U,us,un,mj⟩ := s.swap.support avoid hy hx ((c.symmetric _ _).trans col)
    (by omega) (by omega)
  have wu := disjoint_left.mp s.dw.symm hw
  have mm : Missing c r (Y ∪ insert w U) := by
    rw [union_insert]
    apply mj.add
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · rw [c.symmetric];exact wm z hz
    · exact s.mis _ (mem_union_right _ hw) _ (mem_union_left _ (us hz))
        (fun eq => wu (eq.symm ▸ us hz))
  have h : #(Y ∪ insert w U) = #Y + (#U + 1) := by
    rw [union_insert,card_insert_of_notMem,card_union_of_disjoint (s.dy.symm.mono_right us)]
    · omega
    · simp [disjoint_left.mp s.wy hw,show w ∉ U from fun h => wu (us h)]
  have bh := missing_bound avoid mm
  have sd := s.sd
  obtain ⟨d,hd,du⟩ := exists_mem_notMem_of_card_lt_card (show #U < #D by omega)
  have dm := s.swap.leftover avoid hy hx ((c.symmetric _ _).trans col) (by omega) (by omega)
    (insert_subset (mem_union_left _ hw) (us.trans subset_union_right))
    (by omega) mm hd (by simp [show d ≠ w from fun eq => disjoint_left.mp s.dw hd (eq.symm ▸ hw),du])
  have md : Missing c r (insert d (X ∪ T)) := by
    apply mi.add
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · rw [c.symmetric];exact dm z hz
    · exact s.mis _ (mem_union_left _ hd) _ (mem_union_right _ (ts hz))
        (fun eq => disjoint_left.mp s.dw hd (eq.symm ▸ ts hz))
  have f := missing_bound avoid md
  rw [card_insert_of_notMem] at f
  · omega
  · simp [disjoint_left.mp s.dx hd,show d ∉ T from fun h => disjoint_left.mp s.dw hd (ts h)]

end Split
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W X Y : Finset (Vertex m)} {r : Color}

namespace Split
variable (s : Split c r D W X Y) (avoid : ¬HasMonoCycle c 7)
include s avoid

theorem pair (sx : 10 ≤ #X) {y : Vertex m} (hy : y ∈ Y) (a b : Vertex m) :
    ∃ x ∈ X, ∃ w ∈ W, x ≠ a ∧ w ≠ b ∧ c.color x w = r ∧ c.color y w = r := by
  let T := W.filter fun w => c.color y w = r
  have sub : T.erase b ⊆ W := (erase_subset ..).trans (filter_subset ..)
  have tn : 5 ≤ #T := (s.yw _ hy).many s.sw
  by_contra! h
  have mi : Missing c r (X.erase a ∪ T.erase b) := by
    apply ((rich_miss s.sd avoid s.dx (by omega) s.xd).sub (erase_subset ..)).join
      (s.mis.sub (sub.trans subset_union_right))
    intro x hx w hw xw
    exact h x (mem_erase.mp hx).2 w (sub hw) (mem_erase.mp hx).1 (mem_erase.mp hw).1
      xw (mem_filter.mp (mem_erase.mp hw).2).2
  have cap := missing_bound avoid mi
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

theorem impossible (sx : 7 ≤ #X) (total : #X + #Y = 13) : False := by
  have mx := rich_miss s.sd avoid s.dx (by omega) s.xd
  have my : Missing c r Y := by
    by_cases sy : 4 ≤ #Y
    · exact rich_miss s.sw avoid s.wy sy s.yw
    intro y hy z hz yz col
    obtain ⟨x,hx,w,hw,_,_,xw,yw⟩ := s.pair avoid (by omega) hy y z
    obtain ⟨u,hu,v,hv,ux,vw,uv,zv⟩ := s.pair avoid (by omega) hz x w
    obtain ⟨d,hd,ud,xd,_,_,_⟩ := rich_common s.sd (s.xd _ hu) (s.xd _ hx) x y z
    have := disjoint_left.mp s.xy hx
    have := disjoint_left.mp s.xy hu
    have := disjoint_left.mp s.wx hw
    have := disjoint_left.mp s.wx hv
    have := disjoint_left.mp s.wy hw
    have := disjoint_left.mp s.wy hv
    have := disjoint_left.mp s.dw hd
    have := disjoint_left.mp s.dx hd
    have := disjoint_left.mp s.dy hd
    apply avoid
    apply cycle _ col zv ((c.symmetric v u).trans uv) ud ((c.symmetric d x).trans xd) xw
      ((c.symmetric w y).trans yw)
    simp;grind (splits := 60)
  have h := missing_bound avoid (mx.join my (s.no_cross avoid sx total))
  rw [card_union_of_disjoint s.xy] at h
  omega

end Split

/-- A colouring of K25 avoiding a monochromatic C7 cannot contain an
independent twelve-set in any of its three colour graphs. -/
theorem no_twelve {c : Coloring 25} {A : Finset (Vertex 25)} (avoid : ¬HasMonoCycle c 7)
    (miss : Missing c r A) : #A ≤ 11 := by
  have bd := missing_bound avoid miss
  by_contra! h
  obtain ⟨D,sub,sd,sw,_,_,_,_,rich⟩ := critical_twelve miss (by omega) avoid
  let W := A \ D
  let U := univ \ A
  classical
  let X := U.filter fun x => Rich c r D x
  let Y := U \ X
  have xu : X ⊆ U := filter_subset ..
  have nu : #U = 13 := by
    rw [show U = univ \ A from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
    change 25 - #A = 13
    omega
  have total : #X + #Y = 13 := by
    rw [show Y = U \ X from rfl,card_sdiff_of_subset xu]
    have := card_le_card xu;omega
  have du : Disjoint D U := disjoint_left.mpr fun _ hd hu => (mem_sdiff.mp hu).2 (sub hd)
  have wu : Disjoint W U := disjoint_left.mpr fun _ hw hu =>
    (mem_sdiff.mp hu).2 (mem_sdiff.mp hw).1
  have s : Split c r D W X Y := by
    refine ⟨sd,sw,disjoint_sdiff,du.mono_right xu,du.mono_right sdiff_subset,
      wu.mono_right xu,wu.mono_right sdiff_subset,disjoint_sdiff,
      miss.sub (union_subset sub sdiff_subset),fun _ hx => (mem_filter.mp hx).2,?_⟩
    intro y hy
    obtain ⟨hu,ny⟩ := mem_sdiff.mp hy
    exact (rich y (mem_sdiff.mp hu).2).resolve_left (fun t => ny (mem_filter.mpr ⟨hu,t⟩))
  by_cases hx : 7 ≤ #X
  · exact s.impossible avoid hx total
  · exact s.swap.impossible avoid (by omega) (by omega)

#print axioms Erdos556.Seven.no_twelve
end Erdos556.Seven
