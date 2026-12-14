import Erdos556.SevenFinish

namespace Erdos556.Seven.Eleven
open Finset
abbrev V := Fin 11
abbrev E := V → V → Bool

def Safe (e : E) := ∀ (p : Fin 7 → V) (k : Bool), Function.Injective p →
  (∀ i, e (p i) (p (next i)) = k) → False

set_option maxHeartbeats 600000 in
private theorem hh (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (h36 : e 5 6 = k)
    : False :=
  splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 0 1 2 3 4 6 k (by decide) h5 h1 h10 h18 h25 h32 h36)
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 1 2 3 4 0 5 k (by decide) h14 h10 h18 h25 h4 h5 h36)
  (fun h14 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => avoid 6 0 1 2 3 4 5 k (by decide) h6 h1 h10 h18 h25 h31 h36)
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => avoid 5 1 2 3 4 0 6 k (by decide) h13 h10 h18 h25 h4 h6 h36)
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 3 4 0 1 2 5 k (by decide) h27 h25 h4 h1 h10 h20 h36)
  (fun h27 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h20 => r5 1 2 4 (by decide) h13 h20 h31))))
  (fun h6 => r6 0 1 4 (by decide) h6 h14 h32))))
  (fun h5 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 1 2 3 4 5 k (by decide) h6 h1 h10 h18 h25 h31 h36)
  (fun h6 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 4 0 1 2 3 6 k (by decide) h31 h4 h1 h10 h18 h27 h36)
  (fun h27 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 5 2 3 4 0 1 6 k (by decide) h20 h18 h25 h4 h1 h14 h36)
  (fun h20 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 3 4 0 1 5 k (by decide) h21 h18 h25 h4 h1 h13 h36)
  (fun h21 => r6 0 2 3 (by decide) h6 h21 h27))
  (fun h13 => r5 0 1 2 (by decide) h5 h13 h20)))
  (fun h14 => r6 0 1 3 (by decide) h6 h14 h27))))
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 0 6) k
  (fun h6 => avoid 5 1 2 3 4 0 6 k (by decide) h13 h10 h18 h25 h4 h6 h36)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 2 3 4 0 1 5 k (by decide) h21 h18 h25 h4 h1 h13 h36)
  (fun h21 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 1 6) k
  (fun h14 => avoid 5 2 3 4 0 1 6 k (by decide) h20 h18 h25 h4 h1 h14 h36)
  (fun h14 => r6 0 1 2 (by decide) h6 h14 h21))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31))))
  (fun h13 => r5 0 1 4 (by decide) h5 h13 h31)))

set_option maxHeartbeats 600000 in
private theorem cw (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (_r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (h5 : e 0 5 = k)
    (h13 : e 1 5 = k)
    (h20 : e 2 5 = k)
    : False :=
  splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h21 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h6 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h27 => r6 0 2 3 (by decide) h6 h21 h27))))
  (fun h14 => splitEdge (e 4 6) k
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 5 1 2 3 4 k (by decide) h6 h5 h13 h10 h18 h25 h32)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27))
  (fun h21 => r6 0 1 2 (by decide) h6 h14 h21)))
  (fun h32 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 1 0 4 3 6 2 k (by decide) h13 h1 h4 h25 h27 h21 h20)
  (fun h27 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h21 => r6 1 2 4 (by decide) h14 h21 h32)))

set_option maxHeartbeats 600000 in
private theorem tr0 (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (h5 : e 0 5 = (!k))
    (h6 : e 0 6 = k)
    : False :=
  splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 0 4 5 1 2 3 k (by decide) h6 h4 h31 h13 h10 h18 h27)
  (fun h27 => splitEdge (e 2 6) k
  (fun h21 => avoid 5 1 0 6 2 3 4 k (by decide) h13 h1 h6 h21 h18 h25 h31)
  (fun h21 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 5) k
  (fun h20 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h26 => r5 0 2 3 (by decide) h5 h20 h26)))
  (fun h14 => r6 1 2 3 (by decide) h14 h21 h27))))
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 2 1 0 6 3 4 k (by decide) h20 h10 h1 h6 h27 h25 h31)
  (fun h27 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h14 => r6 1 3 4 (by decide) h14 h27 h32)))
  (fun h26 => r5 0 1 3 (by decide) h5 h13 h26)))
  (fun h20 => r5 0 1 2 (by decide) h5 h13 h20)))
  (fun h31 => splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 1 6) k
  (fun h14 => avoid 6 0 4 3 2 5 1 k (by decide) h6 h4 h25 h18 h20 h13 h14)
  (fun h14 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 2 1 0 4 6 3 k (by decide) h20 h10 h1 h4 h32 h27 h26)
  (fun h32 => r6 1 2 4 (by decide) h14 h21 h32))
  (fun h27 => r6 1 2 3 (by decide) h14 h21 h27)))
  (fun h26 => r5 0 3 4 (by decide) h5 h26 h31)))
  (fun h20 => r5 0 2 4 (by decide) h5 h20 h31))
  (fun h13 => r5 0 1 4 (by decide) h5 h13 h31))

set_option maxHeartbeats 600000 in
private theorem tr1 (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (h13 : e 1 5 = (!k))
    (h14 : e 1 6 = k)
    : False :=
  splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 6) k
  (fun h27 => avoid 5 0 4 3 6 1 2 k (by decide) h5 h4 h25 h27 h14 h10 h20)
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => avoid 6 1 0 5 2 3 4 k (by decide) h14 h1 h5 h20 h18 h25 h32)
  (fun h32 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 5) k
  (fun h31 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h31 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h21 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h26 => r5 1 3 4 (by decide) h13 h26 h31)))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32))))
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 0 4 6 1 2 3 k (by decide) h5 h4 h32 h14 h10 h18 h26)
  (fun h32 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h6 => splitEdge (e 2 6) k
  (fun h21 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32))
  (fun h21 => r6 0 2 4 (by decide) h6 h21 h32)))
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26)))
  (fun h5 => splitEdge (e 2 5) k
  (fun h20 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 2 6) k
  (fun h21 => avoid 6 1 0 4 3 5 2 k (by decide) h14 h1 h4 h25 h26 h20 h21)
  (fun h21 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 1 0 4 5 2 3 k (by decide) h14 h1 h4 h31 h20 h18 h27)
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 3 2 1 0 6 4 k (by decide) h26 h18 h10 h1 h6 h32 h31)
  (fun h32 => r6 2 3 4 (by decide) h21 h27 h32))
  (fun h6 => r6 0 2 3 (by decide) h6 h21 h27)))
  (fun h31 => r5 0 1 4 (by decide) h5 h13 h31)))
  (fun h26 => r5 0 1 3 (by decide) h5 h13 h26))
  (fun h20 => r5 0 1 2 (by decide) h5 h13 h20))

set_option maxHeartbeats 600000 in
private theorem tr2 (e : Edge) (avoid : Avoid e) (k : Bool)
    (h1 : e 0 1 = k)
    (h10 : e 1 2 = k)
    (h18 : e 2 3 = k)
    (h25 : e 3 4 = k)
    (h4 : e 0 4 = k)
    (r5 : ban (row e 5) (!k))
    (r6 : ban (row e 6) (!k))
    (h20 : e 2 5 = (!k))
    (h21 : e 2 6 = k)
    : False :=
  splitEdge (e 1 5) k
  (fun h13 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 0 6) k
  (fun h6 => avoid 6 0 4 3 5 1 2 k (by decide) h6 h4 h25 h26 h13 h10 h21)
  (fun h6 => splitEdge (e 4 6) k
  (fun h32 => avoid 5 1 0 4 6 2 3 k (by decide) h13 h1 h4 h32 h21 h18 h26)
  (fun h32 => splitEdge (e 1 6) k
  (fun h14 => splitEdge (e 0 5) k
  (fun h5 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h5 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h27 => r6 0 3 4 (by decide) h6 h27 h32))
  (fun h31 => r5 0 2 4 (by decide) h5 h20 h31)))
  (fun h14 => r6 0 1 4 (by decide) h6 h14 h32))))
  (fun h26 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 1 6) k
  (fun h14 => avoid 5 0 4 3 2 6 1 k (by decide) h5 h4 h25 h18 h21 h14 h13)
  (fun h14 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 0 6) k
  (fun h6 => avoid 5 1 0 6 2 3 4 k (by decide) h13 h1 h6 h21 h18 h25 h31)
  (fun h6 => splitEdge (e 3 6) k
  (fun h27 => splitEdge (e 4 6) k
  (fun h32 => avoid 6 3 2 1 0 5 4 k (by decide) h27 h18 h10 h1 h5 h31 h32)
  (fun h32 => r6 0 1 4 (by decide) h6 h14 h32))
  (fun h27 => r6 0 1 3 (by decide) h6 h14 h27)))
  (fun h31 => r5 2 3 4 (by decide) h20 h26 h31)))
  (fun h5 => r5 0 2 3 (by decide) h5 h20 h26)))
  (fun h13 => splitEdge (e 0 5) k
  (fun h5 => splitEdge (e 3 5) k
  (fun h26 => splitEdge (e 4 6) k
  (fun h32 => avoid 6 2 1 0 5 3 4 k (by decide) h21 h10 h1 h5 h26 h25 h32)
  (fun h32 => splitEdge (e 4 5) k
  (fun h31 => splitEdge (e 3 6) k
  (fun h27 => avoid 6 2 1 0 4 5 3 k (by decide) h21 h10 h1 h4 h31 h26 h27)
  (fun h27 => splitEdge (e 0 6) k
  (fun h6 => splitEdge (e 1 6) k
  (fun h14 => avoid 5 0 6 1 2 3 4 k (by decide) h5 h6 h14 h10 h18 h25 h31)
  (fun h14 => r6 1 3 4 (by decide) h14 h27 h32))
  (fun h6 => r6 0 3 4 (by decide) h6 h27 h32)))
  (fun h31 => r5 1 2 4 (by decide) h13 h20 h31)))
  (fun h26 => r5 1 2 3 (by decide) h13 h20 h26))
  (fun h5 => r5 0 1 2 (by decide) h5 h13 h20))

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

set_option maxHeartbeats 1000000 in
private theorem from_five (e : E) (sym : ∀ a b, e a b = e b a) (safe : Safe e)
    (f : Fin 5 → V) (inj : Function.Injective f) (k : Bool)
    (red : ∀ i, e (f i) (f (next i)) = k) :
    ∃ T : Finset V, #T = 5 ∧ ∃ j : Bool, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → e x y = j := by
  classical
  let U := (univ : Finset V) \ univ.image f
  have hu : #U = 6 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj]
    simp
  let r := fun x i => e (f i) x
  let L := U.filter fun x => ban (r x) k
  let H := U.filter fun x => ¬ban (r x) k
  have sizes : #L + #H = 6 := by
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
  by_cases many : 4 ≤ #H
  · have pair (x : V) (hx : x ∈ H) (y : V) (hy : y ∈ H) (xy : x ≠ y) :
        e x y = (!k) ∧ (∃ i ∈ ({0,1,2} : Finset (Fin 5)), e (f i) x = (!k)) ∧
        ∀ i ∈ ({0,1,2} : Finset (Fin 5)), e (f i) x = (!k) → e (f i) y = (!k) := by
      obtain ⟨z,_,w,_,t,_,nd,s⟩ := three U (Subset.refl _) (by omega) x y
        (mem_filter.mp hx).1 (mem_filter.mp hy).1 xy
      let o := fun i j => e (g x y z w t i) (g x y z w t j)
      have no := ok x y z w t s nd
      have r5 : ban (row o 5) (!k) := by unfold o;rw [roweq _ _ _ _ _ x _ rfl];exact hhigh _ hx
      have r6 : ban (row o 6) (!k) := by unfold o;rw [roweq _ _ _ _ _ y _ rfl];exact hhigh _ hy
      have alt (a : Bool) : a ≠ (!k) → a = k := by cases a <;> cases k <;> decide
      refine ⟨?_,?_,?_⟩
      · by_contra h
        exact hh o no k (red 0) (red 1) (red 2) (red 3) last r5 r6 (alt _ h)
      · by_contra! h
        exact cw o no k (red 0) (red 1) (red 2) (red 3) last r5 r6 (alt _ (h 0 (by simp)))
          (alt _ (h 1 (by simp))) (alt _ (h 2 (by simp)))
      intro i hi b
      by_contra h
      simp at hi
      rcases hi with rfl|rfl|rfl
      · exact tr0 o no k (red 0) (red 1) (red 2) (red 3) last r5 r6 b (alt _ h)
      · exact tr1 o no k (red 0) (red 1) (red 2) (red 3) last r5 r6 b (alt _ h)
      · exact tr2 o no k (red 0) (red 1) (red 2) (red 3) last r5 r6 b (alt _ h)
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < #H by omega)
    obtain ⟨i,hi,xi⟩ := (pair x hx y hy xy).2.1
    obtain ⟨T,sub,sz⟩ := exists_subset_card_eq many
    have notin : f i ∉ T := fun h => (mem_sdiff.mp (mem_filter.mp (sub h)).1).2
      (mem_image_of_mem f (mem_univ i))
    have blue (u : V) (hu : u ∈ T) : e (f i) u = (!k) := by
      by_cases ne : x = u
      · rw [← ne];exact xi
      · exact (pair _ hx _ (sub hu) ne).2.2 i hi xi
    refine ⟨insert (f i) T,by rw [card_insert_of_notMem notin,sz],!k,?_⟩
    intro u hu v hv ne
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
    · exact False.elim (ne rfl)
    · exact blue _ hv
    · rw [sym];exact blue _ hu
    · exact (pair _ (sub hu) _ (sub hv) ne).1
  have tiny : #H ≤ 1 := by
    by_contra! nh
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp nh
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
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 5 ≤ #L by omega)
  exact ⟨T,sz,k,fun x hx y hy => clique _ (sub hx) _ (sub hy)⟩

theorem five_set (e : E) (sym : ∀ x y, e x y = e y x) (safe : Safe e) :
    ∃ T : Finset V, #T = 5 ∧ ∃ k : Bool, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → e x y = k := by
  let j := fun a : Fin 9 => Fin.castAdd 2 a
  let pair : Five.Edge := fun a b => e (j a) (j b)
  obtain ⟨a,b,c,d,f,h,ab,bc,cd,df⟩ := Five.boolCycle pair (fun _ _ => sym _ _)
  let p : Fin 5 → Fin 9 := [a,b,c,d,f].get
  have pinj : Function.Injective p := List.nodup_iff_injective_get.mp h.1
  have ji : Function.Injective j := fun _ _ eq => Fin.ext (congrArg (@Fin.val 11) eq)
  apply from_five e sym safe (j ∘ p) (ji.comp pinj) (pair a b)
  simp only [Fin.forall_fin_succ]
  exact ⟨rfl,ab.symm,bc.symm,cd.symm,df.symm,fun i => Fin.elim0 i⟩

end Erdos556.Seven.Eleven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}

theorem five_block (miss : Missing c r A) (n : #A = 11) (avoid : ¬HasMonoCycle c 7) :
    ∃ D ⊆ A, #D = 5 ∧ ∃ k : Color, k ≠ r ∧ Full c k D := by
  let f : Fin 11 → Vertex m := fun i => ((A.equivFinOfCardEq n).symm i).val
  have fi : Function.Injective f :=
    fun _ _ eq => (A.equivFinOfCardEq n).symm.injective (Subtype.ext eq)
  have fm (i : Fin 11) : f i ∈ A := ((A.equivFinOfCardEq n).symm i).property
  have mi (i j : Fin 11) (ne : i ≠ j) : c.color (f i) (f j) ≠ r :=
    miss _ (fm _) _ (fm _) (fun h => ne (fi h))
  let e : Eleven.E := fun i j => Five.bit r (c.color (f i) (f j))
  have sf : Eleven.Safe e := by
    intro p b pi h
    apply avoid
    have ne (i : Fin 7) : p i ≠ p (next i) := fun eq =>
      next_ne_self (by decide : 2 ≤ 7) i (pi eq).symm
    refine ⟨f ∘ p,c.color (f (p 0)) (f (p (next 0))),fun _ _ eq => pi (fi eq),?_⟩
    intro i
    exact Five.bit_inj r _ _ (mi _ _ (ne i)) (mi _ _ (ne 0)) ((h i).trans (h 0).symm)
  obtain ⟨T,sz,j,co⟩ := Eleven.five_set e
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

def touch (c : Coloring m) (k : Color) (D : Finset (Vertex m)) (x : Vertex m) :=
  D.filter fun z => c.color x z = k

theorem touch_pair (f : Full c k D) (n : #D = 5) (avoid : ¬ HasMonoCycle c 7)
    {x y : Vertex m} (nx : x ∉ D) (ny : y ∉ D) (xy : x ≠ y)
    (ax : 2 ≤ #(touch c k D x)) (ay : 2 ≤ #(touch c k D y)) :
    touch c k D y ⊆ touch c k D x ∧ #(touch c k D y) ≤ 2 := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp ax
  have ja := (mem_filter.mp ha).1
  have jb := (mem_filter.mp hb).1
  have xa := (mem_filter.mp ha).2
  have xb := (mem_filter.mp hb).2
  have sub : touch c k D y ⊆ {a,b} := by
    intro z hz
    obtain ⟨dz,yz⟩ := mem_filter.mp hz
    by_contra out
    simp at out
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #((touch c k D y).erase z) by
      rw [card_erase_of_mem hz];omega)
    obtain ⟨wz,hw⟩ := mem_erase.mp hw
    obtain ⟨dw,yw⟩ := mem_filter.mp hw
    have rest : #(((D.erase a).erase b).erase z) = 2 := by
      rw [card_erase_of_mem (show z ∈ (D.erase a).erase b by simp [dz,out]),
          card_erase_of_mem (show b ∈ D.erase a by simp [jb,ab.symm]),card_erase_of_mem ja,n]
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < #(((D.erase a).erase b).erase z) by omega)
    simp only [mem_erase] at hu hv
    have du := hu.2.2.2
    have dv := hv.2.2.2
    apply avoid
    by_cases wa : w = a
    · subst w
      apply cycle _ xb (f _ jb _ du hu.2.1.symm) (f _ du _ dv uv) (f _ dv _ dz hv.1)
        ((c.symmetric z y).trans yz) yw ((c.symmetric a x).trans xa)
      simp;grind (splits := 60)
    by_cases wb : w = b
    · subst w
      apply cycle _ xa (f _ ja _ du hu.2.2.1.symm) (f _ du _ dv uv) (f _ dv _ dz hv.1)
        ((c.symmetric z y).trans yz) yw ((c.symmetric b x).trans xb)
      simp;grind (splits := 60)
    obtain ⟨q,hq,qw⟩ := exists_mem_notMem_of_card_lt_card
      (show #({w} : Finset (Vertex m)) < #(((D.erase a).erase b).erase z) by simp [rest])
    simp only [mem_erase] at hq
    simp at qw
    have dq := hq.2.2.2
    apply cycle _ xa (f _ ja _ dz (Ne.symm out.1)) ((c.symmetric z y).trans yz) yw
      (f _ dw _ dq (Ne.symm qw)) (f _ dq _ jb hq.2.1) ((c.symmetric b x).trans xb)
    simp;grind (splits := 60)
  exact ⟨sub.trans (by intro z hz;rcases mem_insert.mp hz with rfl|h;exact ha;simpa [mem_singleton.mp h] using hb),(card_le_card sub).trans (by simp [ab])⟩

theorem common_three (f : Full c k D) (n : #D = 5) (avoid : ¬ HasMonoCycle c 7)
    {x y : Vertex m} (nx : x ∉ D) (ny : y ∉ D) (xy : x ≠ y)
    (ax : #(touch c k D x) ≤ 2) (ay : #(touch c k D y) ≤ 2) :
    #(touch c k D x ∪ touch c k D y) ≤ 3 ∧
    ((#(touch c k D x) ≤ 1 ↔ #(touch c k D y) ≤ 1) →
      #(touch c k D x ∪ touch c k D y) ≤ 2) := by
  have cap := card_union_le (touch c k D x) (touch c k D y)
  by_cases a : 2 ≤ #(touch c k D x)
  · by_cases b : 2 ≤ #(touch c k D y)
    · rw [union_eq_left.mpr (touch_pair f n avoid nx ny xy a b).1]
      omega
    · omega
  · omega

#print axioms Erdos556.Seven.five_block
#print axioms Erdos556.Seven.touch_pair
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}

private theorem pick {P Q R : Finset (Vertex m)} (sp : 2 ≤ #P) (sq : 2 ≤ #Q)
    (sr : 3 ≤ #R) : ∃ a ∈ P, ∃ b ∈ Q, ∃ d ∈ R, a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #P by omega)
  obtain ⟨b,hb,ba⟩ := exists_mem_notMem_of_card_lt_card
    (show #({a} : Finset (Vertex m)) < #Q by rw [card_singleton];omega)
  simp at ba
  obtain ⟨d,hd,dd⟩ := exists_mem_notMem_of_card_lt_card
    (show #({a,b} : Finset (Vertex m)) < #R by simp [Ne.symm ba];omega)
  simp at dd
  exact ⟨a,ha,b,hb,d,hd,Ne.symm ba,Ne.symm dd.1,Ne.symm dd.2⟩

theorem moderate_miss (f : Full c k D) (n : #D = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (sz : 4 ≤ #W) (modest : ∀ x ∈ W, #(touch c k D x) ≤ 2)
    (two : ∀ x ∈ W, ∀ z ∈ D, c.color x z = k ∨ c.color x z = t) :
    Missing c t W := by
  intro x hx y hy xy col
  have h : 1 < #((W.erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm xy,hy⟩),card_erase_of_mem hx];omega
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp h
  simp only [mem_erase] at hu hv
  let L := fun x => #(touch c k D x) ≤ 1
  let P := fun x y => D \ (touch c k D x ∪ touch c k D y)
  have good {a b : Vertex m} (ha : a ∈ W) (hb : b ∈ W) (ab : a ≠ b) :
      2 ≤ #(P a b) ∧ ((L a ↔ L b) → 3 ≤ #(P a b)) := by
    have g := common_three f n avoid (disjoint_left.mp sep.symm ha)
      (disjoint_left.mp sep.symm hb) ab (modest _ ha) (modest _ hb)
    unfold P L
    have sub : touch c k D a ∪ touch c k D b ⊆ D := union_subset (filter_subset ..) (filter_subset ..)
    rw [card_sdiff_of_subset sub]
    omega
  have link {a b z : Vertex m} (ha : a ∈ W) (hb : b ∈ W) (hz : z ∈ P a b) :
      z ∉ W ∧ c.color a z = t ∧ c.color z b = t := by
    obtain ⟨dz,out⟩ := mem_sdiff.mp hz
    simp [touch,dz] at out
    exact ⟨disjoint_left.mp sep dz,(two _ ha _ dz).resolve_left out.1,
      (c.symmetric _ _).trans ((two _ hb _ dz).resolve_left out.2)⟩
  have force (a b : Vertex m) (ha : a ∈ W) (hb : b ∈ W) (ab : a ≠ b)
      (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y)
      (eq : (L a ↔ L b) ∨ (L b ↔ L x)) : False := by
    have p := good hy ha ay.symm
    have q := good ha hb ab
    have z := good hb hx bx
    have h : ∃ i ∈ P y a, ∃ j ∈ P a b, ∃ d ∈ P b x, i ≠ j ∧ i ≠ d ∧ j ≠ d := by
      rcases eq with l|l
      · obtain ⟨i,hi,d,hd,j,hj,id,ij,dj⟩ := pick p.1 z.1 (q.2 l)
        exact ⟨i,hi,j,hj,d,hd,ij,id,dj.symm⟩
      · exact pick p.1 q.1 (z.2 l)
    obtain ⟨i,hi,j,hj,d,hd,ij,id,jd⟩ := h
    obtain ⟨iw,yi,ia⟩ := link hy ha hi
    obtain ⟨jw,aj,jb⟩ := link ha hb hj
    obtain ⟨dw,bd,dx⟩ := link hb hx hd
    apply avoid
    apply cycle _ col yi ia aj jb bd dx
    simp;grind (splits := 60)
  by_cases h : (L u ↔ L v) ∨ (L v ↔ L x)
  · exact force u v hu.2.2 hv.2.2 uv hu.2.1 hu.1 hv.2.1 hv.1 h
  · exact force v u hv.2.2 hu.2.2 uv.symm hv.2.1 hv.1 hu.2.1 hu.1 (by tauto)

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}

def Two (c : Coloring m) (k t : Color) (A : Finset (Vertex m)) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c.color x y = k ∨ c.color x y = t

theorem Full.add (f : Full c k D) {x : Vertex m} (h : ∀ a ∈ D, c.color x a = k) :
    Full c k (insert x D) := by
  intro u ui v vi ne
  rcases mem_insert.mp ui with rfl|hu <;> rcases mem_insert.mp vi with rfl|hv
  · exact False.elim (ne rfl)
  · exact h _ hv
  · exact (c.symmetric _ _).trans (h _ hu)
  · exact f _ hu _ hv ne

theorem extend_five (f : Full c k D) (n : #D = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (sz : #W = 5) (fw : Full c k W)
    (modest : ∀ x ∈ W, #(touch c k D x) ≤ 1)
    {z : Vertex m} (nz : z ∉ D) (nw : z ∉ W)
    (ds : D ⊆ A) (ws : W ⊆ A) (za : z ∈ A) (two : Two c k t A) :
    ∃ T ⊆ A, #T = 6 ∧ Full c k T := by
  by_contra h
  have need {B : Finset (Vertex m)} (b : B ⊆ A) (bn : #B = 5) (fb : Full c k B)
      {x : Vertex m} (xa : x ∈ A) (xb : x ∉ B) : ∃ u ∈ B, c.color x u = t := by
    by_contra! no
    apply h
    refine ⟨insert x B,insert_subset xa b,by rw [card_insert_of_notMem xb,bn],fb.add ?_⟩
    exact fun a ha => (two x xa a (b ha) (fun e => xb (e.symm ▸ ha))).resolve_right (no a ha)
  obtain ⟨d,hd,zd⟩ := need ds n f za nz
  have dw := disjoint_left.mp sep hd
  have dz : d ≠ z := fun e => nz (e ▸ hd)
  have cross : ∃ u ∈ W, ∃ w ∈ W, u ≠ w ∧ c.color d u = t ∧ c.color z w = t := by
    obtain ⟨a,ha,da⟩ := need ws sz fw (ds hd) dw
    obtain ⟨b,hb,zb⟩ := need ws sz fw za nw
    by_contra! no
    have light {x : Vertex m} (xa : x ∈ A) (xw : x ∉ W) {q : Vertex m}
        (s : ∀ u ∈ W, u ≠ q → c.color x u ≠ t) : 4 ≤ #(touch c k W x) := by
      have sub : W ⊆ insert q (touch c k W x) := by
        intro i hi
        by_cases eq : i = q
        · exact mem_insert.mpr (Or.inl eq)
        · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hi,(two x xa i (ws hi)
            (fun e => xw (e.symm ▸ hi))).resolve_right (s _ hi eq)⟩))
      have := card_le_card sub
      have := card_insert_le q (touch c k W x)
      omega
    have e := light (ds hd) dw (q:=b) (fun u hu ne g => no u hu b hb ne g zb)
    have j := light za nw (q:=a) (fun w hw ne => no a ha w hw ne.symm da)
    have := (touch_pair fw sz avoid dw nw dz (by omega) (by omega)).2
    omega
  obtain ⟨u,hu,w,hw,uw,du,zw⟩ := cross
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({u,w} : Finset (Vertex m)) < #W by simp [uw,sz])
  simp at out
  have pick {a b : Vertex m} (ha : a ∈ W) (hb : b ∈ W) (j : Vertex m) :
      ∃ p ∈ D, p ≠ d ∧ p ≠ j ∧ c.color a p = t ∧ c.color p b = t := by
    let B := touch c k D a ∪ touch c k D b
    have cap : #B ≤ 2 := (card_union_le ..).trans (Nat.add_le_add (modest _ ha) (modest _ hb))
    have lt : #(insert d (insert j B)) < #D := by
      have := card_insert_le d (insert j B)
      have := card_insert_le j B
      omega
    obtain ⟨p,hp,po⟩ := exists_mem_notMem_of_card_lt_card lt
    simp [B,touch,hp] at po
    have pd := disjoint_left.mp sep hp
    exact ⟨p,hp,po.1,po.2.1,(two _ (ws ha) _ (ds hp)
      (fun e => pd (e ▸ ha))).resolve_left po.2.2.1,
      (c.symmetric p b).trans ((two _ (ws hb) _ (ds hp)
        (fun e => pd (e ▸ hb))).resolve_left po.2.2.2)⟩
  obtain ⟨p,hp,pd,_,up,pv⟩ := pick hu hv d
  obtain ⟨q,hq,qd,qp,vq,qw⟩ := pick hv hw p
  have := disjoint_left.mp sep hp
  have := disjoint_left.mp sep hq
  apply avoid
  apply cycle _ zd du up pv vq qw ((c.symmetric w z).trans zw)
  simp;grind (splits := 60)

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}

theorem two_fives (f : Full c k D) (n : #D = 5) (avoid : ¬ HasMonoCycle c 7)
    (sub : D ⊆ A) (na : #A = 11) (two : Two c k t A) :
    ∃ T ⊆ A, #T = 6 ∧ Full c k T := by
  let Y := A \ D
  have ys : Y ⊆ A := sdiff_subset
  have sy : #Y = 6 := by unfold Y;rw [card_sdiff_of_subset sub,na,n]
  have sep : Disjoint D Y := disjoint_sdiff
  have inside {B : Finset (Vertex m)} (bs : B ⊆ Y) (sz : 4 ≤ #B)
      (mod : ∀ y ∈ B, #(touch c k D y) ≤ 2) : Full c k B := by
    have mis := moderate_miss f n avoid (sep.mono_right bs) sz mod
      (fun y hy d hd => two _ (ys (bs hy)) _ (sub hd)
        (fun e => disjoint_left.mp sep hd (e ▸ bs hy)))
    exact fun a ha b hb ne => (two _ (ys (bs ha)) _ (ys (bs hb)) ne).resolve_right
      (mis _ ha _ hb ne)
  by_cases sm : ∀ y ∈ Y, #(touch c k D y) ≤ 2
  · exact ⟨Y,ys,sy,inside (Subset.refl _) (by omega) sm⟩
  push Not at sm
  obtain ⟨z,hz,dense⟩ := sm
  have nz := disjoint_left.mp sep.symm hz
  have mod (u : Vertex m) (hu : u ∈ Y.erase z) : #(touch c k D u) ≤ 1 := by
    obtain ⟨uz,uy⟩ := mem_erase.mp hu
    by_contra! bad
    have := (touch_pair f n avoid (disjoint_left.mp sep.symm uy) nz uz bad
      (by omega)).2
    omega
  have sz : #(Y.erase z) = 5 := by rw [card_erase_of_mem hz,sy]
  exact extend_five f n avoid (sep.mono_right (erase_subset ..)) sz
    (inside (erase_subset ..) (by omega) (fun u hu => (mod u hu).trans (by decide)))
    mod nz (by simp) sub ((erase_subset ..).trans ys) (ys hz) two

theorem critical_eleven (mis : Missing c r A) (na : #A = 11) (avoid : ¬ HasMonoCycle c 7) :
    ∃ D ⊆ A, #D = 6 ∧ #(A \ D) = 5 ∧ ∃ k t : Color,
      r ≠ k ∧ r ≠ t ∧ k ≠ t ∧ Two c k t A ∧ Full c k D ∧ Full c k (A \ D) ∧
      ∀ w ∈ A \ D, Rich c t D w := by
  obtain ⟨B,bs,sz,k,kr,fb⟩ := five_block mis na avoid
  obtain ⟨t,rt,kt,tri⟩ := (show ∀ r k : Color, k ≠ r →
      ∃ t : Color, r ≠ t ∧ k ≠ t ∧ ∀ a : Color, a = r ∨ a = k ∨ a = t by decide) r k kr
  have two : Two c k t A := fun a ha b hb ab =>
    (tri _).resolve_left (mis _ ha _ hb ab)
  obtain ⟨D,ds,n,fd⟩ := two_fives fb sz avoid bs na two
  have sw : #(A \ D) = 5 := by rw [card_sdiff_of_subset ds,na,n]
  have rich (w : Vertex m) (hw : w ∈ A \ D) : Rich c t D w := by
    obtain ⟨wa,nd⟩ := mem_sdiff.mp hw
    apply le_trans _ (scarce fd n avoid nd)
    apply card_le_card
    intro d hd
    obtain ⟨hd,hc⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hd,(two _ wa _ (ds hd)
      (fun e => nd (e.symm ▸ hd))).resolve_right hc⟩
  have mw := rich_miss n avoid disjoint_sdiff (by omega) rich
  exact ⟨D,ds,n,sw,k,t,kr.symm,rt,kt,two,fd,fun a ha b hb ne =>
    (two _ (mem_sdiff.mp ha).1 _ (mem_sdiff.mp hb).1 ne).resolve_right (mw _ ha _ hb ne),rich⟩

#print axioms Erdos556.Seven.critical_eleven
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A B D W X Y : Finset (Vertex 25)} {r : Color}

structure NearSplit (c : Coloring 25) (r : Color) (D W X Y : Finset (Vertex 25)) : Prop where
  sd : #D = 6
  sw : #W = 6
  dw : Disjoint D W
  dx : Disjoint D X
  dy : Disjoint D Y
  wx : Disjoint W X
  wy : Disjoint W Y
  xy : Disjoint X Y
  d5 : ∃ U ⊆ D, 5 ≤ #U ∧ Missing c r U
  w5 : ∃ U ⊆ W, 5 ≤ #U ∧ Missing c r U
  xd : ∀ x ∈ X, Rich c r D x
  yw : ∀ y ∈ Y, Rich c r W y

namespace NearSplit
variable (s : NearSplit c r D W X Y) (avoid : ¬HasMonoCycle c 7)
include s
theorem swap : NearSplit c r W D Y X :=
  ⟨s.sw,s.sd,s.dw.symm,s.wy,s.wx,s.dy,s.dx,s.xy.symm,s.w5,s.d5,s.yw,s.xd⟩

include avoid
theorem no_self {x u y w : Vertex 25} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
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

theorem no_other {x u y v w : Vertex 25} (hx : x ∈ X) (hu : u ∈ X) (hy : y ∈ Y)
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


theorem row_miss (sy : 3 ≤ #Y) {y : Vertex 25} (hy : y ∈ Y) :
    Missing c r (touch c r W y) := by
  intro a ha b hb ab col
  obtain ⟨wa,ya⟩ := mem_filter.mp ha
  obtain ⟨wb,yb⟩ := mem_filter.mp hb
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < #(Y.erase y) by
    rw [card_erase_of_mem hy];omega)
  obtain ⟨uy,hu⟩ := mem_erase.mp hu
  obtain ⟨vy,hv⟩ := mem_erase.mp hv
  have aux {i j : Vertex 25} (wi : i ∈ W) (wj : j ∈ W) (ij : i ≠ j)
      (yi : c.color y i = r) (uj : c.color u j = r) (ijr : c.color i j = r) : False := by
    obtain ⟨p,hp,yp,vp,pi,pj,_⟩ := rich_common s.sw (s.yw _ hy) (s.yw _ hv) i j u
    obtain ⟨q,hq,vq,uq,qi,qj,qp⟩ := rich_common s.sw (s.yw _ hv) (s.yw _ hu) i j p
    have := disjoint_left.mp s.wy wi
    have := disjoint_left.mp s.wy wj
    have := disjoint_left.mp s.wy hp
    have := disjoint_left.mp s.wy hq
    apply avoid
    apply cycle _ ijr ((c.symmetric _ _).trans uj) uq ((c.symmetric _ _).trans vq)
      vp ((c.symmetric _ _).trans yp) yi
    simp;grind (splits := 60)
  by_cases ua : c.color u a = r
  · exact aux wb wa ab.symm yb ua ((c.symmetric _ _).trans col)
  by_cases ub : c.color u b = r
  · exact aux wa wb ab ya ub col
  exact ab (card_le_one.mp (s.yw _ hu) _ (mem_filter.mpr ⟨wa,ua⟩) _ (mem_filter.mpr ⟨wb,ub⟩))

theorem no_cross (sx : 7 ≤ #X) (total : #X + #Y = 13) :
    ∀ x ∈ X, ∀ y ∈ Y, c.color x y ≠ r := by
  intro x hx y hy col
  have mx := rich_miss s.sd avoid s.dx (by omega) s.xd
  by_cases sy : 3 ≤ #Y
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(Y.erase y) by rw [card_erase_of_mem hy];omega)
    obtain ⟨vy,hv⟩ := mem_erase.mp hv
    have mm : Missing c r (X ∪ touch c r W v) := by
      apply mx.join (s.row_miss avoid sy hv)
      intro u hu w hw
      exact s.no_other avoid hx hu hy hv (mem_filter.mp hw).1 vy col (mem_filter.mp hw).2 sy
    have b := no_twelve avoid mm
    have sub : touch c r W v ⊆ W := filter_subset ..
    rw [card_union_of_disjoint (s.wx.symm.mono_right sub)] at b
    have lower : 5 ≤ #(touch c r W v) := (s.yw _ hv).many s.sw
    omega
  obtain ⟨U,us,un,um⟩ := s.w5
  let T := touch c r U y
  have tu : T ⊆ U := filter_subset ..
  have many : 4 ≤ #T := by
    have eq := card_filter_add_card_filter_not (s:=U) (fun w => c.color y w = r)
    have le : #(U.filter (fun w => ¬c.color y w = r)) ≤ 1 :=
      (card_le_card (filter_subset_filter _ us)).trans (s.yw _ hy)
    unfold T touch
    omega
  have mm : Missing c r (X.erase x ∪ T) := by
    apply (mx.sub (erase_subset ..)).join (um.sub tu)
    intro u hu w hw
    exact s.no_self avoid hx (mem_erase.mp hu).2 hy (us (tu hw))
      (mem_erase.mp hu).1 col (mem_filter.mp hw).2 (by omega)
  have b := no_twelve avoid mm
  rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) (tu.trans us)),
    card_erase_of_mem hx] at b
  omega

theorem pair (sx : 10 ≤ #X) {y : Vertex 25} (hy : y ∈ Y) (a b : Vertex 25) :
    ∃ x ∈ X, ∃ w ∈ W, x ≠ a ∧ w ≠ b ∧ c.color x w = r ∧ c.color y w = r := by
  obtain ⟨U,us,un,um⟩ := s.w5
  let T := U.filter fun w => c.color y w = r
  have sub : T.erase b ⊆ U := (erase_subset ..).trans (filter_subset ..)
  have tn : 4 ≤ #T := by
    have eq := card_filter_add_card_filter_not (s:=U) (fun w => c.color y w = r)
    have le : #(U.filter (fun w => ¬c.color y w = r)) ≤ 1 :=
      (card_le_card (filter_subset_filter _ us)).trans (s.yw _ hy)
    unfold T
    omega
  by_contra! h
  have mi : Missing c r (X.erase a ∪ T.erase b) := by
    apply ((rich_miss s.sd avoid s.dx (by omega) s.xd).sub (erase_subset ..)).join
      (um.sub sub)
    intro x hx w hw xw
    exact h x (mem_erase.mp hx).2 w (us (sub hw)) (mem_erase.mp hx).1 (mem_erase.mp hw).1
      xw (mem_filter.mp (mem_erase.mp hw).2).2
  have cap := no_twelve avoid mi
  rw [card_union_of_disjoint (s.wx.symm.mono (erase_subset ..) (sub.trans us))] at cap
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
  have h := no_twelve avoid (mx.join my (s.no_cross avoid sx total))
  rw [card_union_of_disjoint s.xy] at h
  omega

end NearSplit
end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {D W : Finset (Vertex m)} {r k t : Color}

private theorem routes {a b p q u v z j : Vertex m}
    (nd : [a,p,q,u,v,b].Nodup) :
    let L := fun i h => ¬ ((i = z ∧ h = j) ∨ (i = j ∧ h = z))
    (L a p ∧ L p q ∧ L q u ∧ L u v ∧ L v b) ∨
    (L a q ∧ L q v ∧ L v p ∧ L p u ∧ L u b) := by
  simp at nd ⊢; grind (splits := 100)

theorem scarce_minus (full : Full c k W) (sw : #W = 5) (avoid : ¬HasMonoCycle c 7)
    {z x : Vertex m} (nz : z ∉ W) (rich : Rich c k W z)
    (nx : x ∉ insert z W) : #(touch c k (insert z W) x) ≤ 1 := by
  let D := insert z W
  have sz : #D = 6 := by unfold D; rw [card_insert_of_notMem nz,sw]
  obtain ⟨j,hj⟩ : ∃ j : Vertex m, ∀ i ∈ W, c.color z i ≠ k → i = j := by
    by_cases h : ∃ i ∈ W, c.color z i ≠ k
    · obtain ⟨i,hi,zi⟩ := h
      exact ⟨i,fun a ha za => card_le_one.mp rich _ (mem_filter.mpr ⟨ha,za⟩)
        _ (mem_filter.mpr ⟨hi,zi⟩)⟩
    · exact ⟨z,fun a ha za => (h ⟨a,ha,za⟩).elim⟩
  have link {i h : Vertex m} (hi : i ∈ D) (hh : h ∈ D) (ne : i ≠ h)
      (ok : ¬ ((i = z ∧ h = j) ∨ (i = j ∧ h = z))) : c.color i h = k := by
    rcases mem_insert.mp hi with rfl|wi <;> rcases mem_insert.mp hh with rfl|wh
    · exact False.elim (ne rfl)
    · by_contra col;exact ok (Or.inl ⟨rfl,hj _ wh col⟩)
    · rw [c.symmetric];by_contra col;exact ok (Or.inr ⟨hj _ wi col,rfl⟩)
    · exact full _ wi _ wh ne
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨da,xa⟩ := mem_filter.mp ha
  obtain ⟨db,xb⟩ := mem_filter.mp hb
  change a ∈ D at da
  change b ∈ D at db
  change x ∉ D at nx
  by_contra ab
  have rest : #((D.erase a).erase b) = 4 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ab,db⟩),card_erase_of_mem da,sz]
  obtain ⟨p,q,u,v,pq,pu,pv,qu,qv,uv,eq⟩ := card_eq_four.mp rest
  have h : ∀ i ∈ ({p,q,u,v} : Finset (Vertex m)), i ≠ b ∧ i ≠ a ∧ i ∈ D := by
    rw [← eq];simp
  obtain ⟨pb,pa,dp⟩ := h p (by simp)
  obtain ⟨qb,qa,dq⟩ := h q (by simp)
  obtain ⟨ub,ua,du⟩ := h u (by simp)
  obtain ⟨vb,va,dv⟩ := h v (by simp)
  have nd : [a,p,q,u,v,b].Nodup := by simp;grind
  apply avoid
  rcases routes (z:=z) (j:=j) nd with ⟨l1,l2,l3,l4,l5⟩|⟨l1,l2,l3,l4,l5⟩
  · apply cycle _ xa (link da dp pa.symm l1) (link dp dq pq l2) (link dq du qu l3)
      (link du dv uv l4) (link dv db vb l5) ((c.symmetric _ _).trans xb)
    simp;grind (splits := 60)
  · apply cycle _ xa (link da dq qa.symm l1) (link dq dv qv l2) (link dv dp pv.symm l3)
      (link dp du pu l4) (link du db ub l5) ((c.symmetric _ _).trans xb)
    simp;grind (splits := 60)

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}

theorem bend (n : #D = 6) (sw : #W = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (rich : ∀ u ∈ W, Rich c t D u)
    {x d u w : Vertex m} (nx : x ∉ D) (nw : x ∉ W)
    (hd : d ∈ D) (hu : u ∈ W) (nd : w ∉ D) (wx : w ≠ x) (uw : u ≠ w)
    (rb : #(D.filter (fun i => c.color w i ≠ t)) ≤ 2)
    (xd : c.color x d = t) (du : c.color d u = t) (xw : c.color x w = t) : False := by
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({u,w} : Finset (Vertex m)) < #W by simp [uw,sw])
  simp at out
  obtain ⟨p,hp,up,vp,pd,_,_⟩ := rich_common n (rich _ hu) (rich _ hv) d x w
  let B := D.filter fun i => c.color v i ≠ t
  let C := D.filter fun i => c.color w i ≠ t
  have lt : #(insert p (insert d (B ∪ C))) < #D := by
    have vb : #B ≤ 1 := rich _ hv
    change #C ≤ 2 at rb
    have := card_union_le B C
    have := card_insert_le d (B ∪ C)
    have := card_insert_le p (insert d (B ∪ C))
    omega
  obtain ⟨q,hq,no⟩ := exists_mem_notMem_of_card_lt_card lt
  simp [B,C,hq] at no
  have := disjoint_left.mp sep hd
  have := disjoint_left.mp sep hp
  have := disjoint_left.mp sep hq
  apply avoid
  apply cycle _ xd du up ((c.symmetric _ _).trans vp) no.2.2.1
    ((c.symmetric _ _).trans no.2.2.2) ((c.symmetric _ _).trans xw)
  simp;grind (splits := 60)

theorem stay (n : #D = 6) (sw : #W = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (rich : ∀ u ∈ W, Rich c t D u)
    {z : Vertex m} (nz : z ∉ D) (nw : z ∉ W)
    (rb : #(D.filter (fun i => c.color z i ≠ t)) ≤ 2) :
    ∀ w ∈ W, c.color z w ≠ t := by
  intro w hw zw
  obtain ⟨u,hu,uw⟩ := exists_mem_notMem_of_card_lt_card
    (show #({w} : Finset (Vertex m)) < #W by simp [sw])
  simp at uw
  let B := D.filter fun i => c.color u i ≠ t
  let C := D.filter fun i => c.color z i ≠ t
  have lt : #(B ∪ C) < #D := by
    have vb : #B ≤ 1 := rich _ hu
    change #C ≤ 2 at rb
    have := card_union_le B C
    omega
  obtain ⟨d,hd,no⟩ := exists_mem_notMem_of_card_lt_card lt
  simp [B,C,hd] at no
  exact bend n sw avoid sep rich nz nw hd hu (disjoint_left.mp sep.symm hw)
    (fun e => nw (e ▸ hw)) uw ((rich w hw).trans (by decide)) no.2
    ((c.symmetric _ _).trans no.1) zw

theorem near_rich (n : #D = 6) (sw : #W = 5) (avoid : ¬ HasMonoCycle c 7)
    (sep : Disjoint D W) (rich : ∀ u ∈ W, Rich c t D u)
    (fd : Full c k D) (fw : Full c k W) (two : Two c k t (D ∪ W))
    (tri : ∀ j : Color, j = r ∨ j = k ∨ j = t)
    {z : Vertex m} (nz : z ∉ D) (nw : z ∉ W) (few : #(touch c r (D ∪ W) z) ≤ 1) :
    ∀ x ∉ D ∪ insert z W, Rich c r D x ∨ Rich c r (insert z W) x := by
  have rb : #(D.filter (fun i => c.color z i ≠ t)) ≤ 2 := by
    have sub : (D.filter (fun i => c.color z i ≠ t)) ⊆ touch c k D z ∪ touch c r (D ∪ W) z := by
      intro i hi
      obtain ⟨di,col⟩ := mem_filter.mp hi
      rcases (tri _).elim Or.inl (fun h => Or.inr (h.resolve_right col)) with h|h
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_union_left _ di,h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨di,h⟩)
    have sk : #(touch c k D z) ≤ 1 := scarce fd n avoid nz
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add sk few))
  have rz : Rich c k W z := by
    apply le_trans _ few
    apply card_le_card
    intro i hi
    obtain ⟨wi,col⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_union_right _ wi,(tri _).resolve_right
      (fun h => stay n sw avoid sep rich nz nw rb i wi (h.resolve_left col))⟩
  intro x hx
  obtain ⟨xd,xw⟩ := not_or.mp (fun h => hx (mem_union.mpr h))
  by_cases no : ∀ d ∈ D, c.color x d ≠ t
  · left
    apply le_trans _ (scarce fd n avoid xd)
    apply card_le_card
    intro i hi
    obtain ⟨di,col⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨di,((tri _).resolve_left col).resolve_right (no _ di)⟩
  push Not at no
  obtain ⟨d,hd,xdt⟩ := no
  right
  apply le_trans _ (scarce_minus fw sw avoid nw rz xw)
  apply card_le_card
  intro w hw
  obtain ⟨hw,col⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨hw,((tri _).resolve_left col).resolve_right ?_⟩
  intro xwt
  have dnw := disjoint_left.mp sep hd
  have dno : d ∉ insert z W := by simp [dnw,show d ≠ z from fun e => nz (e ▸ hd)]
  have bd := scarce_minus fw sw avoid nw rz dno
  have lt : #(insert w (touch c k (insert z W) d)) < #W := by
    have := card_insert_le w (touch c k (insert z W) d)
    omega
  obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card lt
  simp [touch,hu] at out
  have du := (two _ (mem_union_left _ hd) _ (mem_union_right _ hu)
    (fun eq => dnw (eq.symm ▸ hu))).resolve_left out.2
  have nd : w ∉ D := by
    rcases mem_insert.mp hw with h|h
    · rwa [h]
    · exact disjoint_left.mp sep.symm h
  have bound : #(D.filter (fun i => c.color w i ≠ t)) ≤ 2 := by
    rcases mem_insert.mp hw with h|h
    · rwa [h]
    · exact (rich w h).trans (by decide)
  exact bend n sw avoid sep rich xd (fun hi => xw (mem_insert_of_mem hi)) hd hu nd
    (fun eq => xw (eq ▸ hw)) out.1 bound xdt du xwt

end Erdos556.Seven

namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A D W : Finset (Vertex 25)} {r : Color}

theorem not_covered (avoid : ¬HasMonoCycle c 7)
    (sd : #D = 6) (sw : #W = 6) (sep : Disjoint D W)
    (d5 : ∃ U ⊆ D, 5 ≤ #U ∧ Missing c r U)
    (w5 : ∃ U ⊆ W, 5 ≤ #U ∧ Missing c r U)
    (rich : ∀ x ∉ D ∪ W, Rich c r D x ∨ Rich c r W x) : False := by
  let U := univ \ (D ∪ W)
  classical
  let X := U.filter fun x => Rich c r D x
  let Y := U \ X
  have xu : X ⊆ U := filter_subset ..
  have nu : #U = 13 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint sep,sd,sw]
    rfl
  have total : #X + #Y = 13 := by
    unfold Y
    rw [card_sdiff_of_subset xu]
    have := card_le_card xu;omega
  have du : Disjoint D U := disjoint_left.mpr fun _ hd hu =>
    (mem_sdiff.mp hu).2 (mem_union_left _ hd)
  have wu : Disjoint W U := disjoint_left.mpr fun _ hw hu =>
    (mem_sdiff.mp hu).2 (mem_union_right _ hw)
  have s : NearSplit c r D W X Y := by
    refine ⟨sd,sw,sep,du.mono_right xu,du.mono_right sdiff_subset,
      wu.mono_right xu,wu.mono_right sdiff_subset,disjoint_sdiff,d5,w5,
      fun _ hx => (mem_filter.mp hx).2,?_⟩
    intro y hy
    obtain ⟨hu,ny⟩ := mem_sdiff.mp hy
    exact (rich y (mem_sdiff.mp hu).2).resolve_left (fun t => ny (mem_filter.mpr ⟨hu,t⟩))
  by_cases hx : 7 ≤ #X
  · exact s.impossible avoid hx total
  · exact s.swap.impossible avoid (by omega) (by omega)

/-- In a three-colouring of K25 without monochromatic C7, an independent
eleven-set in one colour must see every exterior vertex at least twice in
that colour. Equivalently, a twelve-set cannot contain just one such edge. -/
theorem eleven_contacts (avoid : ¬HasMonoCycle c 7) (mis : Missing c r A)
    (na : #A = 11) (z : Vertex 25) (nz : z ∉ A) :
    2 ≤ #(touch c r A z) := by
  by_contra! bad
  obtain ⟨D,ds,n,sw,k,t,rk,rt,kt,two,fd,fw,rich⟩ := critical_eleven mis na avoid
  let W := A \ D
  change #W = 5 at sw
  have sep : Disjoint D W := disjoint_sdiff
  have nd : z ∉ D := fun h => nz (ds h)
  have nw : z ∉ W := fun h => nz (mem_sdiff.mp h).1
  have eq : D ∪ W = A := union_sdiff_of_subset ds
  have tri := (show ∀ r k t : Color, r ≠ k → r ≠ t → k ≠ t →
      ∀ j : Color, j = r ∨ j = k ∨ j = t by decide) _ _ _ rk rt kt
  have cover := near_rich n sw avoid sep rich fd fw (by rw [eq];exact two) tri nd nw
    (by rw [eq];omega)
  have sn : #(insert z W) = 6 := by rw [card_insert_of_notMem nw,sw]
  have sep' : Disjoint D (insert z W) := by simp [nd,sep]
  exact not_covered avoid n sn sep' ⟨D,Subset.refl _,by omega,mis.sub ds⟩
    ⟨W,subset_insert ..,by omega,mis.sub sdiff_subset⟩ cover

#print axioms Erdos556.Seven.eleven_contacts
end Erdos556.Seven
