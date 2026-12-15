import Erdos556.OddGeneral
import Erdos556.OddPaths

/-! A minimal induced piece supporting an odd cycle. A cut-off piece
with no odd cycle only needs Mantel's bound; no extremal odd-cycle
theorem is assumed in this extraction. -/
namespace Erdos556.OddBlock
open Finset SimpleGraph Six Levels OddGeneral
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S H A B X : Finset V} {k : Nat} {z w : V}

def OddIn (S : Finset V) := ∃ l : Nat, 3 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l

def Piece (H S : Finset V) (z : V) :=
  S ⊆ H ∧ z ∈ S ∧ ∀ x ∈ S, x ≠ z → ∀ y ∈ H, G.Adj x y → y ∈ S

def NoCut (S : Finset V) :=
  ∀ z ∈ S, ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B →
    A ∪ B = S.erase z → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

omit [DecidableRel G.Adj] in
theorem odd_size (occ : OddIn G S) : 3 ≤ #S := by
  obtain ⟨l,hl,_,v,vi,vm,_⟩ := occ
  have sub : univ.image v ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact vm _
  have b := card_le_card sub
  rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin] at b
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem triangle {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : OddIn G S := by
  let L := [a,b,c]
  let f := fun i : Fin 3 => L.get ⟨i.val,i.isLt⟩
  have nd : L.Nodup := by simp [L,ab.ne,bc.ne,ca.ne.symm]
  refine ⟨3,by decide,by decide,f,fun _ _ e => Fin.ext
    (congrArg Fin.val (List.nodup_iff_injective_get.mp nd e)),?_,?_⟩
  · intro i;fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · intro i;fin_cases i
    · exact ab
    · exact bc
    · exact ca

theorem mantel (no : ¬OddIn G S) : 4 * edges G S ≤ #S * #S := by
  have localSum (x : V) (hx : x ∈ S) :
      (∑ y ∈ N G S x, (d G S x + d G S y)) ≤ ∑ _ ∈ N G S x, #S := by
    apply sum_le_sum
    intro y hy
    obtain ⟨hy,xy⟩ := mem_filter.mp hy
    have sep : Disjoint (N G S x) (N G S y) := by
      refine disjoint_left.mpr ?_
      intro z hz hz'
      obtain ⟨hz,xz⟩ := mem_filter.mp hz
      exact no (triangle G hx hy hz xy (mem_filter.mp hz').2 xz.symm)
    unfold d
    rw [← card_union_of_disjoint sep]
    exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  have c := sum_le_sum localSum
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at c
  rw [sum_cross_weighted] at c
  change (∑ x ∈ S, d G S x * d G S x) + (∑ x ∈ S, d G S x * d G S x) ≤
      ∑ x ∈ S, d G S x * #S at c
  rw [← sum_mul,hand] at c
  have cs := meanSq (d G S) S
  rw [hand] at cs
  by_cases h : edges G S = 0
  · simp [h]
  have p := Nat.mul_le_mul_left #S c
  rw [Nat.mul_add] at p
  have m := le_trans (Nat.add_le_add cs cs) p
  apply Nat.le_of_mul_le_mul_left (c:=2 * edges G S) (by
    rw [← Nat.mul_add] at m
    rw [show 4*edges G S=2*edges G S+2*edges G S by omega]
    rw [show #S * (2*edges G S * #S) = 2*edges G S * (#S*#S) by
      rw [Nat.mul_left_comm]] at m
    exact m) (by omega)

theorem piece_strict (st : strict G k H) (pc : Piece G H S z)
    {R : Finset V} (rs : R ⊂ S) (zr : z ∈ R) :
    edges G R + k * #S < edges G S + k * #R := by
  let X := S \ R
  have xs : X ⊆ S := sdiff_subset
  have xh : X ⊆ H := xs.trans pc.1
  have xn : 0 < #X := by
    unfold X
    rw [card_sdiff_of_subset rs.1]
    exact Nat.sub_pos_of_lt (card_lt_card rs)
  have sh := card_sdiff_add_card_eq_card xh
  have cut : H \ X ⊂ H :=
    Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun h => by rw [h] at sh; omega⟩
  have sc := st _ cut
  have ss : S \ X = R := by
    unfold X;rw [sdiff_sdiff_self_left,inter_eq_right.mpr rs.1]
  have eq : (∑ x ∈ X, d G (H \ X) x) = ∑ x ∈ X, d G R x := by
    apply sum_congr rfl
    intro x hx
    have xz : x ≠ z := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ zr)
    unfold d
    congr 1
    ext y
    simp only [N,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨yh,yn⟩,adj⟩
      exact ⟨ss ▸ (mem_sdiff.mpr ⟨pc.2.2 x (xs hx) xz y yh adj,yn⟩ : y ∈ S \ X),adj⟩
    · rintro ⟨yr,adj⟩
      exact ⟨⟨pc.1 (rs.1 yr),fun h => (mem_sdiff.mp h).2 yr⟩,adj⟩
  rw [split_edges G xh,eq] at sc
  rw [split_edges G xs,ss]
  have eq' := card_sdiff_add_card_eq_card xs
  rw [ss] at eq'
  have k1 := congrArg (fun n => k*n) sh
  have k2 := congrArg (fun n => k*n) eq'
  simp only [Nat.mul_add] at k1 k2
  omega

theorem transfer (st : strict G k H) (pc : Piece G H S z) : blockStrict G k 1 S := by
  intro R rs r
  have sz := card_insert_le z R
  have ins : insert z R ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨insert_subset pc.2.1 rs,fun e => by rw [e] at sz; omega⟩
  have a := piece_strict G st pc ins (mem_insert_self ..)
  have b := Nat.mul_le_mul_left k sz
  rw [Nat.mul_add,Nat.mul_one] at b
  have e := split_edges G (subset_insert z R)
  rw [Nat.mul_one]
  omega

theorem at_most_one (st : strict G k H) (pc : Piece G H S z) :
    #(S.filter fun x => d G S x ≤ k) ≤ 1 := by
  have only (x) (hx : x ∈ S.filter fun x => d G S x ≤ k) : x = z := by
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    by_contra ne
    have sub : N G H x ⊆ N G S x := by
      intro y hy
      obtain ⟨yh,xy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨pc.2.2 _ hx ne _ yh xy,xy⟩
    exact (strict_degree G st x (pc.1 hx)).not_ge ((card_le_card sub).trans e)
  exact card_le_one.mpr fun x hx y hy => (only x hx).trans (only y hy).symm

theorem size_floor (h : blockStrict G k 1 S) (s : 2 ≤ #S) :
    2*k + 1 ≤ #S := by
  have e := h ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one] at e
  have c := bound_edges G S
  unfold pairs at c
  have step : 2*k*(#S-1) < #S*(#S-1) := by
    have a := Nat.mul_le_mul_left k s
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_right step

theorem size_avoid (h : blockStrict G k 1 S) (s : 2 ≤ #S) (hk : 4 ≤ k)
    (avoid : ¬Occurs G S (2*k+1)) : 2*k+2 ≤ #S := by
  have f := size_floor G h s
  by_contra ne
  have eq : #S = 2*k+1 := by omega
  have e := h ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one,eq] at e
  have dense : pairs (2*k+1) - (2*k+1-4) < edges G S := by
    unfold pairs
    rw [Nat.add_sub_cancel,Nat.mul_comm,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have h := Nat.mul_le_mul_left k (show 3 ≤ 2*k+1 by omega)
    omega
  apply avoid
  refine close_loose G eq (Subset.refl _) ?_ (by omega) ?_
  · intro a ha b hb nn _
    have := core_sum G (by omega) eq dense a ha b hb nn
    exact Or.inl (by omega)
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #S by omega)
    refine loose_of_prefix G [v] (by simp) (by simp) (by simp) hv hv ?_ eq
    ext x; simp; grind

theorem large_or_odd (st : strict G k H) (pc : Piece G H S z) (s : 2 ≤ #S)
    (no : ¬OddIn G S) : 4*k ≤ #S := by
  have e := transfer G st pc ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one] at e
  have c := mantel G no
  by_contra hn
  have e' : k*(#S-1) < edges G S := by
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left k s
    omega
  have d' := Nat.mul_le_mul_right (#S-1) (show #S+1 ≤ 4*k by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one,Nat.mul_assoc] at d'
  omega

omit [DecidableRel G.Adj] in
theorem split_odd (occ : OddIn G S) (sep : A ∪ B = S.erase z)
    (no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    OddIn G (insert z A) ∨ OddIn G (insert z B) := by
  obtain ⟨l,hl,ho,v,vi,vm,ve⟩ := occ
  have : NeZero l := ⟨by omega⟩
  obtain ⟨i,hi⟩ : ∃ i : Fin l, ∀ j, v j = z → i = j := by
    by_cases ex : ∃ j, v j = z
    · obtain ⟨j,hj⟩ := ex
      exact ⟨j,fun t ht => vi (hj.trans ht.symm)⟩
    exact ⟨0,fun j h => False.elim (ex ⟨j,h⟩)⟩
  let f := fun j : Fin l => v (next i+j)
  have fi : Function.Injective f := fun _ _ h => add_left_cancel (vi h)
  have fe : ∀ j, G.Adj (f j) (f (next j)) := by
    intro j
    have a := ve (next i+j)
    rw [next_eq_add_one (by omega) (next i+j),add_assoc,← next_eq_add_one (by omega)] at a
    exact a
  have belong (j : Fin l) : f j ∈ A ∨ f j ∈ B ∨ f j = z := by
    by_cases h : f j = z
    · exact Or.inr (Or.inr h)
    have u : f j ∈ A ∪ B := sep.symm ▸ (mem_erase.mpr ⟨h,vm _⟩ : f j ∈ S.erase z)
    exact (mem_union.mp u).imp_right Or.inl
  have nz (j : Fin l) (hj : j.val+1 < l) : f j ≠ z := by
    intro e
    have t := hi (next i+j) e
    rw [next_eq_add_one (by omega),add_assoc] at t
    have eq : 1+j = (0:Fin l) := add_left_cancel (a:=i) (t.symm.trans (add_zero _).symm)
    rw [add_comm,← next_eq_add_one (by omega)] at eq
    have n := congrArg Fin.val eq
    rw [next_val_of_lt hj,Fin.val_zero] at n
    omega
  have same (j : Fin l) : f j = z ∨ (f j ∈ A ↔ f 0 ∈ A) ∧ (f j ∈ B ↔ f 0 ∈ B) := by
    obtain ⟨j,hj⟩ := j
    induction j with
    | zero => exact .inr ⟨Iff.rfl,Iff.rfl⟩
    | succ j ih =>
      let u : Fin l := ⟨j,by omega⟩
      let w : Fin l := ⟨j+1,hj⟩
      by_cases e : f w = z
      · exact .inl e
      have hu : f u ≠ z := nz _ hj
      have prev := (ih (by omega)).resolve_left hu
      have a : G.Adj (f u) (f w) := by
        rw [show w = next u by apply Fin.ext; exact (next_val_of_lt (i:=u) hj).symm]
        exact fe u
      have s := belong u
      have t := belong w
      have h1 : f u ∈ A → f w ∈ B → False := fun h k => no _ h _ k a
      have h2 : f w ∈ A → f u ∈ B → False := fun h k => no _ h _ k a.symm
      change (f u ∈ A ↔ f 0 ∈ A) ∧ (f u ∈ B ↔ f 0 ∈ B) at prev
      right
      change (f w ∈ A ↔ f 0 ∈ A) ∧ (f w ∈ B ↔ f 0 ∈ B)
      tauto
  rcases belong 0 with ha | hb | hz
  · left; refine ⟨l,hl,ho,f,fi,fun j => mem_insert.mpr ?_,fe⟩
    exact (same j).imp_right fun h => h.1.mpr ha
  · right; refine ⟨l,hl,ho,f,fi,fun j => mem_insert.mpr ?_,fe⟩
    exact (same j).imp_right fun h => h.2.mpr hb
  · exact False.elim (nz 0 (by simp;omega) hz)

def LeastPiece (H S : Finset V) : Prop :=
  ∀ T z, Piece G H T z → OddIn G T → #S ≤ #T

theorem small_piece (global : #H ≤ 8*k+1) (st : strict G k H)
    (pc : Piece G H S w) (least : LeastPiece G H S) (proper : S ≠ H) :
    #S ≤ 4*k+2 := by
  let T := insert w (H \ S)
  have p : Piece G H T w := by
    refine ⟨insert_subset (pc.1 pc.2.1) sdiff_subset,mem_insert_self ..,?_⟩
    intro x hx xw y hy xy
    have xs := (mem_sdiff.mp ((mem_insert.mp hx).resolve_left xw)).2
    by_cases yw : y = w
    · exact mem_insert.mpr (Or.inl yw)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨hy,fun h =>
      xs (pc.2.2 y h yw x (mem_sdiff.mp ((mem_insert.mp hx).resolve_left xw)).1 xy.symm)⟩)
  have sz : #T = #H - #S + 1 := by
    unfold T
    rw [card_insert_of_notMem (by simp [pc.2.1]),card_sdiff_of_subset pc.1]
  have shr := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨pc.1,proper⟩)
  by_cases h : OddIn G T
  · have := least T _ p h
    omega
  · have := large_or_odd G st p (by omega) h
    omega

omit [DecidableRel G.Adj] in
theorem subpiece (pc : Piece G H S w) (zs : z ∈ S)
    (cover : A ∪ B = S.erase z) (no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (ext : w ∉ A ∨ S = H) : Piece G H (insert z A) z := by
  have sub : A ⊆ S.erase z := by rw [←cover];exact subset_union_left
  refine ⟨insert_subset (pc.1 zs) ((sub.trans (erase_subset ..)).trans pc.1),
    mem_insert_self ..,?_⟩
  intro x hx xz y hy xy
  have xa := (mem_insert.mp hx).resolve_left xz
  have ys : y ∈ S := by
    rcases ext with h|h
    · exact pc.2.2 x (mem_erase.mp (sub xa)).2 (by intro e;subst x;contradiction) y hy xy
    · rwa [h]
  by_cases yz : y = z
  · exact mem_insert.mpr (.inl yz)
  have yu : y ∈ A ∪ B := cover.symm ▸ (mem_erase.mpr ⟨yz,ys⟩ : y ∈ S.erase z)
  exact mem_insert_of_mem ((mem_union.mp yu).resolve_right (fun yb => no x xa y yb xy))

theorem cut_contra (global : #H ≤ 8*k+1) (hk : 4 ≤ k) (st : strict G k H)
    (pc : Piece G H S w) (least : LeastPiece G H S)
    (zs : z ∈ S) (bn : B.Nonempty) (dis : Disjoint A B) (cover : A ∪ B = S.erase z)
    (no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (oa : OddIn G (insert z A)) : False := by
  have za : z ∉ A := by intro e; have h := mem_union_left B e;rw [cover] at h;simp at h
  have zb : z ∉ B := by intro e; have h := mem_union_right A e;rw [cover] at h;simp at h
  have sa := card_insert_of_notMem za
  have sb := card_insert_of_notMem zb
  have ha := odd_size G oa
  have bh := card_pos.mpr bn
  have sz := congrArg Finset.card cover
  rw [card_union_of_disjoint dis,card_erase_of_mem zs] at sz
  have sn := card_pos.mpr ⟨_,zs⟩
  have bad : ¬(w ∉ A ∨ S = H) := by
    intro e
    have := least _ _ (subpiece G pc zs cover no e) oa
    omega
  have wa : w ∈ A := by by_contra h;exact bad (.inl h)
  have wb : w ∉ B := disjoint_left.mp dis wa
  have hs := small_piece G global st pc least (fun h => bad (.inr h))
  have pb := subpiece G pc zs ((union_comm B A).trans cover)
    (fun b hb a ha h => no a ha b hb h.symm) (Or.inl wb)
  have big := large_or_odd G st pb (by omega) (fun h => by
    have := least _ _ pb h
    omega)
  obtain ⟨x,hx,xw⟩ := exists_mem_ne (s:=A) (by omega) w
  have xs : x ∈ S := by
    have a := mem_union_left B hx
    rw [cover] at a
    exact (mem_erase.mp a).2
  have sub : N G H x ⊆ insert z A := by
    intro y hy
    obtain ⟨yh,xy⟩ := mem_filter.mp hy
    have ys := pc.2.2 x xs xw y yh xy
    by_cases yz : y = z
    · exact mem_insert.mpr (.inl yz)
    have yu : y ∈ A ∪ B := cover.symm ▸ (mem_erase.mpr ⟨yz,ys⟩ : y ∈ S.erase z)
    exact mem_insert_of_mem ((mem_union.mp yu).resolve_right (fun yb => no x hx y yb xy))
  have a := card_le_card sub
  have b := strict_degree G st x (pc.1 xs)
  unfold d at b
  omega

theorem no_cut (global : #H ≤ 8*k+1) (hk : 4 ≤ k) (st : strict G k H)
    (pc : Piece G H S w) (least : LeastPiece G H S) (occ : OddIn G S) : NoCut G S := by
  intro z zs A B an bn dis cover
  by_contra no
  have n : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb ab => no ⟨a,ha,b,hb,ab⟩
  rcases split_odd G occ cover n with h|h
  · exact cut_contra G global hk st pc least zs bn dis cover n h
  · exact cut_contra G global hk st pc least zs an dis.symm ((union_comm B A).trans cover)
      (fun b hb a ha e => n a ha b hb e.symm) h

/-- Extract an induced block carrying an actual odd cycle, with at most
one boundary vertex and the corrected size bound when there is a charge. -/
theorem extract (global : #H ≤ 8*k+1) (hk : 4 ≤ k) (st : strict G k H)
    (odd : OddIn G H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ S : Finset V, ∃ t : Nat, S ⊆ H ∧ 2*k+2 ≤ #S ∧ #S ≤ 8*k+1 ∧
      (t = 1 → #S ≤ 4*k+2) ∧ t ≤ 1 ∧ blockStrict G k t S ∧
      #(S.filter fun x => d G S x ≤ k) ≤ 1 ∧ OddIn G S ∧ NoCut G S := by
  classical
  let P : Finset V → Prop := fun S => OddIn G S ∧ ∃ z, Piece G H S z
  have n := odd_size G odd
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #H by omega)
  have whole : P H := ⟨odd,v,Subset.refl _,hv,fun _ _ _ _ h _ => h⟩
  obtain ⟨S,hS,hm⟩ := exists_min_image (H.powerset.filter P) card
    ⟨H,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),whole⟩⟩
  obtain ⟨occ,w,pc⟩ := (mem_filter.mp hS).2
  have least : LeastPiece G H S := fun T z pt ot =>
    hm T (mem_filter.mpr ⟨mem_powerset.mpr pt.1,ot,z,pt⟩)
  have free : ¬Occurs G S (2*k+1) := by
    rintro ⟨f,fi,fm,fa⟩
    exact avoid ⟨f,fi,fun i => pc.1 (fm i),fa⟩
  have bl := transfer G st pc
  have lo := size_avoid G bl (by have := odd_size G occ;omega) hk free
  have low := at_most_one G st pc
  have nc := no_cut G global hk st pc least occ
  by_cases eq : S = H
  · subst S
    exact ⟨H,0,Subset.refl _,lo,global,by simp,by decide,strict_block G st,low,occ,nc⟩
  · exact ⟨S,1,pc.1,lo,(card_le_card pc.1).trans global,fun _ =>
      small_piece G global st pc least eq,le_rfl,bl,low,occ,nc⟩

end Erdos556.OddBlock
#print axioms Erdos556.OddBlock.mantel
#print axioms Erdos556.OddBlock.no_cut
#print axioms Erdos556.OddBlock.extract
