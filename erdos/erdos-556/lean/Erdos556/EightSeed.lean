import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Erdos556.Marked
import Erdos556.SixCore
import Erdos556.EightStart

/-! The marked-pair seed of CORE B. This is a large-minimum-degree seed,
not by itself the Ramsey statement on 29 vertices. -/
namespace Erdos556.Eight
open SimpleGraph Finset Six
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem peel {S : Finset V} {x : V} (hx : x ∈ S) {k : ℕ}
    (low : 2*d G S x ≤ k) (ih : (∑ y ∈ S.erase x, d G (S.erase x) y) ≤ k*#(S.erase x)) :
    (∑ y ∈ S, d G S y) ≤ k*#S := by
  have h := degrees_cut G S {x} (singleton_subset_iff.mpr hx)
  have e : d G {x} x = 0 := by simp [d,N]
  simp only [sdiff_singleton_eq_erase,sum_singleton,e] at h
  have m : d G (S.erase x) x ≤ d G S x :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  rw [← card_erase_add_one hx,Nat.mul_add,Nat.mul_one]
  omega

private theorem sparse_four (S : Finset V)
    (free : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, [a,b,c,e].Nodup →
      G.Adj a b → G.Adj b c → G.Adj c e → False) :
    (∑ x ∈ S, d G S x) ≤ 2*#S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ x ∈ S, d G S x ≤ 1
    · obtain ⟨x,hx,lo⟩ := h
      apply peel hx (by omega)
      apply ih _ (erase_ssubset hx)
      exact fun a ha b hb c hc e he => free a (mem_of_mem_erase ha)
        b (mem_of_mem_erase hb) c (mem_of_mem_erase hc) e (mem_of_mem_erase he)
    apply le_trans _ (show (∑ _ ∈ S, 2 : ℕ) ≤ 2*#S by simp [Nat.mul_comm])
    apply sum_le_sum
    intro x hx
    by_contra! big
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(N G S x) from lt_trans (by decide) big)
    obtain ⟨bs,xb⟩ := mem_filter.mp hb
    have lb : 1 < #(N G S b) := Nat.lt_of_not_ge (fun e => h ⟨b,bs,e⟩)
    obtain ⟨a,ha,ax⟩ := exists_mem_notMem_of_card_lt_card
      (show #({x} : Finset V) < #(N G S b) by simpa)
    obtain ⟨as',ba⟩ := mem_filter.mp ha
    obtain ⟨c,hc,cn⟩ := exists_mem_notMem_of_card_lt_card
      (show #({a,b} : Finset V) < #(N G S x) from
        lt_of_le_of_lt (by simpa using card_insert_le a ({b} : Finset V)) big)
    obtain ⟨cs,xc⟩ := mem_filter.mp hc
    have := xb.ne
    have := ba.ne
    have := xc.ne
    exact free a as' b bs x hx c cs (by simp at ax cn ⊢; grind) ba.symm xb.symm xc

def marked (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ 3 ≤ #(common G B a b)
  symm := ⟨fun a b h => ⟨Ne.symm h.1, by
    rw [show common G B b a = common G B a b by ext z; simp [common,and_comm]]
    exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (B : Finset V) : DecidableRel (marked G B).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ 3 ≤ #(common G B a b)))

def light (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (a b : V) :=
  a ≠ b ∧ #(common G B a b) ≤ 2

instance (B : Finset V) : DecidableRel (light G B) := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ #(common G B a b) ≤ 2))

def lightCount (G : SimpleGraph V) [DecidableRel G.Adj] (B S : Finset V) :=
  ∑ a ∈ S, #(S.filter (light G B a))

theorem splitPairs (B S : Finset V) :
    #S * #S = #S + (∑ a ∈ S, d (marked G B) S a) + lightCount G B S := by
  unfold lightCount
  have h : ∀ a ∈ S, #S = 1 + d (marked G B) S a + #(S.filter (light G B a)) := by
    intro a ha
    have part : (S.erase a) =
        N (marked G B) S a ∪ S.filter (light G B a) := by
      ext b
      simp only [N,mem_erase,mem_union,mem_filter,light,marked]
      grind
    have dj : Disjoint (N (marked G B) S a) (S.filter (light G B a)) := by
      rw [Finset.disjoint_left]
      intro b hb he
      have h1 := (mem_filter.mp hb).2.2
      have h2 := (mem_filter.mp he).2.2
      omega
    have t := card_erase_add_one ha
    rw [part,card_union_of_disjoint dj] at t
    unfold d
    omega
  have e := sum_congr (s₁:=S) (s₂:=S) rfl h
  simpa only [sum_const_nat,sum_add_distrib,Nat.mul_one] using e

theorem lightTotal (A B : Finset V) :
    (∑ y ∈ B, lightCount G B (N G A y)) ≤ #A * (#A-1) * 2 := by
  have reorder : (∑ y ∈ B, lightCount G B (N G A y)) =
      ∑ a ∈ A, ∑ b ∈ A.filter (light G B a), #(common G B a b) := by
    simp only [lightCount, N, common, card_filter, sum_filter]
    simp only [ite_sum_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro y _
    have ay := G.adj_comm (v:=a) (u:=y)
    have by' := G.adj_comm (v:=b) (u:=y)
    split_ifs <;> grind
  rw [reorder]
  have aux (a : V) (ha : a ∈ A) :
      (∑ b ∈ A.filter (light G B a), #(common G B a b)) ≤ (#A-1)*2 := by
    have sub : A.filter (light G B a) ⊆ A.erase a := fun b hb =>
      mem_erase.mpr ⟨Ne.symm (mem_filter.mp hb).2.1, (mem_filter.mp hb).1⟩
    have le := card_le_card sub
    rw [card_erase_of_mem ha] at le
    exact le_trans (sum_le_sum (fun _ hb => (mem_filter.mp hb).2.2))
      (by simpa using Nat.mul_le_mul_right 2 le)
  exact le_trans (sum_le_sum aux) (by simp [Nat.mul_assoc])


omit [DecidableEq V] in
private theorem squareMean (S : Finset V) (f : V → ℕ) :
    (∑ x ∈ S, f x)*(∑ x ∈ S, f x) ≤ #S*(∑ x ∈ S, f x*f x) := by
  have sq (a b : ℕ) : 2*(a*b) ≤ a*a + b*b := by
    have h := mul_self_nonneg ((a : ℤ) - b)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (b : ℤ) a] at h
    simp only [← Int.natCast_mul] at h
    omega
  have h : (∑ x ∈ S, ∑ y ∈ S, 2*(f x*f y)) ≤
      ∑ x ∈ S, ∑ y ∈ S, (f x*f x + f y*f y) :=
    sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => sq _ _))
  simp only [sum_add_distrib, sum_const_nat] at h
  simp only [← mul_sum] at h
  rw [← sum_mul] at h
  omega

theorem marked_multiplicity {v : V} {A B : Finset V}
    (free : ¬ cycleGraph 8 ⊑ G) (star : ∀ a ∈ A, G.Adj v a)
    (sep : Disjoint A B) (out : v ∉ B) :
    (∑ y ∈ B, d G A y) * (∑ y ∈ B, d G A y) ≤
      #B * (3*(∑ y ∈ B, d G A y) + #A * (#A-1) * 2) := by
  have each (y : V) (_ : y ∈ B) : d G A y*d G A y ≤
      3*d G A y + lightCount G B (N G A y) := by
    let S := N G A y
    have sub : S ⊆ A := filter_subset _ _
    have h : (∑ x ∈ S, d (marked G B) S x) ≤ 2*#S := by
      apply sparse_four
      intro a ha b hb c hc e he nd ab bc ce
      exact marked_no_path free star sep out (sub ha) (sub hb) (sub hc) (sub he)
        nd ab.2 bc.2 ce.2
    change #S * #S ≤ 3*#S + lightCount G B S
    have := splitPairs (G:=G) B S
    omega
  apply le_trans (squareMean B (d G A))
  apply Nat.mul_le_mul_left
  apply le_trans (sum_le_sum each)
  rw [sum_add_distrib,← mul_sum]
  exact Nat.add_le_add_left (lightTotal A B) _

#print axioms Erdos556.Eight.marked_multiplicity

/-! An elementary path bound. A longest simple path through a high-degree
vertex cannot close into a cycle. The first and last vertices therefore
have disjoint shifted sets of neighbours along this path. -/
private def join (G : SimpleGraph V) (p q : List V) : Prop :=
  ∀ x ∈ p.getLast?, ∀ y ∈ q.head?, G.Adj x y

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem rev {l : List V} (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact h.imp (fun _ _ hxy => hxy.symm)

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem close {l : List V} {a b u w : V} {p q : List V}
    (h : l.IsChain G.Adj) (ha : l.head? = some a) (hb : l.getLast? = some b)
    (cut : l = p ++ u :: w :: q) (aw : G.Adj a w) (bu : G.Adj b u) :
    ∃ r : List V, r.Perm l ∧ r.IsChain G.Adj ∧ join G r r := by
  subst l
  obtain ⟨hp,_,hq⟩ := List.isChain_append_cons_cons.mp h
  have lhd : (p ++ [u]).head? = some a := by
    cases p <;> simpa using ha
  have rlast : (w :: q).getLast? = some b := by
    simpa [List.getLast?_append] using hb
  refine ⟨(p ++ [u]) ++ (w :: q).reverse, ?_, ?_, ?_⟩
  · simpa using (List.Perm.refl (p ++ [u])).append (List.reverse_perm (w :: q))
  · apply List.isChain_append.mpr
    refine ⟨hp,rev hq,?_⟩
    rw [List.head?_reverse,rlast,List.getLast?_append]
    simpa using bu.symm
  · unfold join
    rw [List.getLast?_append,List.getLast?_reverse,List.head?_append,lhd]
    simpa using aw.symm

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem rotate_high {l : List V} {x : V} (hx : x ∈ l)
    (h : l.IsChain G.Adj) (j : join G l l) :
    ∃ r : List V, r.Perm l ∧ r.IsChain G.Adj ∧ r.head? = some x := by
  obtain ⟨p,q,eq⟩ := List.mem_iff_append.mp hx
  subst l
  refine ⟨(x :: q) ++ p,List.perm_append_comm,?_,by simp⟩
  obtain ⟨hp,hq,_⟩ := List.isChain_append.mp h
  refine List.isChain_append.mpr ⟨hq,hp,?_⟩
  cases p with
  | nil => simp
  | cons a p =>
    unfold join at j
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at j
    simpa using j

omit [DecidableEq V] in
private theorem noCross {a b : V} {l : List V}
    (hl : l.IsChain (fun u w => ¬ (G.Adj a w ∧ G.Adj b u))) {f t : V}
    (hf : l.head? = some f) (ht : l.getLast? = some t) :
    (l.map (fun x => if G.Adj a x then 1 else 0 : V → ℕ)).sum +
      (l.map (fun x => if G.Adj b x then 1 else 0 : V → ℕ)).sum + 1 ≤
      l.length + (if G.Adj a f then 1 else 0) + (if G.Adj b t then 1 else 0) := by
  induction l generalizing f with
  | nil => simp at hf
  | cons x xs ih =>
    simp at hf; subst f
    cases xs with
    | nil => simp at ht; subst t; simp [Nat.add_comm,Nat.add_assoc]
    | cons y ys =>
      obtain ⟨pair,rest⟩ := List.isChain_cons_cons.mp hl
      have aux := ih rest (f:=y) rfl (by simpa using ht)
      simp only [List.map_cons,List.sum_cons,List.length_cons] at aux ⊢
      by_cases ay : G.Adj a y
      · have bx : ¬ G.Adj b x := fun e => pair ⟨ay,e⟩
        simp only [if_pos ay,if_neg bx] at aux ⊢
        omega
      · simp only [if_neg ay] at aux ⊢
        split_ifs at * <;> omega


private theorem grow {S : Finset V} {x : V} {l : List V} {k : ℕ}
    (md : ∀ a ∈ S, k ≤ d G S a) (big : l.length ≤ 2*k) (large : l.length ≤ d G S x)
    (hx : x ∈ l) (sub : ∀ t ∈ l, t ∈ S) (nd : l.Nodup) (ch : l.IsChain G.Adj) :
    ∃ r : List V, r.length = l.length + 1 ∧ x ∈ r ∧ (∀ t ∈ r, t ∈ S) ∧ r.Nodup ∧
      r.IsChain G.Adj := by
  by_contra missing
  have contain {r : List V} {a : V} (perm : r.Perm l) (chain : r.IsChain G.Adj)
      (start : r.head? = some a) : N G S a ⊆ l.toFinset := by
    intro y hy
    obtain ⟨ys,ay⟩ := mem_filter.mp hy
    by_contra absent
    have yn : y ∉ r := fun yr => absent (List.mem_toFinset.mpr (perm.mem_iff.mp yr))
    apply missing
    refine ⟨y :: r,by simp [perm.length_eq], List.mem_cons_of_mem _ (perm.mem_iff.mpr hx),
      ?_,List.nodup_cons.mpr ⟨yn,perm.nodup_iff.mpr nd⟩,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact ys
      · exact sub _ (perm.mem_iff.mp h)
    · change ([y] ++ r).IsChain G.Adj
      rw [List.isChain_append,start]
      simpa [chain] using ay.symm
  have close_bad : ∀ r : List V, r.Perm l → r.IsChain G.Adj → join G r r → False := by
    intro r rp rc rj
    obtain ⟨u,up,uc,uh⟩ := rotate_high (rp.mem_iff.mpr hx) rc rj
    have t := contain (up.trans rp) uc uh
    have u' : N G S x ⊆ l.toFinset.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨Ne.symm (mem_filter.mp hy).2.ne,t hy⟩
    have h := card_le_card u'
    have e := card_erase_add_one (List.mem_toFinset.mpr hx)
    rw [List.toFinset_card_of_nodup nd] at e
    unfold d at large
    omega
  have ne : l ≠ [] := List.ne_nil_of_mem hx
  let a := l.head ne
  let b := l.getLast ne
  have ha : l.head? = some a := List.head?_eq_some_head ne
  have hb : l.getLast? = some b := List.getLast?_eq_some_getLast ne
  have m (z : V) (hz : z ∈ l) (adj : N G S z ⊆ l.toFinset) :
      k ≤ (l.map (fun t => if G.Adj z t then 1 else 0 : V → ℕ)).sum := by
    rw [← List.sum_toFinset _ nd,← card_filter]
    have ss : N G S z ⊆ l.toFinset.filter (G.Adj z) := fun y hy =>
      mem_filter.mpr ⟨adj hy,(mem_filter.mp hy).2⟩
    exact (md _ (sub z hz)).trans (card_le_card ss)
  have ma := m a (List.head_mem ne) (contain (List.Perm.refl l) ch ha)
  have mb := m b (List.getLast_mem ne)
    (contain (List.reverse_perm l) (rev ch) (by rw [List.head?_reverse,hb]))
  have ux : l.IsChain (fun u w => ¬ (G.Adj a w ∧ G.Adj b u)) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    rintro u w p q cut ⟨aw,bu⟩
    obtain ⟨r,pr,chain,j⟩ := close ch ha hb cut aw bu
    exact close_bad r pr chain j
  have z := noCross ux ha hb
  simp at z
  omega

theorem long_path {S : Finset V} {x : V} {k : ℕ} (hx : x ∈ S)
    (md : ∀ a ∈ S, k ≤ d G S a) (high : 2*k ≤ d G S x) (n : ℕ) (hn : n ≤ 2*k) :
    ∃ l : List V, l.length = n+1 ∧ x ∈ l ∧ (∀ t ∈ l, t ∈ S) ∧ l.Nodup ∧
      l.IsChain G.Adj := by
  induction n with
  | zero => exact ⟨[x],by simp [hx]⟩
  | succ n ih =>
    obtain ⟨l,hl,xl,sub,nd,ch⟩ := ih (by omega)
    obtain ⟨r,hr,rest⟩ := grow md (by omega : l.length ≤ 2*k) (by omega) xl sub nd ch
    exact ⟨r,by omega,rest⟩

theorem path_bound (S : Finset V) (k : ℕ) (pos : 0 < k)
    (h : ∀ l : List V, l.length = 2*k+1 → (∀ t ∈ l, t ∈ S) →
      l.Nodup → l.IsChain G.Adj → False) :
    (∑ x ∈ S, d G S x) ≤ (2*k-1)*#S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases low : ∃ x ∈ S, d G S x < k
    · obtain ⟨x,hx,lo⟩ := low
      apply peel hx (by omega)
      apply ih _ (erase_ssubset hx)
      exact fun l hl sub => h l hl (fun t ht => mem_of_mem_erase (sub _ ht))
    push Not at low
    apply le_trans _ (show (∑ _ ∈ S, (2*k-1)) ≤ (2*k-1)*#S by simp [Nat.mul_comm])
    apply sum_le_sum
    intro x hx
    by_contra! big
    obtain ⟨l,hl,_,sub,nd,ch⟩ := long_path hx low (by omega) (2*k) le_rfl
    exact h l hl sub nd ch


omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem no_seven {A : Finset V} {v : V}
    (free : ¬ cycleGraph 8 ⊑ G) (star : ∀ x ∈ A, G.Adj v x)
    (l : List V) (len : l.length = 7) (sub : ∀ t ∈ l, t ∈ A)
    (nd : l.Nodup) (ch : l.IsChain G.Adj) : False := by
  have vn : v ∉ l := fun h => (star _ (sub _ h)).ne rfl
  have nd' := List.nodup_cons.mpr ⟨vn,nd⟩
  rcases l with _ | ⟨a,l⟩
  · simp at len
  rcases l with _ | ⟨b,l⟩
  · simp at len
  rcases l with _ | ⟨c,l⟩
  · simp at len
  rcases l with _ | ⟨e,l⟩
  · simp at len
  rcases l with _ | ⟨f,l⟩
  · simp at len
  rcases l with _ | ⟨g,l⟩
  · simp at len
  rcases l with _ | ⟨i,l⟩
  · simp at len
  simp at len
  subst l
  simp only [List.isChain_cons_cons] at ch
  obtain ⟨ab,bc,ce,ef,fg,gi,_⟩ := ch
  exact free (cycle_eight nd' (star a (sub a (by simp))) ab bc ce ef fg gi
    (star i (sub i (by simp))).symm)

private theorem arith {D b E : ℕ} (lo : 33 ≤ D) (sz : b < 5*D)
    (he : D*D ≤ 6*D + E) (hc : E*E ≤ b*(3*E + D*(D-1)*2)) : False := by
  have dd : D ≤ D*D := by
    simpa using Nat.mul_le_mul_left D (show 1 ≤ D by omega)
  have zz : D*(D-1) + D = D*D := by rw [Nat.mul_sub,Nat.mul_one];omega
  have hc' : E*E + b*(D*2) ≤ b*(3*E + D*D*2) := by
    rw [show 3*E + D*D*2 = 3*E + D*(D-1)*2 + D*2 by omega,Nat.mul_add]
    exact Nat.add_le_add_right hc _
  have h1 := (Rat.natCast_le_natCast).mpr lo
  have h2 := (Rat.natCast_lt_natCast).mpr sz
  have h3 := (Rat.natCast_le_natCast).mpr he
  have h4 := (Rat.natCast_le_natCast).mpr hc'
  simp only [Rat.natCast_mul, Rat.natCast_add] at h1 h2 h3 h4
  apply EvenLarge.marked_contradiction D b E
  · exact h1
  · exact h2
  · change (D : Rat)*D ≤ 6*D+E at h3
    grind
  · change (E : Rat)*E + b*(D*2) ≤ b*(3*E+D*D*2) at h4
    grind

theorem seed {S : Finset V} {v : V} (hv : v ∈ S) (lo : 33 ≤ d G S v)
    (md : ∀ x ∈ S, d G S v ≤ d G S x) (sz : #S ≤ 6*d G S v) :
    cycleGraph 8 ⊑ G := by
  by_contra free
  let A := N G S v
  let B := S  \ insert v A
  have sub : A ⊆ S := filter_subset _ _
  have star : ∀ a ∈ A, G.Adj v a := fun a ha => (mem_filter.mp ha).2
  have vn : v ∉ A := fun h => (star _ h).ne rfl
  have sj : insert v A ⊆ S := insert_subset hv sub
  have dj : Disjoint (insert v A) B := disjoint_sdiff
  have ss : Disjoint A B := dj.mono_left (subset_insert ..)
  have out : v ∉ B := Finset.disjoint_left.mp dj (mem_insert_self ..)
  have m := marked_multiplicity free star ss out
  have b : #B < 5*#A := by
    have zz : #B + #(insert v A) = #S := card_sdiff_add_card_eq_card sj
    rw [card_insert_of_notMem vn] at zz
    change #S ≤ 6*#A at sz
    omega
  apply arith lo b _ m
  have pa : (∑ x ∈ A, d G A x) ≤ 5*#A :=
    path_bound A 3 (by decide) (no_seven free star)
  have eq (x : V) (hx : x ∈ A) : d G S x = 1 + d G A x + d G B x := by
    have un : insert v A ∪ B = S := union_sdiff_of_subset sj
    conv => lhs; rw [← un]
    unfold d N
    rw [filter_union,card_union_of_disjoint (dj.mono (filter_subset ..) (filter_subset ..))]
    rw [filter_insert]
    have nv : v ∉ A.filter (G.Adj x) := fun h => vn (mem_filter.mp h).1
    simp [nv,(star _ hx).symm,Nat.add_comm]
  have tot := sum_le_sum (s:=A) (fun x hx => md x (sub hx))
  have cross : (∑ x ∈ A, d G B x) = ∑ y ∈ B, d G A y := by
    simpa only [Six.d,Finset.sum_const_nat,Nat.mul_one] using
      Six.sum_cross_weighted G A B (fun _ => 1)
  rw [sum_const_nat (m:=d G S v) (by intros; rfl),sum_congr rfl eq,
    sum_add_distrib,sum_add_distrib,cross] at tot
  change #A * #A ≤ (∑ _ ∈ A, 1) + _ + _ at tot
  change #A * #A ≤ 6*#A + _
  simp only [sum_const_nat,Nat.mul_one] at tot
  omega

#print axioms Erdos556.Eight.path_bound
#print axioms Erdos556.Eight.seed
end Erdos556.Eight
