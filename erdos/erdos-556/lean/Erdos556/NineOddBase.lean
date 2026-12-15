import Erdos556.NineLayerTables
import Erdos556.OddBip

/-! Supplement H, base of the nested odd-cycle induction.  The graph
is not assumed to be triangle-free.  A pair of disjoint exits to a
triangle first gives an odd cycle of order at least five. -/
namespace Erdos556.Nine.Gap

open Finset SimpleGraph Six Levels OddBlock OddLinkage

namespace Thin
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n : Nat}

structure Ring (G : SimpleGraph V) (S : Finset V) (v : Fin n → V) : Prop where
  large : 11 ≤ n
  odd : n%2 = 1
  inj : Function.Injective v
  mem : ∀ i, v i ∈ S
  step : ∀ i, G.Adj (v i) (v (next i))
  least : ∀ m : Nat, 5 ≤ m → m%2=1 → m < n → ¬ Occurs G S m

section Cyclic
variable [NeZero n] {v : Fin n → V} {i j : Fin n} {x : V}

def rot (i : Fin n) (k : Nat) := i + Fin.ofNat n k

@[simp] theorem rot_zero (i : Fin n) : rot i 0=i := by simp [rot]
@[simp] theorem rot_period (i : Fin n) : rot i n=i := by
  simp [rot]

theorem rot_sum (i : Fin n) (a b : Nat) : rot (rot i a) b=rot i (a+b) := by
  unfold rot
  rw [add_assoc,EvenCore.ofAdd]

theorem rot_distinct (i : Fin n) {a b : Nat} (ha : a<n) (hb : b<n)
    (eq : rot i a=rot i b) : a=b := by
  have e := congrArg Fin.val (add_left_cancel eq)
  simpa [Fin.val_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using e

theorem reverse_rot {h : Nat} (le : h≤n) (eq : rot i h=j) : rot j (n-h)=i := by
  rw [←eq,rot_sum,Nat.add_sub_of_le le,rot_period]

theorem dist (ne : i ≠ j) : ∃ h : Nat, 0<h ∧ h<n ∧ rot i h=j := by
  have e : i.val ≠ j.val := fun h => ne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne e with lt|lt
  · exact ⟨j.val-i.val,by omega,by omega,OddLong.move (by omega) (Or.inl (by omega))⟩
  exact ⟨j.val+n-i.val,by omega,by omega,OddLong.move (by omega) (Or.inr (by omega))⟩

namespace Ring
variable (r : Ring G S v)
include r

theorem stepRot (i : Fin n) (k : Nat) :
    G.Adj (v (rot i k)) (v (rot i (k+1))) := by
  have h := r.large
  have q := r.step (rot i k)
  rw [next_eq_add_one (by omega)] at q
  unfold rot at *
  rwa [add_assoc,←EvenCore.ofSucc (by omega)] at q

theorem chord {h : Nat} (hi : h<n) (eq : rot i h=j) (edge : G.Adj (v i) (v j)) :
    Occurs G S (h+1) := by
  refine occurs_nat G (w:=fun k => v (rot i k)) (fun _ _ => r.mem _) ?_
    (fun k _ => r.stepRot i k) ?_
  · exact fun a b ha hb e => rot_distinct i (by omega) (by omega) (r.inj e)
  simpa only [Nat.add_sub_cancel,rot_zero,eq] using
    (show G.Adj (v (rot i (h+1-1))) (v (rot i 0)) by
      rw [Nat.add_sub_cancel,eq,rot_zero];exact edge.symm)

theorem outside {h : Nat} (hi : h<n) (eq : rot i h=j)
    (m : x ∈ S) (away : ∀ i, x ≠ v i) (a : G.Adj x (v i)) (b : G.Adj x (v j)) :
    Occurs G S (h+2) := by
  let f := fun k => if k=0 then x else v (rot i (k-1))
  refine occurs_nat G (w:=f) ?_ ?_ ?_ ?_
  · intro k _;unfold f;split
    · exact m
    exact r.mem _
  · intro p q hp hq e
    unfold f at e
    split_ifs at e
    · omega
    · exact False.elim (away _ e)
    · exact False.elim (away _ e.symm)
    have := rot_distinct i (a:=p-1) (b:=q-1) (by omega) (by omega) (r.inj e)
    omega
  · intro k _
    by_cases z : k=0
    · subst k;simpa [f] using a
    have t := r.stepRot i (k-1)
    rw [Nat.sub_add_cancel (by omega : 1≤k)] at t
    simpa [f,z] using t
  simpa [f,eq] using (show G.Adj (v (rot i h)) x from eq.symm ▸ b.symm)

/-- A chord and a pair of contacts both constrain circular distance to
at most two, but use opposite parities of the arc. -/
theorem near (ne : i ≠ j)
    (rel : G.Adj (v i) (v j) ∨
      ∃ x ∈ S, (∀ k, x ≠ v k) ∧ G.Adj x (v i) ∧ G.Adj x (v j)) :
    rot i 1=j ∨ rot i 2=j ∨ rot j 1=i ∨ rot j 2=i := by
  have l := r.large
  have p := r.odd
  obtain ⟨h,lo,hi,eq⟩ := dist ne
  have rev := reverse_rot hi.le eq
  by_cases low : h≤2
  · rcases (show h=1 ∨ h=2 by omega) with e|e <;> rw [e] at eq <;> tauto
  by_cases high : n-h≤2
  · rcases (show n-h=1 ∨ n-h=2 by omega) with e|e <;> rw [e] at rev <;> tauto
  exfalso
  rcases rel with e|⟨x,m,a,e,f⟩
  · by_cases t : h%2=0
    · exact r.least _ (by omega) (by omega) (by omega) (r.chord hi eq e)
    exact r.least _ (by omega) (by omega) (by omega) (r.chord (by omega) rev e.symm)
  by_cases t : h%2=1
  · exact r.least _ (by omega) (by omega) (by omega) (r.outside hi eq m a e f)
  exact r.least _ (by omega) (by omega) (by omega) (r.outside (by omega) rev m a f e)

theorem consecutive (ne : i ≠ j)
    (a : G.Adj (v i) (v (rot i 2))) (b : G.Adj (v j) (v (rot j 2))) :
    rot i 1=j ∨ rot j 1=i := by
  obtain ⟨h,lo,hi,eq⟩ := dist ne
  by_cases left : h=1
  · exact Or.inl (left ▸ eq)
  by_cases right : n-h=1
  · exact Or.inr (right ▸ reverse_rot hi.le eq)
  have l := r.large
  have o := r.odd
  let t := fun k : Nat => if k < h-2+1 then k+2 else k+3
  have inb (k) (hk : k<n-2) : t k ≤ n := by unfold t;split <;> omega
  have endp : t (n-2-1)=n := by unfold t;split <;> omega
  have st : t 0=2 := by simp [t]
  have skip := r.stepRot i
  have lifted {p q} (hp : p<n-2) (hq : q<n-2)
      (e : v (rot i (t p))=v (rot i (t q))) : p=q := by
    have k := congrArg Fin.val (add_left_cancel (r.inj e))
    rw [Fin.val_ofNat,Fin.val_ofNat] at k
    have aa := inb p hp
    have bb := inb q hq
    have mod (a) (ha : a≤n) : a%n=if a=n then 0 else a := by
      split
      · subst a;exact Nat.mod_self _
      exact Nat.mod_eq_of_lt (by omega)
    rw [mod _ aa,mod _ bb] at k
    unfold t at k;split_ifs at k <;> omega
  exfalso
  apply r.least (n-2) (by omega) (by omega) (by omega)
  refine occurs_nat G (w:=fun k => v (rot i (t k))) (fun _ _ => r.mem _)
    (fun _ _ p q e => lifted p q e) ?_ ?_
  · intro k hk
    by_cases cross : k=h-2
    · rw [show t k=h by unfold t;split <;> omega,
        show t (k+1)=h+2 by unfold t;split <;> omega,←rot_sum,eq]
      exact b
    rw [show t (k+1)=t k+1 by unfold t;split_ifs <;> omega]
    exact skip _
  rw [endp,st,rot_period]
  exact a

omit r in
private theorem thin_pair {A : Finset (Fin n)} {a b : Nat}
    (p : ∀ y ∈ A, rot i a=y ∨ rot y b=i)
    (q : ∀ y ∈ A, ∀ z ∈ A, rot y (b+a) ≠ z) : #A ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  rcases p y hy with e|e <;> rcases p z hz with f|f
  · exact e.symm.trans f
  · exact False.elim (q z hz y hy (by rw [←rot_sum,f,e]))
  · exact False.elim (q y hy z hz (by rw [←rot_sum,e,f]))
  exact add_right_cancel (e.trans f.symm)

theorem touches [DecidableEq V] [DecidableRel G.Adj] (m : x ∈ S)
    (away : ∀ k, x ≠ v k) : d G (univ.image v) x ≤ 3 := by
  let A := univ.filter fun i => G.Adj x (v i)
  have e : N G (univ.image v) x ⊆ A.image v := by
    intro y my
    obtain ⟨s,p⟩ := mem_filter.mp my
    obtain ⟨i,_,rfl⟩ := mem_image.mp s
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,p⟩,rfl⟩
  apply ((card_le_card e).trans card_image_le).trans
  have l := r.large
  have no (i) (mi : i ∈ A) (j) (mj : j ∈ A) (f : rot i 3=j) : False :=
    r.least 5 (by decide) (by decide) (by omega) (r.outside (by omega) f m away
      (mem_filter.mp mi).2 (mem_filter.mp mj).2)
  by_cases empty : A=∅
  · simp [empty]
  obtain ⟨i,mi⟩ := nonempty_iff_ne_empty.mpr empty
  let B := A.filter fun j => rot i 1=j ∨ rot j 2=i
  let C := A.filter fun j => rot i 2=j ∨ rot j 1=i
  have sb : B ⊆ A := filter_subset ..
  have sc : C ⊆ A := filter_subset ..
  have b : #B ≤ 1 := thin_pair (i:=i) (a:=1) (b:=2) (fun _ h => (mem_filter.mp h).2)
    (fun _ h _ k => no _ (sb h) _ (sb k))
  have c : #C ≤ 1 := thin_pair (i:=i) (a:=2) (b:=1) (fun _ h => (mem_filter.mp h).2)
    (fun _ h _ k => no _ (sc h) _ (sc k))
  have sub : A.erase i ⊆ B ∪ C := by
    intro j mj
    obtain ⟨ne,h⟩ := mem_erase.mp mj
    have p := r.near ne.symm (Or.inr ⟨x,m,away,(mem_filter.mp mi).2,(mem_filter.mp h).2⟩)
    simp only [B,C,mem_union,mem_filter]
    change (j ∈ A ∧ _) ∨ (j ∈ A ∧ _)
    tauto
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_erase_add_one mi
  omega

theorem chords [DecidableRel G.Adj] :
    #(univ.filter fun i => G.Adj (v i) (v (rot i 2))) ≤ 2 := by
  let K := univ.filter fun i => G.Adj (v i) (v (rot i 2))
  change #K ≤ 2
  by_cases empty : K=∅
  · simp [empty]
  obtain ⟨i,mi⟩ := nonempty_iff_ne_empty.mpr empty
  have l := r.large
  have adj (j k) (mj : j ∈ K) (mk : k ∈ K) (ne : j≠k) :=
    r.consecutive ne (mem_filter.mp mj).2 (mem_filter.mp mk).2
  have b : #(K.erase i) ≤ 1 := by
    apply thin_pair (i:=i) (a:=1) (b:=1)
    · exact fun j mj => adj i j mi (mem_erase.mp mj).2 (mem_erase.mp mj).1.symm
    intro j mj k mk e
    have ne : j ≠ k := by
      intro f
      have := rot_distinct j (a:=2) (b:=0) (by omega) (by omega) (by rw [e,rot_zero,f])
      omega
    rcases adj j k (mem_erase.mp mj).2 (mem_erase.mp mk).2 ne with a|a
    · have := rot_distinct j (a:=1) (b:=2) (by omega) (by omega) (a.trans e.symm)
      omega
    have f : rot j 3=rot j 0 := by
      rw [show (3:Nat)=1+1+1 from rfl,←rot_sum,e,a,rot_zero]
    have := rot_distinct j (by omega) (by omega) f
    omega
  have := card_erase_add_one mi
  omega

theorem edgesCap [DecidableEq V] [DecidableRel G.Adj] : edges G (univ.image v) ≤ n+2 := by
  let D := fun i j => if rot i 1=j ∨ (rot i 2=j ∧ G.Adj (v i) (v (rot i 2))) then 1 else (0:Nat)
  have vertex (i) : (∑ j, D i j) ≤ 1+if G.Adj (v i) (v (rot i 2)) then 1 else 0 := by
    unfold D
    rw [sum_boole,Nat.cast_id]
    split
    · refine le_trans (card_le_card (t:={rot i 1,rot i 2}) ?_) (card_le_two)
      intro j mj
      rcases (mem_filter.mp mj).2 with e|⟨e,_⟩ <;> simp [e]
    rename_i no
    apply card_le_one.mpr
    intro j mj k mk
    have eq {t} (e : rot i 1=t ∨ rot i 2=t ∧ G.Adj (v i) (v (rot i 2))) : rot i 1=t :=
      e.resolve_right fun h => no h.2
    exact (eq (mem_filter.mp mj).2).symm.trans (eq (mem_filter.mp mk).2)
  have cost := sum_le_sum (s:=univ) fun i _ => vertex i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_one,
    sum_boole,Nat.cast_id] at cost
  have q : (∑ i, d G (univ.image v) (v i)) ≤ ∑ i, ∑ j, (D i j+D j i) := by
    apply sum_le_sum
    intro i _
    unfold d N
    rw [card_filter,sum_image r.inj.injOn]
    apply sum_le_sum
    intro j _
    by_cases e : G.Adj (v i) (v j)
    · have ne : i ≠ j := fun h => e.ne (congrArg v h)
      have ne' := r.near ne (Or.inl e)
      simp only [if_pos e]
      unfold D
      rcases ne' with a|a|a|a
      · rw [if_pos (Or.inl a)];omega
      · rw [if_pos (Or.inr ⟨a,by rwa [a]⟩)];omega
      · rw [if_pos (Or.inl a : rot j 1=i ∨ _ )];omega
      rw [if_pos (Or.inr ⟨a,by rw [a];exact e.symm⟩ : rot j 1=i ∨ _ )];omega
    rw [if_neg e];omega
  rw [←sum_image r.inj.injOn,hand] at q
  simp only [sum_add_distrib] at q
  have eq : (∑ i, ∑ j, D j i) = ∑ i, ∑ j, D i j := sum_comm
  rw [eq] at q
  have := r.chords
  omega

end Ring
end Cyclic

variable [DecidableEq V] [DecidableRel G.Adj]

theorem triangleEar (nc : NoCut G S) (tri : Occurs G S 3) (big : 9 ≤ #S)
    (high : ∀ x ∈ S, 5 ≤ d G S x) :
    ∃ l, 5 ≤ l ∧ l%2=1 ∧ Occurs G S l := by
  obtain ⟨v,vi,vs,va⟩ := tri
  let C := univ.image v
  have sub : C ⊆ S := by
    intro y my;obtain ⟨i,_,rfl⟩ := mem_image.mp my;exact vs _
  have card : #C=3 := by unfold C;rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin]
  have full (i j : Fin 3) (ne : i≠j) : G.Adj (v i) (v j) := by
    have dich : ∀ a b : Fin 3, a ≠ b → next a=b ∨ next b=a := by decide
    rcases dich i j ne with e|e
    · rw [←e];exact va _
    rw [←e];exact (va _).symm
  obtain ⟨x,xs,xo⟩ := exists_mem_notMem_of_card_lt_card (show #C < #S by omega)
  obtain ⟨y,hy,yo⟩ := exists_mem_notMem_of_card_lt_card
    (show #C < #(N G S x) from card.trans_lt (lt_of_lt_of_le (by decide) (high x xs)))
  obtain ⟨ys,xy⟩ := mem_filter.mp hy
  obtain ⟨a,b,ea,eb,ds⟩ := two G nc sub (by omega) x y xs ys xy.ne
  have ha : a ≠ [] := by intro e;have := ea.head;simp [e] at this
  have hb : b ≠ [] := by intro e;have := eb.head;simp [e] at this
  obtain ⟨j,_,ja⟩ := mem_image.mp (ea.stop _ (List.getLast?_eq_getLast_of_ne_nil ha))
  obtain ⟨i,_,ib⟩ := mem_image.mp (eb.stop _ (List.getLast?_eq_getLast_of_ne_nil hb))
  have al : a.getLast? = some (v j) := by rw [ja,List.getLast?_eq_getLast_of_ne_nil ha]
  have bl : b.getLast? = some (v i) := by rw [ib,List.getLast?_eq_getLast_of_ne_nil hb]
  have ij : i ≠ j := by
    intro e
    exact List.disjoint_left.mp ds (List.mem_of_mem_getLast? al)
      (List.mem_of_mem_getLast? (e ▸ bl))
  let P := a.reverse ++ b
  have hd : P.head?=some (v j) := by rw [show P=a.reverse ++ b from rfl,
    List.head?_append,List.head?_reverse,al];rfl
  have tl : P.getLast?=some (v i) := by
    unfold P;rw [List.getLast?_append,bl];rfl
  have ch : P.IsChain G.Adj := by
    apply (List.isChain_reverse.mpr (ea.chain.imp fun _ _ e => e.symm)).append eb.chain
    rw [List.getLast?_reverse,ea.head,eb.head]
    simpa
  have nd : P.Nodup := (List.nodup_reverse.mpr ea.nd).append eb.nd
    (List.disjoint_left.mpr fun _ m => List.disjoint_left.mp ds (List.mem_reverse.mp m))
  have inside (z) (m : z ∈ P) : z ∈ S := by
    rcases List.mem_append.mp m with u|u
    · exact ea.inside _ (List.mem_reverse.mp u)
    exact eb.inside _ u
  have len : 4 ≤ P.length := by
    have size {u} {A : List V} (p : Exit G S C u A) (o : u ∉ C) : 2 ≤ A.length := by
      obtain ⟨L,h⟩ := List.head?_eq_some_iff.mp p.head
      have last := p.stop
      rw [h] at last ⊢
      cases L with
      | nil => exact False.elim (o (last u rfl))
      | cons => simp
    rw [show P=a.reverse ++ b from rfl,List.length_append,List.length_reverse]
    exact Nat.add_le_add (size ea xo) (size eb yo)
  by_cases odd : P.length%2=1
  · exact ⟨_,by omega,odd,OddBip.close G nd ch inside hd tl (full _ _ ij.symm)⟩
  obtain ⟨k,_,m⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,j} : Finset (Fin 3)) < #(univ : Finset (Fin 3)) by
      rw [card_univ,Fintype.card_fin]; exact lt_of_le_of_lt card_le_two (by decide))
  simp only [mem_insert,mem_singleton,not_or] at m
  have away : v k ∉ P := by
    intro e
    have kC : v k ∈ C := mem_image_of_mem _ (mem_univ k)
    rcases List.mem_append.mp e with a|b
    · exact m.2 (vi (Option.some.inj
        ((ea.interior _ (List.mem_reverse.mp a) kC).symm.trans al)))
    exact m.1 (vi (Option.some.inj ((eb.interior _ b kC).symm.trans bl)))
  have close := OddBip.close G (P:=v k::P) (List.nodup_cons.mpr ⟨away,nd⟩)
    (List.isChain_cons.mpr ⟨by rw [hd];simpa using full _ _ m.2,ch⟩)
    (fun z mz => by rcases List.mem_cons.mp mz with rfl|h;exact vs _;exact inside _ h)
    rfl (by rw [List.getLast?_cons,tl];rfl) (full _ _ m.1)
  exact ⟨_,by rw [List.length_cons];omega,by rw [List.length_cons];omega,close⟩

omit [DecidableEq V] in
theorem strictCard {A B : Finset V} (sub : A ⊆ B) (lt : #A < #B) : A ⊂ B :=
  ⟨sub,fun back => Nat.not_le.mpr lt (card_le_card back)⟩

theorem cutSplit (cut : ¬ NoCut G S) :
    ∃ A B : Finset V, A ⊂ S ∧ B ⊂ S ∧ #A+#B=#S+1 ∧ edges G S=edges G A+edges G B := by
  unfold NoCut at cut
  push Not at cut
  obtain ⟨z,zs,A,B,na,nb,dis,eq,no⟩ := cut
  have za : z ∉ A := by intro e; have h := mem_union_left B e;rw [eq] at h;simp at h
  have zb : z ∉ B := by intro e; have h := mem_union_right A e;rw [eq] at h;simp at h
  have sa := card_insert_of_notMem za
  have sb := card_insert_of_notMem zb
  have ah := card_pos.mpr na
  have bh := card_pos.mpr nb
  have sz := congrArg Finset.card eq
  rw [card_union_of_disjoint dis,card_erase_of_mem zs] at sz
  have sn := card_pos.mpr ⟨_,zs⟩
  have u : A ⊆ S := by
    intro a ha
    have m := mem_union_left B ha
    rw [eq] at m;exact (mem_erase.mp m).2
  have v : B ⊆ S := by
    intro b hb
    have m := mem_union_right A hb
    rw [eq] at m;exact (mem_erase.mp m).2
  refine ⟨insert z A,insert z B,Thin.strictCard (insert_subset zs u) (by omega),
    Thin.strictCard (insert_subset zs v) (by omega),by omega,?_⟩
  have e : S \ A=insert z B := by
    ext y
    by_cases yz : y=z
    · subst y;simp [zs,za]
    have t : y ∈ A ∪ B ↔ y ∈ S := by rw [eq];simp [yz]
    simp only [mem_sdiff,mem_insert,yz,false_or]
    exact ⟨fun h => (mem_union.mp (t.mpr h.1)).resolve_left h.2,
      fun h => ⟨v h,disjoint_right.mp dis h⟩⟩
  have f : insert z A \ A={z} := by ext y;simp;grind
  have same : (∑ a ∈ A, d G (insert z B) a) = ∑ a ∈ A, d G {z} a := by
    apply sum_congr rfl
    intro a ha
    unfold d
    congr 1
    ext b
    simp only [N,mem_filter,mem_insert,mem_singleton]
    exact ⟨fun h => ⟨h.1.resolve_right (fun k => no a ha b k h.2),h.2⟩,
      fun h => ⟨Or.inl h.1,h.2⟩⟩
  have zero : edges G {z} = 0 := by simpa [pairs] using bound_edges G {z}
  rw [split_edges G u,e,same,split_edges G (subset_insert z A),f,zero]
  omega

theorem thinCycle (odd : OddIn G S) (nc : NoCut G S) (big : 9 ≤ #S)
    (high : ∀ x ∈ S, 5 ≤ d G S x)
    (five : ¬Occurs G S 5) (seven : ¬Occurs G S 7) (nine : ¬Occurs G S 9) :
    ∃ C ⊆ S, 11 ≤ #C ∧ edges G S ≤ edges G (S \ C)+(#C+2)+3*(#S-#C) := by
  classical
  have existsOdd : ∃ l, 5 ≤ l ∧ l%2=1 ∧ Occurs G S l := by
    obtain ⟨l,k,p,h⟩ := odd
    by_cases e : l=3
    · exact triangleEar nc (e ▸ h) big high
    exact ⟨l,by omega,p,h⟩
  let n := Nat.find existsOdd
  obtain ⟨lo,par,cyc⟩ : 5 ≤ n ∧ n%2=1 ∧ Occurs G S n := Nat.find_spec existsOdd
  have large : 11 ≤ n := by
    have a : n ≠ 5 := fun e => five (e ▸ cyc)
    have b : n ≠ 7 := fun e => seven (e ▸ cyc)
    have c : n ≠ 9 := fun e => nine (e ▸ cyc)
    omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨v,inj,mem,step⟩ := cyc
  have r : Ring G S v := ⟨large,par,inj,mem,step,fun _ a b lt occ =>
    Nat.find_min existsOdd lt ⟨a,b,occ⟩⟩
  let C := univ.image v
  have sub : C ⊆ S := by
    intro y my;obtain ⟨i,_,rfl⟩ := mem_image.mp my;exact mem _
  have card : #C=n := by unfold C;rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  refine ⟨C,sub,by omega,?_⟩
  have bound : edges G C ≤ n+2 := r.edgesCap
  have cross : (∑ x ∈ S \ C, d G C x) ≤ 3*(#S-#C) := by
    rw [←card_sdiff_of_subset sub,Nat.mul_comm,←Nat.nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun x mx => r.touches (mem_sdiff.mp mx).1 ?_
    intro i e
    exact (mem_sdiff.mp mx).2 (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
  have decomp := split_edges G (show S \ C ⊆ S from sdiff_subset)
  rw [sdiff_sdiff_self_left,inter_eq_right.mpr sub] at decomp
  omega

end Thin

theorem baseBound {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (small : #S ≤ 33)
    (five : ¬Occurs G S 5) (seven : ¬Occurs G S 7) (nine : ¬Occurs G S 9)
    (bip : ∀ T ⊆ S, ¬OddIn G T → edges G T ≤ 4*#T) : edges G S ≤ base #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have table := Levels.extract baseTable small
    unfold baseTest at table
    by_cases short : #S < 9
    · rw [if_pos short,decide_eq_true_eq] at table
      exact (bound_edges G S).trans table
    rw [if_neg short] at table
    simp only [Bool.and_eq_true,decide_eq_true_eq] at table
    obtain ⟨⟨⟨del,cap⟩,split⟩,thin⟩ := table
    have sub (T : Finset V) (ts : T ⊂ S) : edges G T ≤ base #T := by
      have le := (card_lt_card ts).le.trans small
      have mono (m) (o : Occurs G T m) : Occurs G S m := by
        obtain ⟨v,i,a,e⟩ := o; exact ⟨v,i,fun j => ts.1 (a j),e⟩
      exact ih T ts le (fun e => five (mono _ e)) (fun e => seven (mono _ e))
        (fun e => nine (mono _ e)) (fun U h => bip U (h.trans ts.1))
    by_cases odd : OddIn G S
    case neg =>
      have a := OddBlock.mantel G odd
      exact le_trans (le_min (by omega) (bip S (Subset.refl _) odd)) cap
    by_cases high : ∀ x ∈ S, 5 ≤ d G S x
    case neg =>
      push Not at high
      obtain ⟨x,hx,low⟩ := high
      have e := split_edges G (singleton_subset_iff.mpr hx)
      have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
      have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
      rw [sdiff_singleton_eq_erase,one,sum_singleton] at e
      have s := sub _ (erase_ssubset hx)
      rw [card_erase_of_mem hx] at s
      omega
    by_cases nc : NoCut G S
    case neg =>
      obtain ⟨A,B,a,b,s,e⟩ := Thin.cutSplit nc
      have x := card_lt_card a
      have y := card_lt_card b
      have w := Levels.extract split (show #A ≤ #S-1 by omega)
      rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,
        show #S+1-#A=#B by omega] at w
      have u := sub _ a
      have v := sub _ b
      omega
    obtain ⟨C,cs,lo,pr⟩ := Thin.thinCycle odd nc (by omega) high five seven nine
    have w := Levels.extract thin (card_le_card cs)
    rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at w
    have u := sub (S \ C) (Thin.strictCard sdiff_subset
      (by rw [card_sdiff_of_subset cs];omega))
    rw [card_sdiff_of_subset cs] at u
    omega

end Erdos556.Nine.Gap
#print axioms Erdos556.Nine.Gap.Thin.Ring.edgesCap
#print axioms Erdos556.Nine.Gap.Thin.triangleEar
#print axioms Erdos556.Nine.Gap.baseBound
