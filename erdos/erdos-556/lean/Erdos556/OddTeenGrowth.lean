import Erdos556.OddTeenRound
import Erdos556.OddLower
import Erdos556.OddSmallRange

/-! Quantitative growth of a nonempty optimal bipartite strict core.
All layers are constructed globally and then restricted to the host.
In the high regime we charge the first residual by adaptive peeling;
in the low regime we use the local 4k edge bound and one further
layer. -/
namespace Erdos556.OddTeenGrowth
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddLower OddBlock

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {A B C H : Finset V} {k m : ℕ}

/-- The first exceptional layer pays for the only possible additional
contacts into the preceding layer. -/
private theorem step (ba : B ⊆ A) (ac : A ⊆ C) (ch : C ⊆ H)
    (first : ∀ x ∈ H \ A, d G B x ≤ 1) (second : ∀ x ∈ H \ C, d G A x ≤ 1) :
    edges G H ≤ edges G A + edges G (H \ A) + #(H \ A) + #(A \ B)*#(C \ A) := by
  have ah := ac.trans ch
  have sub : C \ A ⊆ H \ A := sdiff_subset_sdiff ch Subset.rfl
  have eq : H \ (H \ A) = A := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => of_not_not fun no => h.2 ⟨h.1,no⟩,fun hx => ⟨ah hx,fun h => h.2 hx⟩⟩
  have b := split_edges G (show H \ A ⊆ H from sdiff_subset)
  rw [eq] at b
  have cap : (∑ x ∈ H \ A, d G A x) ≤
      ∑ x ∈ H \ A, (1+(if x ∈ C \ A then #(A \ B) else 0)) := by
    refine sum_le_sum fun x hx => ?_
    split
    · rw [split_d G ba]
      exact Nat.add_le_add (first x hx) (card_le_card (filter_subset ..))
    · next no =>
      obtain ⟨hm,out⟩ := mem_sdiff.mp hx
      exact second x (mem_sdiff.mpr ⟨hm,fun h => no (mem_sdiff.mpr ⟨h,out⟩)⟩)
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,Nat.mul_comm #(C \ A)] at cap
  omega

private theorem layer (ba : B ⊆ A) (ac : A ⊆ C)
    (first : ∀ x ∈ C \ A, d G B x ≤ 1) :
    edges G C ≤ edges G A + pairs #(C \ A) + #(C \ A)*(1+#(A \ B)) := by
  have eq : C \ (C \ A) = A := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => of_not_not fun no => h.2 ⟨h.1,no⟩,fun hx => ⟨ac hx,fun h => h.2 hx⟩⟩
  have b := split_edges G (show C \ A ⊆ C from sdiff_subset)
  rw [eq] at b
  have cap : (∑ x ∈ C \ A, d G A x) ≤ ∑ _ ∈ C \ A, (1+#(A \ B)) := by
    refine sum_le_sum fun x hx => ?_
    rw [split_d G ba]
    exact Nat.add_le_add (first x hx) (card_le_card (filter_subset ..))
  rw [sum_const,smul_eq_mul] at cap
  have := bound_edges G (C \ A)
  omega

private theorem price {u M : ℕ} (hu : u ≤ M) (hm : 2*k ≤ M) (hk : 10 ≤ k) :
    min (pairs u + peelCost (2*k)) (pairs (2*k) + peelCost u) + (k-1)*M ≤
      pairs (2*k) + peelCost M + (k-1)*u := by
  have mono {n : ℕ} (lo : 2*k ≤ n) (hi : n ≤ M) :
      peelCost n + (k-1)*M ≤ peelCost M + (k-1)*n := by
    clear hu hm
    induction M, hi using Nat.le_induction with
    | base => omega
    | succ m le ih =>
      rw [peelCost,Nat.mul_add,Nat.mul_one]
      omega
  by_cases big : 2*k ≤ u
  · have := mono big hu
    omega
  have a := mono le_rfl hm
  have t : pairs u + (k-1)*(2*k) ≤ pairs (2*k) + (k-1)*u := by
    have p := Nat.mul_le_mul_left u (show u-1 ≤ 2*k-1 by omega)
    have e : u*(2*k-1) + u = 2*((k-1)*u)+2*u := by
      rw [show 2*k-1 = 2*(k-1)+1 by omega];grind
    have q : 2*k*(2*k-1) = 2*((k-1)*(2*k)) + 2*k := by
      rw [show 2*k-1 = 2*(k-1)+1 by omega];grind
    unfold pairs
    omega
  omega

variable {c : Coloring m} {g : Color}

private theorem peel (hk : 10 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1))
    {U : Finset (Vertex m)} {M : ℕ} (hu : #U ≤ M) (hm : 2*k ≤ M) :
    edges (c.colourGraph g) U + peelCost (2*k) + (k-1)*M ≤
      pairs (2*k) + peelCost M + (k-1)*#U := by
  let G := c.colourGraph g
  obtain ⟨D,_,dense,pay⟩ := adaptive G U
  have cap : #D ≤ 2*k := by
    by_contra! big
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #D by omega)
    have pos : 0 < #(N G D x) := by
      have a := dense x hx
      change 0 < d G D x
      omega
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨ym,adj⟩ := mem_filter.mp hy
    obtain ⟨f,fi,_,fst,lst,con⟩ := OddPaths.williamson G dense hx ym adj.ne
      (show 3 ≤ 2*k+1 by omega) big
    apply avoid
    refine ⟨f,g,fun _ _ h => fi h,fun i => ?_⟩
    by_cases hi : i.val + 1 < 2*k+1
    · exact (con i (next i) (Nat.mod_eq_of_lt hi).symm).2
    · have e : i = ⟨2*k+1-1,by omega⟩ := Fin.ext (by simp;omega)
      have a : next i = ⟨0,by omega⟩ := by
        apply Fin.ext
        simp [next,show i.val+1=2*k+1 by omega]
      rw [a,e,lst,fst]
      exact adj.symm.2
  have h := price_mono cap (by omega)
  have a := price hu hm hk
  have b := bound_edges G U
  unfold G at pay b
  omega


def lowBudget (k s : ℕ) :=
  if 5*k ≤ s then min 70 (k+2+(k-2)*(6*k-s)) else 4*k + k*(k-1)

private def amount (k s : ℕ) :=
  if k ≤ 11 then lowBudget k s else OddTeenRound.budget k s

private def highTest (k : ℕ) :=
  (List.range (k+1)).all fun t => (List.range (t+1)).all fun a =>
    let M := 2*k+1+t-a
    decide (pairs (2*k) + peelCost M + a*(t-a) ≤
      peelCost (2*k) + (k-1)*M + amount k (6*k-t))

private def lowTest (k : ℕ) :=
  (List.range (2*k+1)).all fun b =>
    decide (4*k-b + b*(2*k-b) + b + pairs b ≤ k*b +
      (if k ≤ 11 then 4*k + k*(k-1) else 120+35*(k-12)))

set_option maxHeartbeats 1500000 in
private theorem verified :
    ∀ k ∈ [10,11,12,13,14,15], (highTest k && lowTest k) = true := by
  rw [← List.all_eq_true]
  decide +kernel

private theorem checked (hk : 10 ≤ k) (up : k ≤ 15) :
    highTest k = true ∧ lowTest k = true :=
  Bool.and_eq_true _ _ |>.mp (verified k (by simp;omega))

private theorem high (hk : 10 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    {U : Finset (Vertex m)} {s a b : ℕ} (big : 5*k ≤ s)
    (size : #U + s + a ≤ m) (cap : s+a+b ≤ 6*k) :
    edges (c.colourGraph g) U + #U + a*b ≤ k*#U + amount k s := by
  let t := 6*k-s
  let M := 2*k+1+t-a
  have t0 : t ≤ k := by unfold t;omega
  have t1 : a ≤ t := by unfold t;omega
  have p := peel (g:=g) hk avoid (U:=U) (M:=M) (by unfold M t;omega) (by unfold M;omega)
  have h := (checked hk up).1
  unfold highTest at h
  have q := List.all_eq_true.mp h t (List.mem_range.mpr (by omega))
  have r := of_decide_eq_true (List.all_eq_true.mp q a (List.mem_range.mpr (by omega)))
  change pairs (2*k) + peelCost M + a*(t-a) ≤
    peelCost (2*k) + (k-1)*M + amount k (6*k-t) at r
  rw [show 6*k-t=s by unfold t;omega] at r
  have b1 := Nat.mul_le_mul_left a (show b ≤ t-a by unfold t;omega)
  have w : (k-1)*#U + #U = k*#U := by
    rw [←Nat.succ_mul,show (k-1).succ = k by omega]
  omega

private theorem small (hk : 12 ≤ k) (up : k ≤ 15) {a b c s u : ℕ}
    (lo : 4*k < s) (hi : s < 5*k) (size : u+a+b ≤ 4*k) (cap : a+b+c ≤ 2*k) :
    u + b*c + b*(1+a) + pairs b ≤ k*b + OddTeenRound.budget k s := by
  have h := (checked (by omega : 10 ≤ k) up).2
  unfold lowTest at h
  have v := of_decide_eq_true (List.all_eq_true.mp h b (List.mem_range.mpr (by omega)))
  rw [if_neg (show ¬k≤11 by omega)] at v
  have m := Nat.mul_le_mul_left b (show c+a ≤ 2*k-b by omega)
  rw [Nat.mul_add] at m
  rw [Nat.mul_add,mul_one,OddTeenRound.budget,if_neg (by omega),if_neg (by omega)]
  omega

private theorem lowTwo (hk : 10 ≤ k) (up : k ≤ 11) {a b s u : ℕ}
    (hi : s < 5*k) (size : u+a ≤ 4*k) (cap : a+b ≤ 2*k) :
    u + a*b ≤ lowBudget k s := by
  have m := Nat.mul_le_mul_left a (show b ≤ 2*k-a by omega)
  rw [lowBudget,if_neg (by omega)]
  have cert : ∀ i : Fin 2, ∀ j : Fin 23,
      4*(10+i.val)-j.val+j.val*(2*(10+i.val)-j.val) ≤
        4*(10+i.val)+(10+i.val)*(10+i.val-1) := by decide +kernel
  have w := cert ⟨k-10,by omega⟩ ⟨a,by omega⟩
  simp only [show 10+(k-10) = k by omega] at w
  omega


section Local
variable [Fintype V]

private theorem outside {Q R : Finset V} (sub : Q ⊆ R) :
    ∀ x ∈ H \ (H ∩ Low.raise G R), d G Q x ≤ 1 := by
  intro x hx
  obtain ⟨hX,out⟩ := mem_sdiff.mp hx
  have no : x ∉ Low.raise G R := fun h => out (mem_inter.mpr ⟨hX,h⟩)
  by_contra! high
  have lt : 2 ≤ d G R x :=
    high.trans_le (card_le_card (filter_subset_filter _ sub))
  have away : x ∉ R := fun h => no (mem_union_left _ h)
  exact no (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,away⟩,lt⟩))

omit [Fintype V] in
private theorem large (st : strict G k B) (ne : B.Nonempty) (no : ¬OddIn G B) :
    4*k < #B := by
  have p := st ∅ (empty_ssubset.mpr ne)
  rw [card_empty,Nat.mul_zero] at p
  have t := mantel G no
  by_contra! small
  have u := Nat.mul_le_mul_right (#B) small
  rw [Nat.mul_assoc] at u
  omega

end Local

variable {B H : Finset (Vertex m)}

private theorem main (hk : 10 ≤ k) (up : k ≤ 15) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1)) (sub : B ⊆ H)
    (st : strict (c.colourGraph g) k B) (ne : B.Nonempty)
    (no : ¬OddIn (c.colourGraph g) B)
    (best : ∀ T ⊆ H, ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + k*#B ≤ edges (c.colourGraph g) B + k*#T)
    (low : ∀ T : Finset (Vertex m), #T ≤ 4*k → edges (c.colourGraph g) T ≤ k*#T) :
    edges (c.colourGraph g) H + k*#B ≤
      edges (c.colourGraph g) B + k*#H + amount k #B := by
  let G := c.colourGraph g
  obtain ⟨s,bip⟩ := OddBip.bipOfNoOdd G no
  let R := Low.raise G B
  let S := Low.raise G R
  let A := H ∩ R
  let C := H ∩ S
  have ba : B ⊆ A := subset_inter sub subset_union_left
  have ah : A ⊆ H := inter_subset_left
  have ac : A ⊆ C := inter_subset_inter Subset.rfl subset_union_left
  have ch : C ⊆ H := inter_subset_left
  have first : ∀ x ∈ H \ A, d G B x ≤ 1 := outside G Subset.rfl
  have second : ∀ x ∈ H \ C, d G A x ≤ 1 := outside G inter_subset_right
  obtain ⟨⟨t,col⟩,ceiling⟩ := Low.two hk up eq avoid st bip
  have free : Low.Bip G A t :=
    fun x hx y hy => col x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
  have bestA : edges G A + k*#B ≤ edges G B + k*#A := best A ah free.noOdd
  have bound : #C ≤ 6*k := (card_le_card (show C ⊆ S from inter_subset_right)).trans ceiling
  have one := card_sdiff_add_card_eq_card ba
  have two := card_sdiff_add_card_eq_card ac
  have rest := card_sdiff_add_card_eq_card ah
  have upper : #H ≤ m := (card_le_univ _).trans (by simp)
  have md := large G st ne no
  have cut := step G ba ac ch first second
  have times := congrArg (fun u => k*u) rest
  rw [Nat.mul_add] at times
  change edges G H + k*#B ≤ edges G B + k*#H + amount k #B
  by_cases big : 5*k ≤ #B
  · have v := high (g:=g) hk up eq avoid (U:=H \ A) (a:=#(A \ B)) (b:=#(C \ A))
      big (by omega) (by omega)
    change edges G (H \ A) + #(H \ A) + #(A \ B)*#(C \ A) ≤
      k*#(H \ A) + amount k #B at v
    omega
  by_cases young : k ≤ 11
  · have v := lowTwo hk young (u:=#(H \ A)) (a:=#(A \ B)) (b:=#(C \ A))
      (by omega : #B < 5*k) (by omega) (by omega)
    have w : edges G (H \ A) ≤ k*#(H \ A) := low _ (by omega)
    rw [amount,if_pos young]
    omega
  let D := H ∩ Low.raise G S
  have cd : C ⊆ D := inter_subset_inter Subset.rfl subset_union_left
  have dh : D ⊆ H := inter_subset_left
  have third : ∀ x ∈ H \ D, d G C x ≤ 1 := outside G inter_subset_right
  have cap : #D ≤ 6*k :=
    (card_le_card (show D ⊆ Low.raise G S from inter_subset_right)).trans
      (Low.three (by omega) up eq avoid st bip).2.2
  have three := card_sdiff_add_card_eq_card cd
  have hb := card_sdiff_add_card_eq_card ch
  have add := layer G ba ac (fun x hx => first x (sdiff_subset_sdiff ch Subset.rfl hx))
  have last := step G ac cd dh second third
  have w : edges G (H \ C) ≤ k*#(H \ C) := low _ (by omega)
  have v := small (by omega : 12 ≤ k) up (a:=#(A \ B)) (b:=#(C \ A)) (c:=#(D \ C))
    (u:=#(H \ C)) md (by omega) (by omega) (by omega)
  have u := congrArg (fun n => k*n) two
  have z := congrArg (fun n => k*n) hb
  rw [Nat.mul_add] at u z
  rw [amount,if_neg young]
  omega

theorem grow (hk : 12 ≤ k) (up : k ≤ 15) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1)) (sub : B ⊆ H)
    (st : strict (c.colourGraph g) k B) (ne : B.Nonempty)
    (no : ¬OddIn (c.colourGraph g) B)
    (best : ∀ T ⊆ H, ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + k*#B ≤ edges (c.colourGraph g) B + k*#T)
    (low : ∀ T : Finset (Vertex m), #T ≤ 4*k → edges (c.colourGraph g) T ≤ k*#T) :
    edges (c.colourGraph g) H + k*#B ≤
      edges (c.colourGraph g) B + k*#H + OddTeenRound.budget k #B := by
  have h := main (by omega : 10 ≤ k) up eq avoid sub st ne no best low
  rwa [amount,if_neg (by omega : ¬ k ≤ 11)] at h

theorem growLow (hk : 10 ≤ k) (up : k ≤ 11) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1)) (sub : B ⊆ H)
    (st : strict (c.colourGraph g) k B) (ne : B.Nonempty)
    (no : ¬OddIn (c.colourGraph g) B)
    (best : ∀ T ⊆ H, ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + k*#B ≤ edges (c.colourGraph g) B + k*#T)
    (low : ∀ T : Finset (Vertex m), #T ≤ 4*k → edges (c.colourGraph g) T ≤ k*#T) :
    edges (c.colourGraph g) H + k*#B ≤
      edges (c.colourGraph g) B + k*#H + lowBudget k #B := by
  have h := main hk (by omega : k ≤ 15) eq avoid sub st ne no best low
  rwa [amount,if_pos up] at h

#print axioms Erdos556.OddTeenGrowth.grow
#print axioms Erdos556.OddTeenGrowth.growLow
end Erdos556.OddTeenGrowth
