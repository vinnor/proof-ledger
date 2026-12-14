import Erdos556.OddEarlyRound

/-! Sharpen the opposite-cell ledger by adding two pair projections.
A pair opposed in all three coordinates costs two duplications and
can therefore pay both charges. Once the triple set contains five
or seven vertices, at least three or respectively all four cells of
each projection are occupied. -/
namespace Erdos556.OddMidLowRound
open Finset SimpleGraph Six Levels OddGeneral OddAggregate OddSmall OddSmall.Low OddLower OddBlock
open private Erdos556.OddSmallRound.total Erdos556.OddSmallRound.piece
  Erdos556.OddSmallRound.box Erdos556.OddSmallRound.cross Erdos556.OddSmallRound.both
  Erdos556.OddSmallRound.sumBox Erdos556.OddSmallRound.split
  Erdos556.OddSmallRound.totalAdd Erdos556.OddSmallRound.sumCross
  Erdos556.OddSmallRound.arrange Erdos556.OddSmallRound.allThree
  Erdos556.OddSmallRound.edgeTotal Erdos556.OddSmallRound.balance
  Erdos556.OddSmallRound.value from Erdos556.OddSmallRound
open private Erdos556.OddTeenRound.size from Erdos556.OddTeenRound
open private Erdos556.OddLowRound.shore Erdos556.OddLowRound.loss from Erdos556.OddLowRound
open private Erdos556.OddEarlyRound.peak Erdos556.OddEarlyRound.price
  Erdos556.OddEarlyRound.growth from Erdos556.OddEarlyRound
variable {m k : ℕ} {c : Coloring m} {g : Color}
  {A B C T : Finset (Vertex m)} {s t u : Vertex m → Bool}

def budget (k n : ℕ) := if n=0 then (if k=6 then 88 else 121)
    else Erdos556.OddEarlyRound.peak (Erdos556.OddEarlyRound.price k (6*k-n)) (6*k-n)

private def score (k x : ℕ) :=
  x*x + 4*k*x + 4*budget k (if x=0 then 0 else 4*k+x)

private def cost (k r n : ℕ) :=
  max ((k+1)*(n-(3*k+2))) (if 7 ≤ r then n-3 else if 5 ≤ r then n-(2*k+2) else 0)

private def penalty (k x y z : ℕ) :=
  let r := x+y+z-(4*k+2)
  max (2*(cost k r (x+y) + cost k r (x+z))) (if 4 ≤ r then 1 else 0)

private def check (k : ℕ) : Bool :=
  (List.range (2*k+1)).all fun x => (List.range (x+1)).all fun y =>
    (List.range (min y (4*k+10-(x+y))+1)).all fun z =>
      decide (score k x + score k y + score k z <
        4*k*(8*k+1) + 2*penalty k x y z)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem checked : check 6 = true ∧ check 7 = true := by decide +kernel

private theorem arithmetic (hk : 6 ≤ k) (up : k ≤ 7)
    (x y z : ℕ) (a : x ≤ 2*k) (b : y ≤ x) (d : z ≤ y) (sz : x+y+z ≤ 4*k+10) :
    score k x + score k y + score k z < 4*k*(8*k+1)+2*penalty k x y z := by
  have h : check k = true := by
    rcases show k=6 ∨ k=7 by omega with rfl|rfl
    · exact checked.1
    exact checked.2
  unfold check at h
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have q := List.all_eq_true.mp p y (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp q z (List.mem_range.mpr (by omega)))

private theorem positive {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a+b ≤ a*b+1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [Nat.succ_mul,Nat.mul_succ]
  omega

private theorem array {a b c d v w y z r : ℕ} (hk : 1 ≤ k)
    (ha : a ≤ 2*k) (hb : b ≤ 2*k) (hc : c ≤ 2*k) (hd : d ≤ 2*k)
    (av : v ≤ a) (bw : w ≤ b) (cy : y ≤ c) (dz : z ≤ d)
    (va : v ≤ 2) (wb : w ≤ 2) (yc : y ≤ 2) (zd : z ≤ 2)
    (low : r ≤ v+w+y+z) :
    (if 7 ≤ r then a+b+c+d-2 else if 5 ≤ r then a+b+c+d-(2*k+1) else 0) ≤
      a*d + b*c := by
  split
  · have p := positive (a:=a) (b:=d) (by omega) (by omega)
    have q := positive (a:=b) (b:=c) (by omega) (by omega)
    omega
  split
  · by_cases p : a=0 ∨ d=0
    · have q := positive (a:=b) (b:=c) (by omega) (by omega)
      omega
    have l := positive (a:=a) (b:=d) (by omega) (by omega)
    by_cases q : b=0 ∨ c=0
    · omega
    have h := positive (a:=b) (b:=c) (by omega) (by omega)
    omega
  exact Nat.zero_le _


private def cell (A : Finset (Vertex m)) (s t : Vertex m → Bool) (a b : Bool) :=
  Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece A s a) t b

private def count (A B : Finset (Vertex m)) (s t : Vertex m → Bool) :=
  Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.both (A ∩ B) s t)

private theorem cells (U : Finset (Vertex m)) (s t : Vertex m → Bool) :
    #(cell U s t true true) + #(cell U s t true false) +
      #(cell U s t false true) + #(cell U s t false false) = #U := by
  unfold cell
  rw [Nat.add_assoc _ #(Erdos556.OddSmallRound.piece
    (Erdos556.OddSmallRound.piece U s false) t true),
    Erdos556.OddSmallRound.split,Erdos556.OddSmallRound.split,Erdos556.OddSmallRound.split]

private theorem projection (hk : 4 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1))
    {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    (sa : Bip (c.colourGraph i) A s) (tb : Bip (c.colourGraph j) B t)
    (uc : Bip (c.colourGraph g) C u) (sub : T ⊆ A ∩ B) (subC : T ⊆ C)
    {r n : ℕ} (rt : r ≤ #T) (low : n ≤ #(A ∩ B)+1 ∨ n ≤ 2*k ∧ r=0)
    (left : ∀ a, #(A.filter fun x => s x = a) ≤ 3*k+1)
    (right : ∀ b, #(B.filter fun x => t x = b) ≤ 3*k+1) :
    2*cost k r n ≤ count A B s t := by
  rcases low with low|⟨w,z⟩
  case inr =>
    rw [cost,if_neg (by omega),if_neg (by omega),Nat.sub_eq_zero_of_le (by omega)]
    simp
  let U := A ∩ B
  let F := cell U s t
  let R := cell T s t
  have base := Erdos556.OddLowRound.loss hk avoid ij ig jg sa tb left right
  have h : 2*((k+1)*(n-(3*k+2))) ≤ count A B s t :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (k+1) (show n-(3*k+2) ≤ #(A ∩ B)-(3*k+1)
      by omega))).trans base
  have subR (a b) : R a b ⊆ F a b :=
    filter_subset_filter _ (filter_subset_filter _ sub)
  have forced (a b) : Repair.Clique c g (F a b).toList := by
    intro x hx y hy ne
    obtain ⟨o,p⟩ := mem_filter.mp (mem_toList.mp hx)
    obtain ⟨v,w⟩ := mem_filter.mp (mem_toList.mp hy)
    obtain ⟨xu,f⟩ := mem_filter.mp o
    obtain ⟨yu,h⟩ := mem_filter.mp v
    obtain ⟨xa,xb⟩ := mem_inter.mp xu
    obtain ⟨ya,yb⟩ := mem_inter.mp yu
    rcases Erdos556.OddSmallRound.allThree i j g ij ig jg (c.color x y) with e|e|e
    · exact False.elim (sa x xa y ya ⟨ne,e⟩ (f.trans h.symm))
    · exact False.elim (tb x xb y yb ⟨ne,e⟩ (p.trans w.symm))
    exact e
  have full (a b) : #(F a b) ≤ 2*k := by
    by_contra! big
    exact avoid (Repair.cliqueCycle (forced a b) (nodup_toList _) (by omega)
      (by rw [length_toList];omega))
  have small (a b) : #(R a b) ≤ 2 := by
    have inj : Set.InjOn u ↑(R a b) := by
      intro x hx y hy e
      have mem {v} (hv : v ∈ R a b) := subC (mem_filter.mp (mem_filter.mp hv).1).1
      by_contra ne
      exact uc _ (mem hx) _ (mem hy) ⟨ne,forced _ _ _ (mem_toList.mpr (subR _ _ hx))
        _ (mem_toList.mpr (subR _ _ hy)) ne⟩ e
    rw [←card_image_of_injOn inj]
    exact (card_le_univ _).trans (by decide)
  have q := array (by omega : 1 ≤ k)
    (full true true) (full true false) (full false true) (full false false)
    (card_le_card (subR true true)) (card_le_card (subR true false))
    (card_le_card (subR false true)) (card_le_card (subR false false))
    (small true true) (small true false) (small false true) (small false false)
    (rt.trans (cells T s t).symm.le)
  rw [show #(F true true) + #(F true false) + #(F false true) + #(F false false) = #U
    from cells U s t] at q
  have exactCount : count A B s t =
      2*(#(F true true)*#(F false false)+#(F true false)*#(F false true)) := by
    have e := show Erdos556.OddSmallRound.both U s t = fun x y =>
        (Erdos556.OddSmallRound.box (F true true) (F false false) x y +
        Erdos556.OddSmallRound.box (F false false) (F true true) x y) +
        (Erdos556.OddSmallRound.box (F true false) (F false true) x y +
        Erdos556.OddSmallRound.box (F false true) (F true false) x y) from by
      funext x y
      cases a : s x <;> cases b : s y <;> cases p : t x <;> cases q : t y <;>
        simp [Erdos556.OddSmallRound.both,Erdos556.OddSmallRound.box,F,cell,
          Erdos556.OddSmallRound.piece,a,b,p,q]
    change Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.both U s t) = _
    rw [e,Erdos556.OddSmallRound.totalAdd,Erdos556.OddSmallRound.totalAdd,
      Erdos556.OddSmallRound.totalAdd,Erdos556.OddSmallRound.sumBox,Erdos556.OddSmallRound.sumBox,
      Erdos556.OddSmallRound.sumBox,Erdos556.OddSmallRound.sumBox,
      Nat.mul_comm #(F false false),Nat.mul_comm #(F false true)]
    omega
  change n ≤ #U+1 at low
  unfold cost
  split_ifs at q ⊢ <;> omega

private theorem dual {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    (sa : Bip (c.colourGraph i) A s) (tb : Bip (c.colourGraph j) B t)
    (uc : Bip (c.colourGraph g) C u) :
    2*edges (c.colourGraph i) A + 2*edges (c.colourGraph j) B + 2*edges (c.colourGraph g) C +
    count A B s t + count A C s u ≤
    Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.cross A s) +
    Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.cross B t) +
    Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.cross C u) := by
  let f := fun i A => pair (c.colourGraph i) A A
  have one (x y : Vertex m) :
      f i A x y + f j B x y + f g C x y +
      Erdos556.OddSmallRound.both (A ∩ B) s t x y +
      Erdos556.OddSmallRound.both (A ∩ C) s u x y ≤
      Erdos556.OddSmallRound.cross A s x y + Erdos556.OddSmallRound.cross B t x y +
      Erdos556.OddSmallRound.cross C u x y := by
    have hit {v : Color} {R : Finset (Vertex m)} {w : Vertex m → Bool}
        (b : Bip (c.colourGraph v) R w) :
        f v R x y = 0 ∨ f v R x y = 1 ∧
          Erdos556.OddSmallRound.cross R w x y = 1 ∧ c.color x y = v := by
      unfold f pair
      split
      · next h => exact Or.inr ⟨rfl,if_pos ⟨h.1,h.2.1,b _ h.1 _ h.2.1 h.2.2⟩,h.2.2.2⟩
      exact Or.inl rfl
    have both (R Q : Finset (Vertex m)) (w l : Vertex m → Bool) :
        Erdos556.OddSmallRound.both (R ∩ Q) w l x y = 0 ∨
        Erdos556.OddSmallRound.both (R ∩ Q) w l x y = 1 ∧
          Erdos556.OddSmallRound.cross R w x y = 1 ∧
          Erdos556.OddSmallRound.cross Q l x y = 1 := by
      unfold Erdos556.OddSmallRound.both
      split
      · next h =>
        obtain ⟨a,b⟩ := mem_inter.mp h.1
        obtain ⟨a',b'⟩ := mem_inter.mp h.2.1
        exact Or.inr ⟨rfl,if_pos ⟨a,a',h.2.2.1⟩,if_pos ⟨b,b',h.2.2.2⟩⟩
      exact Or.inl rfl
    have a := hit sa
    have b := hit tb
    have d := hit uc
    have limit : f i A x y + f j B x y + f g C x y ≤ 1 := by grind
    have e := both A B s t
    have h := both A C s u
    omega
  have h := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => one x y
  simp only [f,sum_add_distrib,pairSum,hand] at h
  exact h

private theorem zeros (h : count A B s t = 0)
    {x y : Vertex m} (xa : x ∈ A) (xb : x ∈ B) (ya : y ∈ A) (yb : y ∈ B) :
    s x = s y ∨ t x = t y := by
  by_contra! bad
  let f := Erdos556.OddSmallRound.both (A ∩ B) s t
  have one : f x y = 1 :=
    if_pos ⟨mem_inter.mpr ⟨xa,xb⟩,mem_inter.mpr ⟨ya,yb⟩,bad⟩
  have low : f x y ≤ count A B s t :=
    (single_le_sum (f:=f x) (fun _ _ => Nat.zero_le _) (mem_univ y)).trans
      (single_le_sum (f:=fun v => ∑ w, f v w) (fun _ _ => Nat.zero_le _) (mem_univ x))
  omega

private theorem positiveTriple {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    (sa : Bip (c.colourGraph i) A s) (tb : Bip (c.colourGraph j) B t)
    (uc : Bip (c.colourGraph g) C u) (big : 3 ≤ #(A ∩ B ∩ C)) :
    0 < count A B s t + count A C s u + count B C t u := by
  by_contra! empty
  let T := A ∩ B ∩ C
  let label := fun x => xor (xor (s x) (t x)) (u x)
  have inj : Set.InjOn label ↑T := by
    intro x hx y hy eq
    obtain ⟨ab,xc⟩ := mem_inter.mp hx
    obtain ⟨de,yc⟩ := mem_inter.mp hy
    obtain ⟨xa,xb⟩ := mem_inter.mp ab
    obtain ⟨ya,yb⟩ := mem_inter.mp de
    have a := zeros (s:=s) (t:=t) (by omega) xa xb ya yb
    have b := zeros (s:=s) (t:=u) (by omega) xa xc ya yc
    have h := zeros (s:=t) (t:=u) (by omega) xb xc yb yc
    have all : s x=s y ∧ t x=t y ∧ u x=u y := by
      have table : ∀ p q r v w j : Bool, p=v ∨ q=w → p=v ∨ r=j → q=w ∨ r=j →
          xor (xor p q) r = xor (xor v w) j → p=v ∧ q=w ∧ r=j := by decide +kernel
      exact table _ _ _ _ _ _ a b h eq
    by_contra ne
    rcases Erdos556.OddSmallRound.allThree i j g ij ig jg (c.color x y) with m|m|m
    · exact sa _ xa _ ya ⟨ne,m⟩ all.1
    · exact tb _ xb _ yb ⟨ne,m⟩ all.2.1
    exact uc _ xc _ yc ⟨ne,m⟩ all.2.2
  have cap : #T ≤ 2 := by
    rw [←card_image_of_injOn inj]
    exact (card_le_univ _).trans (by decide)
  exact Nat.not_le_of_lt big cap

private theorem together {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    (hk : 4 ≤ k) (eq : m = 8*k+1) (avoid : ¬HasMonoCycle c (2*k+1))
    (sa : Bip (c.colourGraph i) A s) (tb : Bip (c.colourGraph j) B t)
    (uc : Bip (c.colourGraph g) C u)
    (ha : ∀ a, #(A.filter fun x => s x = a) ≤ 3*k+1)
    (hb : ∀ b, #(B.filter fun x => t x = b) ≤ 3*k+1)
    (hc : ∀ b, #(C.filter fun x => u x = b) ≤ 3*k+1)
    (ca : #A ≤ 6*k) (cb : #B ≤ 6*k) (cc : #C ≤ 6*k) :
    let x := #A-4*k
    let y := #B-4*k
    let z := #C-4*k
    x+y+z ≤ 4*k+10 ∧
      4*edges (c.colourGraph i) A + 4*edges (c.colourGraph j) B +
      4*edges (c.colourGraph g) C + 2*penalty k x y z ≤ #A*#A + #B*#B + #C*#C := by
  intro x y z
  let T := A ∩ B ∩ C
  let r := x+y+z-(4*k+2)
  have bound : r ≤ #T := by
    have a : #(A ∪ B) ≤ m := (card_le_univ _).trans (by simp)
    have b : #((A ∩ B) ∪ C) ≤ m := (card_le_univ _).trans (by simp)
    have p := card_union_add_card_inter A B
    have q := card_union_add_card_inter (A ∩ B) C
    unfold r x y z T
    omega
  have ab : x+y ≤ #(A ∩ B)+1 ∨ x+y ≤ 2*k ∧ r=0 := by
    have a : #(A ∪ B) ≤ m := (card_le_univ _).trans (by simp)
    have p := card_union_add_card_inter A B
    unfold r x y z
    omega
  have ac : x+z ≤ #(A ∩ C)+1 ∨ x+z ≤ 2*k ∧ r=0 := by
    have a : #(A ∪ C) ≤ m := (card_le_univ _).trans (by simp)
    have p := card_union_add_card_inter A C
    unfold r x y z
    omega
  have ch₁ := projection hk avoid ij ig jg sa tb uc inter_subset_left inter_subset_right
    bound ab ha hb
  have sub : T ⊆ A ∩ C := inter_subset_inter inter_subset_left Subset.rfl
  have sub' : T ⊆ B := inter_subset_left.trans inter_subset_right
  have ch₂ := projection hk avoid ig ij jg.symm sa uc tb sub sub' bound ac ha hc
  have a := dual ij ig jg sa tb uc
  have d := dual jg ij.symm ig.symm tb uc sa
  have p := Erdos556.OddSmallRound.sumCross A s
  have q := Erdos556.OddSmallRound.sumCross B t
  have h := Erdos556.OddSmallRound.sumCross C u
  constructor
  · have v := Erdos556.OddTeenRound.size c ij ig jg sa tb uc
    unfold x y z
    omega
  have pos : (if 4 ≤ r then 1 else 0) ≤ count A B s t + count A C s u + count B C t u := by
    split
    · exact positiveTriple ij ig jg sa tb uc (show 3 ≤ #T by omega)
    exact Nat.zero_le _
  change _ + 2*max (2*(cost k r (x+y) + cost k r (x+z))) (if 4 ≤ r then 1 else 0) ≤ _
  split_ifs at pos ⊢ <;> omega

private theorem finish (hk : 6 ≤ k) (up : k ≤ 7)
    (eq : m = 8*k+1) (avoid : ¬HasMonoCycle c (2*k+1))
    (cores : ∀ g : Color, ∃ B : Finset (Vertex m), ∃ s : Vertex m → Bool,
      Bip (c.colourGraph g) B s ∧ #B ≤ 6*k ∧ (B = ∅ ∨ 4*k < #B) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
        route c g B x y (if s x = s y then 2*k-1 else 2*k)) ∧
      edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
        k * #(univ \ B) + budget k #B) : False := by
  choose B s side upper order paths pay using cores
  obtain ⟨i,j,g,ij,ig,jg,h₁,h₂⟩ := Erdos556.OddSmallRound.arrange fun a => #(B a)
  have edgesAll := Erdos556.OddSmallRound.edgeTotal c ij ig jg eq
  have left (a : Color) :
      4*edges (c.colourGraph a) univ + #(B a)*#(B a) ≤
        4*edges (c.colourGraph a) (B a) + score k (#(B a)-4*k) + 4*k*m := by
    have q := Erdos556.OddSmallRound.balance (order a)
    have h := pay a
    have e : (if #(B a)-4*k=0 then 0 else 4*k+(#(B a)-4*k)) = #(B a) := by
      rcases order a with z|big
      · simp [z]
      split <;> omega
    unfold score
    rw [e]
    unfold Erdos556.OddSmallRound.value at q
    omega
  have shr (a : Color) := Erdos556.OddLowRound.shore (by omega : 4 ≤ k) eq avoid
    (side a) (paths a)
  obtain ⟨sz,payPair⟩ := together ij ig jg (by omega) eq avoid (side i) (side j) (side g)
    (shr i) (shr j) (shr g) (upper i) (upper j) (upper g)
  have a := upper i
  have ar := arithmetic hk up _ _ _ (by omega : #(B i)-4*k ≤ 2*k)
    (Nat.sub_le_sub_right h₁ _) (Nat.sub_le_sub_right h₂ _) sz
  rw [←eq] at ar
  have aa := left i
  have bb := left j
  have zz := left g
  omega

theorem ofEmpty (hk : 6 ≤ k) (up : k ≤ 7) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (paths : ∀ g : Color, ∀ B : Finset (Vertex m), ∀ s : Vertex m → Bool,
      strict (c.colourGraph g) k B → Bip (c.colourGraph g) B s →
      ∃ t, Supply c g B t k (2*k-5))
    (base : ∀ g : Color,
      (∀ B : Finset (Vertex m), ¬OddIn (c.colourGraph g) B → edges (c.colourGraph g) B ≤ k*#B) →
      edges (c.colourGraph g) univ ≤ k*m + (if k=6 then 88 else 121)) : False := by
  apply finish hk up eq avoid
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,best⟩ := OddSmallRound.bestBip G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd G free
  obtain ⟨t,r⟩ := paths g B s st col
  have cap := r.cap (by omega) (by omega) eq avoid
  refine ⟨B,t,r.bip,cap,order,?_,?_⟩
  · intro x hx y hy ne
    apply r.paths x hx y hy ne
    · split <;> omega
    · split <;> omega
    rcases show k=6 ∨ k=7 by omega with rfl|rfl <;> split <;> simp_all
  by_cases empty : B = ∅
  · subst B
    have zero : edges G ∅ = 0 := by simp [edges]
    have a := base g (by
      intro T h
      have p := best T h
      rw [zero,card_empty,Nat.mul_zero] at p
      simpa using p)
    unfold G at zero
    rw [zero,zero_add,sdiff_empty,card_empty,budget,if_pos rfl]
    simpa using a
  have w := Erdos556.OddEarlyRound.growth (by omega : 4 ≤ k) eq avoid
    (nonempty_iff_ne_empty.mpr empty) r best
  have nz := (card_pos.mpr (nonempty_iff_ne_empty.mpr empty)).ne'
  rw [budget,if_neg nz]
  rwa [OddEarlyRound.budget,if_neg nz] at w

#print axioms Erdos556.OddMidLowRound.ofEmpty
end Erdos556.OddMidLowRound
