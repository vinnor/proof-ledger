import Erdos556.OddTeenGrowth

/-! Overlap rounding for k=10,11. The two largest cores intersect
in a 2×2 array of joint cells. Each row and column has at most
3k+1 vertices by the sharp shore bound, and each cell has at most
2k since it is a clique in the omitted colour. Opposite-cell pairs
therefore deduct at least (k+1) times the excess over 3k+1. -/
namespace Erdos556.OddLowRound
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddTeenGrowth OddBlock
open private Erdos556.OddSmallRound.value Erdos556.OddSmallRound.total
  Erdos556.OddSmallRound.piece Erdos556.OddSmallRound.box
  Erdos556.OddSmallRound.cross Erdos556.OddSmallRound.both
  Erdos556.OddSmallRound.sumBox Erdos556.OddSmallRound.split
  Erdos556.OddSmallRound.totalAdd Erdos556.OddSmallRound.sumCross
  Erdos556.OddSmallRound.arrange Erdos556.OddSmallRound.allThree
  Erdos556.OddSmallRound.edgeTotal Erdos556.OddSmallRound.duplicate
  Erdos556.OddSmallRound.individual Erdos556.OddSmallRound.balance from Erdos556.OddSmallRound
open private Erdos556.OddTeenRound.size from Erdos556.OddTeenRound

variable {m k : ℕ} {c : Coloring m}

private theorem under {x y t : ℕ} (a : x ≤ t) (b : y ≤ t) :
    t*(x+y) ≤ x*y + t*t := by
  have p := Nat.mul_le_mul_right (t-y) a
  rw [Nat.mul_sub,Nat.mul_sub] at p
  have q := Nat.mul_le_mul_left x b
  have z := Nat.mul_le_mul_left t b
  rw [Nat.mul_comm x t] at p q
  rw [Nat.mul_add]
  omega

private theorem wide {x y : ℕ} (hk : 1 ≤ k) (a : x ≤ 2*k) (b : y ≤ 2*k) :
    (k+1)*(x+y) ≤ x*y + (k+1)*(2*k) := by
  by_cases h : x ≤ k+1 ∧ y ≤ k+1
  · exact (under h.1 h.2).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by omega : k+1 ≤ 2*k)) _)
  rw [Nat.mul_add]
  rcases show k+1 ≤ x ∨ k+1 ≤ y by omega with l|l
  · have p := Nat.mul_le_mul_right y l
    have q := Nat.mul_le_mul_left (k+1) a
    omega
  have p := Nat.mul_le_mul_right x l
  rw [Nat.mul_comm y x] at p
  have q := Nat.mul_le_mul_left (k+1) b
  omega

private theorem minimum {x y : ℕ} (h : ¬(x ≤ k+1 ∧ y ≤ k+1)) :
    (k+1)*min x y ≤ x*y := by
  rcases le_total x y with p|p
  · rw [min_eq_left p,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [min_eq_right p]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Off-diagonal loss for a capped two-by-two array. -/
theorem array {a b c d : ℕ} (hk : 1 ≤ k)
    (ca : a ≤ 2*k) (cb : b ≤ 2*k) (cc : c ≤ 2*k) (cd : d ≤ 2*k)
    (r : a+b ≤ 3*k+1) (s : c+d ≤ 3*k+1) (u : a+c ≤ 3*k+1) (v : b+d ≤ 3*k+1) :
    (k+1)*(a+b+c+d-(3*k+1)) ≤ a*d + b*c := by
  have together {x y z w : ℕ} (j : x+y+z+w = a+b+c+d)
      (p : x ≤ k+1 ∧ y ≤ k+1) (q : z ≤ 2*k) (l : w ≤ 2*k) :
      (k+1)*(a+b+c+d-(3*k+1)) ≤ x*y+z*w := by
    have h := Nat.add_le_add (under p.1 p.2) (wide hk q l)
    rw [←Nat.mul_add, show x+y+(z+w) = a+b+c+d by omega] at h
    have e : (k+1)*(3*k+1) = (k+1)*(k+1)+(k+1)*(2*k) := by
      rw [←Nat.mul_add,show k+1+2*k = 3*k+1 by omega]
    rw [Nat.mul_sub]
    omega
  by_cases t : a ≤ k+1 ∧ d ≤ k+1
  · exact together (by omega) t cb cc
  by_cases f : b ≤ k+1 ∧ c ≤ k+1
  · rw [Nat.add_comm (a*d)]
    exact together (by omega) f ca cd
  have sz : a+b+c+d-(3*k+1) ≤ min a d + min b c := by omega
  have h := Nat.add_le_add (minimum t) (minimum f)
  rw [←Nat.mul_add] at h
  exact (Nat.mul_le_mul_left _ sz).trans h

private theorem shore (hk : 4 ≤ k) (ord : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1)) {g : Color}
    {A : Finset (Vertex m)} {s : Vertex m → Bool}
    (b : Low.Bip (c.colourGraph g) A s)
    (paths : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      route c g A x y (if s x = s y then 2*k-1 else 2*k))
    (w : Bool) : #(A.filter fun x => s x = w) ≤ 3*k+1 := by
  let L := A.filter fun x => s x = w
  let R := A.filter fun x => s x ≠ w
  let U := univ \ A
  have left : Blank c g L := by
    intro x hx y hy ne e
    obtain ⟨xA,h⟩ := mem_filter.mp hx
    obtain ⟨yA,q⟩ := mem_filter.mp hy
    exact b x xA y yA ⟨ne,e⟩ (h.trans q.symm)
  have right : Blank c g R := by
    intro x hx y hy ne e
    obtain ⟨xA,h⟩ := mem_filter.mp hx
    obtain ⟨yA,q⟩ := mem_filter.mp hy
    apply b x xA y yA ⟨ne,e⟩
    cases w <;> simp_all
  have sep : Disjoint L R := disjoint_left.mpr fun _ hx hy =>
    (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have outside (x) (hx : x ∈ U) : x ∉ A := (mem_sdiff.mp hx).2
  have dis {S : Finset (Vertex m)} (sub : S ⊆ A) : Disjoint U S :=
    disjoint_left.mpr fun _ hx hy => outside _ hx (sub hy)
  have size : #L + #R + #U = m := by
    have h : #L + #R = #A := card_filter_add_card_filter_not (s:=A) (fun x => s x = w)
    have y : #U + #A = m := (card_sdiff_add_card_eq_card (subset_univ _)).trans (by simp)
    omega
  have guards : Guards c g L R U := by
    refine ⟨left,right,sep,dis (filter_subset ..),dis (filter_subset ..),size,?_,?_⟩
    · intro x hx a ha y hy xa xy
      obtain ⟨aA,e⟩ := mem_filter.mp ha
      obtain ⟨yA,n⟩ := mem_filter.mp hy
      have dif : s a ≠ s y := fun h => n (h.symm.trans e)
      have p := paths _ aA _ yA (fun h => dif (congrArg s h))
      rw [if_neg dif] at p
      exact avoid (p.one (outside _ hx) xa xy)
    intro x hx y hy ne edge a ha z hz xa yz
    by_contra dif
    obtain ⟨aA,e⟩ := mem_filter.mp ha
    obtain ⟨zA,f⟩ := mem_filter.mp hz
    have p := paths _ aA _ zA dif
    rw [if_pos (e.trans f.symm)] at p
    exact avoid (p.two (by omega) (outside _ hx) (outside _ hy) ne xa yz edge)
  exact guards.small hk ord avoid

private theorem sumBoth {A B : Finset (Vertex m)} {s t : Vertex m → Bool}
    (hk : 1 ≤ k)
    (left : ∀ a, #(A.filter fun x => s x = a) ≤ 3*k+1)
    (right : ∀ b, #(B.filter fun x => t x = b) ≤ 3*k+1)
    (cap : ∀ a b, #(Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece (A ∩ B) s a) t b) ≤ 2*k) :
    2*((k+1)*(#(A ∩ B)-(3*k+1))) ≤ Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.both (A ∩ B) s t) := by
  let U := A ∩ B
  let F := fun a b => Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece U s a) t b
  have eq : Erdos556.OddSmallRound.both U s t = fun x y => (Erdos556.OddSmallRound.box (F true true) (F false false) x y +
      Erdos556.OddSmallRound.box (F false false) (F true true) x y) + (Erdos556.OddSmallRound.box (F true false) (F false true) x y +
      Erdos556.OddSmallRound.box (F false true) (F true false) x y) := by
    funext x y
    cases a : s x <;> cases b : s y <;> cases p : t x <;> cases q : t y <;>
      simp [Erdos556.OddSmallRound.both,Erdos556.OddSmallRound.box,F,Erdos556.OddSmallRound.piece,a,b,p,q]
  have rows (a) : #(F a true) + #(F a false) ≤ 3*k+1 := by
    rw [show #(F a true)+#(F a false)=#(Erdos556.OddSmallRound.piece U s a) from Erdos556.OddSmallRound.split (Erdos556.OddSmallRound.piece U s a) t]
    exact (card_le_card (filter_subset_filter _ inter_subset_left)).trans (left a)
  have cols (b) : #(F true b) + #(F false b) ≤ 3*k+1 := by
    have e (a) : F a b = Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece U t b) s a := by
      ext x
      simp [F,Erdos556.OddSmallRound.piece,and_left_comm,and_comm]
    rw [e,e,Erdos556.OddSmallRound.split]
    exact (card_le_card (filter_subset_filter _ inter_subset_right)).trans (right b)
  have loss := array hk (cap true true) (cap true false) (cap false true) (cap false false)
    (rows true) (rows false) (cols true) (cols false)
  rw [Nat.add_assoc _ #(Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece (A ∩ B) s false) t true),
    Erdos556.OddSmallRound.split,Erdos556.OddSmallRound.split,Erdos556.OddSmallRound.split] at loss
  change 2*((k+1)*(#U-(3*k+1))) ≤ Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.both U s t)
  rw [eq,Erdos556.OddSmallRound.totalAdd,Erdos556.OddSmallRound.totalAdd,Erdos556.OddSmallRound.totalAdd,Erdos556.OddSmallRound.sumBox,Erdos556.OddSmallRound.sumBox,Erdos556.OddSmallRound.sumBox,Erdos556.OddSmallRound.sumBox,
    Nat.mul_comm #(F false false),Nat.mul_comm #(F false true)]
  change (k+1)*(#U-(3*k+1)) ≤ #(F true true)*#(F false false)+#(F true false)*#(F false true) at loss
  omega

private theorem loss (hk : 4 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1))
    {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    {A B : Finset (Vertex m)} {s t : Vertex m → Bool}
    (sa : Low.Bip (c.colourGraph i) A s) (tb : Low.Bip (c.colourGraph j) B t)
    (left : ∀ a, #(A.filter fun x => s x = a) ≤ 3*k+1)
    (right : ∀ b, #(B.filter fun x => t x = b) ≤ 3*k+1) :
    2*((k+1)*(#(A ∩ B)-(3*k+1))) ≤ Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.both (A ∩ B) s t) := by
  apply sumBoth (by omega) left right
  intro a b
  let L := Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece (A ∩ B) s a) t b
  have cl : Repair.Clique c g L.toList := by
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
  change #L ≤ 2*k
  by_contra! big
  exact avoid (Repair.cliqueCycle cl (nodup_toList _) (by omega) (by rw [length_toList];omega))

def budget (k s : ℕ) : ℕ :=
  if s=0 then (if k=10 then 248 else 301) else lowBudget k s

private def score (k x : ℕ) := Erdos556.OddSmallRound.value k x +
  4*budget k (if x=0 then 0 else 4*k+x)

private def best (k : ℕ) : ℕ → ℕ
  | 0 => score k 0
  | n+1 => max (score k (n+1)) (best k n)

private theorem le_best {n z : ℕ} (le : z ≤ n) : score k z ≤ best k n := by
  induction n with
  | zero => simp [show z=0 by omega,best]
  | succ n ih =>
    rw [best]
    by_cases eq : z = n+1
    · rw [eq];exact le_max_left ..
    exact (ih (by omega)).trans (le_max_right ..)

private def check (k : ℕ) : Bool :=
  (List.range (2*k+1)).all fun x => (List.range (x+1)).all fun y =>
    decide (score k x + score k y + best k (min y (4*k+10-(x+y))) + 4 ≤
      4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))))

set_option maxRecDepth 8000 in
private theorem checked : check 10 = true ∧ check 11 = true := by decide +kernel

private theorem arithmetic {x y z : ℕ} (hk : 10 ≤ k) (up : k ≤ 11)
    (a : x ≤ 2*k) (b : y ≤ x) (d : z ≤ y) (sz : x+y+z ≤ 4*k+10) :
    score k x + score k y + score k z <
      4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))) := by
  have h : check k = true := by
    rcases show k=10 ∨ k=11 by omega with rfl|rfl
    · exact checked.1
    exact checked.2
  unfold check at h
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have q := of_decide_eq_true (List.all_eq_true.mp p y (List.mem_range.mpr (by omega)))
  have v : score k z ≤ best k (min y (4*k+10-(x+y))) := le_best (by omega)
  omega

/-- A reusable overlap criterion: the core paths and scalar budget
inequality are explicit hypotheses, not added graph axioms. -/
theorem finish (hk : 4 ≤ k) (eq : m = 8*k+1) (avoid : ¬HasMonoCycle c (2*k+1))
    (f : ℕ → ℕ)
    (numeric : ∀ x y z : ℕ, x ≤ 2*k → y ≤ x → z ≤ y → x+y+z ≤ 4*k+10 →
      let v := fun a => a*a+4*k*a+4*f (if a=0 then 0 else 4*k+a)
      v x + v y + v z < 4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))))
    (cores : ∀ g : Color, ∃ B : Finset (Vertex m), ∃ s : Vertex m → Bool,
      Low.Bip (c.colourGraph g) B s ∧ #B ≤ 6*k ∧ (B = ∅ ∨ 4*k < #B) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
        route c g B x y (if s x = s y then 2*k-1 else 2*k)) ∧
      edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
        k * #(univ \ B) + f #B) : False := by
  choose B s side upper order paths pay using cores
  obtain ⟨i,j,g,ij,ig,jg,h₁,h₂⟩ := Erdos556.OddSmallRound.arrange fun a => #(B a)
  have edgesAll := Erdos556.OddSmallRound.edgeTotal c ij ig jg eq
  have sum := Erdos556.OddTeenRound.size c ij ig jg (side i) (side j) (side g)
  let v := fun a => Erdos556.OddSmallRound.value k a + 4*f (if a=0 then 0 else 4*k+a)
  have left (a : Color) :
      4*edges (c.colourGraph a) univ + #(B a)*#(B a) ≤
        4*edges (c.colourGraph a) (B a) + v (#(B a)-4*k) + 4*k*m := by
    have q := Erdos556.OddSmallRound.balance (order a)
    have h := pay a
    have e : (if #(B a)-4*k=0 then 0 else 4*k+(#(B a)-4*k)) = #(B a) := by
      rcases order a with z|big
      · simp [z]
      split <;> omega
    unfold v
    rw [e]
    omega
  let x := #(B i)-4*k
  let y := #(B j)-4*k
  let z := #(B g)-4*k
  have le (a : Color) : #(B a)-4*k ≤ 2*k := by have := upper a;omega
  have sz : x+y+z ≤ 4*k+10 := by
    have := le i;have := le j;have := le g
    unfold x y z
    omega
  have ar : v x + v y + v z < 4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))) :=
    numeric x y z (le i) (Nat.sub_le_sub_right h₁ _) (Nat.sub_le_sub_right h₂ _) sz
  rw [←eq] at ar
  have ab := Erdos556.OddSmallRound.duplicate c ij (side i) (side j)
  have cc := Erdos556.OddSmallRound.individual c (side g)
  have xa := Erdos556.OddSmallRound.sumCross (B i) (s i)
  have xb := Erdos556.OddSmallRound.sumCross (B j) (s j)
  have xc := Erdos556.OddSmallRound.sumCross (B g) (s g)
  have h := loss hk avoid ij ig jg (side i) (side j)
    (shore hk eq avoid (side i) (paths i)) (shore hk eq avoid (side j) (paths j))
  have q : x+y-(3*k+2) ≤ #(B i ∩ B j)-(3*k+1) := by
    have u := card_union_add_card_inter (B i) (B j)
    have w : #(B i ∪ B j) ≤ m := (card_le_univ _).trans (by simp)
    have := le i;have := le j
    unfold x y
    omega
  have p := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (k+1) q)).trans h
  have aa := left i
  have bb := left j
  have zz := left g
  unfold x y z at ar
  unfold x y at p
  omega

/-- The two remaining inputs are the 4k-local bound and the price of
a host having no bipartite subgraph of positive induced gain. -/
theorem ofEmpty (hk : 10 ≤ k) (up : k ≤ 11) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (low : ∀ g : Color, ∀ T : Finset (Vertex m), #T ≤ 4*k → edges (c.colourGraph g) T ≤ k*#T)
    (base : ∀ g : Color, ∀ H : Finset (Vertex m),
      (∀ B ⊆ H, ¬OddIn (c.colourGraph g) B → edges (c.colourGraph g) B ≤ k*#B) →
      edges (c.colourGraph g) H ≤ k*#H + (if k=10 then 248 else 301)) : False := by
  apply finish (by omega : 4 ≤ k) eq avoid (budget k)
    (fun _ _ _ => arithmetic hk up)
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,best⟩ := OddSmallRound.bestBip G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd G free
  obtain ⟨cap,paths⟩ := Low.bipartitePaths hk (by omega) eq avoid st col
  refine ⟨B,s,col,cap,order,paths,?_⟩
  by_cases empty : B = ∅
  · subst B
    have zero : edges G ∅ = 0 := by simp [edges]
    have cap := base g univ (by
      intro T _ h
      have p := best T h
      rw [zero,card_empty,Nat.mul_zero] at p
      simpa using p)
    unfold G at zero
    rw [zero,zero_add,sdiff_empty,card_empty,budget,if_pos rfl]
    exact cap
  have pos := nonempty_iff_ne_empty.mpr empty
  have v := growLow hk up eq avoid (subset_univ B) st pos free (fun T _ => best T) (low g)
  have t := congrArg (fun u => k*u) (card_sdiff_add_card_eq_card (subset_univ B))
  rw [Nat.mul_add] at t
  rw [budget,if_neg (card_pos.mpr pos).ne']
  omega

#print axioms Erdos556.OddLowRound.array
#print axioms Erdos556.OddLowRound.finish
#print axioms Erdos556.OddLowRound.ofEmpty
end Erdos556.OddLowRound
