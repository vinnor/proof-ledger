import Erdos556.OddSmall

/-! A short overlap rounding criterion. We pay for opposite cells
of the two largest bipartitions, without orienting unpaid edges.
The triple intersection contains only the eight possible bit labels.
The resulting convex bound is attained at the candidate excesses
(4k+1-L,L,9), where L is the corrected outsider floor. -/
namespace Erdos556.OddSmallRound
open Finset SimpleGraph Six Levels OddGeneral OddAggregate

variable {m k : ℕ} {c : Coloring m}

private def value (k x : ℕ) := x*x+4*k*x

private theorem profile (hk : 16 ≤ k) (up : k ≤ 22) :
    value k (4*k+1-3*k/2) + value k (3*k/2) + value k 9 + 12*(15*k-142) <
      4*k*(8*k+1) := by
  rcases show k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem square {x y A B : ℕ} (ord : y ≤ x) (high : x ≤ A) (ba : B ≤ A) :
    x*x + y*y + (A+B)*(y+B) ≤ A*A + B*B + (x+y)*(y+B) := by
  have c := Nat.mul_le_mul_left (A-x) (show y+B ≤ x+A by omega)
  have e : (A-x)*x+x*x = A*x := by
    rw [← Nat.add_mul, Nat.sub_add_cancel high]
  have f : (A-x)*A+x*A = A*A := by
    rw [← Nat.add_mul, Nat.sub_add_cancel high]
  have g : (A-x)*(y+B)+x*(y+B) = A*(y+B) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel high]
  rw [Nat.mul_add (A-x) x, Nat.mul_comm A x] at *
  rw [Nat.add_mul A, Nat.add_mul x, Nat.mul_add B, Nat.mul_add y, Nat.mul_comm B y]
  omega

private theorem convex (hk : 16 ≤ k) {x y z : ℕ} (a : x ≤ 4*k+1-3*k/2)
    (b : y ≤ x) (c : z ≤ y) (sz : z=0 ∨ x+y+z ≤ 4*k+10) :
    value k x + value k y + value k z ≤
      value k (4*k+1-3*k/2) + value k (3*k/2) + value k 9 + 8*k*(x+y-(4*k+1)) := by
  let A := 4*k+1-3*k/2
  let B := 3*k/2
  have ba : B ≤ A := by unfold A B;omega
  have total : A+B=4*k+1 := by unfold A B;omega
  have s := square b a ba
  change x*x + y*y + (A+B)*(y+B) ≤ A*A + B*B + (x+y)*(y+B) at s
  have yh : y+B ≤ 4*k+1 := by unfold B;omega
  have zl : z+9 ≤ y+B := by unfold B;omega
  have parts : x+y+z ≤ 4*k+10 ∨ z=0 := sz.symm
  have head : (x+y+z)*(4*k) = x*(4*k)+y*(4*k)+z*(4*k) := by grind
  have tail : (A+B+9)*(4*k) = A*(4*k)+B*(4*k)+9*(4*k) := by grind
  change value k x + value k y + value k z ≤
    value k A + value k B + value k 9 + 8*k*(x+y-(4*k+1))
  simp only [value,Nat.mul_comm (4*k),Nat.mul_comm (8*k)]
  by_cases lt : x+y ≤ A+B
  · have sum : x+y+z ≤ A+B+9 := by omega
    have h := Nat.mul_le_mul_right (4*k) sum
    have smooth := Nat.mul_le_mul_left (A+B-(x+y)) zl
    have w := Nat.mul_le_mul_right (z+9) sum
    have norm (u : ℕ) : (A+B-(x+y))*u + (x+y)*u = (A+B)*u := by
      rw [← Nat.add_mul,Nat.sub_add_cancel lt]
    have v := norm (z+9)
    have q := norm (y+B)
    rw [Nat.add_mul (x+y), Nat.add_mul (A+B), Nat.mul_add z, Nat.mul_add 9] at w
    omega
  let e := x+y-(4*k+1)
  have diff : x+y = A+B+e := by unfold e;omega
  have un : (x+y)*(y+B) = (A+B)*(y+B)+e*(y+B) := by rw [diff,Nat.add_mul]
  have pay := Nat.mul_le_mul_left e yh
  rw [Nat.mul_add _ _ 1, Nat.mul_one] at pay
  have ev : e*(8*k)=e*(4*k)+e*(4*k) := by grind
  have low := Nat.mul_le_mul_left e (show 1 ≤ 4*k by omega)
  rw [Nat.mul_one] at low
  change x*x+x*(4*k)+(y*y+y*(4*k))+(z*z+z*(4*k)) ≤
    A*A+A*(4*k)+(B*B+B*(4*k))+(9*9+9*(4*k))+e*(8*k)
  rcases parts with sum|empty
  · have h := Nat.mul_le_mul_right (4*k) (show x+y+z ≤ A+B+9 by omega)
    have q := Nat.mul_le_mul (show z ≤ 9 by omega) (show z ≤ 9 by omega)
    omega
  · have q : e ≤ 4*k := by unfold e;omega
    have h := congrArg (fun u => u*(4*k)) diff
    simp only [Nat.add_mul] at h
    rw [empty,Nat.zero_mul,Nat.zero_mul]
    omega

private def total (f : Vertex m → Vertex m → ℕ) := ∑ x, ∑ y, f x y
private def box (A B : Finset (Vertex m)) (x y : Vertex m) := if x ∈ A ∧ y ∈ B then 1 else 0
private def piece (A : Finset (Vertex m)) (s : Vertex m → Bool) (b : Bool) := A.filter (s · = b)
private def cross (A : Finset (Vertex m)) (s : Vertex m → Bool) (x y : Vertex m) :=
  if x ∈ A ∧ y ∈ A ∧ s x ≠ s y then 1 else 0
private def both (U : Finset (Vertex m)) (s t : Vertex m → Bool) (x y : Vertex m) :=
  if x ∈ U ∧ y ∈ U ∧ s x ≠ s y ∧ t x ≠ t y then 1 else 0

private theorem sumBox (A B : Finset (Vertex m)) : total (box A B) = #A * #B := by
  unfold total box
  have row (x : Vertex m) :
      (∑ y : Vertex m, if x ∈ A ∧ y ∈ B then 1 else 0 : ℕ) = if x ∈ A then #B else 0 := by
    by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [row]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]

private theorem split (A : Finset (Vertex m)) (s : Vertex m → Bool) :
    #(piece A s true) + #(piece A s false) = #A := by
  simpa [piece] using card_filter_add_card_filter_not (s:=A) (fun x => s x = true)

private theorem totalAdd (f g : Vertex m → Vertex m → ℕ) :
    total (fun x y => f x y + g x y) = total f + total g := by
  simp only [total,sum_add_distrib]

private theorem sumCross (A : Finset (Vertex m)) (s : Vertex m → Bool) :
    2 * total (cross A s) ≤ #A * #A := by
  let a := piece A s true
  let b := piece A s false
  have eq : cross A s = fun x y => box a b x y + box b a x y := by
    funext x y
    cases p : s x <;> cases q : s y <;> simp [cross,box,a,b,piece,p,q]
  have ab : #a + #b = #A := split A s
  rw [eq,totalAdd,sumBox,sumBox,←ab]
  have prod : #a * #b + #b * #a ≤ #a * #a + #b * #b := by
    rcases le_total #a #b with h|h
    · have p := Nat.mul_le_mul_right (#b-#a) h
      rw [Nat.mul_sub,Nat.mul_sub] at p
      have y := Nat.mul_le_mul_left #a h
      have z := Nat.mul_le_mul_left #b h
      omega
    have p := Nat.mul_le_mul_right (#a-#b) h
    rw [Nat.mul_sub,Nat.mul_sub] at p
    have y := Nat.mul_le_mul_left #a h
    have z := Nat.mul_le_mul_left #b h
    omega
  simp only [Nat.add_mul,Nat.mul_add]
  omega

private theorem opposite {x y : ℕ} (hx : x ≤ 2*k) (hy : y ≤ 2*k) :
    2*k*(x+y) ≤ x*y + 2*k*(2*k) := by
  have p := Nat.mul_le_mul_right (2*k-y) hx
  rw [Nat.mul_sub,Nat.mul_sub] at p
  have q := Nat.mul_le_mul_left x hy
  have z := Nat.mul_le_mul_left (2*k) hy
  rw [Nat.mul_comm x (2*k)] at p q
  rw [Nat.mul_add];omega

private theorem sumBoth (U : Finset (Vertex m)) (s t : Vertex m → Bool)
    (cap : ∀ a b, #(piece (piece U s a) t b) ≤ 2*k) :
    4*k*(#U-4*k) ≤ total (both U s t) := by
  let F := fun a b => piece (piece U s a) t b
  have eq : both U s t = fun x y => (box (F true true) (F false false) x y +
      box (F false false) (F true true) x y) + (box (F true false) (F false true) x y +
      box (F false true) (F true false) x y) := by
    funext x y
    cases a : s x <;> cases b : s y <;> cases p : t x <;> cases q : t y <;>
      simp [both,box,F,piece,a,b,p,q]
  rw [eq,totalAdd,totalAdd,totalAdd,sumBox,sumBox,sumBox,sumBox]
  have ord : #(F true true)+#(F false false)+(#(F true false)+#(F false true)) = #U := by
    unfold F
    have a := split (piece U s true) t
    have b := split (piece U s false) t
    have h := split U s
    omega
  have p := opposite (cap true true) (cap false false)
  have q := opposite (cap true false) (cap false true)
  have u := Nat.add_le_add p q
  change 2*k*(#(F true true)+#(F false false))+2*k*(#(F true false)+#(F false true)) ≤
    #(F true true) * #(F false false)+2*k*(2*k)+(#(F true false) * #(F false true)+2*k*(2*k)) at u
  rw [← Nat.mul_add,ord] at u
  rw [Nat.mul_sub,Nat.mul_comm #(F false false),Nat.mul_comm #(F false true)]
  have a : 4*k * #U = 2*(2*k * #U) := by grind
  have b : 4*k*(4*k) = 4*(2*k*(2*k)) := by grind
  omega

private theorem arrange (f : Color → ℕ) : ∃ i j g, i ≠ j ∧ i ≠ g ∧ j ≠ g ∧
    f j ≤ f i ∧ f g ≤ f j := by
  by_cases h : f 0 ≤ f 1
  · by_cases a : f 1 ≤ f 2
    · exact ⟨2,1,0,by decide,by decide,by decide,a,h⟩
    by_cases b : f 0 ≤ f 2
    · exact ⟨1,2,0,by decide,by decide,by decide,by omega,b⟩
    exact ⟨1,0,2,by decide,by decide,by decide,h,by omega⟩
  by_cases a : f 0 ≤ f 2
  · exact ⟨2,0,1,by decide,by decide,by decide,a,by omega⟩
  by_cases b : f 1 ≤ f 2
  · exact ⟨0,2,1,by decide,by decide,by decide,by omega,b⟩
  exact ⟨0,1,2,by decide,by decide,by decide,by omega,by omega⟩

private theorem allThree : ∀ i j g : Color, i ≠ j → i ≠ g → j ≠ g →
    ∀ u : Color, u=i ∨ u=j ∨ u=g := by decide +kernel

private theorem edgeTotal (c : Coloring m) {i j g : Color}
    (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g) (eq : m = 8*k+1) :
    edges (c.colourGraph i) univ + edges (c.colourGraph j) univ +
      edges (c.colourGraph g) univ = 4*k*m := by
  let F := fun h => pair (c.colourGraph h) univ univ
  have each (x y : Vertex m) :
      F i x y + F j x y + F g x y = if x=y then 0 else 1 := by
    have d := allThree i j g ij ig jg (c.color x y)
    simp only [F,pair,mem_univ,true_and]
    change (if x ≠ y ∧ c.color x y = i then 1 else 0) +
      (if x ≠ y ∧ c.color x y = j then 1 else 0) +
      (if x ≠ y ∧ c.color x y = g then 1 else 0) = _
    split_ifs <;> grind
  have row (x : Vertex m) : (∑ y, if x=y then (0:ℕ) else 1) = 8*k := by
    have a := sum_congr (s₁:=univ) rfl fun y _ =>
      (show (if x=y then (0:ℕ) else 1) + (if x=y then 1 else 0) = 1 by split <;> decide)
    rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _),sum_const,smul_eq_mul,
      card_univ,Fintype.card_fin,mul_one] at a
    omega
  have all := sum_congr (s₁:=univ) rfl fun x _ => sum_congr (s₁:=univ) rfl fun y _ => each x y
  simp only [F,sum_add_distrib,pairSum,hand,row,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin] at all
  have id : m*(8*k)=2*(4*k*m) := by grind
  omega

private theorem duplicate (c : Coloring m) {i j : Color} (ij : i ≠ j)
    {A B : Finset (Vertex m)} {s t : Vertex m → Bool}
    (sa : ∀ x ∈ A, ∀ y ∈ A, (c.colourGraph i).Adj x y → s x ≠ s y)
    (tb : ∀ x ∈ B, ∀ y ∈ B, (c.colourGraph j).Adj x y → t x ≠ t y) :
    2*edges (c.colourGraph i) A + 2*edges (c.colourGraph j) B +
      total (both (A ∩ B) s t) ≤ total (cross A s) + total (cross B t) := by
  let F := pair (c.colourGraph i) A A
  let G := pair (c.colourGraph j) B B
  have step (x y : Vertex m) :
      F x y + G x y + both (A ∩ B) s t x y ≤ cross A s x y + cross B t x y := by
    have u : F x y = 0 ∨ F x y = 1 ∧ cross A s x y = 1 ∧ c.color x y = i := by
      unfold F pair
      split
      · next h => exact Or.inr ⟨rfl,if_pos ⟨h.1,h.2.1,sa x h.1 y h.2.1 h.2.2⟩,h.2.2.2⟩
      exact Or.inl rfl
    have v : G x y = 0 ∨ G x y = 1 ∧ cross B t x y = 1 ∧ c.color x y = j := by
      unfold G pair
      split
      · next h => exact Or.inr ⟨rfl,if_pos ⟨h.1,h.2.1,tb x h.1 y h.2.1 h.2.2⟩,h.2.2.2⟩
      exact Or.inl rfl
    have f : F x y + G x y ≤ 1 := by
      rcases u with h|⟨a,b,d⟩ <;> rcases v with h'|⟨a',b',d'⟩ <;>
        first | omega | exact False.elim (ij (d.symm.trans d'))
    unfold both
    split
    · next h =>
      obtain ⟨a,b⟩ := mem_inter.mp h.1
      obtain ⟨a',b'⟩ := mem_inter.mp h.2.1
      rw [show cross A s x y=1 from if_pos ⟨a,a',h.2.2.1⟩,
        show cross B t x y=1 from if_pos ⟨b,b',h.2.2.2⟩]
      omega
    omega
  have z := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => step x y
  simp only [F,G,sum_add_distrib,pairSum,hand] at z
  exact z

private theorem individual (c : Coloring m) {g : Color} {A : Finset (Vertex m)}
    {s : Vertex m → Bool}
    (sa : ∀ x ∈ A, ∀ y ∈ A, (c.colourGraph g).Adj x y → s x ≠ s y) :
    2*edges (c.colourGraph g) A ≤ total (cross A s) := by
  have step (x y : Vertex m) : pair (c.colourGraph g) A A x y ≤ cross A s x y := by
    unfold pair
    split
    · next h => exact le_of_eq (if_pos ⟨h.1,h.2.1,sa x h.1 y h.2.1 h.2.2⟩).symm
    exact Nat.zero_le _
  have z := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => step x y
  rw [pairSum,hand] at z
  exact z

private theorem limits (hk : 16 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1))
    {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    {A B C : Finset (Vertex m)} {s t u : Vertex m → Bool}
    (sa : ∀ x ∈ A, ∀ y ∈ A, (c.colourGraph i).Adj x y → s x ≠ s y)
    (tb : ∀ x ∈ B, ∀ y ∈ B, (c.colourGraph j).Adj x y → t x ≠ t y)
    (uc : ∀ x ∈ C, ∀ y ∈ C, (c.colourGraph g).Adj x y → u x ≠ u y) :
    #A + #B + #C ≤ 2*m+8 ∧
    4*k*(#(A ∩ B)-4*k) ≤ total (both (A ∩ B) s t) := by
  let U := A ∩ B
  have forced (x) (hx : x ∈ U) (y) (hy : y ∈ U) (ne : x ≠ y)
      (a : s x = s y) (b : t x = t y) : c.color x y = g := by
    obtain ⟨xa,xb⟩ := mem_inter.mp hx
    obtain ⟨ya,yb⟩ := mem_inter.mp hy
    rcases allThree i j g ij ig jg (c.color x y) with h|h|h
    · exact False.elim (sa x xa y ya ⟨ne,h⟩ a)
    · exact False.elim (tb x xb y yb ⟨ne,h⟩ b)
    exact h
  constructor
  · let v := fun x => (s x,t x,u x)
    have dist : Set.InjOn v ↑(U ∩ C : Finset (Vertex m)) := by
      intro x hx y hy e
      have a : s x=s y ∧ t x=t y ∧ u x=u y := by simpa [v] using e
      obtain ⟨xv,xc⟩ := mem_inter.mp hx
      obtain ⟨yv,yc⟩ := mem_inter.mp hy
      by_contra ne
      exact uc x xc y yc ⟨ne,forced x xv y yv ne a.1 a.2.1⟩ a.2.2
    have sm : #(U ∩ C) ≤ 8 := by
      rw [← card_image_of_injOn dist]
      exact (card_le_univ _).trans (by decide)
    have a : #(A ∪ B) ≤ m := (card_le_univ _).trans (by simp)
    have b : #(U ∪ C) ≤ m := (card_le_univ _).trans (by simp)
    have p : #(A ∪ B) + #U = #A + #B := card_union_add_card_inter A B
    have q := card_union_add_card_inter U C
    omega
  · apply sumBoth
    intro a b
    let L := piece (piece U s a) t b
    have cl : Repair.Clique c g L.toList := by
      intro x hx y hy ne
      obtain ⟨o,p⟩ := mem_filter.mp (mem_toList.mp hx)
      obtain ⟨v,w⟩ := mem_filter.mp (mem_toList.mp hy)
      obtain ⟨xu,f⟩ := mem_filter.mp o
      obtain ⟨yu,h⟩ := mem_filter.mp v
      exact forced x xu y yu ne (f.trans h.symm) (p.trans w.symm)
    change #L ≤ 2*k
    by_contra! big
    exact avoid (Repair.cliqueCycle cl (nodup_toList _) (by omega) (by rw [length_toList];omega))

private theorem balance {A : Finset (Vertex m)} (h : A = ∅ ∨ 4*k < #A) :
    #A * #A + 4*(k * #(univ \ A)) = value k (#A-4*k) + 4*k*m := by
  have v : #(univ \ A) + #A = m := (card_sdiff_add_card_eq_card (subset_univ A)).trans (by simp)
  have z := congrArg (fun q => 4*k*q) v
  rw [Nat.mul_add] at z
  rw [←Nat.mul_assoc]
  unfold value
  rcases h with h|h
  · subst A
    simp at z ⊢
  have p : #A = (#A-4*k)+4*k := by omega
  have f : #A * #A = (#A-4*k)*(#A-4*k) + 4*k*(#A-4*k) + 4*k * #A := by
    let r := #A-4*k
    suffices ∀ a : ℕ, a = r+4*k → a*a = r*r+4*k*r+4*k*a from this _ p
    intro a e;rw [e];grind
  omega

/-- Overlap rounding at a uniform linear allowance on each colour. -/
theorem finish (hk : 16 ≤ k) (up : k ≤ 22) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (cores : ∀ g : Color, ∃ B : Finset (Vertex m), ∃ s : Vertex m → Bool,
      (∀ x ∈ B, ∀ y ∈ B, (c.colourGraph g).Adj x y → s x ≠ s y) ∧
      (3*k)/2 ≤ #(univ \ B) ∧ (B = ∅ ∨ 4*k < #B) ∧
      edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
        k * #(univ \ B) + (15*k-142)) : False := by
  choose B s side floor order pay using cores
  obtain ⟨i,j,g,ij,ig,jg,h₁,h₂⟩ := arrange fun a => #(B a)
  have budget := edgeTotal c ij ig jg eq
  have ab := duplicate c ij (side i) (side j)
  have cc := individual c (side g)
  obtain ⟨sum,dup⟩ := limits hk avoid ij ig jg (side i) (side j) (side g)
  let x := #(B i)-4*k
  let y := #(B j)-4*k
  let z := #(B g)-4*k
  have hb : #(univ \ B i) + #(B i) = m :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans (by simp)
  have high : x ≤ 4*k+1-3*k/2 := by unfold x; have := floor i;omega
  have b : y ≤ x := Nat.sub_le_sub_right h₁ _
  have a : z ≤ y := Nat.sub_le_sub_right h₂ _
  have sz : z=0 ∨ x+y+z ≤ 4*k+10 := by unfold x y z;omega
  have arithmetic := convex hk high b a sz
  have law := profile hk up
  rw [←eq] at law
  have le : #(B i ∪ B j) ≤ m := (card_le_univ _).trans (by simp)
  have u := card_union_add_card_inter (B i) (B j)
  have v : x+y-(4*k+1) ≤ #(B i ∩ B j)-4*k := by unfold x y;omega
  have w := (Nat.mul_le_mul_left (4*k) v).trans dup
  have factor : 8*k*(x+y-(4*k+1)) = 2*(4*k*(x+y-(4*k+1))) := by grind
  have xa := sumCross (B i) (s i)
  have xb := sumCross (B j) (s j)
  have xc := sumCross (B g) (s g)
  have p := pay i
  have q := pay j
  have r := pay g
  have a₁ := balance (order i)
  have a₂ := balance (order j)
  have a₃ := balance (order g)
  unfold x y z at arithmetic
  unfold x y at factor w
  omega

section Optimum
open OddBlock
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V}

private theorem incident (x : V) (out : x ∉ B) :
    edges G (insert x B) = edges G B + d G B x := by
  have a := split_edges G (U:=insert x B) (singleton_subset_iff.mpr (mem_insert_self x B))
  have rem : (insert x B) \ {x} = B := by rw [sdiff_singleton_eq_erase,erase_insert out]
  have zero : edges G {x} = 0 := by
    have := bound_edges G {x}
    simpa [pairs] using this
  simpa [rem,zero] using a

theorem strictInsert (h : strict G k B) (x : V) (out : x ∉ B) (big : k < d G B x) :
    strict G k (insert x B) := by
  intro R rs
  rw [incident G x out,card_insert_of_notMem out,Nat.mul_add,Nat.mul_one]
  have sub : R.erase x ⊆ B := by
    intro y hy
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    exact (mem_insert.mp (rs.1 m)).resolve_left ne
  by_cases m : x ∈ R
  · have proper : R.erase x ⊂ B := by
      refine ⟨sub,?_⟩
      intro s
      apply rs.2
      rw [Subset.antisymm s sub,insert_erase m]
    have gain := h _ proper
    have de : d G (R.erase x) x ≤ d G B x :=
      card_le_card (filter_subset_filter _ sub)
    have e := incident G (B:=R.erase x) x (notMem_erase _ _)
    rw [insert_erase m] at e
    have q := congrArg (fun t => k*t) (card_erase_add_one m)
    rw [Nat.mul_add, Nat.mul_one] at q
    omega
  rw [erase_eq_of_notMem m] at sub
  by_cases other : B ⊆ R
  · rw [Subset.antisymm sub other];omega
  have p := h _ ⟨sub,other⟩
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem avoidSub (h : ¬OddIn G B) (sub : A ⊆ B) : ¬OddIn G A := by
  rintro ⟨n,hn,odd,f,fi,fm,fe⟩
  exact h ⟨n,hn,odd,f,fi,fun i => sub (fm i),fe⟩

theorem bestBip [Fintype V] (k : ℕ) :
    ∃ B, ¬OddIn G B ∧ strict G k B ∧ (B = ∅ ∨ 4*k < #B) ∧
      ∀ R : Finset V, ¬OddIn G R → edges G R + k * #B ≤ edges G B + k * #R := by
  classical
  let F := univ.filter fun T : Finset V => ¬OddIn G T
  let f := fun T => (edges G T : ℤ) - ↑(k * #T)
  have nil : (∅ : Finset V) ∈ F :=
    mem_filter.mpr ⟨mem_univ _,fun h => by have := odd_size G h; simp at this⟩
  obtain ⟨A,ha,max⟩ := exists_max_image F f ⟨_,nil⟩
  obtain ⟨B,bs,st,ge⟩ := optimize G A k
  have free := avoidSub G (mem_filter.mp ha).2 bs
  have best (R : Finset V) (h : ¬OddIn G R) :
      edges G R + k * #B ≤ edges G B + k * #R := by
    have q := max R (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold f at q;omega
  refine ⟨B,free,st,?_,best⟩
  by_cases z : B = ∅
  · exact Or.inl z
  right
  have p := st ∅ (empty_ssubset.mpr (nonempty_iff_ne_empty.mpr z))
  rw [card_empty,Nat.mul_zero] at p
  have t := mantel G free
  by_contra! small
  have u := Nat.mul_le_mul_right (#B) small
  rw [Nat.mul_assoc] at u
  omega

end Optimum

/-- Pass from strict gain and the bipartizing singleton test to the
exact overlap contradiction. -/
theorem ofGain (hk : 16 ≤ k) (up : k ≤ 22) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (gain : ∀ g : Color, ∀ H : Finset (Vertex m), strict (c.colourGraph g) k H →
      ∃ B : Finset (Vertex m), ¬ OddBlock.OddIn (c.colourGraph g) B ∧
        edges (c.colourGraph g) H + k * #B ≤ edges (c.colourGraph g) B + k * #H + (15*k-142))
    (single : ∀ g : Color, ∀ H : Finset (Vertex m), strict (c.colourGraph g) k H →
      ∀ x ∈ H, ¬ OddBlock.OddIn (c.colourGraph g) (H.erase x) →
      ¬ OddBlock.OddIn (c.colourGraph g) H) : False := by
  apply finish hk up eq avoid
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,best⟩ := bestBip G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd _ free
  refine ⟨B,s,col,?_,order,?_⟩
  · apply floorWithLoss (σ:=0) (by omega) eq avoid g B s col
    intro x out
    rw [Nat.add_zero]
    by_contra! big
    have good := single g _ (strictInsert G st x out big) x (mem_insert_self x B)
      (by rwa [erase_insert out])
    have h := best _ good
    rw [incident G x out,card_insert_of_notMem out,Nat.mul_add,Nat.mul_one] at h
    unfold G at *
    omega
  · obtain ⟨H,_,hs,opt⟩ := optimize G univ k
    obtain ⟨A,af,lo⟩ := gain g H hs
    have a := best A af
    have t := congrArg (fun u => k*u) (card_sdiff_add_card_eq_card (subset_univ B))
    rw [Nat.mul_add] at t
    unfold G at *
    omega

#print axioms Erdos556.OddSmallRound.finish
#print axioms Erdos556.OddSmallRound.strictInsert
#print axioms Erdos556.OddSmallRound.bestBip
#print axioms Erdos556.OddSmallRound.ofGain
end Erdos556.OddSmallRound
