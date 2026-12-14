import Erdos556.NineLarge

/-! Supplement H, simultaneous contact and marginal prices.
The external point is counted in the contact test throughout. -/
namespace Erdos556.Nine.Large.Price
namespace Budget

def dim (h b : Nat) := 33-b-2*h
def lim (h X Y : Nat) := if h=2 then 4 else if 4≤X ∧ 4≤Y then 3 else 2
def offset (h X : Nat) := min (5-h) (X-1)

def ceiling (w q : Nat) := if w ≤ 2*q then q*(w-q) else w*w/4

def iceCap (h b X Y : Nat) :=
  let p := offset h X
  let q := offset h Y
  let w := dim h b-p-q
  ceiling w (max (X-p) (Y-q)) - (X-p)*(Y-q)

def posCap (h X Y : Nat) := min (X*(Y-(5-h))) (Y*(X-(5-h)))

def raw (h b X Y : Nat) :=
  h*dim h b + 5*(X+Y+h*h+lim h X Y) - 5*(8*h+1)

def augmented (h b X Y : Nat) :=
  raw h b X Y + (5-h-1)*posCap h X Y

def demand (h b X Y : Nat) := 175-8*h-b*(b-1)/2-iceCap h b X Y
def base (b : Nat) := if b=1 then 12 else 5
def maxD (h b X Y : Nat) :=
  (augmented h b X Y - (5-h)*(4*dim h b - iceCap h b X Y))/5

def screen (h b X Y : Nat) :=
  let r := 5-h
  let k := demand h b X Y
  let Q := augmented h b X Y
  let R := raw h b X Y
  decide (r*k + (5-r*b)*base b > Q + (r*b-5)*maxD h b X Y ∨
    (b≤5 ∧ k + (5-b)*base b > R))

def check (h b X Y : Nat) :=
  if 5-h ≤ X ∧ 5-h ≤ Y ∧ X+Y ≤ dim h b then screen h b X Y else true

set_option maxHeartbeats 900000 in
set_option maxRecDepth 4096 in
theorem checked : ∀ h : Fin 2, ∀ b : Fin 6, ∀ X Y : Fin 17,
    check (h.val+2) (b.val+1) X.val Y.val = true := by
  decide +kernel

theorem sq (i j : Nat) : 4*(i*j) ≤ (i+j)*(i+j) := by
  rcases Nat.le_total i j with t|t
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w i]
    omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w j]
    omega

theorem ceiling_bound {i j q : Nat} (low : q ≤ max i j) :
    i*j ≤ ceiling (i+j) q := by
  unfold ceiling
  split
  · rcases le_max_iff.mp low with left|right
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le left
      have u := Nat.mul_le_mul_left r (show j ≤ q by omega)
      rw [show q+r+j-q=r+j by omega,Nat.add_mul,Nat.mul_add,Nat.mul_comm q r];omega
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le right
      have u := Nat.mul_le_mul_right r (show i ≤ q by omega)
      rw [show i+(q+r)-q=i+r by omega,Nat.mul_add,Nat.mul_add,Nat.mul_comm q i];omega
  have := sq i j;omega

theorem fringe {h b X Y u v Z : Nat} (length : X+u+Y+v=dim h b)
    (cap : Z ≤ u*v+u*(Y-offset h Y)+(X-offset h X)*v) :
    Z ≤ iceCap h b X Y := by
  let p := X-offset h X
  let q := Y-offset h Y
  have d : dim h b-offset h X-offset h Y=(u+p)+(v+q) := by
    unfold p q offset;omega
  have bound := ceiling_bound (i:=u+p) (j:=v+q)
    (show max p q ≤ max (u+p) (v+q) by omega)
  unfold iceCap
  dsimp only
  rw [d]
  change Z ≤ ceiling _ (max p q)-p*q
  change Z ≤ u*v+u*q+p*v at cap
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add] at bound
  omega

theorem impossible {h b X Y d E W Z : Nat}
    (hlo : 2 ≤ h) (hhi : h ≤ 3) (blo : 1 ≤ b) (bhi : b ≤ 6)
    (xl : 5-h ≤ X) (yl : 5-h ≤ Y) (xu : X≤16) (yu : Y≤16)
    (size : X+Y ≤ dim h b) (dl : base b ≤ d)
    (hot : E ≤ posCap h X Y) (cold : Z ≤ iceCap h b X Y)
    (profit : 4*dim h b ≤ E+W+Z)
    (total : 175 ≤ 8*h + b*(b-1)/2 + E+W+Z + b*d)
    (paid : 5*d + (5-h)*W + E ≤ raw h b X Y) : False := by
  have test : check h b X Y=true := by
    have c := checked ⟨h-2,by omega⟩ ⟨b-1,by omega⟩ ⟨X,by omega⟩ ⟨Y,by omega⟩
    change check (h-2+2) (b-1+1) X Y = true at c
    rwa [Nat.sub_add_cancel hlo,Nat.sub_add_cancel blo] at c
  unfold check screen at test
  rw [if_pos ⟨xl,yl,size⟩] at test
  simp only [decide_eq_true_eq] at test
  let r := 5-h
  let K := demand h b X Y
  have need : K ≤ E+W+b*d := by unfold K demand;omega
  have aug : 5*d+r*(E+W) ≤ augmented h b X Y := by
    have t := Nat.mul_le_mul_left (r-1) hot
    unfold augmented
    rw [Nat.mul_add,show r*E=(r-1)*E+E by
      rw [← Nat.succ_mul,Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1≤r by unfold r;omega)]]
    change 5*d+r*W+E ≤ _ at paid
    change _ ≤ raw h b X Y+(r-1)*posCap h X Y
    omega
  have high : d ≤ maxD h b X Y := by
    have e := Nat.mul_le_mul_left r (show 4*dim h b-iceCap h b X Y ≤ E+W by omega)
    change d ≤ (augmented h b X Y-r*(4*dim h b-iceCap h b X Y))/5
    omega
  rcases test with p|⟨small,p⟩
  · have l := Nat.mul_le_mul_left r need
    rw [Nat.mul_add,←Nat.mul_assoc r b d] at l
    have u := Nat.mul_le_mul_left (r*b-5) high
    have v := Nat.mul_le_mul_left (5-r*b) dl
    have eq : (r*b-5)*d + 5*d = (5-r*b)*d + r*b*d := by
      rw [← Nat.add_mul,← Nat.add_mul,show r*b-5+5=5-r*b+r*b by omega]
    change r*K + (5-r*b)*base b > augmented h b X Y+(r*b-5)*maxD h b X Y at p
    omega
  · have w := Nat.mul_le_mul_right W (show 1 ≤ 5-h by omega)
    rw [Nat.one_mul] at w
    have e := Nat.mul_le_mul_left (5-b) dl
    have eq : (5-b)*d+b*d=5*d := by rw [← Nat.add_mul,Nat.sub_add_cancel small]
    unfold K at need
    omega
end Budget
end Erdos556.Nine.Large.Price

namespace Erdos556.Nine.Large
open Core Repair Detour Finset
variable {c : Coloring 33} {g : Color} {B L R : Mask 33}
    {P : List (Vertex 33)} {x a d u v z : Vertex 33} {b : Bool}

def seen (c : Coloring 33) (g : Color) (B L : Mask 33)
    (x : Vertex 33) (P : List (Vertex 33)) (z : Vertex 33) (b : Bool) :=
  (hot c g B L x P b).filter fun y => c.color z y=g

theorem active_hot : active c g B L P b ⊆ hot c g B L x P b := by
  intro y hy
  obtain ⟨m,k⟩ := mem_filter.mp hy
  obtain ⟨e,p⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨e,Nat.lt_add_right _ p⟩,k⟩

theorem seenMem (m : u ∈ seen c g B L x P z b) (lz : L z = !b) :
    u ∈ exterior B P ∧ L u=b ∧ c.color z u=g ∧ u≠z ∧ 0 < wt c g P x u := by
  obtain ⟨a,e⟩ := mem_filter.mp m
  obtain ⟨r,k⟩ := mem_filter.mp a
  obtain ⟨s,w⟩ := mem_filter.mp r
  refine ⟨s,k,e,?_,w⟩
  rintro rfl
  rw [k] at lz
  cases b <;> simp at lz

namespace Trial
variable (t : Trial c g B L R x a d P)
include t

theorem floor (b : Bool) : 5-P.length/2 ≤ #(hot c g B L x P b) := by
  have l := t.len
  have f := (t.seed.activeFloor b).trans (card_le_card (active_hot (x:=x)))
  unfold need Detour.Price.r Detour.Price.y Detour.Price.h Detour.Price.H at f
  split at f <;> omega

theorem bound (avoid : ¬ HasMonoCycle c 9) (b : Bool) : #(hot c g B L x P b) ≤ 16 := by
  let T := if b then L else R
  have sub : hot c g B L x P b ⊆ (verts T).toFinset := by
    intro i hi
    obtain ⟨m,l⟩ := mem_filter.mp hi
    have e := (mem_sdiff.mp (mem_filter.mp m).1).1
    have s := mem_verts.mp (List.mem_toFinset.mp e)
    rw [← t.seed.core.union] at s
    exact List.mem_toFinset.mpr (mem_verts.mpr (by cases b <;> simp_all only
      [T,join,Bool.or_eq_true,Bool.false_eq_true,false_or,if_false,if_true]))
  have h := card_le_card sub
  rw [List.toFinset_card_of_nodup (distinctVerts _),verts_length] at h
  obtain ⟨p,q,_⟩ := t.seed.core.sizeBounds avoid (even14OfAvoid avoid)
  unfold T at h;split at h <;> omega

theorem supply
    (over : #(hot c g B L x P b) < #(seen c g B L x P z b) + (5-P.length/2))
    (i : Nat) (pos : 1 ≤ i) (hi : i ≤ P.length) (side : b=true ↔ i%2=0) :
    ∃ y ∈ seen c g B L x P z b, i ∈ hits c g L P x y := by
  let j : Fin P.length := ⟨i-1,by omega⟩
  have k : L (P.get j)= !b := by
    have a := t.seed.atLabel j
    change _ ↔ (i-1)%2=0 at a
    revert a side
    cases L (P.get j) <;> cases b <;> simp <;> omega
  let A := hot c g B L x P b
  let D := seen c g B L x P z b
  have le : D ⊆ A := filter_subset ..
  have e := card_sdiff_add_card_eq_card le
  by_contra! bad
  have sub : (active c g B L P b).filter (fun y => j ∈ labels c g P y) ⊆ A \ D := by
    intro y my
    obtain ⟨p,h⟩ := mem_filter.mp my
    exact mem_sdiff.mpr ⟨active_hot p,fun m => bad y m
      (by rw [← show j.val+1=i from Nat.sub_add_cancel pos];exact oldHit h)⟩
  have f := (t.seed.labelFloor _ k).trans (card_le_card sub)
  have l := t.len
  change #A < #D + (5-P.length/2) at over
  unfold need Detour.Price.r Detour.Price.y Detour.Price.h Detour.Price.H at f
  split at f <;> omega

theorem pair (mu : u ∈ exterior B P) (mv : v ∈ exterior B P)
    (ne : u≠v) (e : c.color u v=g)
    {i j : Nat} (a : i ∈ hits c g L P x u) (b : j ∈ hits c g L P x v)
    (next : i+1=j) : False := by
  exact t.splice (Q:=[u,v]) (by simp [mu,mv]) (by simp [ne]) (by simp [Green,e])
    (i:=⟨0,by simp⟩) (j:=⟨1,by simp⟩) (r:=i) (s:=j) (by simp) (by simpa using next.symm) a b

theorem distant (mz : z ∈ exterior B P) (lz : L z = !b)
    (mu : u ∈ seen c g B L x P z b) (mv : v ∈ seen c g B L x P z b)
    {i j : Nat} (a : i ∈ hits c g L P x u) (p : j ∈ hits c g L P x v)
    (next : i+2=j) : u=v := by
  obtain ⟨ou,_,zu,nu,_⟩ := seenMem mu lz
  obtain ⟨ov,_,zv,nv,_⟩ := seenMem mv lz
  by_contra ne
  exact t.splice (Q:=[u,z,v]) (by simp [ou,ov,mz]) (by simp [ne,nu,nv.symm])
    (by simp [Green,(c.symmetric u z).trans zu,zv])
    (i:=⟨0,by simp⟩) (j:=⟨2,by simp⟩) (r:=i) (s:=j) (by simp) (by simpa using next.symm) a p

theorem overfull (mz : z ∈ exterior B P) (lz : L z = !b)
    (over : #(hot c g B L x P b) < #(seen c g B L x P z b) + (5-P.length/2)) :
    wt c g P x z=0 ∧ #(seen c g B L x P z b) ≤ 1 := by
  have l := t.len
  constructor
  · by_contra! nz
    obtain ⟨i,m⟩ := card_pos.mp (show 0 < #(hits c g L P x z) by rw [hitCard];omega)
    obtain ⟨u,s,_⟩ := t.label mz m
    rw [lz] at s
    let j := if i < P.length then i+1 else i-1
    have step : i+1=j ∨ j+1=i := by unfold j;split <;> omega
    have side : b=true ↔ j%2=0 := by revert s;cases b <;> simp <;> omega
    obtain ⟨y,my,p⟩ := t.supply over j (by unfold j;split <;> omega) (by unfold j;split <;> omega) side
    obtain ⟨oy,_,zy,ne,_⟩ := seenMem my lz
    rcases step with e|e
    · exact t.pair mz oy ne.symm zy m p e
    exact t.pair oy mz ne ((c.symmetric _ _).trans zy) p m e
  let i := if b then 2 else 1
  have step : b=true ↔ i%2=0 := by cases b <;> simp [i]
  have low : 1 ≤ i ∧ i ≤ 2 := by unfold i;split <;> omega
  obtain ⟨u,mu,ui⟩ := t.supply over i low.1 (by omega) step
  obtain ⟨v,mv,vi⟩ := t.supply over (i+2) (by omega) (by omega) (by cases b <;> simp [i])
  have uv := t.distant mz lz mu mv ui vi rfl
  subst v
  have eq (y) (my : y ∈ seen c g B L x P z b) : y=u := by
    obtain ⟨oy,sy,_,_,w⟩ := seenMem my lz
    obtain ⟨j,jm⟩ := card_pos.mp (show 0 < #(hits c g L P x y) by rwa [hitCard])
    obtain ⟨upper,p,_⟩ := t.label oy jm
    rw [sy] at p
    have div : j%2=i%2 := by revert p; cases b <;> simp [i]
    have cases : j+2=i ∨ j=i ∨ j=i+2 ∨ j=i+4 ∨ j=i+6 := by omega
    rcases cases with e|e|e|e|e
    · exact t.distant mz lz my mu jm ui e
    · exact t.distant mz lz my mu jm vi (by omega)
    · exact (t.distant mz lz mu my ui jm e.symm).symm
    · exact (t.distant mz lz mu my vi jm (by omega)).symm
    obtain ⟨r,mr,ri⟩ := t.supply over (i+4) (by omega) (by omega) (by cases b <;> simp [i])
    exact (t.distant mz lz mr my ri jm (by omega)).symm.trans
      (t.distant mz lz mu mr vi ri (by omega)).symm
  exact card_le_one.mpr fun y my w mw => (eq _ my).trans (eq _ mw).symm

open Price

theorem unavailable (mz : z ∈ exterior B P) (lz : L z = !b) :
    let X := #(hot c g B L x P b)
    let h := P.length/2
    let taps := ∑ w ∈ hot c g B L x P b, arc c g L z w
    taps ≤ X - Budget.offset h X ∧ (0 < wt c g P x z → taps ≤ X-(5-h)) := by
  intro X h taps
  have le : taps ≤ #(seen c g B L x P z b) := by
    unfold taps
    simp only [arc,sum_boole,Nat.cast_id]
    apply card_le_card
    intro w m
    obtain ⟨u,_,k⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨u,k⟩
  unfold Budget.offset
  by_cases over : X < #(seen c g B L x P z b) + (5-h)
  · obtain ⟨zero,one⟩ := t.overfull mz lz over
    have low : 1 ≤ X := by
      have f := t.floor b
      have l := t.len
      unfold X; omega
    omega
  omega

theorem between (b : Bool) :
    let F := hot c g B L x P
    links c g L (F (!b)) (F b) ≤ #(F (!b)) * (#(F b) - (5-P.length/2)) := by
  intro F
  unfold links
  rw [←smul_eq_mul]
  apply sum_le_card_nsmul
  intro z m
  obtain ⟨a,l⟩ := mem_filter.mp m
  obtain ⟨mz,p⟩ := mem_filter.mp a
  exact (t.unavailable mz l).2 p

theorem fringe (b : Bool) :
    let X := hot c g B L x P b
    let Z := ice c g B L x P (!b)
    links c g L Z X ≤ #Z * (#X - Budget.offset (P.length/2) #X) := by
  intro X Z
  unfold links
  rw [←smul_eq_mul]
  apply sum_le_card_nsmul
  intro z m
  obtain ⟨a,l⟩ := mem_filter.mp m
  exact (t.unavailable (mem_filter.mp a).1 l).1

omit t in
private theorem partition (c : Coloring 33) (g : Color) (B L : Mask 33)
    (x : Vertex 33) (P : List (Vertex 33)) (b : Bool) :
    Disjoint (hot c g B L x P b) (ice c g B L x P b) ∧
    hot c g B L x P b ∪ ice c g B L x P b = shore (exterior B P) L b := by
  constructor
  · apply disjoint_left.mpr
    intro i m n
    exact (mem_filter.mp (mem_filter.mp n).1).2 (mem_filter.mp (mem_filter.mp m).1).2
  · ext i
    by_cases h : 0 < wt c g P x i <;> simp [hot,ice,happy,shore,h] <;> grind

theorem cap : e c g (restrict P.toFinset) ≤ P.length/2 * (P.length/2) := by
  have sub : P.toFinset ⊆ (verts B).toFinset :=
    fun _ m => List.mem_toFinset.mpr (t.seed.sub (List.mem_toFinset.mp m))
  rw [t.seed.induced sub,linksSym]
  have l := t.len
  have k := (linkCap c g L _ _).trans
    (Nat.mul_le_mul (t.seed.shoreBound false) (t.seed.shoreBound true))
  rcases l with h|h <;> rw [h] at k ⊢ <;> exact k

omit t in
private theorem balance {h b X Y d E A C J s D : Nat} (hh : h ≤ 3)
    (eq : d=J+s) (pr : 8*h+1+D ≤ C+A)
    (cap : C+s ≤ h*h+Budget.lim h X Y)
    (ch : 5*(A+J)+E ≤ h*(Budget.dim h b+D)+5*(X+Y)) :
    5*d+(5-h)*(C+A-(8*h+1))+E ≤ Budget.raw h b X Y := by
  let W := C+A-(8*h+1)
  have m := Nat.mul_le_mul_left h (show D ≤ W by unfold W;omega)
  have n := Nat.mul_le_mul_right W (show h≤5 by omega)
  change 5*d+(5-h)*W+E ≤ _
  rw [Nat.sub_mul]
  rw [Nat.mul_add h] at ch
  unfold Budget.raw
  have e : W+8*h+1=C+A := by unfold W;omega
  omega

/-- At a blocked contact, all but at most three of the possible spine
edges and external contacts are present. At most two are missing when
each shore still has four active vertices. -/
theorem residual (avoid : ¬ HasMonoCycle c 9) (big : 27 ≤ size B)
    (five : 5 ≤ contacts c x g (verts B))
    (twelve : size B=32 → 12 ≤ contacts c x g (verts B))
    (mass : 352 ≤ 2*e c g B + 2*size (Nine.outside B)*contacts c x g (verts B) +
      size (Nine.outside B)*(size (Nine.outside B)-1)) :
    let C := e c g (restrict P.toFinset)
    let s := contacts c x g P
    P.length=6 ∧ 12 ≤ C+s ∧
      (4 ≤ #(hot c g B L x P true) → 4 ≤ #(hot c g B L x P false) → 13 ≤ C+s) := by
  intro C s
  let U := exterior B P
  let X := hot c g B L x P true
  let Y := hot c g B L x P false
  let D := ice c g B L x P true
  let F := ice c g B L x P false
  let Z := links c g L D F + links c g L D Y + links c g L F X
  let E := links c g L X Y
  let A := ∑ z ∈ U, count c g P z
  let J := ∑ z ∈ U, extra c g x z
  let W := C+A-(8*(P.length/2)+1)
  let b := size (Nine.outside B)
  let h := P.length/2
  let n := contacts c x g (verts B)
  obtain ⟨dx,l⟩ : Disjoint X D ∧ X ∪ D = shore U L true := partition _ _ _ _ _ _ _
  obtain ⟨fy,r⟩ : Disjoint Y F ∧ Y ∪ F = shore U L false := partition _ _ _ _ _ _ _
  have parts : #U = #X + #D + #Y + #F := by
    obtain ⟨ap,eq⟩ := splitShore U L
    have len := card_union_of_disjoint ap
    rw [eq,←l,←r,card_union_of_disjoint dx,card_union_of_disjoint fy] at len
    omega
  have ed : links c g L (shore U L true) (shore U L false) = E + Z := by
    rw [←l,←r,linksAdd _ _ _ dx,linksSym _ _ _ X (Y ∪ F),linksSym _ _ _ D (Y ∪ F),
      linksAdd _ _ _ fy,linksAdd _ _ _ fy,linksSym _ _ _ Y X,linksSym _ _ _ Y D,
      linksSym _ _ _ F D]
    unfold E Z
    omega
  obtain ⟨order,tot,margin,contact⟩ := t.totals
  change P.length+#U = size B at order
  change e c g B = C+A+links c g L (shore U L true) (shore U L false) at tot
  rw [ed] at tot
  have lng := t.len
  have upper := (t.seed.core.sizeBounds avoid (even14OfAvoid avoid)).2.2
  have sizeb : size B+b=33 := outside_count B
  have bnds : 2 ≤ h ∧ h ≤ 3 ∧ P.length=2*h := by unfold h;omega
  have dim : Budget.dim h b=#U := by unfold Budget.dim; omega
  have high : h*h+Budget.lim h #X #Y < C+s := by
    by_contra! low
    apply Budget.impossible (X:=#X) (Y:=#Y) (d:=n) (E:=E) (W:=W) (Z:=Z)
      bnds.1 bnds.2.1 (show 1 ≤ b by omega) (by omega)
      (t.floor true) (t.floor false) (t.bound avoid true) (t.bound avoid false) (by omega)
    · unfold Budget.base n
      split
      · exact twelve (by omega)
      exact five
    · apply le_min
      · exact t.between false
      · rw [show E = links c g L Y X from linksSym _ _ _ _ _]
        exact t.between true
    · apply Budget.fringe (u:=#D) (v:=#F) (by omega)
      have left : links c g L D Y ≤ #D*(#Y-Budget.offset h #Y) := t.fringe false
      have right : links c g L F X ≤ (#X-Budget.offset h #X)*#F := by
        rw [Nat.mul_comm]
        exact t.fringe true
      exact Nat.add_le_add (Nat.add_le_add (linkCap _ _ _ _ _) left) right
    · have pos := t.seed.core.strict (by omega)
      change 4*_ ≤ E+(C+A-(8*h+1))+Z
      omega
    · change 352 ≤ 2*e c g B + 2*b*n + b*(b-1) at mass
      rw [Nat.mul_assoc] at mass
      change 175 ≤ 8*h+b*(b-1)/2+E+(C+A-(8*h+1))+Z+b*n
      omega
    · apply balance (D:=loss c g L U) (A:=A) (J:=J) bnds.2.1 contact _ low
      · rw [dim];exact t.charge
      change 4*P.length+1+loss c g L U ≤ C+A at margin
      omega
  have cap : C ≤ h*h := t.cap
  have cnt : s ≤ P.length := List.countP_le_length
  change P.length=6 ∧ 12 ≤ C+s ∧ (4 ≤ #X → 4 ≤ #Y → 13 ≤ C+s)
  unfold Budget.lim at high
  rcases lng with eq|eq
  · rw [show h=2 by omega] at high cap
    rw [if_pos rfl] at high;omega
  rw [show h=3 by omega] at high
  simp only [show ¬ (3:Nat)=2 by decide,if_false] at high
  split at high <;> omega

end Trial
end Erdos556.Nine.Large
#print axioms Erdos556.Nine.Large.Price.Budget.checked
#print axioms Erdos556.Nine.Large.Trial.residual
