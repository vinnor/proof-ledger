import Erdos556.LevelsBridge

/-!
A numerical sieve for the odd profile. It only certifies a bound:
failure of the sieve does not imply that the profile can be realized.
-/

namespace Erdos556.OddEarly.Fifth

open Erdos556.Levels

/-- Charge reserved at total order n. -/
def inner (l n : Nat) : Nat :=
  if l = 5 then (if n ≤ 33 then 7 else 10)
  else if l = 7 then 18 else 31

/-- Assumptions on a level vector and its associated charges. -/
structure oddProfile (p H L : Nat → Nat) (l m E A b c t low : Nat) : Prop where
  sentinel : b = 1 ∨ (l+1)/2 < b
  ceiling : b ≤ l
  cap : c = min ((l+1)/2) (l+1-b)
  tail : t = b-c
  lower : low = if b = 1 then 0 else 1
  size : H 0 ≤ m
  mono : ∀ i, H (i+1) ≤ H i
  floorH : ∀ i, i < c → low ≤ H i
  ones : ∀ i, c ≤ i → i < c+t → H i = 1
  area : A = H 0 + prefixSum H (c-1) + t
  outside : E ≤ p m
  scarce : E ≤ m + p (m-H (l/2))
  first : E ≤ L 0 + (p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1))
  twice : 2*E ≤ L 0 + 2*(p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1)) + (m-H 0)*H 1
  levels : ∀ i, 1 ≤ i → i < c+t → E ≤ L i + p (m-H i)
  budget : A + L 0 + prefixSum L (c+t-1) ≤ l*m

/- Enumerate positive integers through the specified upper bound. -/
private def through (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => test (n+1) && through test n

private theorem through_at {test : Nat → Bool} {x n : Nat}
    (ok : through test n = true) (hx : 1 ≤ x) (hn : x ≤ n) : test x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [through, Bool.and_eq_true] at ok
    by_cases eq : x = n + 1
    · exact eq ▸ ok.1
    · exact ih ok.2 (by omega)

/- First charge plus the compulsory charges for the trailing ones. -/
private def initial (p : Nat → Nat) (m t x y e : Nat) : Nat :=
  let d := m - x
  let u := p d + d * (m - d - y)
  max (e - u) (2*e - (2*u + d*y)) + t * (e - p (m-1))

private def extend (p : Nat → Nat) (m : Nat) (cost : Nat → Nat) (x e : Nat) : Nat :=
  cost e + (e - p (m-x))

/- With area already at least s and at most s + r*h, any violation
needs at least e exterior edges. Test both the edge and charge budgets. -/
private def stop (outside budget target r s h : Nat) (cost : Nat → Nat) : Bool :=
  let e := target + 1 - (s + r*h)
  Nat.ble (outside+1) e || Nat.ble (budget+1) (s + cost e)

private def upto (test : Nat → Bool) (n : Nat) : Bool :=
  test 0 && through test n

private theorem upto_at {test : Nat → Bool} {x n : Nat}
    (ok : upto test n = true) (hn : x ≤ n) : test x = true := by
  rw [upto, Bool.and_eq_true] at ok
  by_cases h : x = 0
  · exact h ▸ ok.1
  · exact through_at ok.2 (by omega) hn

/- Search downwards. If the edge or charge budget already excludes
all choices up through x, skip the entire remaining interval. -/
private def descend (cut test : Nat → Bool) : Nat → Bool
  | 0 => test 0
  | n+1 => cut (n+1) || (test (n+1) && descend cut test n)

private theorem descend_at {cut test : Nat → Bool} {x n : Nat}
    (ok : descend cut test n = true) (hx : x ≤ n)
    (live : ∀ k, x ≤ k → cut k = true → False) : test x = true := by
  induction n with
  | zero =>
    rw [descend] at ok
    exact (show x = 0 by omega) ▸ ok
  | succ n ih =>
    rw [descend, Bool.or_eq_true, Bool.and_eq_true] at ok
    have pair := ok.resolve_left (live _ hx)
    by_cases eq : x = n + 1
    · exact eq ▸ pair.1
    · exact ih pair.2 (by omega)

/- The assigned prefix ends at i, with h = H i. The state carries
r = c - 1 - i unassigned levels, area s including the tail, and a
charge bound cost on assigned levels plus that same tail. At a leaf,
scarcity applies directly if the last index is l/2. -/
private def scan (p : Nat → Nat) (l m c target : Nat) :
    Nat → Nat → Nat → (Nat → Nat) → Bool
  | 0, s, h, cost =>
    stop (p m) (l*m) target 0 s h cost ||
    (c-1 == l/2 && Nat.ble (s + (m + p (m-h))) target)
  | r+1, s, h, cost =>
    descend (fun k => stop (p m) (l*m) target (r+1) s k cost)
      (fun x => scan p l m c target r (s+x) x (extend p m cost x)) h

/- Fix H 0 = x. When c = 1, the next entry belongs to the tail;
otherwise assign H 1 as well, to initialize the first charge. -/
private def row (p : Nat → Nat) (l m target c t x : Nat) : Bool :=
  if c = 1 then
    scan p l m c target 0 (x+t) x (initial p m t x 1)
  else
    upto (fun y =>
      scan p l m c target (c-2) (x+t+y) y (extend p m (initial p m t x y) y)) x

/-- Sufficient test at total size n. Enumerate allowed b, compute the
corresponding prefix length and tail, and sieve the level vectors. -/
def thin (l : Nat) (p : Nat → Nat) (n : Nat) : Bool :=
  let m := n-l
  let target := p n - inner l n
  through (fun b =>
    if b = 1 ∨ (l+1)/2 < b then
      let c := min ((l+1)/2) (l+1-b)
      upto (row p l m target c (b-c)) m
    else true) l

private theorem sum_step (f : Nat → Nat) (i : Nat) :
    prefixSum f (i+1) = prefixSum f i + f (i+1) := by rfl

private theorem sum_upper {H : Nat → Nat} (mono : ∀ i, H (i+1) ≤ H i)
    (i r k : Nat) (hk : H (i+1) ≤ k) :
    prefixSum H (i+r) ≤ prefixSum H i + r*k := by
  induction r generalizing i with
  | zero => simp only [Nat.add_zero, Nat.zero_mul, Nat.le_refl]
  | succ r ih =>
    rw [show i + r.succ = i + 1 + r by omega, Nat.succ_mul]
    have h := ih (i+1) (Nat.le_trans (mono (i+1)) hk)
    rw [sum_step H i] at h
    omega

private theorem sum_lower {L : Nat → Nat} {i d k : Nat}
    (h : ∀ j, i < j → j ≤ i+d → k ≤ L j) :
    prefixSum L i + d*k ≤ prefixSum L (i+d) := by
  induction d with
  | zero => simp only [Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | succ d ih =>
    rw [← Nat.add_assoc i d 1, sum_step L (i+d), Nat.succ_mul]
    have last := h (i+d+1) (by omega) (by omega)
    have prev := ih (fun j hj hj' => h j hj (by omega))
    omega

variable {p H L : Nat → Nat} {l m E A b c t low : Nat}

/- The accumulated cost is bounded by the charges on the assigned
prefix and the compulsory tail. No monotonicity of p is needed. -/
private def Paid (L : Nat → Nat) (E c t i : Nat) (cost : Nat → Nat) : Prop :=
  ∀ e, e ≤ E → cost e + prefixSum L (c-1) ≤ L 0 + prefixSum L i + prefixSum L (c+t-1)

private theorem start_paid (P : oddProfile p H L l m E A b c t low) (hc : 1 ≤ c) :
    Paid L E c t 0 (initial p m t (H 0) (H 1)) := by
  intro e he
  have tail : prefixSum L (c-1) + t*(e - p (m-1)) ≤ prefixSum L (c-1+t) := by
    apply sum_lower
    intro j hj hj'
    have h := P.levels j (by omega) (by omega)
    rw [P.ones j (by omega) (by omega)] at h
    omega
  rw [show c-1+t = c+t-1 by omega] at tail
  have first := P.first
  have twice := P.twice
  simp only [initial]
  omega

private theorem next_paid (P : oddProfile p H L l m E A b c t low)
    {cost : Nat → Nat} {i : Nat} (hi : i+1 < c) (h : Paid L E c t i cost) :
    Paid L E c t (i+1) (extend p m cost (H (i+1))) := by
  intro e he
  have level := P.levels (i+1) (by omega) (by omega)
  have old := h e he
  rw [sum_step]
  unfold extend
  omega

private theorem cannot_stop (P : oddProfile p H L l m E A b c t low)
    {target s r i : Nat} {cost : Nat → Nat}
    (bad : target < E + A) (hr : i+r = c-1)
    (hs : s = H 0 + prefixSum H i + t) (pay : Paid L E c t i cost)
    {k : Nat} (hk : H (i+1) ≤ k)
    (done : stop (p m) (l*m) target r s k cost = true) : False := by
  have area := P.area
  rw [← hr] at area
  have upper := sum_upper P.mono i r k hk
  have lower : prefixSum H i + r*0 ≤ prefixSum H (i+r) :=
    sum_lower (fun _ _ _ => Nat.zero_le _)
  rw [Nat.mul_zero] at lower
  have he : target + 1 - (s + r * k) ≤ E := by omega
  have bound := pay _ he
  rw [← hr] at bound
  have lmono : prefixSum L i + r*0 ≤ prefixSum L (i+r) :=
    sum_lower (fun _ _ _ => Nat.zero_le _)
  rw [Nat.mul_zero] at lmono
  have budget := P.budget
  have outside := P.outside
  unfold stop at done
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at done
  omega

private theorem scan_sound (P : oddProfile p H L l m E A b c t low)
    {target s r i : Nat} {cost : Nat → Nat}
    (bad : target < E + A) (hr : i+r = c-1)
    (hs : s = H 0 + prefixSum H i + t) (pay : Paid L E c t i cost)
    (ok : scan p l m c target r s (H i) cost = true) : False := by
  induction r generalizing i s cost with
  | zero =>
    rw [scan, Bool.or_eq_true] at ok
    rcases ok with done | more
    · exact cannot_stop P bad hr hs pay (P.mono i) done
    · rw [Bool.and_eq_true, Nat.ble_eq] at more
      have eq : i = l/2 := hr.trans (eq_of_beq more.1)
      have scarce := P.scarce
      rw [← eq] at scarce
      have area := P.area
      rw [← hr, Nat.add_zero] at area
      omega
  | succ r ih =>
    rw [scan] at ok
    have hi : i+1 < c := by omega
    have step := descend_at ok (P.mono i) (fun _ hk => cannot_stop P bad hr hs pay hk)
    exact ih (i := i+1) (by omega) (by rw [sum_step]; omega) (next_paid P hi pay) step

/-- Exhausting the sieve excludes every potential counterexample. -/
theorem profileBound (P : oddProfile p H L l m E A b c t low)
    (hl : 5 ≤ l) (_hm : 2 ≤ m) (ok : thin l p (l+m) = true) :
    E+A ≤ p (l+m) - inner l (l+m) := by
  unfold thin at ok
  rw [Nat.add_sub_cancel_left] at ok
  have hb := P.sentinel
  have ceil := P.ceiling
  have cap := P.cap
  have tail := P.tail
  have hc : 1 ≤ c := by omega
  have rows := through_at ok (show 1 ≤ b by omega) ceil
  simp only [if_pos hb, ← cap, ← tail] at rows
  have good := upto_at rows P.size
  apply Nat.le_of_not_gt
  intro bad
  have pay := start_paid P hc
  unfold row at good
  by_cases small : c = 1
  · have hy := P.ones 1 (by omega) (by omega)
    rw [if_pos small, ← hy] at good
    exact scan_sound P bad (by omega) (by rfl) pay good
  · rw [if_neg small] at good
    have hi : 1 < c := by omega
    have step := upto_at good (P.mono 0)
    have pay' := next_paid P hi pay
    exact scan_sound P bad (by omega)
      (by rw [sum_step H 0, show prefixSum H 0 = 0 by rfl, Nat.zero_add]; omega) pay' step

end Erdos556.OddEarly.Fifth
