import Erdos556.LevelsArithmetic

/-! A kernel-checked deletion certificate for the intermediate even orders.
Tables below are only candidate caps. Each order checks all smaller orders
u, all possible cycle lengths and both extremal alternatives. -/
namespace Erdos556.Mid
open Levels
set_option maxRecDepth 10000
set_option maxHeartbeats 9000000
set_option Elab.async false

def lookup (code i : Nat) := (code >>> (14*i)) % 16384

def toll (l m t b j : Nat) :=
  l*m + t*(b-1-t) + t*max t (m-(if b=1 then 0 else 1)-j-t)

def raw (l m b j : Nat) :=
  m + (min (l/2) (l+1-b) - 1)*j + (b-1)

def profile (l m t k : Nat) :=
  allTo (fun b => if b = 1 ∨ l/2 < b then
    allTo (fun j => decide (m < (if b=1 then 0 else 1)+j ∨
      raw l m b j ≤ k ∨ toll l m t b j < (t+1)*(k+1))) m else true) l

def coarse (l m t : Nat) :=
  l*m + t*(l-1-t) + t*max t (m-t)

def opt (code aux M l : Nat) :=
  let m := M-l
  let entry := lookup aux (M*8+l/2-3)
  let t := max (l/2-1) (lookup code m / m) + entry%2
  let k := if aux=0 then coarse l m t / (t+1) else entry/2
  decide (l/2 ≤ t+1) &&
  (decide (coarse l m t < (t+1)*(k+1)) || profile l m t k) &&
  decide (pairs l + lookup code (m-1) + l + m - 1 ≤ lookup code M) &&
  allTo (fun u => decide (pairs l + lookup code u + 2*m - u ≤ lookup code M ∧
    pairs l - (l-4) + lookup code u + t*(m-u) + k ≤ lookup code M)) m

def row (n code aux M : Nat) :=
  let e := lookup code M + 1
  decide (pairs M ≤ lookup code M) ||
    (decide (4*M*e + 2*(M-1)*M*M < 4*e*e) &&
      allTo (fun h => if 3 ≤ h ∧ 2*h ≤ M ∧ 2*h+2 ≤ n then opt code aux M (2*h)
        else true) (n/2))

def certificate (n code aux : Nat) := allTo (row n code aux) (4*n-3)

theorem base_sound {M E p : Nat}
    (cap : 4*M*(p+1)+2*(M-1)*M*M < 4*(p+1)*(p+1))
    (bound : 4*E*E ≤ 4*M*E + 2*(M-1)*M*M) : E ≤ p := by
  apply Nat.le_of_not_gt; intro h
  have hp : p+1 ≤ E := by omega
  have lhs : 4*M < 4*(p+1) := Nat.lt_of_mul_lt_mul_right
    (show 4*M*(p+1) < 4*(p+1)*(p+1) by omega)
  have step := Nat.mul_le_mul_right (E-(p+1)) (Nat.le_of_lt lhs)
  rw [Nat.mul_sub,Nat.mul_sub] at step
  have m1 := Nat.mul_le_mul_left (4*M) hp
  have m2 := Nat.mul_le_mul_left (4*(p+1)) hp
  have m3 := Nat.mul_le_mul_right E (Nat.mul_le_mul_left 4 hp)
  omega

structure Contact (l m A K b j t : Nat) : Prop where
  select : b = 1 ∨ l/2 < b
  top : b ≤ l
  other : (if b=1 then 0 else 1)+j ≤ m
  rawBound : A ≤ raw l m b j
  weighted : (t+1)*A ≤ toll l m t b j + (t+1)*K

theorem contact_sound {l m A K b j t k : Nat} (c : Contact l m A K b j t)
    (chk : coarse l m t < (t+1)*(k+1) ∨ profile l m t k = true) :
    A ≤ k+K := by
  have ht : A ≤ raw l m b j := c.rawBound
  suffices A ≤ k ∨ toll l m t b j < (t+1)*(k+1) by
    rcases this with h|h
    · omega
    · have h1 := c.weighted
      have h2 : (t+1)*A < (t+1)*(k+1+K) := by rw [Nat.mul_add];omega
      have := Nat.lt_of_mul_lt_mul_left h2
      omega
  rcases chk with h|h
  · right
    apply Nat.lt_of_le_of_lt _ h
    unfold toll coarse
    have := c.top
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
      (Nat.mul_le_mul_left _ (by omega))
  · have e := extract h c.top
    rw [if_pos c.select] at e
    have u := c.other
    have h' := extract e (show j ≤ m by omega)
    rw [decide_eq_true_eq] at h'
    omega

theorem opt_sound {code aux M l E : Nat}
    (ok : opt code aux M l = true)
    (branches : let p := lookup code
                let m := M-l
                E ≤ pairs l + p (m-1) + l + m - 1 ∨
                (∃ i ≤ m, E ≤ pairs l + p i + 2*m - i) ∨
                (∀ t, l/2 ≤ t+1 → ∃ u ≤ m, ∃ A K b j,
                    Contact l m A K b j t ∧ E + K ≤ pairs l - (l-4) + p u + t*(m-u) + A)) :
    E ≤ lookup code M := by
  simp only [opt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ht,ok⟩,hnear⟩,us⟩ := ok
  rcases branches with e|⟨i,hi,e⟩|e
  · omega
  · have h := extract us hi
    rw [decide_eq_true_eq] at h
    omega
  · obtain ⟨u,hu,A,K,b,j,ct,h⟩ := e _ ht
    have h1 := extract us hu
    rw [decide_eq_true_eq] at h1
    have h2 := contact_sound ct ok
    omega
def code14 : Nat := 10619285163140807871876080858513767985014177206240225957831836916450197397331698993136877825319673560163750264646131100981339972234143047776284281530039168895495949394904665708086669679848736253221850020744094841069304199249920
def aux14 : Nat := 59902926018337364498334051401861989098127371708129527527104625676450890778984052381617157537282673740661324054098665863081987667820039321039199937279110059605625812142776134615134975529802213071788870690315813840846400387843475955672987043863522781952043765384478244239809245912074203152376198640631136425023406285345556323439904959986580499845777322853206266257905599332389064972686623591931715760453619417282329783300316921614621083004010171117000292163256477645071616854481485248971438798055783217918875122610710611054037991069054919695856948702103341356913699839287970386099594427995561589907839329550040654389844654555434572699927493861039669026396258433361139454948507486242083442016048221432132050618947956674505804756977738914642894418424417063413316863726173835288260431537024708037424485850114700072767325362079448578885143092832172062179893529231973387264274175925878182869933923423005452722723061966322158660774634271883737293388075242578730325382636560101897054805452000897798138704427890150264739442912333273077230090202513245758748918857732239577751632706114621697291177871546163275125711182254619949644371927952913000216854985586658716394054685408456440092697632814246050577638967936219232313315098821794947420951249988792356515468918543135209210347896174219047625750914577894032423846407404218812609740719992614826772452057085211598282899827949737112278800087666240914714424860156278316426540856503479072464992215024058329599181461916837727339407774517398575830154472471001043275210360397383667401871550130279442074519470633296822086109264233164720313674575781723782921993133765898523569607327738661998011281177176374175197397701819391905509570285959810643148520531810395249886266952494881983457071886667721427882840563457576286760414106137266029862589294369775493242958083138143649792
theorem cert14_0 : allTo (row 14 code14 aux14) 0 = true := by decide +kernel
theorem cert14_1 : allTo (row 14 code14 aux14) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_0⟩
theorem cert14_2 : allTo (row 14 code14 aux14) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_1⟩
theorem cert14_3 : allTo (row 14 code14 aux14) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_2⟩
theorem cert14_4 : allTo (row 14 code14 aux14) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_3⟩
theorem cert14_5 : allTo (row 14 code14 aux14) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_4⟩
theorem cert14_6 : allTo (row 14 code14 aux14) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_5⟩
theorem cert14_7 : allTo (row 14 code14 aux14) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_6⟩
theorem cert14_8 : allTo (row 14 code14 aux14) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_7⟩
theorem cert14_9 : allTo (row 14 code14 aux14) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_8⟩
theorem cert14_10 : allTo (row 14 code14 aux14) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_9⟩
theorem cert14_11 : allTo (row 14 code14 aux14) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_10⟩
theorem cert14_12 : allTo (row 14 code14 aux14) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_11⟩
theorem cert14_13 : allTo (row 14 code14 aux14) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_12⟩
theorem cert14_14 : allTo (row 14 code14 aux14) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_13⟩
theorem cert14_15 : allTo (row 14 code14 aux14) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_14⟩
theorem cert14_16 : allTo (row 14 code14 aux14) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_15⟩
theorem cert14_17 : allTo (row 14 code14 aux14) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_16⟩
theorem cert14_18 : allTo (row 14 code14 aux14) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_17⟩
theorem cert14_19 : allTo (row 14 code14 aux14) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_18⟩
theorem cert14_20 : allTo (row 14 code14 aux14) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_19⟩
theorem cert14_21 : allTo (row 14 code14 aux14) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_20⟩
theorem cert14_22 : allTo (row 14 code14 aux14) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_21⟩
theorem cert14_23 : allTo (row 14 code14 aux14) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_22⟩
theorem cert14_24 : allTo (row 14 code14 aux14) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_23⟩
theorem cert14_25 : allTo (row 14 code14 aux14) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_24⟩
theorem cert14_26 : allTo (row 14 code14 aux14) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_25⟩
theorem cert14_27 : allTo (row 14 code14 aux14) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_26⟩
theorem cert14_28 : allTo (row 14 code14 aux14) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_27⟩
theorem cert14_29 : allTo (row 14 code14 aux14) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_28⟩
theorem cert14_30 : allTo (row 14 code14 aux14) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_29⟩
theorem cert14_31 : allTo (row 14 code14 aux14) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_30⟩
theorem cert14_32 : allTo (row 14 code14 aux14) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_31⟩
theorem cert14_33 : allTo (row 14 code14 aux14) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_32⟩
theorem cert14_34 : allTo (row 14 code14 aux14) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_33⟩
theorem cert14_35 : allTo (row 14 code14 aux14) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_34⟩
theorem cert14_36 : allTo (row 14 code14 aux14) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_35⟩
theorem cert14_37 : allTo (row 14 code14 aux14) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_36⟩
theorem cert14_38 : allTo (row 14 code14 aux14) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_37⟩
theorem cert14_39 : allTo (row 14 code14 aux14) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_38⟩
theorem cert14_40 : allTo (row 14 code14 aux14) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_39⟩
theorem cert14_41 : allTo (row 14 code14 aux14) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_40⟩
theorem cert14_42 : allTo (row 14 code14 aux14) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_41⟩
theorem cert14_43 : allTo (row 14 code14 aux14) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_42⟩
theorem cert14_44 : allTo (row 14 code14 aux14) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_43⟩
theorem cert14_45 : allTo (row 14 code14 aux14) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_44⟩
theorem cert14_46 : allTo (row 14 code14 aux14) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_45⟩
theorem cert14_47 : allTo (row 14 code14 aux14) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_46⟩
theorem cert14_48 : allTo (row 14 code14 aux14) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_47⟩
theorem cert14_49 : allTo (row 14 code14 aux14) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_48⟩
theorem cert14_50 : allTo (row 14 code14 aux14) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_49⟩
theorem cert14_51 : allTo (row 14 code14 aux14) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_50⟩
theorem cert14_52 : allTo (row 14 code14 aux14) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_51⟩
theorem cert14_53 : allTo (row 14 code14 aux14) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_52⟩
theorem cert14 : certificate 14 code14 aux14 = true := cert14_53
def code16 : Nat := 71115444628175460802600138503931874279331729777653501855382360939624527322694181675420531802910188768938237577516145077182661036187556769936388295031210753947836981929252547879523504540372058494093330451148138249549387484521628250275145299521797899531401035776
def aux16 : Nat := 618446447875949897543763906342147375689494545066506025328078722216279919374009267817324231198128170721054530237470025810096931933046750174157947544266426722670227592895461336591084184952543081163780235095651780934292947349860124391605747887698996127083503165782695598790845791445962030973185270041664213929358133137167583601722526636222435786269083570336770843049112479574824533157814533763185832390873798044745542363548616453037578861065361036657700918047624364561995802530535681412739813857164608354982535435936959752915927787207583483073179070775440148643516342058278667867749894493711781564083492770654385140444045373446784309737670823652359206092729455752743972454947368008234197484183210348697692072184846649922919005902054019514559769934869077188882657377219307238736902361641879105158095193932776129179261357589686281562341956893111125107492776497820919819333391415727586175057448834402211194799661750445882258891586584953331657272773405163072268598272391300939032374242334061787282270116202910911486482243186717498462053007027357932244634895282235461816060898657666756884321229526175188522050252880106414875853933659717093473877583487733003900214720768840471153408697785531651315448050654825642902212218834401264678356755086761883949832455140002930863440831776703942805506412858439969663889057240072389330403191254938843842346862512315434590268850099685443192341527661888684844149437611259333509797380859554633705656022968445626952077070529488124948942372620113035667850335913601839609303615251736019882528702680177937164919978652018549034907952723912780577778299635170608523033457823286153818654483589845211698079865010018813937859422284554717987037840303263068386138306975753111688767112773586250357533665517047816829374484617199622658437926293384175094706783602562317071337224294787669158198655784151692162479574130580491368887622244476399042017103335470882142884509689904793304202028673444230477557502832737824290598897820180126636770034145738462542813726162762019297304911680972897844204221369570978703562001702374969212896167361113637643927294375422557471899648
theorem cert16_0 : allTo (row 16 code16 aux16) 0 = true := by decide +kernel
theorem cert16_1 : allTo (row 16 code16 aux16) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_0⟩
theorem cert16_2 : allTo (row 16 code16 aux16) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_1⟩
theorem cert16_3 : allTo (row 16 code16 aux16) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_2⟩
theorem cert16_4 : allTo (row 16 code16 aux16) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_3⟩
theorem cert16_5 : allTo (row 16 code16 aux16) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_4⟩
theorem cert16_6 : allTo (row 16 code16 aux16) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_5⟩
theorem cert16_7 : allTo (row 16 code16 aux16) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_6⟩
theorem cert16_8 : allTo (row 16 code16 aux16) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_7⟩
theorem cert16_9 : allTo (row 16 code16 aux16) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_8⟩
theorem cert16_10 : allTo (row 16 code16 aux16) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_9⟩
theorem cert16_11 : allTo (row 16 code16 aux16) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_10⟩
theorem cert16_12 : allTo (row 16 code16 aux16) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_11⟩
theorem cert16_13 : allTo (row 16 code16 aux16) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_12⟩
theorem cert16_14 : allTo (row 16 code16 aux16) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_13⟩
theorem cert16_15 : allTo (row 16 code16 aux16) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_14⟩
theorem cert16_16 : allTo (row 16 code16 aux16) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_15⟩
theorem cert16_17 : allTo (row 16 code16 aux16) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_16⟩
theorem cert16_18 : allTo (row 16 code16 aux16) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_17⟩
theorem cert16_19 : allTo (row 16 code16 aux16) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_18⟩
theorem cert16_20 : allTo (row 16 code16 aux16) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_19⟩
theorem cert16_21 : allTo (row 16 code16 aux16) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_20⟩
theorem cert16_22 : allTo (row 16 code16 aux16) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_21⟩
theorem cert16_23 : allTo (row 16 code16 aux16) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_22⟩
theorem cert16_24 : allTo (row 16 code16 aux16) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_23⟩
theorem cert16_25 : allTo (row 16 code16 aux16) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_24⟩
theorem cert16_26 : allTo (row 16 code16 aux16) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_25⟩
theorem cert16_27 : allTo (row 16 code16 aux16) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_26⟩
theorem cert16_28 : allTo (row 16 code16 aux16) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_27⟩
theorem cert16_29 : allTo (row 16 code16 aux16) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_28⟩
theorem cert16_30 : allTo (row 16 code16 aux16) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_29⟩
theorem cert16_31 : allTo (row 16 code16 aux16) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_30⟩
theorem cert16_32 : allTo (row 16 code16 aux16) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_31⟩
theorem cert16_33 : allTo (row 16 code16 aux16) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_32⟩
theorem cert16_34 : allTo (row 16 code16 aux16) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_33⟩
theorem cert16_35 : allTo (row 16 code16 aux16) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_34⟩
theorem cert16_36 : allTo (row 16 code16 aux16) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_35⟩
theorem cert16_37 : allTo (row 16 code16 aux16) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_36⟩
theorem cert16_38 : allTo (row 16 code16 aux16) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_37⟩
theorem cert16_39 : allTo (row 16 code16 aux16) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_38⟩
theorem cert16_40 : allTo (row 16 code16 aux16) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_39⟩
theorem cert16_41 : allTo (row 16 code16 aux16) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_40⟩
theorem cert16_42 : allTo (row 16 code16 aux16) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_41⟩
theorem cert16_43 : allTo (row 16 code16 aux16) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_42⟩
theorem cert16_44 : allTo (row 16 code16 aux16) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_43⟩
theorem cert16_45 : allTo (row 16 code16 aux16) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_44⟩
theorem cert16_46 : allTo (row 16 code16 aux16) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_45⟩
theorem cert16_47 : allTo (row 16 code16 aux16) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_46⟩
theorem cert16_48 : allTo (row 16 code16 aux16) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_47⟩
theorem cert16_49 : allTo (row 16 code16 aux16) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_48⟩
theorem cert16_50 : allTo (row 16 code16 aux16) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_49⟩
theorem cert16_51 : allTo (row 16 code16 aux16) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_50⟩
theorem cert16_52 : allTo (row 16 code16 aux16) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_51⟩
theorem cert16_53 : allTo (row 16 code16 aux16) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_52⟩
theorem cert16_54 : allTo (row 16 code16 aux16) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_53⟩
theorem cert16_55 : allTo (row 16 code16 aux16) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_54⟩
theorem cert16_56 : allTo (row 16 code16 aux16) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_55⟩
theorem cert16_57 : allTo (row 16 code16 aux16) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_56⟩
theorem cert16_58 : allTo (row 16 code16 aux16) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_57⟩
theorem cert16_59 : allTo (row 16 code16 aux16) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_58⟩
theorem cert16_60 : allTo (row 16 code16 aux16) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_59⟩
theorem cert16_61 : allTo (row 16 code16 aux16) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_60⟩
theorem cert16 : certificate 16 code16 aux16 = true := cert16_61
def code18 : Nat := 481525217450553375128919078663662598491824981261550668732937928610171484766485569342145075356193041903878329833884127213489392970498064152185966288318243390246940591350408393443453488818522927939117307277408950012841842637545978335025405244923795067376794850058210227161603572171967476281638912
def aux18 : Nat := 0
theorem cert18_0 : allTo (row 18 code18 aux18) 0 = true := by decide +kernel
theorem cert18_1 : allTo (row 18 code18 aux18) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_0⟩
theorem cert18_2 : allTo (row 18 code18 aux18) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_1⟩
theorem cert18_3 : allTo (row 18 code18 aux18) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_2⟩
theorem cert18_4 : allTo (row 18 code18 aux18) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_3⟩
theorem cert18_5 : allTo (row 18 code18 aux18) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_4⟩
theorem cert18_6 : allTo (row 18 code18 aux18) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_5⟩
theorem cert18_7 : allTo (row 18 code18 aux18) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_6⟩
theorem cert18_8 : allTo (row 18 code18 aux18) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_7⟩
theorem cert18_9 : allTo (row 18 code18 aux18) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_8⟩
theorem cert18_10 : allTo (row 18 code18 aux18) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_9⟩
theorem cert18_11 : allTo (row 18 code18 aux18) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_10⟩
theorem cert18_12 : allTo (row 18 code18 aux18) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_11⟩
theorem cert18_13 : allTo (row 18 code18 aux18) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_12⟩
theorem cert18_14 : allTo (row 18 code18 aux18) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_13⟩
theorem cert18_15 : allTo (row 18 code18 aux18) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_14⟩
theorem cert18_16 : allTo (row 18 code18 aux18) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_15⟩
theorem cert18_17 : allTo (row 18 code18 aux18) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_16⟩
theorem cert18_18 : allTo (row 18 code18 aux18) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_17⟩
theorem cert18_19 : allTo (row 18 code18 aux18) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_18⟩
theorem cert18_20 : allTo (row 18 code18 aux18) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_19⟩
theorem cert18_21 : allTo (row 18 code18 aux18) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_20⟩
theorem cert18_22 : allTo (row 18 code18 aux18) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_21⟩
theorem cert18_23 : allTo (row 18 code18 aux18) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_22⟩
theorem cert18_24 : allTo (row 18 code18 aux18) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_23⟩
theorem cert18_25 : allTo (row 18 code18 aux18) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_24⟩
theorem cert18_26 : allTo (row 18 code18 aux18) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_25⟩
theorem cert18_27 : allTo (row 18 code18 aux18) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_26⟩
theorem cert18_28 : allTo (row 18 code18 aux18) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_27⟩
theorem cert18_29 : allTo (row 18 code18 aux18) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_28⟩
theorem cert18_30 : allTo (row 18 code18 aux18) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_29⟩
theorem cert18_31 : allTo (row 18 code18 aux18) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_30⟩
theorem cert18_32 : allTo (row 18 code18 aux18) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_31⟩
theorem cert18_33 : allTo (row 18 code18 aux18) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_32⟩
theorem cert18_34 : allTo (row 18 code18 aux18) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_33⟩
theorem cert18_35 : allTo (row 18 code18 aux18) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_34⟩
theorem cert18_36 : allTo (row 18 code18 aux18) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_35⟩
theorem cert18_37 : allTo (row 18 code18 aux18) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_36⟩
theorem cert18_38 : allTo (row 18 code18 aux18) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_37⟩
theorem cert18_39 : allTo (row 18 code18 aux18) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_38⟩
theorem cert18_40 : allTo (row 18 code18 aux18) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_39⟩
theorem cert18_41 : allTo (row 18 code18 aux18) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_40⟩
theorem cert18_42 : allTo (row 18 code18 aux18) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_41⟩
theorem cert18_43 : allTo (row 18 code18 aux18) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_42⟩
theorem cert18_44 : allTo (row 18 code18 aux18) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_43⟩
theorem cert18_45 : allTo (row 18 code18 aux18) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_44⟩
theorem cert18_46 : allTo (row 18 code18 aux18) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_45⟩
theorem cert18_47 : allTo (row 18 code18 aux18) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_46⟩
theorem cert18_48 : allTo (row 18 code18 aux18) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_47⟩
theorem cert18_49 : allTo (row 18 code18 aux18) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_48⟩
theorem cert18_50 : allTo (row 18 code18 aux18) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_49⟩
theorem cert18_51 : allTo (row 18 code18 aux18) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_50⟩
theorem cert18_52 : allTo (row 18 code18 aux18) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_51⟩
theorem cert18_53 : allTo (row 18 code18 aux18) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_52⟩
theorem cert18_54 : allTo (row 18 code18 aux18) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_53⟩
theorem cert18_55 : allTo (row 18 code18 aux18) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_54⟩
theorem cert18_56 : allTo (row 18 code18 aux18) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_55⟩
theorem cert18_57 : allTo (row 18 code18 aux18) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_56⟩
theorem cert18_58 : allTo (row 18 code18 aux18) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_57⟩
theorem cert18_59 : allTo (row 18 code18 aux18) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_58⟩
theorem cert18_60 : allTo (row 18 code18 aux18) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_59⟩
theorem cert18_61 : allTo (row 18 code18 aux18) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_60⟩
theorem cert18_62 : allTo (row 18 code18 aux18) 62 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_61⟩
theorem cert18_63 : allTo (row 18 code18 aux18) 63 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_62⟩
theorem cert18_64 : allTo (row 18 code18 aux18) 64 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_63⟩
theorem cert18_65 : allTo (row 18 code18 aux18) 65 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_64⟩
theorem cert18_66 : allTo (row 18 code18 aux18) 66 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_65⟩
theorem cert18_67 : allTo (row 18 code18 aux18) 67 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_66⟩
theorem cert18_68 : allTo (row 18 code18 aux18) 68 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_67⟩
theorem cert18_69 : allTo (row 18 code18 aux18) 69 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_68⟩
theorem cert18 : certificate 18 code18 aux18 = true := cert18_69
def code20 : Nat := 3041074101015969208375830389827875580767527633432163272075028167614352616794054026932492229014455027231351585520951999251751302471623683221162205179473789562325628568783031672844323546124439653625617422847924224073719149581947142464226102517877534879576451196741952741684395235638889011678858827529760107229565923425253712723968
def aux20 : Nat := 0
theorem cert20_0 : allTo (row 20 code20 aux20) 0 = true := by decide +kernel
theorem cert20_1 : allTo (row 20 code20 aux20) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_0⟩
theorem cert20_2 : allTo (row 20 code20 aux20) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_1⟩
theorem cert20_3 : allTo (row 20 code20 aux20) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_2⟩
theorem cert20_4 : allTo (row 20 code20 aux20) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_3⟩
theorem cert20_5 : allTo (row 20 code20 aux20) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_4⟩
theorem cert20_6 : allTo (row 20 code20 aux20) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_5⟩
theorem cert20_7 : allTo (row 20 code20 aux20) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_6⟩
theorem cert20_8 : allTo (row 20 code20 aux20) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_7⟩
theorem cert20_9 : allTo (row 20 code20 aux20) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_8⟩
theorem cert20_10 : allTo (row 20 code20 aux20) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_9⟩
theorem cert20_11 : allTo (row 20 code20 aux20) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_10⟩
theorem cert20_12 : allTo (row 20 code20 aux20) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_11⟩
theorem cert20_13 : allTo (row 20 code20 aux20) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_12⟩
theorem cert20_14 : allTo (row 20 code20 aux20) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_13⟩
theorem cert20_15 : allTo (row 20 code20 aux20) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_14⟩
theorem cert20_16 : allTo (row 20 code20 aux20) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_15⟩
theorem cert20_17 : allTo (row 20 code20 aux20) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_16⟩
theorem cert20_18 : allTo (row 20 code20 aux20) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_17⟩
theorem cert20_19 : allTo (row 20 code20 aux20) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_18⟩
theorem cert20_20 : allTo (row 20 code20 aux20) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_19⟩
theorem cert20_21 : allTo (row 20 code20 aux20) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_20⟩
theorem cert20_22 : allTo (row 20 code20 aux20) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_21⟩
theorem cert20_23 : allTo (row 20 code20 aux20) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_22⟩
theorem cert20_24 : allTo (row 20 code20 aux20) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_23⟩
theorem cert20_25 : allTo (row 20 code20 aux20) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_24⟩
theorem cert20_26 : allTo (row 20 code20 aux20) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_25⟩
theorem cert20_27 : allTo (row 20 code20 aux20) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_26⟩
theorem cert20_28 : allTo (row 20 code20 aux20) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_27⟩
theorem cert20_29 : allTo (row 20 code20 aux20) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_28⟩
theorem cert20_30 : allTo (row 20 code20 aux20) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_29⟩
theorem cert20_31 : allTo (row 20 code20 aux20) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_30⟩
theorem cert20_32 : allTo (row 20 code20 aux20) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_31⟩
theorem cert20_33 : allTo (row 20 code20 aux20) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_32⟩
theorem cert20_34 : allTo (row 20 code20 aux20) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_33⟩
theorem cert20_35 : allTo (row 20 code20 aux20) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_34⟩
theorem cert20_36 : allTo (row 20 code20 aux20) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_35⟩
theorem cert20_37 : allTo (row 20 code20 aux20) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_36⟩
theorem cert20_38 : allTo (row 20 code20 aux20) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_37⟩
theorem cert20_39 : allTo (row 20 code20 aux20) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_38⟩
theorem cert20_40 : allTo (row 20 code20 aux20) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_39⟩
theorem cert20_41 : allTo (row 20 code20 aux20) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_40⟩
theorem cert20_42 : allTo (row 20 code20 aux20) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_41⟩
theorem cert20_43 : allTo (row 20 code20 aux20) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_42⟩
theorem cert20_44 : allTo (row 20 code20 aux20) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_43⟩
theorem cert20_45 : allTo (row 20 code20 aux20) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_44⟩
theorem cert20_46 : allTo (row 20 code20 aux20) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_45⟩
theorem cert20_47 : allTo (row 20 code20 aux20) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_46⟩
theorem cert20_48 : allTo (row 20 code20 aux20) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_47⟩
theorem cert20_49 : allTo (row 20 code20 aux20) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_48⟩
theorem cert20_50 : allTo (row 20 code20 aux20) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_49⟩
theorem cert20_51 : allTo (row 20 code20 aux20) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_50⟩
theorem cert20_52 : allTo (row 20 code20 aux20) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_51⟩
theorem cert20_53 : allTo (row 20 code20 aux20) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_52⟩
theorem cert20_54 : allTo (row 20 code20 aux20) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_53⟩
theorem cert20_55 : allTo (row 20 code20 aux20) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_54⟩
theorem cert20_56 : allTo (row 20 code20 aux20) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_55⟩
theorem cert20_57 : allTo (row 20 code20 aux20) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_56⟩
theorem cert20_58 : allTo (row 20 code20 aux20) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_57⟩
theorem cert20_59 : allTo (row 20 code20 aux20) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_58⟩
theorem cert20_60 : allTo (row 20 code20 aux20) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_59⟩
theorem cert20_61 : allTo (row 20 code20 aux20) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_60⟩
theorem cert20_62 : allTo (row 20 code20 aux20) 62 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_61⟩
theorem cert20_63 : allTo (row 20 code20 aux20) 63 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_62⟩
theorem cert20_64 : allTo (row 20 code20 aux20) 64 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_63⟩
theorem cert20_65 : allTo (row 20 code20 aux20) 65 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_64⟩
theorem cert20_66 : allTo (row 20 code20 aux20) 66 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_65⟩
theorem cert20_67 : allTo (row 20 code20 aux20) 67 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_66⟩
theorem cert20_68 : allTo (row 20 code20 aux20) 68 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_67⟩
theorem cert20_69 : allTo (row 20 code20 aux20) 69 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_68⟩
theorem cert20_70 : allTo (row 20 code20 aux20) 70 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_69⟩
theorem cert20_71 : allTo (row 20 code20 aux20) 71 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_70⟩
theorem cert20_72 : allTo (row 20 code20 aux20) 72 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_71⟩
theorem cert20_73 : allTo (row 20 code20 aux20) 73 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_72⟩
theorem cert20_74 : allTo (row 20 code20 aux20) 74 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_73⟩
theorem cert20_75 : allTo (row 20 code20 aux20) 75 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_74⟩
theorem cert20_76 : allTo (row 20 code20 aux20) 76 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_75⟩
theorem cert20_77 : allTo (row 20 code20 aux20) 77 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_76⟩
theorem cert20 : certificate 20 code20 aux20 = true := cert20_77
def code24 : Nat := 115690133087978183546193410634630408432401449877057435294746988901452845100629884652674054931768872985502186360873929769929058048699795586234487338706123749545176542303643346667811194591130413396723370936556851873579149560562447704016009220449668134127445276252480645885783649271617149869220677818442245098159037433425890857577462052167094268169672290050976374182752659761146451957644813783793664
def aux24 : Nat := 0
theorem cert24_0 : allTo (row 24 code24 aux24) 0 = true := by decide +kernel
theorem cert24_1 : allTo (row 24 code24 aux24) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_0⟩
theorem cert24_2 : allTo (row 24 code24 aux24) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_1⟩
theorem cert24_3 : allTo (row 24 code24 aux24) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_2⟩
theorem cert24_4 : allTo (row 24 code24 aux24) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_3⟩
theorem cert24_5 : allTo (row 24 code24 aux24) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_4⟩
theorem cert24_6 : allTo (row 24 code24 aux24) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_5⟩
theorem cert24_7 : allTo (row 24 code24 aux24) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_6⟩
theorem cert24_8 : allTo (row 24 code24 aux24) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_7⟩
theorem cert24_9 : allTo (row 24 code24 aux24) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_8⟩
theorem cert24_10 : allTo (row 24 code24 aux24) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_9⟩
theorem cert24_11 : allTo (row 24 code24 aux24) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_10⟩
theorem cert24_12 : allTo (row 24 code24 aux24) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_11⟩
theorem cert24_13 : allTo (row 24 code24 aux24) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_12⟩
theorem cert24_14 : allTo (row 24 code24 aux24) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_13⟩
theorem cert24_15 : allTo (row 24 code24 aux24) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_14⟩
theorem cert24_16 : allTo (row 24 code24 aux24) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_15⟩
theorem cert24_17 : allTo (row 24 code24 aux24) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_16⟩
theorem cert24_18 : allTo (row 24 code24 aux24) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_17⟩
theorem cert24_19 : allTo (row 24 code24 aux24) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_18⟩
theorem cert24_20 : allTo (row 24 code24 aux24) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_19⟩
theorem cert24_21 : allTo (row 24 code24 aux24) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_20⟩
theorem cert24_22 : allTo (row 24 code24 aux24) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_21⟩
theorem cert24_23 : allTo (row 24 code24 aux24) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_22⟩
theorem cert24_24 : allTo (row 24 code24 aux24) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_23⟩
theorem cert24_25 : allTo (row 24 code24 aux24) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_24⟩
theorem cert24_26 : allTo (row 24 code24 aux24) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_25⟩
theorem cert24_27 : allTo (row 24 code24 aux24) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_26⟩
theorem cert24_28 : allTo (row 24 code24 aux24) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_27⟩
theorem cert24_29 : allTo (row 24 code24 aux24) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_28⟩
theorem cert24_30 : allTo (row 24 code24 aux24) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_29⟩
theorem cert24_31 : allTo (row 24 code24 aux24) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_30⟩
theorem cert24_32 : allTo (row 24 code24 aux24) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_31⟩
theorem cert24_33 : allTo (row 24 code24 aux24) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_32⟩
theorem cert24_34 : allTo (row 24 code24 aux24) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_33⟩
theorem cert24_35 : allTo (row 24 code24 aux24) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_34⟩
theorem cert24_36 : allTo (row 24 code24 aux24) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_35⟩
theorem cert24_37 : allTo (row 24 code24 aux24) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_36⟩
theorem cert24_38 : allTo (row 24 code24 aux24) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_37⟩
theorem cert24_39 : allTo (row 24 code24 aux24) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_38⟩
theorem cert24_40 : allTo (row 24 code24 aux24) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_39⟩
theorem cert24_41 : allTo (row 24 code24 aux24) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_40⟩
theorem cert24_42 : allTo (row 24 code24 aux24) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_41⟩
theorem cert24_43 : allTo (row 24 code24 aux24) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_42⟩
theorem cert24_44 : allTo (row 24 code24 aux24) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_43⟩
theorem cert24_45 : allTo (row 24 code24 aux24) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_44⟩
theorem cert24_46 : allTo (row 24 code24 aux24) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_45⟩
theorem cert24_47 : allTo (row 24 code24 aux24) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_46⟩
theorem cert24_48 : allTo (row 24 code24 aux24) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_47⟩
theorem cert24_49 : allTo (row 24 code24 aux24) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_48⟩
theorem cert24_50 : allTo (row 24 code24 aux24) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_49⟩
theorem cert24_51 : allTo (row 24 code24 aux24) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_50⟩
theorem cert24_52 : allTo (row 24 code24 aux24) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_51⟩
theorem cert24_53 : allTo (row 24 code24 aux24) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_52⟩
theorem cert24_54 : allTo (row 24 code24 aux24) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_53⟩
theorem cert24_55 : allTo (row 24 code24 aux24) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_54⟩
theorem cert24_56 : allTo (row 24 code24 aux24) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_55⟩
theorem cert24_57 : allTo (row 24 code24 aux24) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_56⟩
theorem cert24_58 : allTo (row 24 code24 aux24) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_57⟩
theorem cert24_59 : allTo (row 24 code24 aux24) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_58⟩
theorem cert24_60 : allTo (row 24 code24 aux24) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_59⟩
theorem cert24_61 : allTo (row 24 code24 aux24) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_60⟩
theorem cert24_62 : allTo (row 24 code24 aux24) 62 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_61⟩
theorem cert24_63 : allTo (row 24 code24 aux24) 63 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_62⟩
theorem cert24_64 : allTo (row 24 code24 aux24) 64 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_63⟩
theorem cert24_65 : allTo (row 24 code24 aux24) 65 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_64⟩
theorem cert24_66 : allTo (row 24 code24 aux24) 66 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_65⟩
theorem cert24_67 : allTo (row 24 code24 aux24) 67 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_66⟩
theorem cert24_68 : allTo (row 24 code24 aux24) 68 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_67⟩
theorem cert24_69 : allTo (row 24 code24 aux24) 69 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_68⟩
theorem cert24_70 : allTo (row 24 code24 aux24) 70 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_69⟩
theorem cert24_71 : allTo (row 24 code24 aux24) 71 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_70⟩
theorem cert24_72 : allTo (row 24 code24 aux24) 72 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_71⟩
theorem cert24_73 : allTo (row 24 code24 aux24) 73 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_72⟩
theorem cert24_74 : allTo (row 24 code24 aux24) 74 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_73⟩
theorem cert24_75 : allTo (row 24 code24 aux24) 75 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_74⟩
theorem cert24_76 : allTo (row 24 code24 aux24) 76 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_75⟩
theorem cert24_77 : allTo (row 24 code24 aux24) 77 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_76⟩
theorem cert24_78 : allTo (row 24 code24 aux24) 78 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_77⟩
theorem cert24_79 : allTo (row 24 code24 aux24) 79 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_78⟩
theorem cert24_80 : allTo (row 24 code24 aux24) 80 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_79⟩
theorem cert24_81 : allTo (row 24 code24 aux24) 81 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_80⟩
theorem cert24_82 : allTo (row 24 code24 aux24) 82 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_81⟩
theorem cert24_83 : allTo (row 24 code24 aux24) 83 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_82⟩
theorem cert24_84 : allTo (row 24 code24 aux24) 84 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_83⟩
theorem cert24_85 : allTo (row 24 code24 aux24) 85 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_84⟩
theorem cert24_86 : allTo (row 24 code24 aux24) 86 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_85⟩
theorem cert24_87 : allTo (row 24 code24 aux24) 87 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_86⟩
theorem cert24_88 : allTo (row 24 code24 aux24) 88 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_87⟩
theorem cert24_89 : allTo (row 24 code24 aux24) 89 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_88⟩
theorem cert24_90 : allTo (row 24 code24 aux24) 90 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_89⟩
theorem cert24_91 : allTo (row 24 code24 aux24) 91 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_90⟩
theorem cert24_92 : allTo (row 24 code24 aux24) 92 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_91⟩
theorem cert24_93 : allTo (row 24 code24 aux24) 93 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_92⟩
theorem cert24 : certificate 24 code24 aux24 = true := cert24_93
def code30 : Nat := 24750510342279762889093011609850616650856795864435587245620046752226226424811489656058939673674534472582229951187804748420720701010013905886337741511040824678252103533000109466208950874560877977075666025873640231263710675656444849650084683755304008906478960337579056593840588813997942222183025763349260667931959621030737438409972617710813426462619265175125889266423012652135033178897404896470587595418695418140808187032312186393586397958357040387070241122998092377559998603860722039444376932843520
def aux30 : Nat := 0
theorem cert30_0 : allTo (row 30 code30 aux30) 0 = true := by decide +kernel
theorem cert30_1 : allTo (row 30 code30 aux30) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_0⟩
theorem cert30_2 : allTo (row 30 code30 aux30) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_1⟩
theorem cert30_3 : allTo (row 30 code30 aux30) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_2⟩
theorem cert30_4 : allTo (row 30 code30 aux30) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_3⟩
theorem cert30_5 : allTo (row 30 code30 aux30) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_4⟩
theorem cert30_6 : allTo (row 30 code30 aux30) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_5⟩
theorem cert30_7 : allTo (row 30 code30 aux30) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_6⟩
theorem cert30_8 : allTo (row 30 code30 aux30) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_7⟩
theorem cert30_9 : allTo (row 30 code30 aux30) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_8⟩
theorem cert30_10 : allTo (row 30 code30 aux30) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_9⟩
theorem cert30_11 : allTo (row 30 code30 aux30) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_10⟩
theorem cert30_12 : allTo (row 30 code30 aux30) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_11⟩
theorem cert30_13 : allTo (row 30 code30 aux30) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_12⟩
theorem cert30_14 : allTo (row 30 code30 aux30) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_13⟩
theorem cert30_15 : allTo (row 30 code30 aux30) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_14⟩
theorem cert30_16 : allTo (row 30 code30 aux30) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_15⟩
theorem cert30_17 : allTo (row 30 code30 aux30) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_16⟩
theorem cert30_18 : allTo (row 30 code30 aux30) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_17⟩
theorem cert30_19 : allTo (row 30 code30 aux30) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_18⟩
theorem cert30_20 : allTo (row 30 code30 aux30) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_19⟩
theorem cert30_21 : allTo (row 30 code30 aux30) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_20⟩
theorem cert30_22 : allTo (row 30 code30 aux30) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_21⟩
theorem cert30_23 : allTo (row 30 code30 aux30) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_22⟩
theorem cert30_24 : allTo (row 30 code30 aux30) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_23⟩
theorem cert30_25 : allTo (row 30 code30 aux30) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_24⟩
theorem cert30_26 : allTo (row 30 code30 aux30) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_25⟩
theorem cert30_27 : allTo (row 30 code30 aux30) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_26⟩
theorem cert30_28 : allTo (row 30 code30 aux30) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_27⟩
theorem cert30_29 : allTo (row 30 code30 aux30) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_28⟩
theorem cert30_30 : allTo (row 30 code30 aux30) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_29⟩
theorem cert30_31 : allTo (row 30 code30 aux30) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_30⟩
theorem cert30_32 : allTo (row 30 code30 aux30) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_31⟩
theorem cert30_33 : allTo (row 30 code30 aux30) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_32⟩
theorem cert30_34 : allTo (row 30 code30 aux30) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_33⟩
theorem cert30_35 : allTo (row 30 code30 aux30) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_34⟩
theorem cert30_36 : allTo (row 30 code30 aux30) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_35⟩
theorem cert30_37 : allTo (row 30 code30 aux30) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_36⟩
theorem cert30_38 : allTo (row 30 code30 aux30) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_37⟩
theorem cert30_39 : allTo (row 30 code30 aux30) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_38⟩
theorem cert30_40 : allTo (row 30 code30 aux30) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_39⟩
theorem cert30_41 : allTo (row 30 code30 aux30) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_40⟩
theorem cert30_42 : allTo (row 30 code30 aux30) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_41⟩
theorem cert30_43 : allTo (row 30 code30 aux30) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_42⟩
theorem cert30_44 : allTo (row 30 code30 aux30) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_43⟩
theorem cert30_45 : allTo (row 30 code30 aux30) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_44⟩
theorem cert30_46 : allTo (row 30 code30 aux30) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_45⟩
theorem cert30_47 : allTo (row 30 code30 aux30) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_46⟩
theorem cert30_48 : allTo (row 30 code30 aux30) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_47⟩
theorem cert30_49 : allTo (row 30 code30 aux30) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_48⟩
theorem cert30_50 : allTo (row 30 code30 aux30) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_49⟩
theorem cert30_51 : allTo (row 30 code30 aux30) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_50⟩
theorem cert30_52 : allTo (row 30 code30 aux30) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_51⟩
theorem cert30_53 : allTo (row 30 code30 aux30) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_52⟩
theorem cert30_54 : allTo (row 30 code30 aux30) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_53⟩
theorem cert30_55 : allTo (row 30 code30 aux30) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_54⟩
theorem cert30_56 : allTo (row 30 code30 aux30) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_55⟩
theorem cert30_57 : allTo (row 30 code30 aux30) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_56⟩
theorem cert30_58 : allTo (row 30 code30 aux30) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_57⟩
theorem cert30_59 : allTo (row 30 code30 aux30) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_58⟩
theorem cert30_60 : allTo (row 30 code30 aux30) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_59⟩
theorem cert30_61 : allTo (row 30 code30 aux30) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_60⟩
theorem cert30_62 : allTo (row 30 code30 aux30) 62 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_61⟩
theorem cert30_63 : allTo (row 30 code30 aux30) 63 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_62⟩
theorem cert30_64 : allTo (row 30 code30 aux30) 64 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_63⟩
theorem cert30_65 : allTo (row 30 code30 aux30) 65 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_64⟩
theorem cert30_66 : allTo (row 30 code30 aux30) 66 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_65⟩
theorem cert30_67 : allTo (row 30 code30 aux30) 67 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_66⟩
theorem cert30_68 : allTo (row 30 code30 aux30) 68 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_67⟩
theorem cert30_69 : allTo (row 30 code30 aux30) 69 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_68⟩
theorem cert30_70 : allTo (row 30 code30 aux30) 70 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_69⟩
theorem cert30_71 : allTo (row 30 code30 aux30) 71 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_70⟩
theorem cert30_72 : allTo (row 30 code30 aux30) 72 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_71⟩
theorem cert30_73 : allTo (row 30 code30 aux30) 73 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_72⟩
theorem cert30_74 : allTo (row 30 code30 aux30) 74 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_73⟩
theorem cert30_75 : allTo (row 30 code30 aux30) 75 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_74⟩
theorem cert30_76 : allTo (row 30 code30 aux30) 76 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_75⟩
theorem cert30_77 : allTo (row 30 code30 aux30) 77 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_76⟩
theorem cert30_78 : allTo (row 30 code30 aux30) 78 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_77⟩
theorem cert30_79 : allTo (row 30 code30 aux30) 79 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_78⟩
theorem cert30_80 : allTo (row 30 code30 aux30) 80 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_79⟩
theorem cert30_81 : allTo (row 30 code30 aux30) 81 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_80⟩
theorem cert30_82 : allTo (row 30 code30 aux30) 82 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_81⟩
theorem cert30_83 : allTo (row 30 code30 aux30) 83 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_82⟩
theorem cert30_84 : allTo (row 30 code30 aux30) 84 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_83⟩
theorem cert30_85 : allTo (row 30 code30 aux30) 85 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_84⟩
theorem cert30_86 : allTo (row 30 code30 aux30) 86 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_85⟩
theorem cert30_87 : allTo (row 30 code30 aux30) 87 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_86⟩
theorem cert30_88 : allTo (row 30 code30 aux30) 88 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_87⟩
theorem cert30_89 : allTo (row 30 code30 aux30) 89 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_88⟩
theorem cert30_90 : allTo (row 30 code30 aux30) 90 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_89⟩
theorem cert30_91 : allTo (row 30 code30 aux30) 91 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_90⟩
theorem cert30_92 : allTo (row 30 code30 aux30) 92 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_91⟩
theorem cert30_93 : allTo (row 30 code30 aux30) 93 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_92⟩
theorem cert30_94 : allTo (row 30 code30 aux30) 94 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_93⟩
theorem cert30_95 : allTo (row 30 code30 aux30) 95 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_94⟩
theorem cert30_96 : allTo (row 30 code30 aux30) 96 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_95⟩
theorem cert30_97 : allTo (row 30 code30 aux30) 97 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_96⟩
theorem cert30_98 : allTo (row 30 code30 aux30) 98 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_97⟩
theorem cert30_99 : allTo (row 30 code30 aux30) 99 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_98⟩
theorem cert30_100 : allTo (row 30 code30 aux30) 100 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_99⟩
theorem cert30_101 : allTo (row 30 code30 aux30) 101 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_100⟩
theorem cert30_102 : allTo (row 30 code30 aux30) 102 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_101⟩
theorem cert30_103 : allTo (row 30 code30 aux30) 103 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_102⟩
theorem cert30_104 : allTo (row 30 code30 aux30) 104 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_103⟩
theorem cert30_105 : allTo (row 30 code30 aux30) 105 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_104⟩
theorem cert30_106 : allTo (row 30 code30 aux30) 106 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_105⟩
theorem cert30_107 : allTo (row 30 code30 aux30) 107 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_106⟩
theorem cert30_108 : allTo (row 30 code30 aux30) 108 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_107⟩
theorem cert30_109 : allTo (row 30 code30 aux30) 109 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_108⟩
theorem cert30_110 : allTo (row 30 code30 aux30) 110 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_109⟩
theorem cert30_111 : allTo (row 30 code30 aux30) 111 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_110⟩
theorem cert30_112 : allTo (row 30 code30 aux30) 112 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_111⟩
theorem cert30_113 : allTo (row 30 code30 aux30) 113 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_112⟩
theorem cert30_114 : allTo (row 30 code30 aux30) 114 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_113⟩
theorem cert30_115 : allTo (row 30 code30 aux30) 115 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_114⟩
theorem cert30_116 : allTo (row 30 code30 aux30) 116 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_115⟩
theorem cert30_117 : allTo (row 30 code30 aux30) 117 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_116⟩
theorem cert30 : certificate 30 code30 aux30 = true := cert30_117
def code38 : Nat := 28259268482503752502265650845963227205220376605673593106029665361939234297784454511730400048730676098273859820731596554088994823443327155513783002086403446347019976437619607386454278631708688499008929205321757251648077407349128441570464291868382697995477943629450981612795125631583310686822456337731815459096197049207401055707090088943952967837500451056117113132916297701869049856855191007706477541426919574294047199388303428390494093681880915389225714336648599288830101568479227954235736040002188748454417035794872076790315394394964181149641650342755394924979738286327398102383571256199170834267686632265853908407783588881764450304
def aux38 : Nat := 0
theorem cert38_0 : allTo (row 38 code38 aux38) 0 = true := by decide +kernel
theorem cert38_1 : allTo (row 38 code38 aux38) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_0⟩
theorem cert38_2 : allTo (row 38 code38 aux38) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_1⟩
theorem cert38_3 : allTo (row 38 code38 aux38) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_2⟩
theorem cert38_4 : allTo (row 38 code38 aux38) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_3⟩
theorem cert38_5 : allTo (row 38 code38 aux38) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_4⟩
theorem cert38_6 : allTo (row 38 code38 aux38) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_5⟩
theorem cert38_7 : allTo (row 38 code38 aux38) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_6⟩
theorem cert38_8 : allTo (row 38 code38 aux38) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_7⟩
theorem cert38_9 : allTo (row 38 code38 aux38) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_8⟩
theorem cert38_10 : allTo (row 38 code38 aux38) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_9⟩
theorem cert38_11 : allTo (row 38 code38 aux38) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_10⟩
theorem cert38_12 : allTo (row 38 code38 aux38) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_11⟩
theorem cert38_13 : allTo (row 38 code38 aux38) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_12⟩
theorem cert38_14 : allTo (row 38 code38 aux38) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_13⟩
theorem cert38_15 : allTo (row 38 code38 aux38) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_14⟩
theorem cert38_16 : allTo (row 38 code38 aux38) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_15⟩
theorem cert38_17 : allTo (row 38 code38 aux38) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_16⟩
theorem cert38_18 : allTo (row 38 code38 aux38) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_17⟩
theorem cert38_19 : allTo (row 38 code38 aux38) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_18⟩
theorem cert38_20 : allTo (row 38 code38 aux38) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_19⟩
theorem cert38_21 : allTo (row 38 code38 aux38) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_20⟩
theorem cert38_22 : allTo (row 38 code38 aux38) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_21⟩
theorem cert38_23 : allTo (row 38 code38 aux38) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_22⟩
theorem cert38_24 : allTo (row 38 code38 aux38) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_23⟩
theorem cert38_25 : allTo (row 38 code38 aux38) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_24⟩
theorem cert38_26 : allTo (row 38 code38 aux38) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_25⟩
theorem cert38_27 : allTo (row 38 code38 aux38) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_26⟩
theorem cert38_28 : allTo (row 38 code38 aux38) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_27⟩
theorem cert38_29 : allTo (row 38 code38 aux38) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_28⟩
theorem cert38_30 : allTo (row 38 code38 aux38) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_29⟩
theorem cert38_31 : allTo (row 38 code38 aux38) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_30⟩
theorem cert38_32 : allTo (row 38 code38 aux38) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_31⟩
theorem cert38_33 : allTo (row 38 code38 aux38) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_32⟩
theorem cert38_34 : allTo (row 38 code38 aux38) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_33⟩
theorem cert38_35 : allTo (row 38 code38 aux38) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_34⟩
theorem cert38_36 : allTo (row 38 code38 aux38) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_35⟩
theorem cert38_37 : allTo (row 38 code38 aux38) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_36⟩
theorem cert38_38 : allTo (row 38 code38 aux38) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_37⟩
theorem cert38_39 : allTo (row 38 code38 aux38) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_38⟩
theorem cert38_40 : allTo (row 38 code38 aux38) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_39⟩
theorem cert38_41 : allTo (row 38 code38 aux38) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_40⟩
theorem cert38_42 : allTo (row 38 code38 aux38) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_41⟩
theorem cert38_43 : allTo (row 38 code38 aux38) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_42⟩
theorem cert38_44 : allTo (row 38 code38 aux38) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_43⟩
theorem cert38_45 : allTo (row 38 code38 aux38) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_44⟩
theorem cert38_46 : allTo (row 38 code38 aux38) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_45⟩
theorem cert38_47 : allTo (row 38 code38 aux38) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_46⟩
theorem cert38_48 : allTo (row 38 code38 aux38) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_47⟩
theorem cert38_49 : allTo (row 38 code38 aux38) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_48⟩
theorem cert38_50 : allTo (row 38 code38 aux38) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_49⟩
theorem cert38_51 : allTo (row 38 code38 aux38) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_50⟩
theorem cert38_52 : allTo (row 38 code38 aux38) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_51⟩
theorem cert38_53 : allTo (row 38 code38 aux38) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_52⟩
theorem cert38_54 : allTo (row 38 code38 aux38) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_53⟩
theorem cert38_55 : allTo (row 38 code38 aux38) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_54⟩
theorem cert38_56 : allTo (row 38 code38 aux38) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_55⟩
theorem cert38_57 : allTo (row 38 code38 aux38) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_56⟩
theorem cert38_58 : allTo (row 38 code38 aux38) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_57⟩
theorem cert38_59 : allTo (row 38 code38 aux38) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_58⟩
theorem cert38_60 : allTo (row 38 code38 aux38) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_59⟩
theorem cert38_61 : allTo (row 38 code38 aux38) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_60⟩
theorem cert38_62 : allTo (row 38 code38 aux38) 62 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_61⟩
theorem cert38_63 : allTo (row 38 code38 aux38) 63 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_62⟩
theorem cert38_64 : allTo (row 38 code38 aux38) 64 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_63⟩
theorem cert38_65 : allTo (row 38 code38 aux38) 65 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_64⟩
theorem cert38_66 : allTo (row 38 code38 aux38) 66 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_65⟩
theorem cert38_67 : allTo (row 38 code38 aux38) 67 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_66⟩
theorem cert38_68 : allTo (row 38 code38 aux38) 68 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_67⟩
theorem cert38_69 : allTo (row 38 code38 aux38) 69 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_68⟩
theorem cert38_70 : allTo (row 38 code38 aux38) 70 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_69⟩
theorem cert38_71 : allTo (row 38 code38 aux38) 71 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_70⟩
theorem cert38_72 : allTo (row 38 code38 aux38) 72 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_71⟩
theorem cert38_73 : allTo (row 38 code38 aux38) 73 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_72⟩
theorem cert38_74 : allTo (row 38 code38 aux38) 74 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_73⟩
theorem cert38_75 : allTo (row 38 code38 aux38) 75 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_74⟩
theorem cert38_76 : allTo (row 38 code38 aux38) 76 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_75⟩
theorem cert38_77 : allTo (row 38 code38 aux38) 77 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_76⟩
theorem cert38_78 : allTo (row 38 code38 aux38) 78 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_77⟩
theorem cert38_79 : allTo (row 38 code38 aux38) 79 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_78⟩
theorem cert38_80 : allTo (row 38 code38 aux38) 80 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_79⟩
theorem cert38_81 : allTo (row 38 code38 aux38) 81 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_80⟩
theorem cert38_82 : allTo (row 38 code38 aux38) 82 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_81⟩
theorem cert38_83 : allTo (row 38 code38 aux38) 83 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_82⟩
theorem cert38_84 : allTo (row 38 code38 aux38) 84 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_83⟩
theorem cert38_85 : allTo (row 38 code38 aux38) 85 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_84⟩
theorem cert38_86 : allTo (row 38 code38 aux38) 86 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_85⟩
theorem cert38_87 : allTo (row 38 code38 aux38) 87 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_86⟩
theorem cert38_88 : allTo (row 38 code38 aux38) 88 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_87⟩
theorem cert38_89 : allTo (row 38 code38 aux38) 89 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_88⟩
theorem cert38_90 : allTo (row 38 code38 aux38) 90 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_89⟩
theorem cert38_91 : allTo (row 38 code38 aux38) 91 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_90⟩
theorem cert38_92 : allTo (row 38 code38 aux38) 92 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_91⟩
theorem cert38_93 : allTo (row 38 code38 aux38) 93 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_92⟩
theorem cert38_94 : allTo (row 38 code38 aux38) 94 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_93⟩
theorem cert38_95 : allTo (row 38 code38 aux38) 95 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_94⟩
theorem cert38_96 : allTo (row 38 code38 aux38) 96 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_95⟩
theorem cert38_97 : allTo (row 38 code38 aux38) 97 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_96⟩
theorem cert38_98 : allTo (row 38 code38 aux38) 98 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_97⟩
theorem cert38_99 : allTo (row 38 code38 aux38) 99 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_98⟩
theorem cert38_100 : allTo (row 38 code38 aux38) 100 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_99⟩
theorem cert38_101 : allTo (row 38 code38 aux38) 101 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_100⟩
theorem cert38_102 : allTo (row 38 code38 aux38) 102 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_101⟩
theorem cert38_103 : allTo (row 38 code38 aux38) 103 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_102⟩
theorem cert38_104 : allTo (row 38 code38 aux38) 104 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_103⟩
theorem cert38_105 : allTo (row 38 code38 aux38) 105 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_104⟩
theorem cert38_106 : allTo (row 38 code38 aux38) 106 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_105⟩
theorem cert38_107 : allTo (row 38 code38 aux38) 107 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_106⟩
theorem cert38_108 : allTo (row 38 code38 aux38) 108 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_107⟩
theorem cert38_109 : allTo (row 38 code38 aux38) 109 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_108⟩
theorem cert38_110 : allTo (row 38 code38 aux38) 110 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_109⟩
theorem cert38_111 : allTo (row 38 code38 aux38) 111 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_110⟩
theorem cert38_112 : allTo (row 38 code38 aux38) 112 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_111⟩
theorem cert38_113 : allTo (row 38 code38 aux38) 113 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_112⟩
theorem cert38_114 : allTo (row 38 code38 aux38) 114 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_113⟩
theorem cert38_115 : allTo (row 38 code38 aux38) 115 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_114⟩
theorem cert38_116 : allTo (row 38 code38 aux38) 116 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_115⟩
theorem cert38_117 : allTo (row 38 code38 aux38) 117 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_116⟩
theorem cert38_118 : allTo (row 38 code38 aux38) 118 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_117⟩
theorem cert38_119 : allTo (row 38 code38 aux38) 119 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_118⟩
theorem cert38_120 : allTo (row 38 code38 aux38) 120 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_119⟩
theorem cert38_121 : allTo (row 38 code38 aux38) 121 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_120⟩
theorem cert38_122 : allTo (row 38 code38 aux38) 122 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_121⟩
theorem cert38_123 : allTo (row 38 code38 aux38) 123 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_122⟩
theorem cert38_124 : allTo (row 38 code38 aux38) 124 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_123⟩
theorem cert38_125 : allTo (row 38 code38 aux38) 125 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_124⟩
theorem cert38_126 : allTo (row 38 code38 aux38) 126 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_125⟩
theorem cert38_127 : allTo (row 38 code38 aux38) 127 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_126⟩
theorem cert38_128 : allTo (row 38 code38 aux38) 128 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_127⟩
theorem cert38_129 : allTo (row 38 code38 aux38) 129 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_128⟩
theorem cert38_130 : allTo (row 38 code38 aux38) 130 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_129⟩
theorem cert38_131 : allTo (row 38 code38 aux38) 131 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_130⟩
theorem cert38_132 : allTo (row 38 code38 aux38) 132 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_131⟩
theorem cert38_133 : allTo (row 38 code38 aux38) 133 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_132⟩
theorem cert38_134 : allTo (row 38 code38 aux38) 134 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_133⟩
theorem cert38_135 : allTo (row 38 code38 aux38) 135 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_134⟩
theorem cert38_136 : allTo (row 38 code38 aux38) 136 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_135⟩
theorem cert38_137 : allTo (row 38 code38 aux38) 137 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_136⟩
theorem cert38_138 : allTo (row 38 code38 aux38) 138 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_137⟩
theorem cert38_139 : allTo (row 38 code38 aux38) 139 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_138⟩
theorem cert38_140 : allTo (row 38 code38 aux38) 140 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_139⟩
theorem cert38_141 : allTo (row 38 code38 aux38) 141 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_140⟩
theorem cert38_142 : allTo (row 38 code38 aux38) 142 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_141⟩
theorem cert38_143 : allTo (row 38 code38 aux38) 143 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_142⟩
theorem cert38_144 : allTo (row 38 code38 aux38) 144 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_143⟩
theorem cert38_145 : allTo (row 38 code38 aux38) 145 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_144⟩
theorem cert38_146 : allTo (row 38 code38 aux38) 146 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_145⟩
theorem cert38_147 : allTo (row 38 code38 aux38) 147 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_146⟩
theorem cert38_148 : allTo (row 38 code38 aux38) 148 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_147⟩
theorem cert38_149 : allTo (row 38 code38 aux38) 149 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_148⟩
theorem cert38 : certificate 38 code38 aux38 = true := cert38_149
def code48 : Nat := 167534478722289961732744135242685894264900212974227753269025909313562121588548140117403011331132705174848784973505989700223367252013314730618206299530276197375156456425867709006484734593565153515291623132039197956371376794699327628098290765037316668290761149321603860999274351354186434499444656222837942032873692727097864270127575784250579236064801851489679993154807582324126698513905013023152100419083357819186887738096541920980224452140079027431111093358080784977306864234968194400459235888685688456552787359493567284096379436694115383405364632338898313768808872673191659883998621807364840492309153325308077158922045225978595745628344024225577849517479869156851635638880106583533834109867899758132228808012398352131637015268311263319155519200702844716652821752325156059650920951351613024578255716352
def aux48 : Nat := 0
theorem cert48_0 : allTo (row 48 code48 aux48) 0 = true := by decide +kernel
theorem cert48_1 : allTo (row 48 code48 aux48) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_0⟩
theorem cert48_2 : allTo (row 48 code48 aux48) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_1⟩
theorem cert48_3 : allTo (row 48 code48 aux48) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_2⟩
theorem cert48_4 : allTo (row 48 code48 aux48) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_3⟩
theorem cert48_5 : allTo (row 48 code48 aux48) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_4⟩
theorem cert48_6 : allTo (row 48 code48 aux48) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_5⟩
theorem cert48_7 : allTo (row 48 code48 aux48) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_6⟩
theorem cert48_8 : allTo (row 48 code48 aux48) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_7⟩
theorem cert48_9 : allTo (row 48 code48 aux48) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_8⟩
theorem cert48_10 : allTo (row 48 code48 aux48) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_9⟩
theorem cert48_11 : allTo (row 48 code48 aux48) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_10⟩
theorem cert48_12 : allTo (row 48 code48 aux48) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_11⟩
theorem cert48_13 : allTo (row 48 code48 aux48) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_12⟩
theorem cert48_14 : allTo (row 48 code48 aux48) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_13⟩
theorem cert48_15 : allTo (row 48 code48 aux48) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_14⟩
theorem cert48_16 : allTo (row 48 code48 aux48) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_15⟩
theorem cert48_17 : allTo (row 48 code48 aux48) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_16⟩
theorem cert48_18 : allTo (row 48 code48 aux48) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_17⟩
theorem cert48_19 : allTo (row 48 code48 aux48) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_18⟩
theorem cert48_20 : allTo (row 48 code48 aux48) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_19⟩
theorem cert48_21 : allTo (row 48 code48 aux48) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_20⟩
theorem cert48_22 : allTo (row 48 code48 aux48) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_21⟩
theorem cert48_23 : allTo (row 48 code48 aux48) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_22⟩
theorem cert48_24 : allTo (row 48 code48 aux48) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_23⟩
theorem cert48_25 : allTo (row 48 code48 aux48) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_24⟩
theorem cert48_26 : allTo (row 48 code48 aux48) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_25⟩
theorem cert48_27 : allTo (row 48 code48 aux48) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_26⟩
theorem cert48_28 : allTo (row 48 code48 aux48) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_27⟩
theorem cert48_29 : allTo (row 48 code48 aux48) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_28⟩
theorem cert48_30 : allTo (row 48 code48 aux48) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_29⟩
theorem cert48_31 : allTo (row 48 code48 aux48) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_30⟩
theorem cert48_32 : allTo (row 48 code48 aux48) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_31⟩
theorem cert48_33 : allTo (row 48 code48 aux48) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_32⟩
theorem cert48_34 : allTo (row 48 code48 aux48) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_33⟩
theorem cert48_35 : allTo (row 48 code48 aux48) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_34⟩
theorem cert48_36 : allTo (row 48 code48 aux48) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_35⟩
theorem cert48_37 : allTo (row 48 code48 aux48) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_36⟩
theorem cert48_38 : allTo (row 48 code48 aux48) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_37⟩
theorem cert48_39 : allTo (row 48 code48 aux48) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_38⟩
theorem cert48_40 : allTo (row 48 code48 aux48) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_39⟩
theorem cert48_41 : allTo (row 48 code48 aux48) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_40⟩
theorem cert48_42 : allTo (row 48 code48 aux48) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_41⟩
theorem cert48_43 : allTo (row 48 code48 aux48) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_42⟩
theorem cert48_44 : allTo (row 48 code48 aux48) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_43⟩
theorem cert48_45 : allTo (row 48 code48 aux48) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_44⟩
theorem cert48_46 : allTo (row 48 code48 aux48) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_45⟩
theorem cert48_47 : allTo (row 48 code48 aux48) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_46⟩
theorem cert48_48 : allTo (row 48 code48 aux48) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_47⟩
theorem cert48_49 : allTo (row 48 code48 aux48) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_48⟩
theorem cert48_50 : allTo (row 48 code48 aux48) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_49⟩
theorem cert48_51 : allTo (row 48 code48 aux48) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_50⟩
theorem cert48_52 : allTo (row 48 code48 aux48) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_51⟩
theorem cert48_53 : allTo (row 48 code48 aux48) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_52⟩
theorem cert48_54 : allTo (row 48 code48 aux48) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_53⟩
theorem cert48_55 : allTo (row 48 code48 aux48) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_54⟩
theorem cert48_56 : allTo (row 48 code48 aux48) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_55⟩
theorem cert48_57 : allTo (row 48 code48 aux48) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_56⟩
theorem cert48_58 : allTo (row 48 code48 aux48) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_57⟩
theorem cert48_59 : allTo (row 48 code48 aux48) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_58⟩
theorem cert48_60 : allTo (row 48 code48 aux48) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_59⟩
theorem cert48_61 : allTo (row 48 code48 aux48) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_60⟩
theorem cert48_62 : allTo (row 48 code48 aux48) 62 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_61⟩
theorem cert48_63 : allTo (row 48 code48 aux48) 63 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_62⟩
theorem cert48_64 : allTo (row 48 code48 aux48) 64 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_63⟩
theorem cert48_65 : allTo (row 48 code48 aux48) 65 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_64⟩
theorem cert48_66 : allTo (row 48 code48 aux48) 66 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_65⟩
theorem cert48_67 : allTo (row 48 code48 aux48) 67 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_66⟩
theorem cert48_68 : allTo (row 48 code48 aux48) 68 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_67⟩
theorem cert48_69 : allTo (row 48 code48 aux48) 69 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_68⟩
theorem cert48_70 : allTo (row 48 code48 aux48) 70 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_69⟩
theorem cert48_71 : allTo (row 48 code48 aux48) 71 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_70⟩
theorem cert48_72 : allTo (row 48 code48 aux48) 72 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_71⟩
theorem cert48_73 : allTo (row 48 code48 aux48) 73 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_72⟩
theorem cert48_74 : allTo (row 48 code48 aux48) 74 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_73⟩
theorem cert48_75 : allTo (row 48 code48 aux48) 75 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_74⟩
theorem cert48_76 : allTo (row 48 code48 aux48) 76 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_75⟩
theorem cert48_77 : allTo (row 48 code48 aux48) 77 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_76⟩
theorem cert48_78 : allTo (row 48 code48 aux48) 78 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_77⟩
theorem cert48_79 : allTo (row 48 code48 aux48) 79 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_78⟩
theorem cert48_80 : allTo (row 48 code48 aux48) 80 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_79⟩
theorem cert48_81 : allTo (row 48 code48 aux48) 81 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_80⟩
theorem cert48_82 : allTo (row 48 code48 aux48) 82 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_81⟩
theorem cert48_83 : allTo (row 48 code48 aux48) 83 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_82⟩
theorem cert48_84 : allTo (row 48 code48 aux48) 84 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_83⟩
theorem cert48_85 : allTo (row 48 code48 aux48) 85 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_84⟩
theorem cert48_86 : allTo (row 48 code48 aux48) 86 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_85⟩
theorem cert48_87 : allTo (row 48 code48 aux48) 87 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_86⟩
theorem cert48_88 : allTo (row 48 code48 aux48) 88 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_87⟩
theorem cert48_89 : allTo (row 48 code48 aux48) 89 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_88⟩
theorem cert48_90 : allTo (row 48 code48 aux48) 90 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_89⟩
theorem cert48_91 : allTo (row 48 code48 aux48) 91 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_90⟩
theorem cert48_92 : allTo (row 48 code48 aux48) 92 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_91⟩
theorem cert48_93 : allTo (row 48 code48 aux48) 93 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_92⟩
theorem cert48_94 : allTo (row 48 code48 aux48) 94 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_93⟩
theorem cert48_95 : allTo (row 48 code48 aux48) 95 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_94⟩
theorem cert48_96 : allTo (row 48 code48 aux48) 96 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_95⟩
theorem cert48_97 : allTo (row 48 code48 aux48) 97 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_96⟩
theorem cert48_98 : allTo (row 48 code48 aux48) 98 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_97⟩
theorem cert48_99 : allTo (row 48 code48 aux48) 99 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_98⟩
theorem cert48_100 : allTo (row 48 code48 aux48) 100 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_99⟩
theorem cert48_101 : allTo (row 48 code48 aux48) 101 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_100⟩
theorem cert48_102 : allTo (row 48 code48 aux48) 102 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_101⟩
theorem cert48_103 : allTo (row 48 code48 aux48) 103 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_102⟩
theorem cert48_104 : allTo (row 48 code48 aux48) 104 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_103⟩
theorem cert48_105 : allTo (row 48 code48 aux48) 105 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_104⟩
theorem cert48_106 : allTo (row 48 code48 aux48) 106 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_105⟩
theorem cert48_107 : allTo (row 48 code48 aux48) 107 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_106⟩
theorem cert48_108 : allTo (row 48 code48 aux48) 108 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_107⟩
theorem cert48_109 : allTo (row 48 code48 aux48) 109 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_108⟩
theorem cert48_110 : allTo (row 48 code48 aux48) 110 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_109⟩
theorem cert48_111 : allTo (row 48 code48 aux48) 111 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_110⟩
theorem cert48_112 : allTo (row 48 code48 aux48) 112 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_111⟩
theorem cert48_113 : allTo (row 48 code48 aux48) 113 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_112⟩
theorem cert48_114 : allTo (row 48 code48 aux48) 114 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_113⟩
theorem cert48_115 : allTo (row 48 code48 aux48) 115 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_114⟩
theorem cert48_116 : allTo (row 48 code48 aux48) 116 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_115⟩
theorem cert48_117 : allTo (row 48 code48 aux48) 117 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_116⟩
theorem cert48_118 : allTo (row 48 code48 aux48) 118 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_117⟩
theorem cert48_119 : allTo (row 48 code48 aux48) 119 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_118⟩
theorem cert48_120 : allTo (row 48 code48 aux48) 120 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_119⟩
theorem cert48_121 : allTo (row 48 code48 aux48) 121 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_120⟩
theorem cert48_122 : allTo (row 48 code48 aux48) 122 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_121⟩
theorem cert48_123 : allTo (row 48 code48 aux48) 123 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_122⟩
theorem cert48_124 : allTo (row 48 code48 aux48) 124 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_123⟩
theorem cert48_125 : allTo (row 48 code48 aux48) 125 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_124⟩
theorem cert48_126 : allTo (row 48 code48 aux48) 126 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_125⟩
theorem cert48_127 : allTo (row 48 code48 aux48) 127 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_126⟩
theorem cert48_128 : allTo (row 48 code48 aux48) 128 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_127⟩
theorem cert48_129 : allTo (row 48 code48 aux48) 129 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_128⟩
theorem cert48_130 : allTo (row 48 code48 aux48) 130 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_129⟩
theorem cert48_131 : allTo (row 48 code48 aux48) 131 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_130⟩
theorem cert48_132 : allTo (row 48 code48 aux48) 132 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_131⟩
theorem cert48_133 : allTo (row 48 code48 aux48) 133 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_132⟩
theorem cert48_134 : allTo (row 48 code48 aux48) 134 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_133⟩
theorem cert48_135 : allTo (row 48 code48 aux48) 135 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_134⟩
theorem cert48_136 : allTo (row 48 code48 aux48) 136 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_135⟩
theorem cert48_137 : allTo (row 48 code48 aux48) 137 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_136⟩
theorem cert48_138 : allTo (row 48 code48 aux48) 138 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_137⟩
theorem cert48_139 : allTo (row 48 code48 aux48) 139 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_138⟩
theorem cert48_140 : allTo (row 48 code48 aux48) 140 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_139⟩
theorem cert48_141 : allTo (row 48 code48 aux48) 141 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_140⟩
theorem cert48_142 : allTo (row 48 code48 aux48) 142 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_141⟩
theorem cert48_143 : allTo (row 48 code48 aux48) 143 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_142⟩
theorem cert48_144 : allTo (row 48 code48 aux48) 144 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_143⟩
theorem cert48_145 : allTo (row 48 code48 aux48) 145 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_144⟩
theorem cert48_146 : allTo (row 48 code48 aux48) 146 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_145⟩
theorem cert48_147 : allTo (row 48 code48 aux48) 147 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_146⟩
theorem cert48_148 : allTo (row 48 code48 aux48) 148 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_147⟩
theorem cert48_149 : allTo (row 48 code48 aux48) 149 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_148⟩
theorem cert48_150 : allTo (row 48 code48 aux48) 150 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_149⟩
theorem cert48_151 : allTo (row 48 code48 aux48) 151 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_150⟩
theorem cert48_152 : allTo (row 48 code48 aux48) 152 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_151⟩
theorem cert48_153 : allTo (row 48 code48 aux48) 153 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_152⟩
theorem cert48_154 : allTo (row 48 code48 aux48) 154 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_153⟩
theorem cert48_155 : allTo (row 48 code48 aux48) 155 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_154⟩
theorem cert48_156 : allTo (row 48 code48 aux48) 156 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_155⟩
theorem cert48_157 : allTo (row 48 code48 aux48) 157 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_156⟩
theorem cert48_158 : allTo (row 48 code48 aux48) 158 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_157⟩
theorem cert48_159 : allTo (row 48 code48 aux48) 159 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_158⟩
theorem cert48_160 : allTo (row 48 code48 aux48) 160 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_159⟩
theorem cert48_161 : allTo (row 48 code48 aux48) 161 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_160⟩
theorem cert48_162 : allTo (row 48 code48 aux48) 162 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_161⟩
theorem cert48_163 : allTo (row 48 code48 aux48) 163 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_162⟩
theorem cert48_164 : allTo (row 48 code48 aux48) 164 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_163⟩
theorem cert48_165 : allTo (row 48 code48 aux48) 165 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_164⟩
theorem cert48_166 : allTo (row 48 code48 aux48) 166 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_165⟩
theorem cert48_167 : allTo (row 48 code48 aux48) 167 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_166⟩
theorem cert48_168 : allTo (row 48 code48 aux48) 168 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_167⟩
theorem cert48_169 : allTo (row 48 code48 aux48) 169 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_168⟩
theorem cert48_170 : allTo (row 48 code48 aux48) 170 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_169⟩
theorem cert48_171 : allTo (row 48 code48 aux48) 171 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_170⟩
theorem cert48_172 : allTo (row 48 code48 aux48) 172 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_171⟩
theorem cert48_173 : allTo (row 48 code48 aux48) 173 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_172⟩
theorem cert48_174 : allTo (row 48 code48 aux48) 174 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_173⟩
theorem cert48_175 : allTo (row 48 code48 aux48) 175 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_174⟩
theorem cert48_176 : allTo (row 48 code48 aux48) 176 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_175⟩
theorem cert48_177 : allTo (row 48 code48 aux48) 177 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_176⟩
theorem cert48_178 : allTo (row 48 code48 aux48) 178 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_177⟩
theorem cert48_179 : allTo (row 48 code48 aux48) 179 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_178⟩
theorem cert48_180 : allTo (row 48 code48 aux48) 180 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_179⟩
theorem cert48_181 : allTo (row 48 code48 aux48) 181 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_180⟩
theorem cert48_182 : allTo (row 48 code48 aux48) 182 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_181⟩
theorem cert48_183 : allTo (row 48 code48 aux48) 183 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_182⟩
theorem cert48_184 : allTo (row 48 code48 aux48) 184 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_183⟩
theorem cert48_185 : allTo (row 48 code48 aux48) 185 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_184⟩
theorem cert48_186 : allTo (row 48 code48 aux48) 186 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_185⟩
theorem cert48_187 : allTo (row 48 code48 aux48) 187 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_186⟩
theorem cert48_188 : allTo (row 48 code48 aux48) 188 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_187⟩
theorem cert48_189 : allTo (row 48 code48 aux48) 189 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_188⟩
theorem cert48 : certificate 48 code48 aux48 = true := cert48_189
theorem finite_cases (n : Nat) (lo : 14 ≤ n) (hi : n ≤ 48) (ev : n%2=0) :
    ∃ N code aux, n ≤ N ∧ certificate N code aux = true ∧ 3 * lookup code (4*n-3) < pairs (4*n-3) := by
  by_cases h14 : n = 14
  · subst n; exact ⟨14,code14,aux14,by decide,cert14,by decide +kernel⟩
  by_cases h16 : n = 16
  · subst n; exact ⟨16,code16,aux16,by decide,cert16,by decide +kernel⟩
  by_cases h18 : n = 18
  · subst n; exact ⟨18,code18,aux18,by decide,cert18,by decide +kernel⟩
  by_cases h20 : n = 20
  · subst n; exact ⟨20,code20,aux20,by decide,cert20,by decide +kernel⟩
  by_cases h22 : n = 22
  · subst n; exact ⟨24,code24,aux24,by decide,cert24,by decide +kernel⟩
  by_cases h24 : n = 24
  · subst n; exact ⟨24,code24,aux24,by decide,cert24,by decide +kernel⟩
  by_cases h26 : n = 26
  · subst n; exact ⟨30,code30,aux30,by decide,cert30,by decide +kernel⟩
  by_cases h28 : n = 28
  · subst n; exact ⟨30,code30,aux30,by decide,cert30,by decide +kernel⟩
  by_cases h30 : n = 30
  · subst n; exact ⟨30,code30,aux30,by decide,cert30,by decide +kernel⟩
  by_cases h32 : n = 32
  · subst n; exact ⟨38,code38,aux38,by decide,cert38,by decide +kernel⟩
  by_cases h34 : n = 34
  · subst n; exact ⟨38,code38,aux38,by decide,cert38,by decide +kernel⟩
  by_cases h36 : n = 36
  · subst n; exact ⟨38,code38,aux38,by decide,cert38,by decide +kernel⟩
  by_cases h38 : n = 38
  · subst n; exact ⟨38,code38,aux38,by decide,cert38,by decide +kernel⟩
  by_cases h40 : n = 40
  · subst n; exact ⟨48,code48,aux48,by decide,cert48,by decide +kernel⟩
  by_cases h42 : n = 42
  · subst n; exact ⟨48,code48,aux48,by decide,cert48,by decide +kernel⟩
  by_cases h44 : n = 44
  · subst n; exact ⟨48,code48,aux48,by decide,cert48,by decide +kernel⟩
  by_cases h46 : n = 46
  · subst n; exact ⟨48,code48,aux48,by decide,cert48,by decide +kernel⟩
  by_cases h48 : n = 48
  · subst n; exact ⟨48,code48,aux48,by decide,cert48,by decide +kernel⟩
  omega
end Erdos556.Mid
#print axioms Erdos556.Mid.finite_cases
#print axioms Erdos556.Mid.opt_sound
