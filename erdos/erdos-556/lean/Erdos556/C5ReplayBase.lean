import Lean
import Erdos556.FiveDenseCheck
import Erdos556.FiveDenseCertificates

set_option Elab.async false

namespace Erdos556.FiveDense.Emitter

open Lean Elab Command
open Erdos556.FiveDense.RUP Std.Sat

def Fits (F : CNF Nat) (m : Nat) : Prop := ∀ a, F.eval a = true → Holds a m

def Bundle (F : CNF Nat) (masks : List Nat) : Prop :=
  ∀ m ∈ masks, Fits F m

theorem from_chunk (F : CNF Nat) (cl : List (CNF.Clause Nat)) (masks : List Nat)
    (entry : ∀ a, F.eval a = true → ∀ c ∈ cl, CNF.Clause.eval a c = true)
    (hm : cl.map encode = masks) : Bundle F masks := by
  subst masks
  intro m h a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  exact of_clause a _ (entry a ha _ hc)

theorem getHead (F : CNF Nat) (m : Nat) (l : List Nat) (h : Bundle F (m :: l)) : Fits F m :=
  h m (by simp)

theorem getTail (F : CNF Nat) (m : Nat) (l : List Nat) (h : Bundle F (m :: l)) : Bundle F l :=
  fun n hn => h n (List.mem_cons_of_mem _ hn)

theorem derive (F : CNF Nat) (m : Nat)
    (proof : ∀ a, F.eval a = true → Hints a)
    (v : ∀ a h, check m (proof a h) = true) : Fits F m := by
  intro a h
  exact check_sound a m (proof a h) (v a h)

def mkYes : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)

def mkA : Expr := mkForall .anonymous .default (mkConst ``Nat) (mkConst ``Bool)

def row (n : Nat) : Name := Name.str `RupTest ("row" ++ toString n)

def binders (F v : Expr) : Expr :=
  mkLambda `a .default mkA <|
    mkLambda `h .default (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool)
      (mkApp3 (mkConst ``CNF.eval [.zero]) (mkConst ``Nat) (mkBVar 0) F) (mkConst ``true)) v

def initialBundle (F : Expr) (cs : Array Expr) (n count : Nat) : CoreM Unit := do
  let l := mkApp (mkConst `Erdos556.FiveDense.chunk) (mkRawNatLit n)
  let entry := mkApp2 (mkConst `RupTest.initial) (mkRawNatLit n) mkYes
  let first := n*128+1
  let mut accum := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  let mut tails := #[]
  for j in [0:count] do
    tails := tails.push accum
    accum := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) cs[first+count-1-j]! accum
  let listNat := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let rflProof := mkApp2 (mkConst ``Eq.refl [.succ .zero]) listNat accum
  let mut rest := mkApp5 (mkConst ``from_chunk) F l accum entry rflProof
  for j in [0:count] do
    let m := cs[first+j]!
    let name := row (first+j)
    let tname := Name.str name "tail"
    let t := tails[count-1-j]!
    if j == 0 then
      let bname := Name.str name "bundle"
      addDecl (.thmDecl { name := bname, levelParams := [], type := mkApp2 (mkConst ``Bundle) F accum, value := rest })
      rest := mkConst bname
    let v := mkApp4 (mkConst ``getHead) F m t rest
    addDecl (.thmDecl { name, levelParams := [], type := mkApp2 (mkConst ``Fits) F m, value := v })
    if j+1 < count then
      let v' := mkApp4 (mkConst ``getTail) F m t rest
      addDecl (.thmDecl { name := tname, levelParams := [], type := mkApp2 (mkConst ``Bundle) F t, value := v' })
      rest := mkConst tname

/-- Untrusted textual codec. Misdecoding changes the proof object but cannot
make an invalid derivation pass the Lean kernel. -/
def d90 (b : ByteArray) (i : Nat) : Nat :=
  let n := b[i]!.toNat
  n - (if n > 92 then 36 else 35)

def d2 (b : ByteArray) (i : Nat) := d90 b i + 90 * d90 b (i + 1)
def d3 (b : ByteArray) (i : Nat) := d2 b i + 8100 * d90 b (i+2)

def runPacked (initLen startId endId : Nat) (blocks : Array String) : CoreM Unit := do
  let mut asm := #[mkConst ``Not]
  let mut cs := #[mkConst ``Not]
  let F := mkConst `Erdos556.FiveDense.F
  -- A previous row is usable only through its original checked theorem.
  -- The two loose indices are identical in all chains: #1 = a and #0 = h.
  if startId == 0 || endId < startId then throwError "bad segment range"
  for id in [1:startId] do
    let name := row id
    let .thmInfo info ← getConstInfo name | throwError "expected a row theorem"
    let .app _ mask := info.type | throwError "malformed row type"
    unless mask.rawNatLit?.isSome &&
        Expr.equal info.type (mkApp2 (mkConst ``Fits) F mask) do
      throwError "unexpected imported row type at {id}"
    asm := asm.push (mkApp2 (mkConst name) (mkBVar 1) (mkBVar 0))
    cs := cs.push mask
  for block in blocks do
    let b := block.toUTF8
    let mut pos := 0
    for _ in [0:b.size] do
      if pos == b.size then break
      let cid := asm.size
      let n := d2 b pos
      let count := d2 b (pos+2)
      pos := pos + 4
      let mut m := 0
      for _ in [0:n] do
        m := m ||| ((1 : Nat) <<< d2 b pos)
        pos := pos + 2
      let mask := mkRawNatLit m
      let name := row cid
      if cid > initLen then
        if count == 0 then throwError "missing pivot hints"
        let mut s := m
        let mut reversed := []
        for _ in [1:count] do
          let id := d3 b pos
          pos := pos + 3
          if id == 0 || id ≥ cid then throwError "invalid prior row"
          let c := cs[id]!.rawNatLit?.get!
          let k := (c ^^^ (s &&& c)).log2
          s := s ||| (1 <<< (k ^^^ 1))
          reversed := (id,k) :: reversed
        let last := d3 b pos
        pos := pos + 3
        if last == 0 || last ≥ cid then throwError "invalid last row"
        let mut chain := mkApp3 (mkConst ``Hints.done) (mkBVar 1) cs[last]! asm[last]!
        for (id,k) in reversed do
          chain := mkApp5 (mkConst ``Hints.use) (mkBVar 1) cs[id]! asm[id]! (mkRawNatLit k) chain
        let body := mkApp4 (mkConst ``derive) F mask (binders F chain) (binders F mkYes)
        addDecl (.thmDecl { name, levelParams := [], type := mkApp2 (mkConst ``Fits) F mask, value := body })
      else
        if count != 0 then throwError "unexpected initial hints"
      asm := asm.push (mkApp2 (mkConst name) (mkBVar 1) (mkBVar 0))
      cs := cs.push mask
      if cid ≤ initLen && (cid % 128 == 0 || cid == initLen) then
        initialBundle F cs ((cid-1)/128) ((cid-1)%128+1)
  unless asm.size == endId + 1 do throwError "segment row count"

elab "rup_segment " first:num last:num blocks:str* : command => do
  -- Transport alphabet: tilde denotes the original colon digit.
  let raw := blocks.map fun s => s.getString.map fun c => if c = '~' then ':' else c
  liftCoreM <| runPacked 20436 first.getNat last.getNat raw

end Erdos556.FiveDense.Emitter
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open Erdos556.FiveDense
theorem RupTest.initial (n : Nat) (hn : Nat.ble (n+1) 160 = true)
    (a : Nat → Bool) (h : F.eval a = true) :
    ∀ cl ∈ chunk n, Std.Sat.CNF.Clause.eval a cl = true :=
  chunk_iff a h n (Nat.le_of_ble_eq_true hn)


