/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.TypedFamily
public import Tile.Construction.Passes.Fan.SpellInj
import all Init.Data.List.Lemmas
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice

@[expose] public section

/-!
# G4-d: the FUP spelling is injective on the occurring labels (grammar lemma)

The labels the codec decodes (`Tile.Construction.Passes.Fup.G4Codec.dec`, every code but FAN's two
launch codes) are exactly the values of `toLab` on the flat type `Fam`: one constructor per label
family, with the context fixed as the generator fixes it (state `idS`, route key `.D`, reader `lo`
with `nxt = false`, no launch, no `resetStart`, no `missing`).

`tailT` is a FUP label's spelling after its namespace:
`Tile.Construction.Passes.Fup.TypedFamily.fupSpell side (toLab f) = fupPrefixG side ++ tailT (toLab
f)` (`spell_toLab`; `fupPrefixG side = "c43-r1-FUP{side}:"`).  It is written per constructor (no
wildcard arm), mirroring `spellF.spellLL`/`spellLR` and `bodyL`/`bodyR` of
`Tile.Construction.Passes.Fup.TypedFamily`.

**The grammar lemma** (`spellFam_injective`): `spellFam = tailT ∘ toLab` is injective.  A spelling
is a right-nested chain of literals and fields; fields (`paritySpell`, `bitSpell`, `storeEdgeSpell`,
decimal numbers, the `out`/`in` and `first`/`middle` choices) contain no separator character and
each is followed by a literal that starts with one, so equal chains have equal fields
(`Tile.Construction.Passes.Fan.SpellInj.fld_split`); different literals are told apart by their
characters (`Tile.Construction.Passes.Fan.SpellInj.apart_ne`).  The tactic `fpeel` (the FAN `peel`
with the FUP field spellings, and the pass `j` read from `toString (j + 1)`) performs these steps on
the two spellings of the goal; a terminator `#` is appended first so that the trailing pass number
of a route key is followed by a separator too. One lemma per family, each casing on the other
label's family: no label list, no table, no `String` comparison beyond the literals of two
spellings.

No `sorry`, `axiom` or `native_decide`.  Not imported by `Tile` (step 3; the consumers move in
step 4).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4SpellInj

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)
open Tile.Construction.Passes.Fup.TypedFamily (FupLab bodyL bodyR nb tup stTok stName keyName rl fm
    fanBody fanLnBody)
open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell
    storeEdgeSpell)
open Tile.Construction.Passes.Fan.SpellInj (Fld SepHead Apart sepChars fld_split fld_lit fld_nat
    fld_ite
  sepHead_app apart_ne nat_inj ite_inj)

/-! ## 1. The occurring label families -/

/-- One constructor per family of decoded labels. -/
inductive Fam
  | lo (j : Fin 9) (p : Parity) (n : ℕ)
  | ln (j : Fin 9) (p : Parity) (e : Fin 2)
  | bi (j : Fin 9) (p : Parity)
  | cp (j : Fin 9) (p : Parity)
  | branch (j : Fin 9) (p : Parity) (b : Bool)
  | q (j : Fin 9) (p : Parity) (b : Bool)
  | d (j : Fin 9) (p : Parity) (b : Bool)
  | sa (j : Fin 9) (p : Parity) (b : Bool)
  | gIn (j : Fin 9) (p : Parity)
  | gEdge (j : Fin 9) (p : Parity) (i : Fin 62)
  | gFork (j : Fin 9) (p : Parity)
  | reset (j : Fin 9) (p : Parity)
  | store (j : Fin 9) (p : Parity) (b : Bool) (e : StoreEdge)
  | np (j : Fin 9) (p : Parity) (b : Bool) (n : ℕ)
  | jog (j : Fin 9) (p : Parity) (b : Bool) (e : Fin 2)
  | drop (j : Fin 9) (p : Parity) (b : Bool) (e : Fin 2)
  | rep (j : Fin 9) (p : Parity) (b : Bool) (n : ℕ)
  | ret (j : Fin 9) (p : Parity) (b : Bool) (n : ℕ)
  | bridge (j : Fin 9) (p : Parity) (b : Bool) (k : Fin 2) (o : Bool)
  | shNp (j : Fin 9) (p : Parity) (b : Bool) (n k : ℕ)
  | shRet (j : Fin 9) (p : Parity) (b : Bool) (n k : ℕ)
  | tEdge (j : Fin 9) (p : Parity) (i : ℕ)
  | tFork (j : Fin 9) (p : Parity)
  | lStart (j : Fin 9) (p : Parity) (f : Bool)
  | lEdge (j : Fin 9) (p : Parity) (f : Bool) (i : ℕ)
  | wIn (j : Fin 9) (p : Parity)
  | wEdge (j : Fin 9) (p : Parity) (i : ℕ)
  | wArr (j : Fin 9) (p : Parity)
  | uStart (j : Fin 9) (p : Parity)
  | hEdge (j : Fin 9) (p : Parity) (i : ℕ)
  | shLow (j : Fin 9) (p : Parity) (f : Bool) (i k : ℕ)
  | shHead (j : Fin 9) (p : Parity) (i k : ℕ)
  | fanLn (p : Parity)

/-- The FUP label of a family member. -/
def toLab : Fam → FupLab
  | .lo j p n => .pass j (.inl (.rdr p idS (.lo false n)))
  | .ln j p e => .pass j (.inl (.rdr p idS (.ln e)))
  | .bi j p => .pass j (.inl (.rdr p idS .bi))
  | .cp j p => .pass j (.inl (.rdr p idS .cp))
  | .branch j p b => .pass j (.inl (.rdr p idS (.branch b)))
  | .q j p b => .pass j (.inl (.rdr p idS (.q b)))
  | .d j p b => .pass j (.inl (.rdr p idS (.d b)))
  | .sa j p b => .pass j (.inl (.rdr p idS (.sa b)))
  | .gIn j p => .pass j (.inl (.rdr p idS (.guide .entrance)))
  | .gEdge j p i => .pass j (.inl (.rdr p idS (.guide (.edge i))))
  | .gFork j p => .pass j (.inl (.rdr p idS (.guide .fork)))
  | .reset j p => .pass j (.inl (.rdr p idS .reset))
  | .store j p b e => .pass j (.inl (.prv p idS b (.store e)))
  | .np j p b n => .pass j (.inl (.prv p idS b (.northPath n)))
  | .jog j p b e => .pass j (.inl (.prv p idS b (.evenJog e)))
  | .drop j p b e => .pass j (.inl (.prv p idS b (.evenDrop e)))
  | .rep j p b n => .pass j (.inl (.prv p idS b (.oddRepair n)))
  | .ret j p b n => .pass j (.inl (.prv p idS b (.returnPath n)))
  | .bridge j p b k o => .pass j (.inl (.prv p idS b (.bridge k o)))
  | .shNp j p b n k => .pass j (.inl (.prv p idS b (.shear (.northPath n) k)))
  | .shRet j p b n k => .pass j (.inl (.prv p idS b (.shear (.returnPath n) k)))
  | .tEdge j p i => .pass j (.inr (p, .D, .tailEdge i))
  | .tFork j p => .pass j (.inr (p, .D, .tailFork))
  | .lStart j p f => .pass j (.inr (p, .D, .lowerStart f))
  | .lEdge j p f i => .pass j (.inr (p, .D, .lowerEdge f i))
  | .wIn j p => .pass j (.inr (p, .D, .westIn))
  | .wEdge j p i => .pass j (.inr (p, .D, .westEdge i))
  | .wArr j p => .pass j (.inr (p, .D, .westArrive))
  | .uStart j p => .pass j (.inr (p, .D, .upperStart))
  | .hEdge j p i => .pass j (.inr (p, .D, .headEdge i))
  | .shLow j p f i k => .pass j (.inr (p, .D, .shear (.lowerEdge f i) k))
  | .shHead j p i k => .pass j (.inr (p, .D, .shear (.headEdge i) k))
  | .fanLn p => .fanLn p

/-! ## 2. The spelling after the namespace -/

/-- A station label's spelling after `c43-r1-FUP{side}:` (as `spellF.spellLL`). -/
def tailLL (j : Fin 9) (p : Parity) (b : Bool) : LL → String
  | .lo nxt n => bodyL (stName j) (keyName j) p b (.lo nxt n)
  | .ln e => bodyL (stName j) (keyName j) p b (.ln e)
  | .bi => bodyL (stName j) (keyName j) p b .bi
  | .cp => bodyL (stName j) (keyName j) p b .cp
  | .branch b' => bodyL (stName j) (keyName j) p b (.branch b')
  | .q b' => bodyL (stName j) (keyName j) p b (.q b')
  | .d b' => bodyL (stName j) (keyName j) p b (.d b')
  | .sa b' => bodyL (stName j) (keyName j) p b (.sa b')
  | .store e => bodyL (stName j) (keyName j) p b (.store e)
  | .northPath n => bodyL (stName j) (keyName j) p b (.northPath n)
  | .evenJog e => bodyL (stName j) (keyName j) p b (.evenJog e)
  | .evenDrop e => bodyL (stName j) (keyName j) p b (.evenDrop e)
  | .oddRepair n => bodyL (stName j) (keyName j) p b (.oddRepair n)
  | .returnPath n => bodyL (stName j) (keyName j) p b (.returnPath n)
  | .bridge k o => bodyL (stName j) (keyName j) p b (.bridge k o)
  | .guide g => bodyL (stName j) (keyName j) p b (.guide g)
  | .reset => bodyL (stName j) (keyName j) p b .reset
  | .shear l k => "shear[fup," ++ ("c43-r1-" ++ bodyL (stName j) (keyName j) p b l) ++ "," ++
                      toString k ++ "]"
  | .missing => "<missing-crossing>"

/-- A route label's spelling after `c43-r1-FUP{side}:` (as `spellF.spellLR`). -/
def tailLR (j : Fin 9) (p : Parity) : LR → String
  | .resetStart => bodyR (keyName j) p .resetStart
  | .tailEdge i => bodyR (keyName j) p (.tailEdge i)
  | .tailFork => bodyR (keyName j) p .tailFork
  | .lowerStart f => bodyR (keyName j) p (.lowerStart f)
  | .lowerEdge f i => bodyR (keyName j) p (.lowerEdge f i)
  | .westIn => bodyR (keyName j) p .westIn
  | .westEdge i => bodyR (keyName j) p (.westEdge i)
  | .westArrive => bodyR (keyName j) p .westArrive
  | .upperStart => bodyR (keyName j) p .upperStart
  | .headEdge i => bodyR (keyName j) p (.headEdge i)
  | .launch => bodyR (keyName j) p .launch
  | .shear l k => "shear[fup," ++ ("c43-r1-" ++ bodyR (keyName j) p l) ++ "," ++ toString k ++ "]"
  | .missing => "<missing-crossing>"

/-- **A FUP label's spelling after its namespace.**  (FAN's launch keeps the FAN namespace and is
not a tail; its arm is never read.) -/
def tailT : FupLab → String
  | .pass j (.inl (.rdr p _ l)) => tailLL j p false l
  | .pass j (.inl (.prv p _ b l)) => tailLL j p b l
  | .pass j (.inr (p, _, l)) => tailLR j p l
  | .fan p => fanBody 0 p
  | .fanLn p => fanLnBody p

/-- The tail of a family member. -/
def spellFam (f : Fam) : String := tailT (toLab f)

/-! ## 3. Fields of the FUP spellings -/

theorem fld_par (p : Parity) : Fld (paritySpell p) := by
  cases p <;> exact fld_lit (by decide)

theorem fld_bit (b : Bool) : Fld (bitSpell b) := by
  cases b <;> exact fld_lit (by decide)

theorem fld_edge (e : StoreEdge) : Fld (storeEdgeSpell e) := by
  cases e <;> exact fld_lit (by decide)

theorem par_inj {p q : Parity} (h : paritySpell p = paritySpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem bit_inj {p q : Bool} (h : bitSpell p = bitSpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem edge_inj {p q : StoreEdge} (h : storeEdgeSpell p = storeEdgeSpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

/-! ## 4. The peel tactic (FUP fields) -/

section Peel
open Lean Meta Elab Tactic

meta def appParts? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HAppend.hAppend 6 then some (e.appFn!.appArg!, e.appArg!) else none

meta def strLit (s : String) : Expr := mkStrLit s

/-- A proof of `Fld x` for a field term `x`. -/
meta partial def fldProof (x : Expr) : MetaM Expr := do
  if x.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell then
      mkAppM ``Tile.Construction.Passes.Fup.G4SpellInj.fld_par #[x.appArg!]
  else if x.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.bitSpell then
          mkAppM ``Tile.Construction.Passes.Fup.G4SpellInj.fld_bit #[x.appArg!]
  else if x.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell then
          mkAppM ``Tile.Construction.Passes.Fup.G4SpellInj.fld_edge #[x.appArg!]
  else if x.isAppOfArity ``ToString.toString 3 then
          mkAppM ``Tile.Construction.Passes.Fan.SpellInj.fld_nat #[x.appArg!]
  else if x.isAppOfArity ``ite 5 then
    let args := x.getAppArgs
    let pa ← fldProof args[3]!
    let pb ← fldProof args[4]!
    mkAppOptM ``Tile.Construction.Passes.Fan.SpellInj.fld_ite
        #[args[1]!, args[2]!, none, none, pa, pb]
  else if (getStringValue? x).isSome then
    let ty ← mkAppM ``Tile.Construction.Passes.Fan.SpellInj.Fld #[x]
    let inner ← mkEq (← mkAppM ``List.all #[← mkAppM ``String.toList #[x],
      ← withLocalDeclD `c (mkConst ``Char) fun c => do
        mkLambdaFVars #[c] (← mkAppM ``not #[← mkAppM ``List.contains
            #[mkConst ``Tile.Construction.Passes.Fan.SpellInj.sepChars, c]])])
      (mkConst ``Bool.true)
    let pf ← mkDecideProof inner
    let r ← mkAppM ``Tile.Construction.Passes.Fan.SpellInj.fld_lit #[pf]
    unless ← isDefEq (← inferType r) ty do throwError "fpeel: literal field proof"
    return r
  else throwError "fpeel: unknown field {x}"

/-- A proof of `SepHead r`. -/
meta def sepHeadProof (r : Expr) : MetaM Expr := do
  match appParts? r with
  | some (L, R) =>
    unless (getStringValue? L).isSome do throwError "fpeel: field followed by a field"
    let pL ← mkDecideProof (← mkAppM ``Tile.Construction.Passes.Fan.SpellInj.SepHead #[L])
    mkAppM ``Tile.Construction.Passes.Fan.SpellInj.sepHead_app #[pL, R]
  | none =>
    unless (getStringValue? r).isSome do throwError "fpeel: field followed by a field"
    mkDecideProof (← mkAppM ``Tile.Construction.Passes.Fan.SpellInj.SepHead #[r])

/-- Reduce an equation between field values to equations of variables, then substitute. -/
meta partial def useEq (g : MVarId) (pf : Expr) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← inferType pf)
  let some (_, a, b) := ty.eq? | throwError "fpeel: not an equation"
  if a == b then return g
  if a.isFVar && b.isFVar then
    let g ← g.assert `hpeel ty pf
    let (h, g) ← g.intro1P
    return ← Lean.Meta.subst g h
  if a.isAppOfArity ``Fin.val 2 && b.isAppOfArity ``Fin.val 2 then
    return ← useEq g (← mkAppM ``Fin.ext #[pf])
  if a.isAppOfArity ``HAdd.hAdd 6 && b.isAppOfArity ``HAdd.hAdd 6 && a.appArg! == b.appArg! then
    return ← useEq g (← mkAppM ``Nat.add_right_cancel #[pf])
  let g ← g.assert `hpeel ty pf
  let (_, g) ← g.intro1P
  return g

/-- An equation between two field terms. -/
meta def fieldEq (g : MVarId) (x pf : Expr) : MetaM MVarId := do
  if x.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell then
      useEq g (← mkAppM ``Tile.Construction.Passes.Fup.G4SpellInj.par_inj #[pf])
  else if x.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.bitSpell then
          useEq g (← mkAppM ``Tile.Construction.Passes.Fup.G4SpellInj.bit_inj #[pf])
  else if x.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell then
    useEq g (← mkAppM ``Tile.Construction.Passes.Fup.G4SpellInj.edge_inj #[pf])
  else if x.isAppOfArity ``ToString.toString 3 then useEq g
                                                      (← mkAppM
      ``Tile.Construction.Passes.Fan.SpellInj.nat_inj #[pf])
  else if x.isAppOfArity ``ite 5 then
    let args := x.getAppArgs
    let hab ← mkDecideProof (← mkAppM ``Not #[← mkEq args[3]! args[4]!])
    useEq g (← mkAppM ``Tile.Construction.Passes.Fan.SpellInj.ite_inj #[hab, pf])
  else throwError "fpeel: unknown field {x}"

/-- One peel step on the hypothesis `h`. -/
elab "fpeel_step " h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let g ← getMainGoal
  let ty ← instantiateMVars decl.type
  let some (_, lhs, rhs) := ty.eq? | throwError "fpeel: not an equation"
  if lhs == rhs then
    replaceMainGoal [← g.clear decl.fvarId]
    return
  let hE := decl.toExpr
  let close (pfFalse : Expr) : TacticM Unit := do
    g.assign (← mkFalseElim (← g.getType) pfFalse)
    replaceMainGoal []
  let setH (newTy pf : Expr) : TacticM Unit := do
    let r ← g.replace decl.fvarId pf (some newTy)
    replaceMainGoal [r.mvarId]
  match appParts? lhs, appParts? rhs with
  | none, none =>
    -- two whole literals
    let ne ← mkDecideProof (← mkAppM ``Not #[ty])
    close (mkApp ne hE)
  | none, some _ =>
    unless (getStringValue? lhs).isSome do throwError "fpeel: field at the end"
    let e ← mkAppM ``HAppend.hAppend #[lhs, strLit ""]
    let pf ← mkEqTrans (← mkAppOptM ``String.append_empty #[lhs]) hE
    setH (← mkEq e rhs) pf
  | some _, none =>
    unless (getStringValue? rhs).isSome do throwError "fpeel: field at the end"
    let e ← mkAppM ``HAppend.hAppend #[rhs, strLit ""]
    let pf ← mkEqTrans hE (← mkEqSymm (← mkAppOptM ``String.append_empty #[rhs]))
    setH (← mkEq lhs e) pf
  | some (x, r), some (y, r') =>
    match getStringValue? x, getStringValue? y with
    | some sx, some sy =>
      if sx == sy then
        let pf ← mkAppM ``Iff.mp #[← mkAppOptM ``String.append_right_inj #[x, r, r'], hE]
        setH (← mkEq r r') pf
      else if sy.startsWith sx && sx != "" then
        let rest := strLit (String.ofList (sy.toList.drop sx.length))
        let tail ← mkAppM ``HAppend.hAppend #[rest, r']
        let new ← mkAppM ``HAppend.hAppend #[x, tail]
        let assoc ← mkAppOptM ``String.append_assoc #[x, rest, r']
        let pf := mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``String) lhs rhs new hE assoc
        setH (← mkEq lhs new) pf
      else if sx.startsWith sy && sy != "" then
        let rest := strLit (String.ofList (sx.toList.drop sy.length))
        let tail ← mkAppM ``HAppend.hAppend #[rest, r]
        let new ← mkAppM ``HAppend.hAppend #[y, tail]
        let assoc ← mkAppOptM ``String.append_assoc #[y, rest, r]
        let pf := mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``String) new lhs rhs
          (← mkEqSymm assoc) hE
        setH (← mkEq new rhs) pf
      else
        let hA ← mkDecideProof (← mkAppM ``Tile.Construction.Passes.Fan.SpellInj.Apart #[x, y])
        close (← mkAppM ``Tile.Construction.Passes.Fan.SpellInj.apart_ne #[hA, r, r', hE])
    | none, none =>
      let pf ← mkAppM ``Tile.Construction.Passes.Fan.SpellInj.fld_split
          #[← fldProof x, ← fldProof y, ← sepHeadProof r,
        ← sepHeadProof r', hE]
      let r1 ← g.replace decl.fvarId pf (some (mkAnd (← mkEq x y) (← mkEq r r')))
      replaceMainGoal [r1.mvarId]
      let hx := mkIdent (← mkFreshUserName `hx)
      evalTactic (← `(tactic| obtain ⟨$hx, $h⟩ := $h))
      withMainContext do
        let hd ← getLocalDeclFromUserName hx.getId
        let g' ← fieldEq (← getMainGoal) x hd.toExpr
        replaceMainGoal [g']
    | _, _ => throwError "fpeel: a literal against a field"

/-- Peel the hypothesis `h` completely. -/
macro "fpeel " h:ident : tactic => `(tactic| repeat fpeel_step $h)

end Peel


/-! ## 5. Injectivity, one lemma per family -/

/-- Normalise the spelling hypothesis `h` (passed by name: a hypothesis named inside the quotation
would be hygienic, `h✝`, and not the caller's). -/
macro "fspell_norm " h:ident : tactic => `(tactic| (
  dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
      rl, fm,
    fanLnBody] at $h:ident
  simp only [String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc,
    Tile.Construction.Passes.Fan.SpellWord.litMerge, String.reduceAppend] at $h:ident))

theorem inj_lo (j : Fin 9) (p : Parity) (n : ℕ) (g : Fam) (h : spellFam (.lo j p n) = spellFam g) :
    Fam.lo j p n = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_ln (j : Fin 9) (p : Parity) (e : Fin 2) (g : Fam)
    (h : spellFam (.ln j p e) = spellFam g) :
    Fam.ln j p e = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_bi (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.bi j p) = spellFam g) :
    Fam.bi j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_cp (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.cp j p) = spellFam g) :
    Fam.cp j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_branch (j : Fin 9) (p : Parity) (b : Bool) (g : Fam)
    (h : spellFam (.branch j p b) = spellFam g) :
    Fam.branch j p b = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_q (j : Fin 9) (p : Parity) (b : Bool) (g : Fam) (h : spellFam (.q j p b) = spellFam g) :
    Fam.q j p b = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_d (j : Fin 9) (p : Parity) (b : Bool) (g : Fam) (h : spellFam (.d j p b) = spellFam g) :
    Fam.d j p b = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_sa (j : Fin 9) (p : Parity) (b : Bool) (g : Fam)
    (h : spellFam (.sa j p b) = spellFam g) :
    Fam.sa j p b = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_gIn (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.gIn j p) = spellFam g) :
    Fam.gIn j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_gEdge (j : Fin 9) (p : Parity) (i : Fin 62) (g : Fam)
    (h : spellFam (.gEdge j p i) = spellFam g) :
    Fam.gEdge j p i = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_gFork (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.gFork j p) = spellFam g) :
    Fam.gFork j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_reset (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.reset j p) = spellFam g) :
    Fam.reset j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_store (j : Fin 9) (p : Parity) (b : Bool) (e : StoreEdge) (g : Fam)
    (h : spellFam (.store j p b e) = spellFam g) :
    Fam.store j p b e = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_np (j : Fin 9) (p : Parity) (b : Bool) (n : ℕ) (g : Fam)
    (h : spellFam (.np j p b n) = spellFam g) :
    Fam.np j p b n = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_jog (j : Fin 9) (p : Parity) (b : Bool) (e : Fin 2) (g : Fam)
    (h : spellFam (.jog j p b e) = spellFam g) :
    Fam.jog j p b e = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_drop (j : Fin 9) (p : Parity) (b : Bool) (e : Fin 2) (g : Fam)
    (h : spellFam (.drop j p b e) = spellFam g) :
    Fam.drop j p b e = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_rep (j : Fin 9) (p : Parity) (b : Bool) (n : ℕ) (g : Fam)
    (h : spellFam (.rep j p b n) = spellFam g) :
    Fam.rep j p b n = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_ret (j : Fin 9) (p : Parity) (b : Bool) (n : ℕ) (g : Fam)
    (h : spellFam (.ret j p b n) = spellFam g) :
    Fam.ret j p b n = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_bridge (j : Fin 9) (p : Parity) (b : Bool) (k : Fin 2) (o : Bool) (g : Fam)
    (h : spellFam (.bridge j p b k o) = spellFam g) :
    Fam.bridge j p b k o = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_shNp (j : Fin 9) (p : Parity) (b : Bool) (n k : ℕ) (g : Fam)
    (h : spellFam (.shNp j p b n k) = spellFam g) :
    Fam.shNp j p b n k = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_shRet (j : Fin 9) (p : Parity) (b : Bool) (n k : ℕ) (g : Fam)
    (h : spellFam (.shRet j p b n k) = spellFam g) :
    Fam.shRet j p b n k = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_tEdge (j : Fin 9) (p : Parity) (i : ℕ) (g : Fam)
    (h : spellFam (.tEdge j p i) = spellFam g) :
    Fam.tEdge j p i = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_tFork (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.tFork j p) = spellFam g) :
    Fam.tFork j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_lStart (j : Fin 9) (p : Parity) (f : Bool) (g : Fam)
    (h : spellFam (.lStart j p f) = spellFam g) :
    Fam.lStart j p f = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_lEdge (j : Fin 9) (p : Parity) (f : Bool) (i : ℕ) (g : Fam)
    (h : spellFam (.lEdge j p f i) = spellFam g) :
    Fam.lEdge j p f i = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_wIn (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.wIn j p) = spellFam g) :
    Fam.wIn j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_wEdge (j : Fin 9) (p : Parity) (i : ℕ) (g : Fam)
    (h : spellFam (.wEdge j p i) = spellFam g) :
    Fam.wEdge j p i = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_wArr (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.wArr j p) = spellFam g) :
    Fam.wArr j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_uStart (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.uStart j p) = spellFam g) :
    Fam.uStart j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_hEdge (j : Fin 9) (p : Parity) (i : ℕ) (g : Fam)
    (h : spellFam (.hEdge j p i) = spellFam g) :
    Fam.hEdge j p i = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_shLow (j : Fin 9) (p : Parity) (f : Bool) (i k : ℕ) (g : Fam)
    (h : spellFam (.shLow j p f i k) = spellFam g) :
    Fam.shLow j p f i k = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_shHead (j : Fin 9) (p : Parity) (i k : ℕ) (g : Fam)
    (h : spellFam (.shHead j p i k) = spellFam g) :
    Fam.shHead j p i k = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

theorem inj_fanLn (p : Parity) (g : Fam) (h : spellFam (.fanLn p) = spellFam g) :
    Fam.fanLn p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> fspell_norm h <;> fpeel h <;> rfl

/-- **G4-d: the FUP spelling is injective on the occurring labels** (by grammar, family by
family). -/
theorem spellFam_injective : Function.Injective spellFam := by
  intro f g h
  cases f
  · exact inj_lo (h := h)
  · exact inj_ln (h := h)
  · exact inj_bi (h := h)
  · exact inj_cp (h := h)
  · exact inj_branch (h := h)
  · exact inj_q (h := h)
  · exact inj_d (h := h)
  · exact inj_sa (h := h)
  · exact inj_gIn (h := h)
  · exact inj_gEdge (h := h)
  · exact inj_gFork (h := h)
  · exact inj_reset (h := h)
  · exact inj_store (h := h)
  · exact inj_np (h := h)
  · exact inj_jog (h := h)
  · exact inj_drop (h := h)
  · exact inj_rep (h := h)
  · exact inj_ret (h := h)
  · exact inj_bridge (h := h)
  · exact inj_shNp (h := h)
  · exact inj_shRet (h := h)
  · exact inj_tEdge (h := h)
  · exact inj_tFork (h := h)
  · exact inj_lStart (h := h)
  · exact inj_lEdge (h := h)
  · exact inj_wIn (h := h)
  · exact inj_wEdge (h := h)
  · exact inj_wArr (h := h)
  · exact inj_uStart (h := h)
  · exact inj_hEdge (h := h)
  · exact inj_shLow (h := h)
  · exact inj_shHead (h := h)
  · exact inj_fanLn (h := h)

end Tile.Construction.Passes.Fup.G4SpellInj

#print axioms Tile.Construction.Passes.Fup.G4SpellInj.spellFam_injective
