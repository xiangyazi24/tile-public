/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.SpellWord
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
# The FAN source spelling is injective

`Tile.Construction.Passes.Fan.Spelling.spell : Label → String` is injective (`spell_injective`), for
every label, with every natural-number field arbitrary.  The proof reads a spelling as a
right-nested chain of literals and fields.  Fields (`paritySpell`, `bitSpell`, decimal numbers,
store edges and the two tag choices) contain no separator character, and every field is followed by
a literal that starts with a separator, so equal chains have equal fields (`fld_split`).  Literals
are compared by their characters (`apart_ne`).  The tactic `peel` performs these steps; it inspects
only the two spellings of the goal.  Hence `Tile.Construction.Passes.Fan.String.labelName side` is
injective too (`labelName_injective`).

No `sorry`, `axiom` or `native_decide`; no stock or label list is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellInj

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling
open Tile.Construction.Labels.ReplaceChunks (concat_cons concat_nil)
open Tile.Construction.Passes.Fan.SpellWord (ssn)

/-! ## 1. Literals -/

/-- Two character lists differ at a position both of them have. -/
def apartL : List Char → List Char → Bool
  | [], _ => false
  | _ :: _, [] => false
  | c :: cs, d :: ds => (c != d) || apartL cs ds

theorem apartL_ne {p q : List Char} (h : apartL p q = true) (a b : List Char) :
    p ++ a ≠ q ++ b := by
  induction p generalizing q with
  | nil => cases q <;> simp [apartL] at h
  | cons c cs ih =>
    cases q with
    | nil => simp [apartL] at h
    | cons d ds =>
      simp only [apartL, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      intro he
      simp only [List.cons_append, List.cons.injEq] at he
      rcases h with h | h
      · exact h he.1
      · exact ih h he.2

/-- Two literals differing at a common position. -/
abbrev Apart (P Q : String) : Prop := apartL P.toList Q.toList = true

theorem apart_ne {P Q : String} (h : Apart P Q) (a b : String) (he : P ++ a = Q ++ b) : False := by
  have ht := congrArg String.toList he
  simp only [String.toList_append] at ht
  exact apartL_ne h _ _ ht

/-! ## 2. Fields -/

/-- The separator characters. -/
def sepChars : List Char := [',', ']', ':', '.', '#', '[']

/-- A field: no separator character. -/
def Fld (a : String) : Prop := ∀ c ∈ a.toList, c ∉ sepChars

/-- The first character is a separator. -/
def sepHeadB : List Char → Bool
  | [] => false
  | c :: _ => sepChars.contains c

abbrev SepHead (r : String) : Prop := sepHeadB r.toList = true

theorem sepHead_app {L : String} (hL : SepHead L) (R : String) : SepHead (L ++ R) := by
  unfold SepHead at *
  rw [String.toList_append]
  cases h : L.toList with
  | nil => rw [h] at hL; simp [sepHeadB] at hL
  | cons c t => rw [h] at hL; simpa [sepHeadB] using hL

theorem list_fld_split {a c r r' : List Char} (ha : ∀ x ∈ a, x ∉ sepChars)
    (hc : ∀ x ∈ c, x ∉ sepChars) (hr : sepHeadB r = true) (hr' : sepHeadB r' = true)
    (h : a ++ r = c ++ r') : a = c ∧ r = r' := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl, h⟩
    | cons y ys =>
      exfalso
      simp only [List.nil_append, List.cons_append] at h
      subst h
      simp only [sepHeadB, List.contains_iff_mem] at hr
      exact hc y (by simp) (by simpa using hr)
  | cons x xs ih =>
    cases c with
    | nil =>
      exfalso
      simp only [List.nil_append, List.cons_append] at h
      subst h
      simp only [sepHeadB, List.contains_iff_mem] at hr'
      exact ha x (by simp) (by simpa using hr')
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, ht⟩ := h
      obtain ⟨h1, h2⟩ := ih (fun z hz => ha z (by simp [hz])) (fun z hz => hc z (by simp [hz])) ht
      exact ⟨by rw [h1], h2⟩

/-- **Field splitting.** -/
theorem fld_split {a c r r' : String} (ha : Fld a) (hc : Fld c) (hr : SepHead r)
    (hr' : SepHead r') (h : a ++ r = c ++ r') : a = c ∧ r = r' := by
  have ht := congrArg String.toList h
  simp only [String.toList_append] at ht
  obtain ⟨h1, h2⟩ := list_fld_split ha hc hr hr' ht
  exact ⟨String.toList_injective h1, String.toList_injective h2⟩

theorem fld_lit {s : String} (h : (s.toList.all fun c => !sepChars.contains c) = true) : Fld s := by
  intro c hc hm
  have := List.all_eq_true.mp h c hc
  simp [List.contains_iff_mem, hm] at this

theorem fld_par (p : Parity) : Fld (paritySpell p) := by
  cases p <;> exact fld_lit (by decide)

theorem fld_bit (b : Bool) : Fld (bitSpell b) := by
  cases b <;> exact fld_lit (by decide)

theorem fld_edge (e : StoreEdge) : Fld (storeEdgeSpell e) := by
  cases e <;> exact fld_lit (by decide)

theorem fld_nat (n : Nat) : Fld (toString n) := by
  intro c hc hm
  have hd : c.isDigit := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega)
    (by simpa using hc)
  simp only [sepChars, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hd

theorem fld_ite (c : Prop) [Decidable c] {a b : String} (ha : Fld a) (hb : Fld b) :
    Fld (if c then a else b) := by
  split <;> assumption

theorem par_inj {p q : Parity} (h : paritySpell p = paritySpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem bit_inj {p q : Bool} (h : bitSpell p = bitSpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem edge_inj {p q : StoreEdge} (h : storeEdgeSpell p = storeEdgeSpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem nat_inj {m n : Nat} (h : toString m = toString n) : m = n := Nat.repr_injective h

theorem ite_inj {a b : String} (hab : a ≠ b) {c c' : Bool}
    (h : (if c = true then a else b) = (if c' = true then a else b)) : c = c' := by
  cases c <;> cases c' <;> simp_all

theorem bay_inj {k k' : Bay} (h : bayName k = bayName k') : k = k' := by
  unfold bayName at h
  apply Fin.ext
  have := k.isLt; have := k'.isLt
  split_ifs at h <;> omega

/-! ## 3. The peel tactic -/

section Peel
open Lean Meta Elab Tactic

meta def appParts? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HAppend.hAppend 6 then some (e.appFn!.appArg!, e.appArg!) else none

meta def strLit (s : String) : Expr := mkStrLit s

/-- A proof of `Fld x` for a field term `x`. -/
meta partial def fldProof (x : Expr) : MetaM Expr := do
  if x.isAppOf ``Tile.Construction.Passes.Fan.Core.paritySpell then mkAppM ``fld_par #[x.appArg!]
  else if x.isAppOf ``Tile.Construction.Passes.Fan.Core.bitSpell then mkAppM ``fld_bit #[x.appArg!]
  else if x.isAppOf ``Tile.Construction.Passes.Fan.Spelling.storeEdgeSpell then
          mkAppM ``fld_edge #[x.appArg!]
  else if x.isAppOfArity ``ToString.toString 3 then mkAppM ``fld_nat #[x.appArg!]
  else if x.isAppOfArity ``ite 5 then
    let args := x.getAppArgs
    let pa ← fldProof args[3]!
    let pb ← fldProof args[4]!
    mkAppOptM ``fld_ite #[args[1]!, args[2]!, none, none, pa, pb]
  else if (getStringValue? x).isSome then
    let ty ← mkAppM ``Fld #[x]
    let inner ← mkEq (← mkAppM ``List.all #[← mkAppM ``String.toList #[x],
      ← withLocalDeclD `c (mkConst ``Char) fun c => do
        mkLambdaFVars #[c] (← mkAppM ``not #[← mkAppM ``List.contains #[mkConst ``sepChars, c]])])
      (mkConst ``Bool.true)
    let pf ← mkDecideProof inner
    let r ← mkAppM ``fld_lit #[pf]
    unless ← isDefEq (← inferType r) ty do throwError "peel: literal field proof"
    return r
  else throwError "peel: unknown field {x}"

/-- A proof of `SepHead r`. -/
meta def sepHeadProof (r : Expr) : MetaM Expr := do
  match appParts? r with
  | some (L, R) =>
    unless (getStringValue? L).isSome do throwError "peel: field followed by a field"
    let pL ← mkDecideProof (← mkAppM ``SepHead #[L])
    mkAppM ``sepHead_app #[pL, R]
  | none =>
    unless (getStringValue? r).isSome do throwError "peel: field followed by a field"
    mkDecideProof (← mkAppM ``SepHead #[r])

/-- Reduce an equation between field values to equations of variables, then substitute. -/
meta partial def useEq (g : MVarId) (pf : Expr) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← inferType pf)
  let some (_, a, b) := ty.eq? | throwError "peel: not an equation"
  if a == b then return g
  if a.isFVar && b.isFVar then
    let g ← g.assert `hpeel ty pf
    let (h, g) ← g.intro1P
    return ← Lean.Meta.subst g h
  if a.isAppOfArity ``Fin.val 2 && b.isAppOfArity ``Fin.val 2 then
    return ← useEq g (← mkAppM ``Fin.ext #[pf])
  if a.isAppOf ``Tile.Construction.Passes.Fan.Core.stateRank &&
      b.isAppOf ``Tile.Construction.Passes.Fan.Core.stateRank then
    return ← useEq g
        (mkApp3 (mkConst ``Tile.Construction.Passes.Fan.StructuralStateCode.stateRank_injective)
        a.appArg!
      b.appArg! pf)
  if a.isAppOf ``Tile.Construction.Passes.Fan.Core.bayName &&
      b.isAppOf ``Tile.Construction.Passes.Fan.Core.bayName then
    return ← useEq g (← mkAppM ``bay_inj #[pf])
  let g ← g.assert `hpeel ty pf
  let (_, g) ← g.intro1P
  return g

/-- An equation between two field terms. -/
meta def fieldEq (g : MVarId) (x pf : Expr) : MetaM MVarId := do
  if x.isAppOf ``Tile.Construction.Passes.Fan.Core.paritySpell then
      useEq g (← mkAppM ``par_inj #[pf])
  else if x.isAppOf ``Tile.Construction.Passes.Fan.Core.bitSpell then
          useEq g (← mkAppM ``bit_inj #[pf])
  else if x.isAppOf ``Tile.Construction.Passes.Fan.Spelling.storeEdgeSpell then
    useEq g (← mkAppM ``edge_inj #[pf])
  else if x.isAppOfArity ``ToString.toString 3 then useEq g (← mkAppM ``nat_inj #[pf])
  else if x.isAppOfArity ``ite 5 then
    let args := x.getAppArgs
    let hab ← mkDecideProof (← mkAppM ``Not #[← mkEq args[3]! args[4]!])
    useEq g (← mkAppM ``ite_inj #[hab, pf])
  else throwError "peel: unknown field {x}"

/-- One peel step on the hypothesis `h`. -/
elab "peel_step " h:ident : tactic => withMainContext do
  let decl ← getLocalDeclFromUserName h.getId
  let g ← getMainGoal
  let ty ← instantiateMVars decl.type
  let some (_, lhs, rhs) := ty.eq? | throwError "peel: not an equation"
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
    unless (getStringValue? lhs).isSome do throwError "peel: field at the end"
    let e ← mkAppM ``HAppend.hAppend #[lhs, strLit ""]
    let pf ← mkEqTrans (← mkAppOptM ``String.append_empty #[lhs]) hE
    setH (← mkEq e rhs) pf
  | some _, none =>
    unless (getStringValue? rhs).isSome do throwError "peel: field at the end"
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
        let hA ← mkDecideProof (← mkAppM ``Apart #[x, y])
        close (← mkAppM ``apart_ne #[hA, r, r', hE])
    | none, none =>
      let pf ← mkAppM ``fld_split #[← fldProof x, ← fldProof y, ← sepHeadProof r,
        ← sepHeadProof r', hE]
      let r1 ← g.replace decl.fvarId pf (some (mkAnd (← mkEq x y) (← mkEq r r')))
      replaceMainGoal [r1.mvarId]
      let hx := mkIdent (← mkFreshUserName `hx)
      evalTactic (← `(tactic| obtain ⟨$hx, $h⟩ := $h))
      withMainContext do
        let hd ← getLocalDeclFromUserName hx.getId
        let g' ← fieldEq (← getMainGoal) x hd.toExpr
        replaceMainGoal [g']
    | _, _ => throwError "peel: a literal against a field"

/-- Peel the hypothesis `h` completely. -/
macro "peel " h:ident : tactic => `(tactic| repeat peel_step $h)

end Peel

/-! ## 4. Injectivity -/

macro "label_cases " g:ident : tactic => `(tactic|
  rcases $g:ident with
    ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
      ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
      ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
    ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
    ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)

macro "spell_norm" : tactic => `(tactic| (
  dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
    excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell] at *
  simp only [ssn, stateName, String.append_assoc,
    Tile.Construction.Passes.Fan.SpellWord.litMerge, String.reduceAppend] at *))

theorem inj_lo (p : Parity) (s : State) (n : Nat) (g' : Label)
    (h : spell (.north (.lo p s n)) = spell g') : (.north (.lo p s n) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_ln (p : Parity) (s : State) (n : Fin 2) (g' : Label)
    (h : spell (.north (.ln p s n)) = spell g') : (.north (.ln p s n) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_bi (p : Parity) (s : State) (g' : Label)
    (h : spell (.north (.bi p s)) = spell g') : (.north (.bi p s) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_cp (p : Parity) (s : State) (g' : Label)
    (h : spell (.north (.cp p s)) = spell g') : (.north (.cp p s) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_branch (p : Parity) (s : State) (b : Bool) (g' : Label)
    (h : spell (.north (.branch p s b)) = spell g') : (.north (.branch p s b) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_q (p : Parity) (s : State) (b : Bool) (g' : Label)
    (h : spell (.north (.q p s b)) = spell g') : (.north (.q p s b) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_d (p : Parity) (s : State) (b : Bool) (g' : Label)
    (h : spell (.north (.d p s b)) = spell g') : (.north (.d p s b) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_sa (p : Parity) (s : State) (b : Bool) (g' : Label)
    (h : spell (.north (.sa p s b)) = spell g') : (.north (.sa p s b) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_store (tr : Transition) (e : StoreEdge) (g' : Label)
    (h : spell (.north (.store tr e)) = spell g') : (.north (.store tr e) : Label) = g' := by
  rcases tr with ⟨_, _, _, _, _⟩
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_northPath (tr : Transition) (n : Nat) (g' : Label)
    (h : spell (.north (.northPath tr n)) = spell g') : (.north (.northPath tr n) : Label) =
        g' := by
  rcases tr with ⟨_, _, _, _, _⟩
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_evenJog (tr : Transition) (e : Fin 2) (g' : Label)
    (h : spell (.north (.evenJog tr e)) = spell g') : (.north (.evenJog tr e) : Label) = g' := by
  rcases tr with ⟨_, _, _, _, _⟩
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_evenDrop (tr : Transition) (e : Fin 2) (g' : Label)
    (h : spell (.north (.evenDrop tr e)) = spell g') : (.north (.evenDrop tr e) : Label) = g' := by
  rcases tr with ⟨_, _, _, _, _⟩
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_oddRepair (tr : Transition) (n : Nat) (g' : Label)
    (h : spell (.north (.oddRepair tr n)) = spell g') : (.north (.oddRepair tr n) : Label) =
        g' := by
  rcases tr with ⟨_, _, _, _, _⟩
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_returnPath (tr : Transition) (n : Nat) (g' : Label)
    (h : spell (.north (.returnPath tr n)) = spell g') : (.north (.returnPath tr n) : Label) =
        g' := by
  rcases tr with ⟨_, _, _, _, _⟩
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_bridge (tr : Transition) (n : Fin 2) (o : Bool) (g' : Label)
    (h : spell (.north (.bridge tr n o)) = spell g') : (.north (.bridge tr n o) : Label) = g' := by
  rcases tr with ⟨_, _, _, _, _⟩
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_guideIn (p : Parity) (s : State) (g' : Label)
    (h : spell (.guide p s .entrance) = spell g') : (.guide p s .entrance : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_guideEdge (p : Parity) (s : State) (i : Fin 62) (g' : Label)
    (h : spell (.guide p s (.edge i)) = spell g') : (.guide p s (.edge i) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_guideFork (p : Parity) (s : State) (g' : Label)
    (h : spell (.guide p s .fork) = spell g') : (.guide p s .fork : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_excIn (p : Parity) (s : State) (b : Bool) (g' : Label)
    (h : spell (.excursion p s b .entrance) = spell g') : (.excursion p s b .entrance : Label) =
        g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_excEdge (p : Parity) (s : State) (b : Bool) (i : Nat) (g' : Label)
    (h : spell (.excursion p s b (.edge i)) = spell g') : (.excursion p s b (.edge i) : Label) =
        g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_excOut (p : Parity) (s : State) (b : Bool) (g' : Label)
    (h : spell (.excursion p s b .exit) = spell g') : (.excursion p s b .exit : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_resetLive (p : Parity) (g' : Label)
    (h : spell (.resetStart p .live) = spell g') : (.resetStart p .live : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_resetDormant (p : Parity) (s : State) (g' : Label)
    (h : spell (.resetStart p (.dormant s)) = spell g') : (.resetStart p (.dormant s) : Label) =
        g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_westIn (p : Parity) (g' : Label)
    (h : spell (.west p .entrance) = spell g') : (.west p .entrance : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_westEdge (p : Parity) (i : Fin 29) (g' : Label)
    (h : spell (.west p (.edge i)) = spell g') : (.west p (.edge i) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_westArrive (p : Parity) (g' : Label)
    (h : spell (.west p .arrive) = spell g') : (.west p .arrive : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_tailEdge (p : Parity) (i : Nat) (g' : Label)
    (h : spell (.route p (.tailEdge i)) = spell g') : (.route p (.tailEdge i) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_tailFork (p : Parity) (g' : Label)
    (h : spell (.route p .tailFork) = spell g') : (.route p .tailFork : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_lowerStart (p : Parity) (f : Bool) (g' : Label)
    (h : spell (.route p (.lowerStart f)) = spell g') : (.route p (.lowerStart f) : Label) =
        g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_upperStart (p : Parity) (g' : Label)
    (h : spell (.route p .upperStart) = spell g') : (.route p .upperStart : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_lowerEdge (p : Parity) (f : Bool) (i : Nat) (g' : Label)
    (h : spell (.route p (.lowerEdge f i)) = spell g') : (.route p (.lowerEdge f i) : Label) =
        g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_headEdge (p : Parity) (i : Nat) (g' : Label)
    (h : spell (.route p (.headEdge i)) = spell g') : (.route p (.headEdge i) : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_gateWire (p : Parity) (k : Bay) (g' : Label)
    (h : spell (.gateWire p k) = spell g') : (.gateWire p k : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_bfLaunch (p : Parity) (g' : Label)
    (h : spell (.bfLaunch p) = spell g') : (.bfLaunch p : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

theorem inj_bfReaderStart (p : Parity) (g' : Label)
    (h : spell (.bfReaderStart p) = spell g') : (.bfReaderStart p : Label) = g' := by
  label_cases g' <;> spell_norm <;> peel h <;> rfl

/-- **The FAN source spelling is injective.** -/
theorem spell_injective : Function.Injective spell := by
  intro g g' h
  label_cases g
  · exact inj_lo (h := h)
  · exact inj_ln (h := h)
  · exact inj_bi (h := h)
  · exact inj_cp (h := h)
  · exact inj_branch (h := h)
  · exact inj_q (h := h)
  · exact inj_d (h := h)
  · exact inj_sa (h := h)
  · exact inj_store (h := h)
  · exact inj_northPath (h := h)
  · exact inj_evenJog (h := h)
  · exact inj_evenDrop (h := h)
  · exact inj_oddRepair (h := h)
  · exact inj_returnPath (h := h)
  · exact inj_bridge (h := h)
  · exact inj_guideIn (h := h)
  · exact inj_guideEdge (h := h)
  · exact inj_guideFork (h := h)
  · exact inj_excIn (h := h)
  · exact inj_excEdge (h := h)
  · exact inj_excOut (h := h)
  · exact inj_resetLive (h := h)
  · exact inj_resetDormant (h := h)
  · exact inj_westIn (h := h)
  · exact inj_westEdge (h := h)
  · exact inj_westArrive (h := h)
  · exact inj_tailEdge (h := h)
  · exact inj_tailFork (h := h)
  · exact inj_lowerStart (h := h)
  · exact inj_upperStart (h := h)
  · exact inj_lowerEdge (h := h)
  · exact inj_headEdge (h := h)
  · exact inj_gateWire (h := h)
  · exact inj_bfLaunch (h := h)
  · exact inj_bfReaderStart (h := h)

/-- **The FAN side spelling is injective.** -/
theorem labelName_injective (side : Fin 4) : Function.Injective
    (Tile.Construction.Passes.Fan.String.labelName side) :=
  fun _ _ h => spell_injective (Tile.Construction.Passes.Fan.SpellWord.labelName_eq_spell side h)

end Tile.Construction.Passes.Fan.SpellInj

#print axioms Tile.Construction.Passes.Fan.SpellInj.spell_injective
#print axioms Tile.Construction.Passes.Fan.SpellInj.labelName_injective
