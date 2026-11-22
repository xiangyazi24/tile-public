/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Labels.ReplaceChunks
public import Tile.Construction.Select.StoreSpellingClass
public import Tile.Construction.Passes.Fan.String
import all Init.Prelude
import all Init.Data.Nat.Lemmas
import all Init.Data.Repr
import all Init.Core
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
# FAN spellings as words over two namespace tokens

Every source FAN spelling `Tile.Construction.Passes.Fan.Spelling.spell g` is a word: literal pieces,
the token `FAN0` and the token `BF0` (`spell_eq_word`).  No literal piece contains an `F` or a `B`
byte (`word_good`).  Hence `Tile.Construction.Passes.Fan.String.sideSpell side`, which replaces
`FAN0` and then `BF0` by the side names, replaces exactly the tokens (`labelName_eq_word`, through
`Tile.Construction.Labels.ReplaceChunks`), and the reverse replacement `unSide side` recovers the
source spelling (`unSide_labelName`).  So equal side spellings have equal source spellings
(`labelName_eq_spell`).

No `sorry`, `axiom` or `native_decide`; no stock or label is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellWord

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling
open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte NoByte.append noStartIn_of_noByte
  noByte_toString)
open Tile.Construction.Labels.ReplaceChunks (concat render Chunk replace_chunks concat_cons
  concat_nil)

/-! ## 1. Words -/

/-- A word piece: the `FAN` token, the `BF` token, or a literal. -/
inductive Piece where
  | fan
  | bf
  | lit (s : String)

/-- The string of a piece, for token spellings `F`, `B`. -/
def pieceStr (F B : String) : Piece → String
  | .fan => F
  | .bf => B
  | .lit s => s

/-- The rendering of a word. -/
def renderW (F B : String) (w : List Piece) : String := concat (w.map (pieceStr F B))

/-- A literal piece is nonempty and has no `F` (70) and no `B` (66) byte. -/
def GoodP : Piece → Prop
  | .lit s => 0 < s.utf8ByteSize ∧ NoByte 70 s ∧ NoByte 66 s
  | _ => True

def GoodW (w : List Piece) : Prop := ∀ x ∈ w, GoodP x

theorem ne_of_noStartIn {s pat : String} (hp : 0 < pat.toByteArray.size)
    (h : NoStartIn s pat) : s ≠ pat := by
  rintro rfl
  obtain ⟨k, hk, -, hne⟩ := h 0 hp
  exact hne (by simp)

/-- **Replacing the `FAN` token.** -/
theorem replace_fan (F B F' : String) (w : List Piece) (hw : GoodW w)
    (hF0 : 0 < F.toByteArray.size) (hFb : F.toByteArray[0]'hF0 = 70)
    (hB : 0 < B.utf8ByteSize ∧ NoStartIn B F) :
    (renderW F B w).replace F F' = renderW F' B w := by
  have hFne : F ≠ "" := by
    rintro rfl; simp at hF0
  have hlit : ∀ s, NoByte 70 s → NoStartIn s F := fun s hs =>
    noStartIn_of_noByte hF0 (hFb ▸ hs)
  rw [renderW, replace_chunks F F' hFne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | fan => simp [pieceStr]
    | bf => simp [pieceStr, ne_of_noStartIn hF0 hB.2]
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        simp [pieceStr, ne_of_noStartIn hF0 (hlit s this.2.1)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | fan => exact Or.inl rfl
    | bf => exact Or.inr hB
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        exact Or.inr ⟨this.1, hlit s this.2.1⟩

/-- **Replacing the `BF` token.** -/
theorem replace_bf (F B B' : String) (w : List Piece) (hw : GoodW w)
    (hB0 : 0 < B.toByteArray.size) (hBb : B.toByteArray[0]'hB0 = 66)
    (hF : 0 < F.utf8ByteSize ∧ NoStartIn F B) :
    (renderW F B w).replace B B' = renderW F B' w := by
  have hBne : B ≠ "" := by
    rintro rfl; simp at hB0
  have hlit : ∀ s, NoByte 66 s → NoStartIn s B := fun s hs =>
    noStartIn_of_noByte hB0 (hBb ▸ hs)
  rw [renderW, replace_chunks B B' hBne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | fan => simp [pieceStr, ne_of_noStartIn hB0 hF.2]
    | bf => simp [pieceStr]
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        simp [pieceStr, ne_of_noStartIn hB0 (hlit s this.2.2)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | fan => exact Or.inr hF
    | bf => exact Or.inl rfl
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        exact Or.inr ⟨this.1, hlit s this.2.2⟩

/-! ## 2. Side tokens -/

/-- The side token names. -/
def fanTok (side : Fin 4) : String := "FAN" ++ toString side.val
def bfTok (side : Fin 4) : String := "BF" ++ toString side.val

/-- The reverse side replacement. -/
def unSide (side : Fin 4) (s : String) : String :=
  (s.replace (fanTok side) "FAN0").replace (bfTok side) "BF0"

theorem fanTok_facts : ∀ side : Fin 4, ∃ h : 0 < (fanTok side).toByteArray.size,
    (fanTok side).toByteArray[0]'h = 70 := by decide

theorem bfTok_facts : ∀ side : Fin 4, ∃ h : 0 < (bfTok side).toByteArray.size,
    (bfTok side).toByteArray[0]'h = 66 := by decide

theorem fanTok_chunk : ∀ side : Fin 4, 0 < (fanTok side).utf8ByteSize ∧
    NoStartIn (fanTok side) "BF0" ∧ NoStartIn (fanTok side) (bfTok side) := by decide

theorem bfTok_chunk : ∀ side : Fin 4, 0 < (bfTok side).utf8ByteSize ∧
    NoStartIn (bfTok side) (fanTok side) ∧ NoStartIn "BF0" (fanTok side) := by decide

theorem fan0_chunk : 0 < "FAN0".utf8ByteSize ∧ ∀ side : Fin 4, NoStartIn "FAN0" (bfTok side) := by
  decide

theorem bf0_chunk : 0 < "BF0".utf8ByteSize ∧ NoStartIn "BF0" "FAN0" := by decide

/-- **The side spelling of a word replaces exactly its tokens.** -/
theorem sideSpell_word (side : Fin 4) (w : List Piece) (hw : GoodW w) :
    Tile.Construction.Passes.Fan.String.sideSpell side (renderW "FAN0" "BF0" w) =
        renderW (fanTok side) (bfTok side) w := by
  unfold Tile.Construction.Passes.Fan.String.sideSpell
  rw [replace_fan "FAN0" "BF0" ("FAN" ++ toString side.val) w hw (by decide) (by decide)
      bf0_chunk]
  exact replace_bf _ "BF0" ("BF" ++ toString side.val) w hw (by decide) (by decide)
    ⟨(fanTok_chunk side).1, (fanTok_chunk side).2.1⟩

/-- **The reverse replacement recovers the source rendering.** -/
theorem unSide_word (side : Fin 4) (w : List Piece) (hw : GoodW w) :
    unSide side (renderW (fanTok side) (bfTok side) w) = renderW "FAN0" "BF0" w := by
  obtain ⟨hF0, hFb⟩ := fanTok_facts side
  obtain ⟨hB0, hBb⟩ := bfTok_facts side
  unfold unSide
  rw [replace_fan (fanTok side) (bfTok side) "FAN0" w hw hF0 hFb
      ⟨(bfTok_chunk side).1, (bfTok_chunk side).2.1⟩]
  exact replace_bf "FAN0" (bfTok side) "BF0" w hw hB0 hBb ⟨fan0_chunk.1, fan0_chunk.2 side⟩

/-! ## 3. The word of every FAN label -/

/-- The decimal rank of a control state. -/
def SR (s : State) : String := toString (stateRank s).val

/-- `c43-r1-FAN0:` + `pre`, then `FAN0` + `post`. -/
def oneW (pre post : String) : List Piece :=
  [.lit "c43-r1-", .fan, .lit pre, .fan, .lit post]

/-- A north-base reader label. -/
def baseW (head : String) (p : Parity) (s : State) (tail : String) : List Piece :=
  oneW (":north[north17[base," ++ head ++ paritySpell p ++ "," ++ paritySpell p ++ ":k")
    ("." ++ SR s ++ tail)

/-- A label carrying a whole transition tuple. -/
def tupW (pre : String) (tr : Transition) (tail : String) : List Piece :=
  [.lit "c43-r1-", .fan, .lit (pre ++ paritySpell tr.parity ++ "," ++ paritySpell tr.parity ++
      ":k"),
   .fan, .lit ("." ++ SR tr.current ++ "," ++ bitSpell tr.readBit ++ "," ++
      bitSpell tr.writtenBit ++ "," ++ paritySpell tr.parity ++ ":k"),
   .fan, .lit ("." ++ SR tr.next ++ tail)]

def northWord : NorthPort → List Piece
  | .lo p s n => baseW "lo[" p s ("," ++ toString n ++ "]]]")
  | .ln p s n => baseW "ln[" p s ("," ++ toString n.val ++ "]]]")
  | .bi p s => baseW "bi[" p s "]]]"
  | .cp p s => baseW "cp[" p s "]]]"
  | .branch p s b => baseW "branch[" p s ("," ++ bitSpell b ++ "]]]")
  | .q p s b => baseW "q[" p s ("," ++ bitSpell b ++ "]]]")
  | .d p s b => baseW "d[" p s ("," ++ bitSpell b ++ "]]]")
  | .sa p s b => baseW "sa[" p s ("," ++ bitSpell b ++ "]]]")
  | .store tr e => tupW ":north[north17[base,store[" tr ("," ++ storeEdgeSpell e ++ "]]]")
  | .northPath tr n => tupW ":north[north17[base,np[" tr ("," ++ toString n ++ "]]]")
  | .evenJog tr e => tupW ":north[north17[base,even-jog[" tr ("," ++ toString e.val ++ "]]]")
  | .evenDrop tr e => tupW ":north[north17[base,even-drop[" tr ("," ++ toString e.val ++ "]]]")
  | .oddRepair tr n => tupW ":north[north17[base,odd-repair[" tr ("," ++ toString n ++ "]]]")
  | .returnPath tr n => tupW ":north[north17[base,return[" tr ("," ++ toString n ++ "]]]")
  | .bridge tr n out => tupW ":north[north17[bridge," tr
      ("," ++ toString n.val ++ "," ++ (if out then "out" else "in") ++ "]]")

/-- A release-route label: `pre`, then `FAN0.OUT`. -/
def routeW (pre : String) : List Piece := oneW pre ".OUT"

def word : Label → List Piece
  | .north g => northWord g
  | .guide p s .entrance => oneW (":guide-in[" ++ paritySpell p ++ ",") ("." ++ SR s ++ "]")
  | .guide p s (.edge i) => oneW (":edge[guide," ++ paritySpell p ++ ",")
      ("." ++ SR s ++ "," ++ toString i.val ++ "]")
  | .guide p s .fork => oneW (":guide-fork[" ++ paritySpell p ++ ",") ("." ++ SR s ++ "]")
  | .excursion p s b .entrance => oneW (":fanx-in[" ++ paritySpell p ++ ",")
      ("." ++ SR s ++ "," ++ bitSpell b ++ "]")
  | .excursion p s b (.edge i) => oneW (":edge[fanx," ++ paritySpell p ++ ",")
      ("." ++ SR s ++ "," ++ bitSpell b ++ "," ++ toString i ++ "]")
  | .excursion p s b .exit => oneW (":fanx-out[" ++ paritySpell p ++ ",")
      ("." ++ SR s ++ "," ++ bitSpell b ++ "]")
  | .resetStart p .live => oneW (":reset-start[" ++ paritySpell p ++ ",") ".OUT]"
  | .resetStart p (.dormant s) => oneW (":reset-start[" ++ paritySpell p ++ ",dormant-")
      ("." ++ SR s ++ "]")
  | .west p .entrance => routeW (":reset-west-in[" ++ paritySpell p ++ "]#")
  | .west p (.edge i) => routeW (":edge[west," ++ paritySpell p ++ "," ++ toString i.val ++ "]#")
  | .west p .arrive => routeW (":reset-arrive[" ++ paritySpell p ++ "]#")
  | .route p (.tailEdge i) => routeW (":edge[tail," ++ paritySpell p ++ "," ++ toString i ++ "]#")
  | .route p .tailFork => routeW (":reset-tail-fork[" ++ paritySpell p ++ "]#")
  | .route p (.lowerStart first) => routeW (":reset-lower[" ++ paritySpell p ++ "," ++
      (if first then "first" else "middle") ++ "]#")
  | .route p .upperStart => routeW (":reset-upper[" ++ paritySpell p ++ "]#")
  | .route p (.lowerEdge first i) => routeW (":edge[fanlower," ++ paritySpell p ++ "," ++
      (if first then "first" else "middle") ++ "," ++ toString i ++ "]#")
  | .route p (.headEdge i) => routeW (":edge[fanhead," ++ paritySpell p ++ "," ++
      toString i ++ "]#")
  | .gateWire p k => routeW (":fan-gate[" ++ paritySpell p ++ "," ++ toString (bayName k) ++ "]#")
  | .bfLaunch p => [.lit "c43-r1-", .bf,
      .lit (":north[north17[base,lo[" ++ paritySpell p ++ "," ++ paritySpell p ++ ":kH.out,3]]]")]
  | .bfReaderStart p => [.lit "c43-r1-", .bf,
      .lit (":north[north17[base,ln[" ++ paritySpell p ++ "," ++ paritySpell p ++ ":kH.out,0]]]")]

/-- Merge two adjacent string literals at the head of a right-nested append. -/
simproc_decl litMerge ((_ : String) ++ ((_ : String) ++ _)) := fun e => do
  unless e.isAppOfArity ``HAppend.hAppend 6 do return .continue
  let x := e.appFn!.appArg!
  let yz := e.appArg!
  unless yz.isAppOfArity ``HAppend.hAppend 6 do return .continue
  let y := yz.appFn!.appArg!
  let z := yz.appArg!
  let some _ := Lean.Meta.getStringValue? x | return .continue
  let some _ := Lean.Meta.getStringValue? y | return .continue
  let pf ← Lean.Meta.mkAppOptM ``String.append_assoc #[some x, some y, some z]
  let xy ← Lean.Meta.mkAppM ``HAppend.hAppend #[x, y]
  let new ← Lean.Meta.mkAppM ``HAppend.hAppend #[xy, z]
  return .visit { expr := new, proof? := some (← Lean.Meta.mkEqSymm pf) }

theorem ssn (p : Parity) (s : State) :
    stateSourceName p s = paritySpell p ++ (":k" ++ stateName s) := by
  rw [stateSourceName, String.append_assoc]; rfl

/-- **Every FAN spelling is the rendering of its word.** -/
theorem spell_eq_word (g : Label) : spell g = renderW "FAN0" "BF0" (word g) := by
  rcases g with ⟨g⟩ | ⟨p, s, g⟩ | ⟨p, s, b, g⟩ | ⟨p, k⟩ | ⟨p, g⟩ | ⟨p, g⟩ | ⟨p, k⟩ | p | p <;>
  (try cases g) <;> (try cases k) <;>
  (dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
    excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell, word,
    northWord, baseW, tupW, oneW, routeW, renderW, pieceStr, List.map]) <;>
  simp only [ssn, stateName, SR, concat_cons, concat_nil, String.append_empty, String.append_assoc,
    litMerge, String.reduceAppend]

/-! ## 4. Literal pieces avoid `F` and `B` -/

/-- No `F` and no `B` byte. -/
def NB (s : String) : Prop := NoByte 70 s ∧ NoByte 66 s

instance (s : String) : Decidable (NB s) := inferInstanceAs (Decidable (_ ∧ _))

theorem NB.app {a b : String} (ha : NB a) (hb : NB b) : NB (a ++ b) :=
  ⟨NoByte.append ha.1 hb.1, NoByte.append ha.2 hb.2⟩

theorem NB_par (p : Parity) : NB (paritySpell p) := by
  cases p <;> exact ⟨by decide, by decide⟩

theorem NB_bit (b : Bool) : NB (bitSpell b) := by
  cases b <;> exact ⟨by decide, by decide⟩

theorem NB_nat (n : Nat) : NB (toString n) :=
  ⟨noByte_toString 70 (by decide) n, noByte_toString 66 (by decide) n⟩

theorem NB_ite (c : Prop) [Decidable c] {a b : String} (ha : NB a) (hb : NB b) :
    NB (if c then a else b) := by
  split <;> assumption

theorem NB_SR (s : State) : NB (SR s) := NB_nat _

theorem NB_edge (e : StoreEdge) : NB (storeEdgeSpell e) := by
  cases e <;> exact ⟨by decide, by decide⟩

theorem pos_left {a b : String} (h : 0 < a.utf8ByteSize) : 0 < (a ++ b).utf8ByteSize := by
  simp only [String.utf8ByteSize_append]; omega

theorem good_lit {s : String} (h0 : 0 < s.utf8ByteSize) (h : NB s) : GoodP (.lit s) :=
  ⟨h0, h.1, h.2⟩

/-- `decide +kernel`, only on a closed goal. -/
elab "closed_decide" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  if t.hasFVar || t.hasMVar then throwError "closed_decide: goal is not closed"
  Lean.Elab.Tactic.evalTactic (← `(tactic| decide +kernel))

/-- One `NB` step, chosen by the head symbol of the string (no unification search). -/
elab "nb_step" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOfArity ``HAppend.hAppend 6 then `(tactic| apply NB.app)
    else if s.isAppOf ``Tile.Construction.Passes.Fan.Core.paritySpell then `(tactic| exact NB_par _)
    else if s.isAppOf ``Tile.Construction.Passes.Fan.Core.bitSpell then `(tactic| exact NB_bit _)
    else if s.isAppOf ``ToString.toString then `(tactic| exact NB_nat _)
    else if s.isAppOf ``SR then `(tactic| exact NB_SR _)
    else if s.isAppOf ``Tile.Construction.Passes.Fan.Spelling.storeEdgeSpell then
            `(tactic| exact NB_edge _)
    else if s.isAppOf ``ite then `(tactic| apply NB_ite)
    else `(tactic| closed_decide)
  Lean.Elab.Tactic.evalTactic tac

macro "nb_tac" : tactic => `(tactic| repeat nb_step)

macro "pos_tac" : tactic => `(tactic| repeat (first | closed_decide | apply pos_left))

theorem good_cons_lit {s : String} {w : List Piece} (h0 : 0 < s.utf8ByteSize) (h : NB s)
    (hw : GoodW w) : GoodW (.lit s :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact good_lit h0 h
  · exact hw x hx

theorem good_cons_fan {w : List Piece} (hw : GoodW w) : GoodW (.fan :: w) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · trivial
  · exact hw y hy

theorem good_cons_bf {w : List Piece} (hw : GoodW w) : GoodW (.bf :: w) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · trivial
  · exact hw y hy

theorem good_nil : GoodW [] := fun _ h => absurd h List.not_mem_nil

macro "word_tac" : tactic => `(tactic| repeat (first
  | exact good_nil
  | refine good_cons_fan ?_
  | refine good_cons_bf ?_
  | (refine good_cons_lit ?_ ?_ ?_ <;> [pos_tac; nb_tac; skip])))

/-- **No literal piece of a FAN word has an `F` or a `B` byte.** -/
theorem word_good (g : Label) : GoodW (word g) := by
  rcases g with ⟨g⟩ | ⟨p, s, g⟩ | ⟨p, s, b, g⟩ | ⟨p, k⟩ | ⟨p, g⟩ | ⟨p, g⟩ | ⟨p, k⟩ | p | p <;>
  (try cases g) <;> (try cases k) <;>
  simp only [word, northWord, baseW, tupW, oneW, routeW] <;> word_tac

/-! ## 5. Side spellings -/

/-- **The side spelling of a FAN label is the side rendering of its word.** -/
theorem labelName_eq_word (side : Fin 4) (g : Label) :
    Tile.Construction.Passes.Fan.String.labelName side g =
        renderW (fanTok side) (bfTok side) (word g) := by
  unfold Tile.Construction.Passes.Fan.String.labelName
  rw [spell_eq_word]
  exact sideSpell_word side _ (word_good g)

/-- **The reverse replacement recovers the source spelling.** -/
theorem unSide_labelName (side : Fin 4) (g : Label) :
    unSide side (Tile.Construction.Passes.Fan.String.labelName side g) = spell g := by
  rw [labelName_eq_word, unSide_word side _ (word_good g), spell_eq_word]

/-- **Equal side spellings have equal source spellings.** -/
theorem labelName_eq_spell (side : Fin 4) {g g' : Label}
    (h : Tile.Construction.Passes.Fan.String.labelName side g =
        Tile.Construction.Passes.Fan.String.labelName side g') : spell g = spell g' := by
  rw [← unSide_labelName side g, ← unSide_labelName side g', h]

end Tile.Construction.Passes.Fan.SpellWord

#print axioms Tile.Construction.Passes.Fan.SpellWord.sideSpell_word
#print axioms Tile.Construction.Passes.Fan.SpellWord.unSide_word
#print axioms Tile.Construction.Passes.Fan.SpellWord.labelName_eq_spell
#print axioms Tile.Construction.Passes.Fan.SpellWord.labelName_eq_word
