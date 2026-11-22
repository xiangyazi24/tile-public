/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Lift.Lft1ComponentOrient
import Tile.Construction.Passes.Lift.PaintLiftCopy
import Tile.Construction.Labels.ReplaceChunks
import Tile.Construction.Select.StoreSpellingClass

/-! # Receiving directions and frame safety of the original COPY source

Adapted from the source analysis-0a205497 at source pin
24cb3bf7141966a48105d32e2cf934ef1cb2b3e4. A proof-side decoder normalizes
actual copied station and route labels into the checked LIFT1 relation,
preserving both restored launches and the genuine COPY-pass overlap.
The final consumers cover the entire original copyFamily, arbitrary
nonempty original copy passes, and mixed tiles of the original LIFT1/COPY
lftFamily via an actual-source receiving relation. Whole-U* and cross-family closure remain
separate obligations; arbitrary String replacement injectivity is not claimed.
-/
set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

abbrev Pass := Tile.Construction.Passes.Lift.CopyFamily.Pass
abbrev Mode := Tile.Construction.Passes.Lift.CopyFamily.Mode
abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity

/-- Keep text has no character at which the proof-side scanner can start a token. -/
def NoHot (s : String) : Prop :=
  ∀ c ∈ s.toList, c ≠ 'L' ∧ c ≠ 'T' ∧ c ≠ '~'

instance (s : String) : Decidable (NoHot s) := by
  unfold NoHot
  infer_instance

theorem noHot_nat (n : Nat) : NoHot (toString n) := by
  intro c hc
  have hd : c.isDigit = true :=
    Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c (by simpa using hc)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    subst c
    exact (by decide : ('L' : Char).isDigit ≠ true) hd
  · intro h
    subst c
    exact (by decide : ('T' : Char).isDigit ≠ true) hd
  · intro h
    subst c
    exact (by decide : ('~' : Char).isDigit ≠ true) hd

theorem NoHot.append {a b : String} (ha : NoHot a) (hb : NoHot b) :
    NoHot (a ++ b) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

/-- This is a proof-side word grammar, not a replacement tile alphabet. -/
inductive Atom where
  | txt (s : String)
  | state (j : Pass)
  | key (j : Pass)
  | mode (mu : Mode)
  | trvHeader (mu : Mode)

def atomSpell : Atom → String
  | .txt s => s
  | .state j => Tile.Construction.Passes.Lift.CopyFamily.passName j
  | .key j => Tile.Construction.Passes.Lift.CopyFamily.passKey j
  | .mode mu => "~" ++ Tile.Construction.Passes.Lift.CopyFamily.modeName mu
  | .trvHeader mu => if mu then "TRV.HT" else "TRV.HD"

def oldAtomSpell : Atom → String
  | .txt s => s
  | .state _ => "LFT1.END.LFT1D"
  | .key _ => "LFT1D"
  | .mode _ => ""
  | .trvHeader _ => "LFT1.END.LFT1D"

def GoodAtom : Atom → Prop
  | .txt s => NoHot s
  | _ => True

def GoodWord (w : List Atom) : Prop := ∀ a ∈ w, GoodAtom a

def paintWord (w : List Atom) : String :=
  Tile.Construction.Labels.ReplaceChunks.concat (w.map atomSpell)

def oldWord (w : List Atom) : String :=
  Tile.Construction.Labels.ReplaceChunks.concat (w.map oldAtomSpell)

/-- A total auxiliary decoder. Its role is only to compare actual source words.
It is not injective on arbitrary strings, and no such claim is made. -/
def unpaintChars : List Char → List Char
  | [] => []
  | c :: cs =>
    if c = 'L' then
      match cs with
      | 'F' :: 'T' :: '.' :: '2' :: rest =>
          "LFT1.END.LFT1D".toList ++ unpaintChars rest
      | 'F' :: 'T' :: '.' :: '3' :: rest =>
          "LFT1.END.LFT1D".toList ++ unpaintChars rest
      | 'F' :: 'T' :: '2' :: rest =>
          "LFT1D".toList ++ unpaintChars rest
      | 'F' :: 'T' :: '3' :: rest =>
          "LFT1D".toList ++ unpaintChars rest
      | rest => c :: unpaintChars rest
    else if c = 'T' then
      match cs with
      | 'R' :: 'V' :: '.' :: 'H' :: 'D' :: rest =>
          "LFT1.END.LFT1D".toList ++ unpaintChars rest
      | 'R' :: 'V' :: '.' :: 'H' :: 'T' :: rest =>
          "LFT1.END.LFT1D".toList ++ unpaintChars rest
      | rest => c :: unpaintChars rest
    else if c = '~' then
      match cs with
      | 'D' :: rest => unpaintChars rest
      | 'T' :: rest => unpaintChars rest
      | rest => c :: unpaintChars rest
    else c :: unpaintChars cs

termination_by xs => xs.length
decreasing_by all_goals simp_all <;> omega

def unpaint (s : String) : String := String.ofList (unpaintChars s.toList)

/-- This append law requires a clean left piece. It is not an arbitrary
append homomorphism: the whole ~D/~T tokens must stay together. -/
theorem unpaintChars_clean_append (xs tail : List Char)
    (hx : ∀ c ∈ xs, c ≠ 'L' ∧ c ≠ 'T' ∧ c ≠ '~') :
    unpaintChars (xs ++ tail) = xs ++ unpaintChars tail := by
  revert hx
  induction xs with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro hx
    have hc := hx c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x ≠ 'L' ∧ x ≠ 'T' ∧ x ≠ '~' :=
      fun x h => hx x (List.mem_cons_of_mem _ h)
    simp only [List.cons_append]
    conv_lhs => unfold unpaintChars
    simp only [if_neg hc.1, if_neg hc.2.1, if_neg hc.2.2]
    rw [ih hcs]

/-- Each complete token can be read before an arbitrary tail. -/
theorem unpaint_atom_append (a : Atom) (ha : GoodAtom a) (tail : List Char) :
    unpaintChars ((atomSpell a).toList ++ tail) =
      (oldAtomSpell a).toList ++ unpaintChars tail := by
  cases a with
  | txt s => exact unpaintChars_clean_append s.toList tail ha
  | state j =>
    rcases j with ⟨j, hj⟩
    interval_cases j <;>
      simp [atomSpell, oldAtomSpell, Tile.Construction.Passes.Lift.CopyFamily.passName,
        Tile.Construction.Passes.Lift.CopyFamily.passNumber, unpaintChars,
        show Nat.toDigits 10 2 = ['2'] from rfl,
        show Nat.toDigits 10 3 = ['3'] from rfl]
  | key j =>
    rcases j with ⟨j, hj⟩
    interval_cases j <;>
      simp [atomSpell, oldAtomSpell, Tile.Construction.Passes.Lift.CopyFamily.passKey,
        Tile.Construction.Passes.Lift.CopyFamily.passNumber, unpaintChars,
        show Nat.toDigits 10 2 = ['2'] from rfl,
        show Nat.toDigits 10 3 = ['3'] from rfl]
  | mode mu =>
    cases mu <;>
      simp [atomSpell, oldAtomSpell, Tile.Construction.Passes.Lift.CopyFamily.modeName,
          unpaintChars]
  | trvHeader mu =>
    cases mu <;> simp [atomSpell, oldAtomSpell, unpaintChars]

theorem unpaint_word_append (w : List Atom) (hw : GoodWord w) (tail : List Char) :
    unpaintChars ((paintWord w).toList ++ tail) =
      (oldWord w).toList ++ unpaintChars tail := by
  revert hw
  induction w with
  | nil => intro _; rfl
  | cons a w ih =>
    intro hw
    have ha : GoodAtom a := hw a (List.mem_cons_self ..)
    have ht : GoodWord w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    change unpaintChars (((atomSpell a ++ paintWord w).toList) ++ tail) =
      (oldAtomSpell a ++ oldWord w).toList ++ unpaintChars tail
    simp only [String.toList_append, List.append_assoc]
    rw [unpaint_atom_append a ha, ih ht]

theorem unpaint_word (w : List Atom) (hw : GoodWord w) :
    unpaint (paintWord w) = oldWord w := by
  have h := unpaint_word_append w hw []
  simp only [List.append_nil, unpaintChars] at h
  exact (congrArg String.ofList h).trans String.ofList_toList

end Tile.Construction.Passes.Lift.LftCopyGrammar
namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell
    storeEdgeSpell)
open Tile.Construction.Passes.Lift.CopyFamily (identityState)
open Tile.Construction.Passes.Lift.Lift1J (LL)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)
open Tile.Construction.Select.StoreSpelling
  (NoByte NoStartIn noStartIn_of_noByte noStartIn_append noByte_toString)
open Tile.Construction.Labels.ReplaceChunks (concat render Chunk replace_chunks concat_cons
    concat_nil)

def oldState : String := "LFT1.END.LFT1D"
def oldKey : String := "LFT1D"
inductive Piece where
  | state | key | txt (s : String)
def pieceStr (S K : String) : Piece → String
  | .state => S | .key => K | .txt s => s
def renderW (S K : String) (w : List Piece) : String :=
  concat (w.map (pieceStr S K))
def GoodP : Piece → Prop
  | .txt s => 0 < s.utf8ByteSize ∧ NoByte 76 s ∧ NoHot s
  | _ => True
def GoodW (w : List Piece) : Prop := ∀ x ∈ w, GoodP x

theorem ne_of_noStartIn {s pat : String} (hp : 0 < pat.toByteArray.size)
    (h : NoStartIn s pat) : s ≠ pat := by
  rintro rfl
  obtain ⟨k, hk, -, hne⟩ := h 0 hp
  exact hne (by simp)

theorem replace_state (S K S' : String) (w : List Piece) (hw : GoodW w)
    (hS0 : 0 < S.toByteArray.size) (hSb : S.toByteArray[0]'hS0 = 76)
    (hK : 0 < K.utf8ByteSize ∧ NoStartIn K S) :
    (renderW S K w).replace S S' = renderW S' K w := by
  have hSne : S ≠ "" := by rintro rfl; simp at hS0
  have hlit : ∀ s, NoByte 76 s → NoStartIn s S := fun s hs =>
    noStartIn_of_noByte hS0 (by simpa only [hSb] using hs)
  rw [renderW, replace_chunks S S' hSne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | state => simp [pieceStr]
    | key => simp [pieceStr, ne_of_noStartIn hS0 hK.2]
    | txt s =>
      have hs := hw _ hx
      simp only [GoodP] at hs
      simp [pieceStr, ne_of_noStartIn hS0 (hlit s hs.2.1)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | state => exact Or.inl rfl
    | key => exact Or.inr hK
    | txt s =>
      have hs := hw _ hx
      exact Or.inr ⟨hs.1, hlit s hs.2.1⟩

theorem replace_key (S K K' : String) (w : List Piece) (hw : GoodW w)
    (hK0 : 0 < K.toByteArray.size) (hKb : K.toByteArray[0]'hK0 = 76)
    (hS : 0 < S.utf8ByteSize ∧ NoStartIn S K) :
    (renderW S K w).replace K K' = renderW S K' w := by
  have hKne : K ≠ "" := by rintro rfl; simp at hK0
  have hlit : ∀ s, NoByte 76 s → NoStartIn s K := fun s hs =>
    noStartIn_of_noByte hK0 (by simpa only [hKb] using hs)
  rw [renderW, replace_chunks K K' hKne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | state => simp [pieceStr, ne_of_noStartIn hK0 hS.2]
    | key => simp [pieceStr]
    | txt s =>
      have hs := hw _ hx
      simp only [GoodP] at hs
      simp [pieceStr, ne_of_noStartIn hK0 (hlit s hs.2.1)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | state => exact Or.inr hS
    | key => exact Or.inl rfl
    | txt s =>
      have hs := hw _ hx
      exact Or.inr ⟨hs.1, hlit s hs.2.1⟩

theorem passName_noKey (j : Pass) :
    0 < (Tile.Construction.Passes.Lift.CopyFamily.passName j).utf8ByteSize ∧
      NoStartIn (Tile.Construction.Passes.Lift.CopyFamily.passName j) oldKey := by
  constructor
  · unfold Tile.Construction.Passes.Lift.CopyFamily.passName
    have h : 0 < ("LFT." : String).utf8ByteSize := by decide
    simp only [String.utf8ByteSize_append]
    omega
  · unfold Tile.Construction.Passes.Lift.CopyFamily.passName
    apply noStartIn_append (by decide : 0 < oldKey.toByteArray.size) (by decide)
    exact noByte_toString 76 (by decide) _

theorem copySpell_word (j : Pass) (mu : Mode) (w : List Piece) (hw : GoodW w) :
    Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu (renderW oldState oldKey w) =
      renderW (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (Tile.Construction.Passes.Lift.CopyFamily.passKey j) w ++
        "~" ++ Tile.Construction.Passes.Lift.CopyFamily.modeName mu := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.copySpell
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell
    Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell
  change ((renderW oldState oldKey w).replace oldState
      (Tile.Construction.Passes.Lift.CopyFamily.passName j)).replace
    oldKey (Tile.Construction.Passes.Lift.CopyFamily.passKey j) ++ "~" ++
        Tile.Construction.Passes.Lift.CopyFamily.modeName mu = _
  rw [replace_state oldState oldKey (Tile.Construction.Passes.Lift.CopyFamily.passName j) w hw
      (by decide) (by decide) ⟨by decide, by decide⟩,
    replace_key (Tile.Construction.Passes.Lift.CopyFamily.passName j) oldKey
        (Tile.Construction.Passes.Lift.CopyFamily.passKey j) w hw
      (by decide) (by decide) (passName_noKey j)]

def Cold (s : String) : Prop := NoByte 76 s ∧ NoHot s
instance (s : String) : Decidable (Cold s) :=
  inferInstanceAs (Decidable (NoByte 76 s ∧ NoHot s))
theorem Cold.app {a b : String} (ha : Cold a) (hb : Cold b) : Cold (a ++ b) :=
  ⟨NoByte.append ha.1 hb.1, NoHot.append ha.2 hb.2⟩
theorem cold_par (p : Parity) : Cold (paritySpell p) := by
  cases p <;> exact ⟨by decide, by simp [NoHot, paritySpell]⟩
theorem cold_bit (b : Bool) : Cold (bitSpell b) := by
  cases b <;> exact ⟨by decide, by simp [NoHot, bitSpell]⟩
theorem cold_nat (n : Nat) : Cold (toString n) :=
  ⟨noByte_toString 76 (by decide) n, noHot_nat n⟩
theorem cold_ite (c : Prop) [Decidable c] {a b : String}
    (ha : Cold a) (hb : Cold b) : Cold (if c then a else b) := by
  split <;> assumption
theorem cold_edge (e : StoreEdge) : Cold (storeEdgeSpell e) := by
  cases e <;> exact ⟨by decide, by simp [NoHot, storeEdgeSpell]⟩
theorem pos_left {a b : String} (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  simp only [String.utf8ByteSize_append]
  omega

/-- This tactic refuses evaluation when any symbolic parameter remains. -/
elab "copy_closed_decide" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  if t.hasFVar || t.hasMVar then throwError "copy_closed_decide: not a closed goal"
  Lean.Elab.Tactic.evalTactic (← `(tactic| decide))
elab "copy_cold_step" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOfArity ``HAppend.hAppend 6 then `(tactic| apply Cold.app)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell then
            `(tactic| exact cold_par _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.bitSpell then
            `(tactic| exact cold_bit _)
    else if s.isAppOf ``ToString.toString then `(tactic| exact cold_nat _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell then
            `(tactic| exact cold_edge _)
    else if s.isAppOf ``ite then `(tactic| apply cold_ite)
    else `(tactic| (refine ⟨?_, ?_⟩
                    · copy_closed_decide
                    · simp [NoHot]))
  Lean.Elab.Tactic.evalTactic tac
macro "copy_cold_tac" : tactic => `(tactic| repeat' copy_cold_step)
macro "copy_pos_tac" : tactic =>
  `(tactic| repeat (first | copy_closed_decide | apply pos_left))

theorem good_nil : GoodW [] := fun _ h => absurd h List.not_mem_nil
theorem good_cons_state {w : List Piece} (hw : GoodW w) : GoodW (.state :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · trivial
  · exact hw x hx
theorem good_cons_key {w : List Piece} (hw : GoodW w) : GoodW (.key :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · trivial
  · exact hw x hx
theorem good_cons_txt {s : String} {w : List Piece}
    (hs : 0 < s.utf8ByteSize) (hc : Cold s) (hw : GoodW w) : GoodW (.txt s :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨hs, hc.1, hc.2⟩
  · exact hw x hx
macro "copy_word_tac" : tactic => `(tactic| repeat (first
  | exact good_nil
  | refine good_cons_state ?_
  | refine good_cons_key ?_
  | (refine good_cons_txt ?_ ?_ ?_ <;> [copy_pos_tac; copy_cold_tac; skip])))

def stateWord (head : String) (p : Parity) (tail : String) : List Piece :=
  [.txt ("c43-r1-north[north17[base," ++ head ++ paritySpell p ++ "," ++
    paritySpell p ++ ":k"), .state, .txt tail]
def transitionWord (root : String) (p : Parity) (b : Bool) (tail : String) : List Piece :=
  [.txt (root ++ paritySpell p ++ "," ++ paritySpell p ++ ":k"), .state,
   .txt ("," ++ bitSpell b ++ "," ++ bitSpell b ++ "," ++ paritySpell p ++ ":k"),
   .state, .txt tail]

def baseWord (p : Parity) (b : Bool) : LL → List Piece
  | .lo _ n => stateWord "lo[" p ("," ++ toString n ++ "]" ++ "]]")
  | .ln i => stateWord "ln[" p ("," ++ toString i.val ++ "]" ++ "]]")
  | .bi => stateWord "bi[" p ("]" ++ "]]")
  | .cp => stateWord "cp[" p ("]" ++ "]]")
  | .branch c => stateWord "branch[" p ("," ++ bitSpell c ++ "]" ++ "]]")
  | .q c => stateWord "q[" p ("," ++ bitSpell c ++ "]" ++ "]]")
  | .d c => stateWord "d[" p ("," ++ bitSpell c ++ "]" ++ "]]")
  | .sa c => stateWord "sa[" p ("," ++ bitSpell c ++ "]" ++ "]]")
  | .store e => transitionWord ("c43-r1-north[north17[base," ++ "store[") p b
      ("," ++ storeEdgeSpell e ++ "]" ++ "]]")
  | .northPath n => transitionWord ("c43-r1-north[north17[base," ++ "np[") p b
      ("," ++ toString n ++ "]" ++ "]]")
  | .evenJog i => transitionWord ("c43-r1-north[north17[base," ++ "even-jog[") p b
      ("," ++ toString i.val ++ "]" ++ "]]")
  | .evenDrop i => transitionWord ("c43-r1-north[north17[base," ++ "even-drop[") p b
      ("," ++ toString i.val ++ "]" ++ "]]")
  | .oddRepair n => transitionWord ("c43-r1-north[north17[base," ++ "odd-repair[") p b
      ("," ++ toString n ++ "]" ++ "]]")
  | .returnPath n => transitionWord ("c43-r1-north[north17[base," ++ "return[") p b
      ("," ++ toString n ++ "]" ++ "]]")
  | .bridge i out => transitionWord "c43-r1-north[north17[bridge," p b
      ("," ++ toString i.val ++ "," ++ (if out then "out" else "in") ++ "]]")
  | .guide .entrance =>
      [.txt ("c43-r1-guide-in[" ++ paritySpell p ++ ","), .state, .txt "]"]
  | .guide (.edge i) =>
      [.txt ("c43-r1-edge[guide," ++ paritySpell p ++ ","), .state,
       .txt ("," ++ toString i.val ++ "]")]
  | .guide .fork =>
      [.txt ("c43-r1-guide-fork[" ++ paritySpell p ++ ","), .state, .txt "]"]
  | .reset =>
      [.txt ("c43-r1-reset-start[" ++ paritySpell p ++ ","), .key, .txt "]"]
  | .shear _ _ | .missing => []

theorem identity_source :
    Tile.Construction.Passes.Lift.Lft1Control.sourceStateName identityState = oldState := rfl
theorem identity_reset :
    Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell identityState = oldKey := rfl

theorem baseL_word (p : Parity) (b : Bool) (l : LL) :
    Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b l =
        renderW oldState oldKey (baseWord p b l) := by
  cases l <;> (try cases ‹GuidePort›) <;>
    dsimp only [Tile.Construction.Passes.Lift.Lift1J.baseL, baseWord, stateWord, transitionWord,
      Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
          Tile.Construction.Passes.Lift.Lft1Spelling.northBase,
      Tile.Construction.Passes.Lift.Lft1Spelling.guidePortSpell,
          Tile.Construction.Passes.Lift.Lft1Spelling.resetStartSpell,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
          Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.transitionOf, renderW, pieceStr, List.map] <;>
    simp only [Tile.Construction.Passes.Lift.CopyFamily.identity_step,
        Tile.Construction.Passes.Lift.CopyFamily.identity_written,
      ite_self, identity_source, identity_reset, concat_cons, concat_nil,
      String.append_empty, String.empty_append, String.append_assoc]

theorem baseWord_good (p : Parity) (b : Bool) (l : LL) : GoodW (baseWord p b l) := by
  cases l <;> (try cases ‹GuidePort›) <;>
    simp only [baseWord, stateWord, transitionWord] <;> copy_word_tac

def keyedWord (family : String) (fields : List String) : List Piece :=
  [.txt ("c43-r1-" ++ family ++ "[" ++ String.intercalate "," fields ++ "]" ++ "#"),
   .key]
def routeBaseWord (p : Parity) : LR → List Piece
  | .resetStart =>
      [.txt ("c43-r1-reset-start[" ++ paritySpell p ++ ","), .key, .txt "]"]
  | .tailEdge i => keyedWord "edge" ["tail", paritySpell p, toString i]
  | .tailFork => keyedWord "reset-tail-fork" [paritySpell p]
  | .lowerStart first =>
      keyedWord "reset-lower" [paritySpell p, if first then "first" else "middle"]
  | .lowerEdge first i =>
      keyedWord "edge" ["lower", paritySpell p, if first then "first" else "middle", toString i]
  | .westIn => keyedWord "reset-west-in" [paritySpell p]
  | .westEdge i => keyedWord "edge" ["west", paritySpell p, toString i]
  | .westArrive => keyedWord "reset-arrive" [paritySpell p]
  | .upperStart => keyedWord "reset-upper" [paritySpell p]
  | .headEdge i => keyedWord "edge" ["head", paritySpell p, toString i]
  | .launch | .shear _ _ | .missing => []

theorem baseR_word (p : Parity) (l : LR) (hne : l ≠ .launch) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p .D l =
        renderW oldState oldKey (routeBaseWord p l) := by
  cases l <;> (try exact (hne rfl).elim) <;>
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.baseR, routeBaseWord, keyedWord,
      Tile.Construction.Passes.Lift.Lft1Route.resetStart,
          Tile.Construction.Passes.Lift.Lft1Route.tailEdge,
          Tile.Construction.Passes.Lift.Lft1Route.tailFork,
      Tile.Construction.Passes.Lift.Lft1Route.lowerStart,
          Tile.Construction.Passes.Lift.Lft1Route.lowerEdge,
          Tile.Construction.Passes.Lift.Lft1Route.westIn,
      Tile.Construction.Passes.Lift.Lft1Route.westEdge,
          Tile.Construction.Passes.Lift.Lft1Route.westArrive,
          Tile.Construction.Passes.Lift.Lft1Route.upperStart,
      Tile.Construction.Passes.Lift.Lft1Route.headEdge,
          Tile.Construction.Passes.Lift.Lft1Route.routeLabel,
          Tile.Construction.Passes.Lift.Lft1Route.keyed,
      Tile.Construction.Passes.Lift.Lft1Route.routeKeyName, oldKey, renderW, pieceStr, List.map] <;>
    simp only [concat_cons, concat_nil, String.append_empty, String.empty_append,
      String.append_assoc]

theorem routeBaseWord_good (p : Parity) (l : LR) : GoodW (routeBaseWord p l) := by
  cases l <;>
    simp only [routeBaseWord, keyedWord, Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate4] <;> copy_word_tac

def toAtom (j : Pass) : Piece → Atom
  | .state => .state j | .key => .key j | .txt s => .txt s

theorem concat_append (u v : List String) : concat (u ++ v) = concat u ++ concat v := by
  induction u with
  | nil => simp only [List.nil_append, concat_nil, String.empty_append]
  | cons s u ih =>
      simp only [List.cons_append, concat_cons, ih, String.append_assoc]
theorem paint_append (u v : List Atom) :
    paintWord (u ++ v) = paintWord u ++ paintWord v := by
  simp only [paintWord, List.map_append, concat_append]
theorem old_append (u v : List Atom) : oldWord (u ++ v) = oldWord u ++ oldWord v := by
  simp only [oldWord, List.map_append, concat_append]
theorem paint_txt (s : String) : paintWord [.txt s] = s := by
  simp only [paintWord, List.map, concat_cons, concat_nil, atomSpell, String.append_empty]
theorem old_txt (s : String) : oldWord [.txt s] = s := by
  simp only [oldWord, List.map, concat_cons, concat_nil, oldAtomSpell, String.append_empty]

theorem paint_atoms (j : Pass) (w : List Piece) :
    paintWord (w.map (toAtom j)) =
      renderW (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (Tile.Construction.Passes.Lift.CopyFamily.passKey j) w := by
  have h : atomSpell ∘ toAtom j =
      pieceStr (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (Tile.Construction.Passes.Lift.CopyFamily.passKey j) := by
    funext a
    cases a <;> rfl
  simp only [paintWord, renderW, List.map_map, h]
theorem old_atoms (j : Pass) (w : List Piece) :
    oldWord (w.map (toAtom j)) = renderW oldState oldKey w := by
  have h : oldAtomSpell ∘ toAtom j = pieceStr oldState oldKey := by
    funext a
    cases a <;> rfl
  simp only [oldWord, renderW, List.map_map, h]

theorem good_append {u v : List Atom} (hu : GoodWord u) (hv : GoodWord v) :
    GoodWord (u ++ v) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hu a) (hv a)
theorem good_txt (s : String) (hs : NoHot s) : GoodWord [.txt s] := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact hs
theorem good_mode (mu : Mode) : GoodWord [.mode mu] := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  trivial
theorem good_atoms (j : Pass) (w : List Piece) (hw : GoodW w) :
    GoodWord (w.map (toAtom j)) := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  cases x with
  | state => trivial
  | key => trivial
  | txt s => exact (hw _ hx).2.2

def copyAtoms (j : Pass) (mu : Mode) (w : List Piece) : List Atom :=
  w.map (toAtom j) ++ [.mode mu]
theorem paint_copyAtoms (j : Pass) (mu : Mode) (w : List Piece) (hw : GoodW w) :
    paintWord (copyAtoms j mu w) = Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        (renderW oldState oldKey w) := by
  rw [copySpell_word j mu w hw, copyAtoms, paint_append, paint_atoms]
  simp only [paintWord, List.map, concat_cons, concat_nil, atomSpell,
    String.append_empty, String.append_assoc]
theorem old_copyAtoms (j : Pass) (mu : Mode) (w : List Piece) :
    oldWord (copyAtoms j mu w) = renderW oldState oldKey w := by
  rw [copyAtoms, old_append, old_atoms]
  simp only [oldWord, List.map, concat_cons, concat_nil, oldAtomSpell,
    String.append_empty]
theorem good_copyAtoms (j : Pass) (mu : Mode) (w : List Piece) (hw : GoodW w) :
    GoodWord (copyAtoms j mu w) := good_append (good_atoms j w hw) (good_mode mu)

def shearWord (w : List Atom) (k : Nat) : List Atom :=
  [.txt "c43-r1-shear[lft,"] ++ w ++ [.txt ("," ++ toString k ++ "]")]
theorem paint_shearWord (w : List Atom) (k : Nat) :
    paintWord (shearWord w k) = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (paintWord w)
        k := by
  rw [shearWord, paint_append, paint_append, paint_txt, paint_txt]
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp only [String.append_assoc]
theorem old_shearWord (w : List Atom) (k : Nat) :
    oldWord (shearWord w k) = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (oldWord w) k := by
  rw [shearWord, old_append, old_append, old_txt, old_txt]
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  simp only [String.append_assoc]
theorem good_shearWord (w : List Atom) (k : Nat) (hw : GoodWord w) :
    GoodWord (shearWord w k) := by
  have hp : Cold "c43-r1-shear[lft," := by copy_cold_tac
  have ht : Cold ("," ++ toString k ++ "]") := by copy_cold_tac
  exact good_append (good_append (good_txt _ hp.2) hw) (good_txt _ ht.2)

theorem paint_baseAtoms (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (l : LL) :
    paintWord (copyAtoms j mu (baseWord p b l)) =
      Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
          (Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b l) := by
  rw [baseL_word]
  exact paint_copyAtoms j mu _ (baseWord_good p b l)
theorem old_baseAtoms (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (l : LL) :
    oldWord (copyAtoms j mu (baseWord p b l)) = Tile.Construction.Passes.Lift.Lift1J.baseL p
        identityState b l := by
  rw [old_copyAtoms, baseL_word]

def stationWord (p : Parity) (j : Pass) (mu : Mode) (b : Bool) : LL → List Atom
  | .shear l k => shearWord (stationWord p j mu b l) k
  | .missing => [.txt "<missing-crossing>"]
  | l => copyAtoms j mu (baseWord p b l)

theorem paint_stationWord (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (l : LL) :
    paintWord (stationWord p j mu b l) =
      Tile.Construction.Passes.Lift.Lift1J.spellW
        (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu ∘
            Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b) l := by
  induction l <;>
    simp only [stationWord, paint_shearWord, paint_txt, paint_baseAtoms,
      Tile.Construction.Passes.Lift.Lift1J.spellW, Function.comp_apply, *]
theorem old_stationWord (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (l : LL) :
    oldWord (stationWord p j mu b l) = Tile.Construction.Passes.Lift.Lift1J.spellC p identityState b
        l := by
  induction l <;>
    simp only [stationWord, old_shearWord, old_txt, old_baseAtoms,
      Tile.Construction.Passes.Lift.Lift1J.spellC, Tile.Construction.Passes.Lift.Lift1J.spellW, *]
theorem good_stationWord (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (l : LL) :
    GoodWord (stationWord p j mu b l) := by
  induction l
  case shear l k ih => exact good_shearWord _ _ ih
  case missing => exact good_txt _ (by simp [NoHot])
  all_goals exact good_copyAtoms _ _ _ (baseWord_good _ _ _)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord
namespace Tile.Construction.Passes.Lift.LftCopyGrammar
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

theorem unpaint_station_local (p : Parity) (j : Pass) (mu : Mode)
    (b : Bool) (l : Tile.Construction.Passes.Lift.Lift1J.LL) :
    unpaint
      (Tile.Construction.Passes.Lift.Lift1J.spellW
        (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu ∘
            Tile.Construction.Passes.Lift.Lift1J.baseL p identityState b) l) =
      Tile.Construction.Passes.Lift.Lift1J.spellC p identityState b l := by
  rw [← SourceWord.paint_stationWord,
    unpaint_word _ (SourceWord.good_stationWord p j mu b l), SourceWord.old_stationWord]

end Tile.Construction.Passes.Lift.LftCopyGrammar
namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell)
open Tile.Construction.Labels.ReplaceChunks (concat_cons concat_nil)

def trvWord (p : Parity) (mu : Mode) : List Atom :=
  [.txt ("c43-r1-north[north17[base," ++ "lo[" ++ paritySpell p ++ "," ++
    paritySpell p ++ ":k"), .trvHeader mu,
   .txt ("," ++ toString (3 : Nat) ++ "]" ++ "]]")]

theorem trv_parity (p : Parity) :
    Tile.Construction.Travel.TrvSpelling.paritySpell p = paritySpell p := by
  cases p <;> rfl
theorem trv_source_mode (mu : Mode) :
    Tile.Construction.Travel.TrvControl.sourceStateName
      (Tile.Construction.Travel.TrvControl.initial (if mu then .T else .D)) =
      (if mu then "TRV.HT" else "TRV.HD") := by
  cases mu
  · exact congrArg Tile.Construction.Travel.TrvControl.renderStateName
      Tile.Construction.Travel.TrvControl.stateName_initial_D
  · exact congrArg Tile.Construction.Travel.TrvControl.renderStateName
      Tile.Construction.Travel.TrvControl.stateName_initial_T

theorem paint_trvWord (p : Parity) (mu : Mode) :
    paintWord (trvWord p mu) = Tile.Construction.Travel.TrvRoute.trvLaunch p
        (if mu then .T else .D) := by
  dsimp only [trvWord, paintWord, List.map, atomSpell, Tile.Construction.Travel.TrvRoute.trvLaunch,
    Tile.Construction.Travel.TrvSpelling.northPortSpell,
        Tile.Construction.Travel.TrvSpelling.northBase,
    Tile.Construction.Travel.TrvSpelling.sourceStateName]
  simp only [trv_source_mode, trv_parity, concat_cons, concat_nil,
    String.append_empty, String.append_assoc]
theorem old_trvWord (p : Parity) (mu : Mode) :
    oldWord (trvWord p mu) = Tile.Construction.Passes.Lift.Lift1J.spellG
        (.rdr p identityState (.lo false 3)) := by
  dsimp only [trvWord, oldWord, List.map, oldAtomSpell, Tile.Construction.Passes.Lift.Lift1J.spellG,
    Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell,
        Tile.Construction.Passes.Lift.Lft1Spelling.northBase,
    Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName]
  simp only [identity_source, oldState, concat_cons, concat_nil,
    String.append_empty, String.append_assoc]
theorem good_trvWord (p : Parity) (mu : Mode) : GoodWord (trvWord p mu) := by
  have hp : Cold ("c43-r1-north[north17[base," ++ "lo[" ++ paritySpell p ++ "," ++
      paritySpell p ++ ":k") := by copy_cold_tac
  have ht : Cold ("," ++ toString (3 : Nat) ++ "]" ++ "]]") := by copy_cold_tac
  have hh : GoodWord [.trvHeader mu] := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    trivial
  exact good_append (good_append (good_txt _ hp.2) hh) (good_txt _ ht.2)

def launchWord (p : Parity) (j : Pass) (mu : Mode) : List Atom :=
  if j.val = 0 then copyAtoms 1 mu (baseWord p.flip false (.lo false 3))
  else trvWord p.flip mu

theorem pass1_lo (p : Parity) :
    renderW (Tile.Construction.Passes.Lift.CopyFamily.passName 1)
        (Tile.Construction.Passes.Lift.CopyFamily.passKey 1)
      (baseWord p false (.lo false 3)) =
      "c43-r1-north[north17[base,lo[" ++ paritySpell p ++ "," ++
        paritySpell p ++ ":kLFT.3,3]]]" := by
  have hp : Tile.Construction.Passes.Lift.CopyFamily.passName 1 = "LFT.3" := by decide
  dsimp only [renderW, baseWord, stateWord, pieceStr, List.map]
  simp only [hp, concat_cons, concat_nil, String.append_empty,
    show toString (3 : Nat) = "3" from rfl,
    String.append_assoc, String.reduceAppend] <;>
    simp only [← String.append_assoc, String.reduceAppend]

theorem paint_launchWord (p : Parity) (j : Pass) (mu : Mode) :
    paintWord (launchWord p j mu) = Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu := by
  by_cases hj : j.val = 0
  · simp only [launchWord, Tile.Construction.Passes.Lift.CopyFamily.nextLaunch, if_pos hj]
    rw [copyAtoms, paint_append, paint_atoms, pass1_lo]
    simp only [paintWord, List.map, concat_cons, concat_nil, atomSpell,
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell, String.append_empty, String.append_assoc]
  · simpa only [launchWord, Tile.Construction.Passes.Lift.CopyFamily.nextLaunch, if_neg hj]
      using paint_trvWord p.flip mu

theorem old_launchWord (p : Parity) (j : Pass) (mu : Mode) :
    oldWord (launchWord p j mu) =
      Tile.Construction.Passes.Lift.Lift1J.spellG (.rdr p.flip identityState (.lo false 3)) := by
  by_cases hj : j.val = 0
  · simpa only [launchWord, if_pos hj, Tile.Construction.Passes.Lift.Lift1J.baseL,
      Tile.Construction.Passes.Lift.Lift1J.spellG,
      Bool.false_eq_true, if_false]
      using old_baseAtoms p.flip 1 mu false (.lo false 3)
  · simpa only [launchWord, if_neg hj] using old_trvWord p.flip mu

theorem good_launchWord (p : Parity) (j : Pass) (mu : Mode) :
    GoodWord (launchWord p j mu) := by
  by_cases hj : j.val = 0
  · simpa only [launchWord, if_pos hj]
      using good_copyAtoms 1 mu _ (baseWord_good p.flip false (.lo false 3))
  · simpa only [launchWord, if_neg hj] using good_trvWord p.flip mu

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord
namespace Tile.Construction.Passes.Lift.LftCopyGrammar
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.CopyFamily (identityState)

theorem unpaint_nextLaunch (p : Parity) (j : Pass) (mu : Mode) :
    unpaint (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) =
      Tile.Construction.Passes.Lift.Lift1J.spellG (.rdr p.flip identityState (.lo false 3)) := by
  rw [← SourceWord.paint_launchWord,
    unpaint_word _ (SourceWord.good_launchWord p j mu), SourceWord.old_launchWord]

end Tile.Construction.Passes.Lift.LftCopyGrammar
namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

theorem paint_routeAtoms (p : Parity) (j : Pass) (mu : Mode)
    (l : LR) (hne : l ≠ .launch) :
    paintWord (copyAtoms j mu (routeBaseWord p l)) =
        Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu l := by
  rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase_ne p j mu l hne, baseR_word p l hne]
  exact paint_copyAtoms j mu _ (routeBaseWord_good p l)

def routeWord (p : Parity) (j : Pass) (mu : Mode) : LR → List Atom
  | .launch => launchWord p j mu
  | .shear l k => shearWord (routeWord p j mu l) k
  | .missing => [.txt "<missing-crossing>"]
  | l => copyAtoms j mu (routeBaseWord p l)

theorem paint_routeWord (p : Parity) (j : Pass) (mu : Mode) (l : LR) :
    paintWord (routeWord p j mu l) =
      Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
          (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l := by
  induction l
  case launch => exact paint_launchWord p j mu
  case shear l k ih =>
    simpa only [routeWord, paint_shearWord, Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR] using
      congrArg (fun s => Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s k) ih
  case missing => exact paint_txt _
  all_goals
    simp only [routeWord, Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR]
    apply paint_routeAtoms
    intro h
    cases h

theorem good_routeWord (p : Parity) (j : Pass) (mu : Mode) (l : LR) :
    GoodWord (routeWord p j mu l) := by
  induction l
  case launch => exact good_launchWord p j mu
  case shear l k ih => exact good_shearWord _ _ ih
  case missing => exact good_txt _ (by simp [NoHot])
  all_goals exact good_copyAtoms _ _ _ (routeBaseWord_good _ _)

def NoLaunch : LR → Prop
  | .launch => False
  | .shear l _ => NoLaunch l
  | _ => True

theorem old_routeWord_noLaunch (p : Parity) (j : Pass) (mu : Mode) (l : LR) :
    NoLaunch l → oldWord (routeWord p j mu l) = Tile.Construction.Passes.Lift.Lift1RouteJ.spellR
        p .D l := by
  induction l
  case launch => intro h; exact h.elim
  case shear l k ih =>
    intro h
    simpa only [routeWord, old_shearWord, Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR] using
      congrArg (fun s => Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s k) (ih h)
  case missing => intro _; exact old_txt _
  all_goals
    intro _
    simp only [routeWord, old_copyAtoms, Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR]
    symm
    apply baseR_word
    intro h
    cases h

theorem noLaunch_of_shallow (l : LR) (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (hne : l ≠ .launch) (hbad : ∀ n, l ≠ .shear .launch n) : NoLaunch l := by
  cases l
  case launch => exact (hne rfl).elim
  case shear a n =>
    change NoLaunch a
    change Tile.Construction.Passes.Lift.SpellFaithful.NotShear a at hl
    cases a
    case launch => exact (hbad n rfl).elim
    case shear a m => exact hl.elim
    case missing => exact hl.elim
    all_goals trivial
  all_goals trivial

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord
namespace Tile.Construction.Passes.Lift.LftCopyGrammar
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.CopyFamily (identityState)

theorem unpaint_route_nonlaunch (p : Parity) (j : Pass) (mu : Mode)
    (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
        (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (hne : l ≠ .launch) (hbad : ∀ n, l ≠ .shear .launch n) :
    unpaint (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l) =
      Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p .D l := by
  rw [← SourceWord.paint_routeWord,
    unpaint_word _ (SourceWord.good_routeWord p j mu l)]
  exact SourceWord.old_routeWord_noLaunch p j mu l
    (SourceWord.noLaunch_of_shallow l hl hne hbad)

/-- Source-supported station and route labels. The station bit is coupled
to the actual identity-state output bit. -/
def StationFace (p : Parity) (b : Bool) (gamma : Tile.Construction.Passes.Lift.Lift1J.GLab) :
    Prop :=
  ∃ en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b b, ∃ e,
    Tile.Construction.Passes.Lift.Lift1J.relabel (Tile.Construction.Passes.Lift.Lift1J.tag p
        Tile.Construction.Passes.Lift.CopyFamily.identityState b) en.t e =
      some gamma

def RouteFace (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR) : Prop :=
  ∃ en ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.allE, ∃ e, en.t e = some l

def RecvCopy (L : String) (d : Direction 3) : Prop :=
  (∃ p j mu b gamma, StationFace p b gamma ∧
    Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu gamma = L ∧
        Tile.Construction.Passes.Lift.Lift1J.dirG gamma = d) ∨
  (∃ p j mu l, RouteFace l ∧
    Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l = L ∧
    Tile.Construction.Passes.Lift.Lift1RouteJ.dirR (p, .D, l) = d)

end Tile.Construction.Passes.Lift.LftCopyGrammar
namespace Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR setFaceR shiftedR crossedGlueR bridgeTileR
    bridgeMovesR
  beforeBridgeR afterBridgeR shearGoR shearMovesR headPieceR WR HR TR LoR allE luE luTileR)
open Tile.Construction.Passes.Lift.PaintLiftRaw (cleanL cleanTile noLaunch launchZp clean_blocks
    launch_blocks TBr LoBr)
open Tile.Construction.Passes.Out.BtermLiftJ (mem_dirs)

def GoodLabel : LR → Prop
  | .shear l _ => l ≠ .launch
  | _ => True

def TileGood (t : PhysicalTile 3 LR) : Prop :=
  ∀ e l, t e = some l → GoodLabel l

def YNoLaunch (t : PhysicalTile 3 LR) : Prop :=
  t yp ≠ some .launch ∧ t ym ≠ some .launch

def AllGood (xs : List MoveR) : Prop := ∀ m ∈ xs, TileGood m.2
def RawGood (xs : List MoveR) : Prop :=
  ∀ m ∈ xs, YNoLaunch m.2 ∧ TileGood m.2

theorem allGood_cons {m : MoveR} {xs : List MoveR} :
    AllGood (m :: xs) ↔ TileGood m.2 ∧ AllGood xs := by simp [AllGood]

theorem allGood_append {xs ys : List MoveR} :
    AllGood (xs ++ ys) ↔ AllGood xs ∧ AllGood ys := by
  simp only [AllGood, List.mem_append]
  exact ⟨fun h => ⟨fun m hm => h m (.inl hm), fun m hm => h m (.inr hm)⟩,
    fun h m hm => hm.elim (h.1 m) (h.2 m)⟩

theorem rawGood_cons {m : MoveR} {xs : List MoveR} :
    RawGood (m :: xs) ↔ (YNoLaunch m.2 ∧ TileGood m.2) ∧ RawGood xs := by
  simp [RawGood]

theorem getD_ne_launch (o : Option LR) (ho : o ≠ some .launch) :
    o.getD .missing ≠ .launch := by
  cases o with
  | none => intro h; cases h
  | some l => intro h; exact ho (congrArg some h)

theorem crossed_ne_launch (m : MoveR) (hm : YNoLaunch m.2) (up : Bool) :
    crossedGlueR m up ≠ .launch := by
  cases up
  · exact getD_ne_launch _ hm.2
  · exact getD_ne_launch _ hm.1

theorem setFace_good (t : PhysicalTile 3 LR) (d : Direction 3) (g : Option LR)
    (ht : TileGood t) (hg : ∀ l, g = some l → GoodLabel l) :
    TileGood (setFaceR t d g) := by
  intro e l h
  simp only [setFaceR] at h
  split_ifs at h
  · exact hg l h
  · exact ht e l h

theorem bridgeTile_good (g : LR) (up : Bool) (k : Fin 7) (hg : g ≠ .launch) :
    TileGood (bridgeTileR g up k) := by
  intro e l h
  simp only [bridgeTileR] at h
  split_ifs at h <;> cases h <;> exact hg

theorem bridgeMoves_good (a b : MoveR) (g : LR) (up : Bool) (hg : g ≠ .launch) :
    AllGood (bridgeMovesR a b g up) := by
  intro m hm
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
  exact bridgeTile_good g up k hg

theorem beforeBridge_good (a : MoveR) (g : LR) (up : Bool)
    (ha : TileGood a.2) (hg : g ≠ .launch) :
    TileGood (beforeBridgeR a g up).2 :=
  setFace_good _ _ _ ha (by rintro l ⟨⟩; exact hg)

theorem afterBridge_good (a : MoveR) (g : LR) (up : Bool)
    (ha : TileGood a.2) (hg : g ≠ .launch) :
    TileGood (afterBridgeR a g up).2 :=
  setFace_good _ _ _ (setFace_good _ _ _ ha (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hg)

theorem shearGo_good (oldPrev shiftedPrev : MoveR) (xs : List MoveR)
    (hraw : YNoLaunch oldPrev.2) (hprev : TileGood shiftedPrev.2)
    (hxs : RawGood xs) : AllGood (shearGoR oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGoR, AllGood] using hprev
  | cons cur rest ih =>
    rw [rawGood_cons] at hxs
    have hnext : TileGood (shiftedR cur).2 := hxs.1.2
    have hup := crossed_ne_launch oldPrev hraw true
    have hdown := crossed_ne_launch oldPrev hraw false
    simp only [shearGoR]
    split
    · rw [allGood_append, allGood_cons]
      exact ⟨⟨beforeBridge_good _ _ _ hprev hup, bridgeMoves_good _ _ _ _ hup⟩,
        ih _ _ hxs.1.1 (afterBridge_good _ _ _ hnext hup) hxs.2⟩
    · split
      · rw [allGood_append, allGood_cons]
        exact ⟨⟨beforeBridge_good _ _ _ hprev hdown, bridgeMoves_good _ _ _ _ hdown⟩,
          ih _ _ hxs.1.1 (afterBridge_good _ _ _ hnext hdown) hxs.2⟩
      · rw [allGood_cons]
        exact ⟨hprev, ih _ _ hxs.1.1 hnext hxs.2⟩

theorem shearMoves_good (xs : List MoveR) (hxs : RawGood xs) :
    AllGood (shearMovesR xs) := by
  cases xs with
  | nil => simp [shearMovesR, AllGood]
  | cons first rest =>
    rw [rawGood_cons] at hxs
    exact shearGo_good _ _ _ hxs.1.1 hxs.1.2 hxs.2

theorem clean_tile_good (t : PhysicalTile 3 LR) (ht : cleanTile t = true) :
    TileGood t := by
  intro e l he
  have h := List.all_eq_true.mp ht e (mem_dirs e)
  simp only [he, Option.all_some] at h
  cases l with
  | shear l k => simp [cleanL] at h
  | _ => trivial

theorem noLaunch_y (t : PhysicalTile 3 LR) (ht : noLaunch t = true) :
    YNoLaunch t := by
  exact ⟨of_decide_eq_true (List.all_eq_true.mp ht yp (mem_dirs yp)),
    of_decide_eq_true (List.all_eq_true.mp ht ym (mem_dirs ym))⟩

theorem launchZp_y (t : PhysicalTile 3 LR) (ht : launchZp t = true) :
    YNoLaunch t := by
  have hp := of_decide_eq_true (List.all_eq_true.mp ht yp (mem_dirs yp))
  have hm := of_decide_eq_true (List.all_eq_true.mp ht ym (mem_dirs ym))
  exact ⟨fun h => (by decide : yp ≠ zp) (hp.mp h),
    fun h => (by decide : ym ≠ zp) (hm.mp h)⟩

theorem raw_of_clean_noLaunch (xs : List MoveR)
    (hc : xs.all (fun m => cleanTile m.2) = true)
    (hn : xs.all (fun m => noLaunch m.2) = true) : RawGood xs := by
  intro m hm
  exact ⟨noLaunch_y _ (List.all_eq_true.mp hn m hm),
    clean_tile_good _ (List.all_eq_true.mp hc m hm)⟩

theorem rawT_good : RawGood TBr :=
  raw_of_clean_noLaunch _ clean_blocks.1 launch_blocks.1

theorem rawLo_good (first : Bool) : RawGood (LoBr first) := by
  cases first
  · exact raw_of_clean_noLaunch _ clean_blocks.2.2.1 launch_blocks.2.2.1
  · exact raw_of_clean_noLaunch _ clean_blocks.2.1 launch_blocks.2.1

theorem rawW_good : RawGood WR :=
  raw_of_clean_noLaunch _ clean_blocks.2.2.2.1 launch_blocks.2.2.2.1

theorem rawH_good : RawGood headPieceR := by
  intro m hm
  refine ⟨?_, clean_tile_good _ (List.all_eq_true.mp clean_blocks.2.2.2.2 m hm)⟩
  have hs : headPieceR.dropLast ++
      [headPieceR.getLast Tile.Construction.Passes.Lift.PaintLiftRaw.headPieceR_ne] =
          headPieceR := by
    simp only [List.dropLast_append_getLast]
  rw [← hs] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact noLaunch_y _ (List.all_eq_true.mp launch_blocks.2.2.2.2.1 m hm)
  · have he := List.mem_singleton.mp hm
    rw [he]
    exact launchZp_y _ Tile.Construction.Passes.Lift.PaintLiftRaw.last_launchZp

theorem allE_good (en : Tile.Construction.Passes.Lift.Lift1RouteJ.EntR) (hen : en ∈ allE) :
    TileGood en.t := by
  simp only [allE, List.mem_append, List.mem_singleton] at hen
  rcases hen with ((((hen | hen) | hen) | hen) | hen) | hen
  · obtain ⟨m, hm, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en hen
    rw [he]
    exact shearMoves_good TBr rawT_good m hm
  · obtain ⟨m, hm, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en hen
    rw [he]
    exact shearMoves_good (LoBr true) (rawLo_good true) m hm
  · obtain ⟨m, hm, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en hen
    rw [he]
    exact shearMoves_good (LoBr false) (rawLo_good false) m hm
  · obtain ⟨m, hm, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en hen
    rw [he]
    exact (rawW_good m hm).2
  · obtain ⟨m, hm, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.annotateR_mem _ _ en hen
    rw [he]
    exact shearMoves_good headPieceR rawH_good m hm
  · subst en
    intro e l hl
    change (if e = zm then some LR.launch else none) = some l at hl
    split_ifs at hl <;> cases hl
    trivial

theorem RouteFace_not_shear_launch (n : Nat) :
    ¬ RouteFace (.shear .launch n) := by
  rintro ⟨en, hen, e, he⟩
  exact (allE_good en hen e (.shear .launch n) he) rfl

end Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain
namespace Tile.Construction.Passes.Lift.LftCopyGrammar
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.CopyFamily (identityState)

theorem StationFace_canon {p : Parity} {b : Bool} {gamma :
                                                    Tile.Construction.Passes.Lift.Lift1J.GLab}
    (h : StationFace p b gamma) : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB gamma =
        true := by
  obtain ⟨en, hen, e, he⟩ := h
  exact Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon p
      Tile.Construction.Passes.Lift.CopyFamily.identityState b en
    (by simpa only [Tile.Construction.Passes.Lift.CopyFamily.identity_written] using hen) e gamma he

theorem RouteFace_shallow {l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR} (h : RouteFace l) :
    Tile.Construction.Passes.Lift.SpellFaithful.Shallow l := by
  obtain ⟨en, hen, e, he⟩ := h
  exact Tile.Construction.Passes.Lift.SpellFaithful.allE_shallow en hen e l he

theorem StationFace_unpaint {p : Parity} (j : Pass) (mu : Mode) {b : Bool}
    {gamma : Tile.Construction.Passes.Lift.Lift1J.GLab} (h : StationFace p b gamma) :
    unpaint (Tile.Construction.Passes.Lift.Lift1J.spellG2 j mu gamma) =
        Tile.Construction.Passes.Lift.Lift1J.spellG gamma := by
  obtain ⟨en, hen, e, he⟩ := h
  change (en.t e).map (Tile.Construction.Passes.Lift.Lift1J.tag p
      Tile.Construction.Passes.Lift.CopyFamily.identityState b) =
    some gamma at he
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp he
  rw [Tile.Construction.Passes.Lift.Lift1J.spellG2_tag,
      Tile.Construction.Passes.Lift.Lift1J.spellG_tag]
  exact unpaint_station_local p j mu b l

theorem dirR_launch (p : Parity) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.dirR (p, .D, .launch) = zm := by
  have h := (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p .D
      Tile.Construction.Passes.Lift.Lift1RouteJ.luE
    Tile.Construction.Passes.Lift.Lift1RouteJ.luE_mem).2
  change Tile.Construction.Passes.Lift.Lift1RouteJ.dirR (p, .D,
    (if zm = zm then some Tile.Construction.Passes.Lift.Lift1RouteJ.LR.launch else
                        none).getD .missing) = zm at h
  simpa using h

/-- Direction recovery uses only the already-proved native LIFT1 relation. -/
theorem recvCopy_unpaint {L : String} {d : Direction 3} (h : RecvCopy L d) :
    Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL (unpaint L) d := by
  rcases h with ⟨p, j, mu, b, gamma, hgamma, rfl, rfl⟩ |
    ⟨p, j, mu, l, hl, rfl, rfl⟩
  · exact Or.inl ⟨gamma, StationFace_canon hgamma,
      (StationFace_unpaint j mu hgamma).symm, rfl⟩
  · by_cases hlaunch : l = .launch
    · subst l
      refine Or.inl ⟨.rdr p.flip Tile.Construction.Passes.Lift.CopyFamily.identityState
          (.lo false 3),
        rfl, ?_, ?_⟩
      · exact (unpaint_nextLaunch p j mu).symm
      · change zm = Tile.Construction.Passes.Lift.Lift1RouteJ.dirR (p, .D, .launch)
        exact (dirR_launch p).symm
    · refine Or.inr ⟨p, .D, l, RouteFace_shallow hl, ?_, rfl⟩
      exact (unpaint_route_nonlaunch p j mu l (RouteFace_shallow hl) hlaunch
        (fun n he => RouteDomain.RouteFace_not_shear_launch n (he ▸ hl))).symm

open Tile.Construction.Passes.Lift.Lift1J
  (Ent GLab LL ents relabel tag spellG2 dirG allShapes inFace_some inLab recv_in spellW)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)
open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

abbrev SMove := Tile.Construction.Passes.Lift.Lift1J.SMove

def copyStationTile (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
    (en : Ent) : PhysicalTile 3 String :=
  relabel (spellG2 j mu)
    (relabel (tag p Tile.Construction.Passes.Lift.CopyFamily.identityState b) en.t)

def copyRouteTile (p : Parity) (j : Pass) (mu : Mode)
    (en : EntR) : PhysicalTile 3 String :=
  relabel (spellWR (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)) en.t

theorem station_oriented (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b b) :
    OrientedBy RecvCopy (copyStationTile p j mu b en) en.ind := by
  have hen' : en ∈ ents p b
      (Tile.Construction.Passes.Lift.Lft1Control.written
          Tile.Construction.Passes.Lift.CopyFamily.identityState b) := by
    simpa only [Tile.Construction.Passes.Lift.CopyFamily.identity_written] using hen
  constructor
  · intro L h
    change (relabel (tag p Tile.Construction.Passes.Lift.CopyFamily.identityState b) en.t
        en.ind).map
      (spellG2 j mu) = some L at h
    obtain ⟨gamma, hgamma, rfl⟩ := Option.map_eq_some_iff.mp h
    have hin := inFace_some ((allShapes p b
      (Tile.Construction.Passes.Lift.Lft1Control.written
          Tile.Construction.Passes.Lift.CopyFamily.identityState b)).ent en hen').1
    have heq : gamma = tag p Tile.Construction.Passes.Lift.CopyFamily.identityState b
        (inLab en) := by
      simp only [relabel, hin, Option.map_some, Option.some.injEq] at hgamma
      exact hgamma.symm
    refine Or.inl ⟨p, j, mu, b, gamma, ⟨en, hen, en.ind, hgamma⟩, rfl, ?_⟩
    rw [heq]
    exact (recv_in p Tile.Construction.Passes.Lift.CopyFamily.identityState b
      (allShapes p b (Tile.Construction.Passes.Lift.Lft1Control.written
          Tile.Construction.Passes.Lift.CopyFamily.identityState b))
      en hen').2
  · intro e L h he
    change (relabel (tag p Tile.Construction.Passes.Lift.CopyFamily.identityState b) en.t e).map
      (spellG2 j mu) = some L at h
    obtain ⟨gamma, hgamma, rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := Tile.Construction.Passes.Lift.Lft1StationOrient.face_out p
        Tile.Construction.Passes.Lift.CopyFamily.identityState b
      en hen' e gamma hgamma he
    refine Or.inl ⟨p, j, mu, b, gamma, ⟨en, hen, e, hgamma⟩, rfl, ?_⟩
    rw [ho, Direction.opposite_opposite]

theorem station_in_some (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
    (en : Ent) (hen : en ∈ ents p b b) :
    (copyStationTile p j mu b en en.ind).isSome = true := by
  have hin := inFace_some ((allShapes p b b).ent en hen).1
  simp only [copyStationTile, relabel, Option.isSome_map, hin, Option.isSome_some]

theorem route_oriented (p : Parity) (j : Pass) (mu : Mode)
    (en : EntR) (hen : en ∈ allE) :
    OrientedBy RecvCopy (copyRouteTile p j mu en) en.ind := by
  constructor
  · intro L h
    change (en.t en.ind).map (spellWR (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j
        mu)) =
      some L at h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    have hd := (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p .D en hen).2
    have hil : Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en = l := by
      simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR, hl, Option.getD_some]
    rw [hil] at hd
    exact Or.inr ⟨p, j, mu, l, ⟨en, hen, en.ind, hl⟩, rfl, hd⟩
  · intro e L h he
    change (en.t e).map (spellWR (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)) =
      some L at h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := Tile.Construction.Passes.Lift.Lft1RouteOrient.face_outR p .D en hen e (p, .D, l)
      (by simp only [relabel, hl, Option.map_some, Tile.Construction.Passes.Lift.Lift1RouteJ.tagR])
          he
    refine Or.inr ⟨p, j, mu, l, ⟨en, hen, e, hl⟩, rfl, ?_⟩
    rw [ho, Direction.opposite_opposite]

theorem route_in_some (p : Parity) (j : Pass) (mu : Mode)
    (en : EntR) (hen : en ∈ allE) :
    (copyRouteTile p j mu en en.ind).isSome = true := by
  change ((en.t en.ind).map
    (spellWR (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu))).isSome = true
  rw [Option.isSome_map]
  exact (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en hen).1

theorem modeSpell_safe (mu : Mode) (x : String) :
    FrameSafe (Tile.Construction.Passes.Lift.CopyFamily.modeSpell mu x) := by
  cases mu
  · change FrameSafe (x ++ "~" ++ "D")
    rw [String.append_assoc]
    exact fs_append x "~D" (by decide) (by decide)
  · change FrameSafe (x ++ "~" ++ "T")
    rw [String.append_assoc]
    exact fs_append x "~T" (by decide) (by decide)

theorem copySpell_safe (j : Pass) (mu : Mode) (x : String) :
    FrameSafe (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu x) :=
  modeSpell_safe mu (Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell j x)

theorem nextLaunch_safe (p : Parity) (j : Pass) (mu : Mode) :
    FrameSafe (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · exact modeSpell_safe _ _
  · exact Or.inl (Tile.Construction.Travel.TrvStationOrient.northPort_endsBr _)

theorem copy_spellW_safe (j : Pass) (mu : Mode) (g : LL → String) (l : LL) :
    FrameSafe (spellW (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu ∘ g) l) := by
  cases l with
  | shear l k => exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_endsBr _ k)
  | missing =>
      right
      change "<missing-crossing>".toList.reverse[1]? ≠ some 'F'
      decide
  | _ => exact copySpell_safe j mu _

theorem spellG2_safe (j : Pass) (mu : Mode) (gamma : GLab) :
    FrameSafe (spellG2 j mu gamma) := by
  cases gamma with
  | rdr p s l => exact copySpell_safe j mu _
  | prv p s b l => exact copy_spellW_safe j mu _ l

theorem copy_route_spell_safe (p : Parity) (j : Pass) (mu : Mode) (l : LR) :
    FrameSafe (spellWR (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu) l) := by
  cases l with
  | launch => exact nextLaunch_safe p j mu
  | shear l k => exact Or.inl (Tile.Construction.Passes.Lift.Lft1LabelDir.shear_endsBr _ k)
  | missing =>
      right
      change "<missing-crossing>".toList.reverse[1]? ≠ some 'F'
      decide
  | _ => exact copySpell_safe j mu _

theorem recvCopy_safe : Safe RecvCopy := by
  rintro L d (⟨p, j, mu, b, gamma, hgamma, rfl, hd⟩ |
    ⟨p, j, mu, l, hl, rfl, hd⟩)
  · exact spellG2_safe j mu gamma
  · exact copy_route_spell_safe p j mu l

theorem station_move_cases (p : Parity) (j : Pass) (mu : Mode) (b : Bool)
    (m : SMove) (hm : m ∈ Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b) :
    ∃ en ∈ ents p b b, m.2 = copyStationTile p j mu b en := by
  rw [← Tile.Construction.Passes.Lift.PaintLiftCopy.copy_station_spelled] at hm
  obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hm
  refine ⟨en, ?_, ?_⟩
  · simpa only [Tile.Construction.Passes.Lift.CopyFamily.identity_written] using hen
  · change relabel (spellG2 j mu ∘ tag p Tile.Construction.Passes.Lift.CopyFamily.identityState b)
      en.t = _
    exact (Tile.Construction.Passes.Lift.Lift1J.relabel_relabel _ _ _).symm

theorem station_word_cases (p : Parity) (j : Pass) (mu : Mode) :
    ∀ (bits : List Bool) (i : Nat) (m : SMove),
      m ∈ Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt p j mu i bits →
      ∃ b en, en ∈ ents p b b ∧ m.2 = copyStationTile p j mu b en
  | [], _, _, hm => by simp [Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt] at hm
  | b :: bits, i, m, hm => by
      rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copyStationsAt, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
        obtain ⟨en, hen, he⟩ := station_move_cases p j mu b m0 hm0
        exact ⟨b, en, hen, he⟩
      · exact station_word_cases p j mu bits (i + 1) m hm

theorem pass_move_cases (p : Parity) (j : Pass) (mu : Mode)
    (bits : List Bool) (hb : bits ≠ []) (m : SMove)
    (hm : m ∈ Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu bits) :
    (∃ b en, en ∈ ents p b b ∧ m.2 = copyStationTile p j mu b en) ∨
    (∃ en ∈ allE, m.2 = copyRouteTile p j mu en) := by
  rw [Tile.Construction.Passes.Lift.PaintLiftCopy.copy_pass_eq p j mu bits hb] at hm
  rcases List.mem_append.mp hm with hs | hr
  · exact Or.inl (station_word_cases p j mu bits 0 m hs)
  · obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hr
    obtain ⟨en, hen, he⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.routeR_tiles bits.length
        m0 hm0
    refine Or.inr ⟨en, hen, ?_⟩
    change relabel (spellWR (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)) m0.2 = _
    rw [← he]
    rfl

theorem pass_move_oriented (p : Parity) (j : Pass) (mu : Mode)
    (bits : List Bool) (hb : bits ≠ []) (m : SMove)
    (hm : m ∈ Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu bits) :
    ∃ d, OrientedBy RecvCopy m.2 d ∧ (m.2 d).isSome = true := by
  rcases pass_move_cases p j mu bits hb m hm with
    ⟨b, en, hen, he⟩ | ⟨en, hen, he⟩
  · rw [he]
    exact ⟨en.ind, station_oriented p j mu b en hen,
      station_in_some p j mu b en hen⟩
  · rw [he]
    exact ⟨en.ind, route_oriented p j mu en hen,
      route_in_some p j mu en hen⟩

theorem sourceBits_ne_nil (n : Fin 5) (u v : Bool) :
    Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v ≠ [] := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.sourceBits
  split <;> simp

theorem copy_gen_oriented (ix : Tile.Construction.Passes.Lift.CopyFamily.WordIndex) :
    ∃ d, OrientedBy RecvCopy (Tile.Construction.Passes.Lift.CopyFamily.copyFamily.gen ix) d ∧
      (Tile.Construction.Passes.Lift.CopyFamily.copyFamily.gen ix d).isSome = true := by
  rcases ix with ⟨⟨p, j, mu, n, u, v⟩, k⟩
  dsimp only [Tile.Construction.Passes.Lift.CopyFamily.copyFamily]
  rw [List.getD_eq_getElem _ _ k.isLt]
  exact pass_move_oriented p j mu (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n u v)
    (sourceBits_ne_nil n u v) _ (List.getElem_mem k.isLt)

theorem copyFamily_oriented (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.copyFamily.stock) :
    ∃ d, OrientedBy RecvCopy t d ∧ (t d).isSome = true := by
  obtain ⟨ix, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact copy_gen_oriented ix

theorem copy_mem_lft (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.copyFamily.stock) :
    t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock := by
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union]
  exact Finset.mem_union_right _ ht

/-! ## The original LIFT1 and COPY union

The old relation deliberately admits syntactic shear-launch witnesses which
never occur in the source. Here support comes from the actual station and
route faces. Only the two genuine bare launches change under the decoder.
-/
end Tile.Construction.Passes.Lift.LftCopyGrammar
namespace Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.CopyFamily (identityState)
open Tile.Construction.Passes.Lift.Lift1J
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)
open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

open Tile.Construction.Passes.Lift.Lft1Control (State written step)
open Tile.Construction.Passes.Lift.Lft1Spelling

/-- Old source words contain no capital R. This excludes the scanner's TRV
patterns, including at state-field boundaries, without enumerating states. -/
private def NoR (cs : List Char) : Prop := ∀ c ∈ cs, c ≠ 'R'

private theorem noR_append {xs ys : List Char} (hx : NoR xs) (hy : NoR ys) :
    NoR (xs ++ ys) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (hx c) (hy c)

/-- A fixed prefix before any old tail. The tail restriction is essential:
the terminal T in LFT1T must not be followed by a new TRV token. -/
private def Old (s : String) : Prop :=
  NoR s.toList ∧ ∀ tail, NoR tail →
    unpaintChars (s.toList ++ tail) = s.toList ++ unpaintChars tail

private theorem old_cold (s : String) (hc : NoHot s) (hr : NoR s.toList) : Old s :=
  ⟨hr, fun tail _ => unpaintChars_clean_append _ tail hc⟩

private theorem old_append {s t : String} (hs : Old s) (ht : Old t) : Old (s ++ t) := by
  refine ⟨?_, ?_⟩
  · simpa only [String.toList_append] using noR_append hs.1 ht.1
  · intro tail htail
    simp only [String.toList_append, List.append_assoc]
    rw [hs.2 _ (noR_append ht.1 htail), ht.2 _ htail]

private theorem old_lft1 : Old "LFT1" := by
  refine ⟨by simp [NoR], ?_⟩
  intro tail _
  simp [unpaintChars]
  exact unpaintChars_clean_append ['1'] tail (by simp)

private theorem old_T : Old "T" := by
  refine ⟨by simp [NoR], ?_⟩
  intro tail htail
  change unpaintChars ('T' :: tail) = 'T' :: unpaintChars tail
  conv_lhs => unfold unpaintChars
  simp only [show ('T' : Char) ≠ 'L' by decide, if_false, if_true]
  split <;> simp_all [NoR]

private theorem old_nat (n : Nat) : Old (toString n) := by
  refine old_cold _ (noHot_nat n) ?_
  intro c hc he
  have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c (by simpa using hc)
  subst c
  exact (by decide : ('R' : Char).isDigit ≠ true) hd

private theorem old_par (p : Parity) : Old (paritySpell p) := by
  cases p <;> exact old_cold _ (by simp [NoHot, paritySpell]) (by simp [NoR, paritySpell])

private theorem old_bit (b : Bool) : Old (bitSpell b) := by
  cases b <;> exact old_cold _ (by simp [NoHot, bitSpell]) (by simp [NoR, bitSpell])

private theorem old_edge (e : StoreEdge) : Old (storeEdgeSpell e) := by
  cases e <;> exact old_cold _ (by simp [NoHot, storeEdgeSpell]) (by simp [NoR, storeEdgeSpell])

private theorem old_ite (c : Prop) [Decidable c] {a b : String}
    (ha : Old a) (hb : Old b) : Old (if c then a else b) := by
  split <;> assumption

private theorem old_key (k : Tile.Construction.Passes.Lift.Lft1Control.FinalKey) :
    Old (Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k) := by
  cases k
  · change Old ("LFT1" ++ "D")
    exact old_append old_lft1 (old_cold _ (by simp [NoHot]) (by simp [NoR]))
  · change Old ("LFT1" ++ "T")
    exact old_append old_lft1 old_T
  · exact old_cold _ (by simp [Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey, NoHot])
      (by simp [Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey, NoR])

private theorem old_state (s : State) :
    Old (Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  cases Tile.Construction.Passes.Lift.Lft1Control.stateName s with
  | q n =>
    change Old (("LFT1" ++ ".q") ++ toString n)
    exact old_append (old_append old_lft1
      (old_cold _ (by simp [NoHot]) (by simp [NoR]))) (old_nat n)
  | header =>
    change Old ("LFT1" ++ ".H")
    exact old_append old_lft1 (old_cold _ (by simp [NoHot]) (by simp [NoR]))
  | final k =>
    change Old (("LFT1" ++ ".END.") ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k)
    exact old_append (old_append old_lft1
      (old_cold _ (by simp [NoHot]) (by simp [NoR]))) (old_key k)

private theorem old_routeKey (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    Old (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k) := by
  cases k
  · exact old_key .D
  · exact old_key .T

private theorem old_fixed {s : String} (hs : Old s) : unpaint s = s := by
  have h := hs.2 [] (by simp [NoR])
  simp only [List.append_nil, unpaintChars] at h
  exact (congrArg String.ofList h).trans String.ofList_toList

private theorem old_resetToken (s : State) : Old (resetTokenSpell s) := by
  unfold resetTokenSpell
  cases Tile.Construction.Passes.Lift.Lft1Control.finalKey s with
  | none =>
    apply old_append (old_cold _ (by simp [NoHot]) (by simp [NoR]))
    exact old_state s
  | some k =>
    cases k with
    | D => exact old_key .D
    | T => exact old_key .T
    | dormantBad => exact old_key .dormantBad

attribute [local irreducible] Old

/-- Structural serialization tactic: applications split into original fields;
only fixed small literal chunks are reduced, never a state or stock table. -/
elab "old_source_step" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  let tac ←
    if s.isAppOfArity ``HAppend.hAppend 6 || s.isAppOf ``String.append then
        `(tactic| apply old_append)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Control.sourceStateName then
            `(tactic| exact old_state _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell then
            `(tactic| exact old_par _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.bitSpell then
            `(tactic| exact old_bit _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell then
            `(tactic| exact old_edge _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Route.routeKeyName then
            `(tactic| exact old_routeKey _)
    else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.resetTokenSpell then
            `(tactic| exact old_resetToken _)
    else if s.isAppOf ``ToString.toString then `(tactic| exact old_nat _)
    else if s.isAppOf ``ite then `(tactic| apply old_ite)
    else if s.hasFVar || s.hasMVar then
      throwError "old_source_step: unhandled symbolic field {s}"
    else `(tactic| (refine old_cold _ ?_ ?_ <;> simp [NoHot, NoR]))
  Lean.Elab.Tactic.evalTactic tac
macro "old_source_tac" : tactic => `(tactic| repeat' old_source_step)

private theorem old_scopedState (p : Parity) (s : State) :
    Old (Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName p s) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName]
  old_source_tac

private theorem old_transition (tr : Transition) : Old (transitionTuple tr) := by
  dsimp only [transitionTuple, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName]
  old_source_tac


/-- Reuse the actual common north wrapper instead of re-expanding its
literal prefix independently in each semantic NorthPort constructor. -/
private theorem old_northBase (s : String) (hs : Old s) : Old (northBase s) := by
  dsimp only [northBase]
  exact old_append
    (old_append (old_cold _ (by simp [NoHot]) (by simp [NoR])) hs)
    (old_cold _ (by simp [NoHot]) (by simp [NoR]))

elab "old_field_step" : tactic => do
  let t ← Lean.Elab.Tactic.getMainTarget
  let s := t.consumeMData.appArg!
  if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact old_scopedState _ _))
  else if s.isAppOf ``Tile.Construction.Passes.Lift.Lft1Spelling.transitionTuple then
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact old_transition _))
  else Lean.Elab.Tactic.evalTactic (← `(tactic| old_source_step))
macro "old_field_tac" : tactic => `(tactic| repeat' old_field_step)

private theorem old_north (g : NorthPort) : Old (northPortSpell g) := by
  cases g
  case bridge tr n out =>
    dsimp only [northPortSpell]
    old_field_tac
  all_goals
    dsimp only [northPortSpell]
    apply old_northBase
    old_field_tac

private theorem old_guide (p : Parity) (s : State) (g : GuidePort) :
    Old (guidePortSpell p s g) := by
  cases g <;> dsimp only [guidePortSpell] <;> old_source_tac

private theorem old_reset (p : Parity) (s : State) : Old (resetStartSpell p s) := by
  dsimp only [resetStartSpell]
  old_source_tac

private theorem old_shear (s : String) (n : Nat) (hs : Old s) :
    Old (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel s n) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]
  repeat' first | exact hs | old_source_step

private theorem old_base (p : Parity) (s : State) (b : Bool) (l : LL) :
    Old (Tile.Construction.Passes.Lift.Lift1J.baseL p s b l) := by
  cases l <;> dsimp only [Tile.Construction.Passes.Lift.Lift1J.baseL]
  all_goals first
    | exact old_north _
    | exact old_guide _ _ _
    | exact old_reset _ _
    | exact old_cold _ (by simp [Tile.Construction.Passes.Lift.Lift1J.baseL, NoHot])
        (by simp [Tile.Construction.Passes.Lift.Lift1J.baseL, NoR])

private theorem old_station (p : Parity) (s : State) (b : Bool) (l : LL) :
    Old (Tile.Construction.Passes.Lift.Lift1J.spellC p s b l) := by
  induction l
  case shear l n ih => exact old_shear _ n ih
  case missing =>
    change Old "<missing-crossing>"
    exact old_cold _ (by simp [NoHot]) (by simp [NoR])
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1J.spellC,
        Tile.Construction.Passes.Lift.Lift1J.spellW]
    exact old_base p s b _

theorem unpaint_station (p : Parity) (s : State) (b : Bool) (l : LL) :
    unpaint (Tile.Construction.Passes.Lift.Lift1J.spellC p s b l) =
        Tile.Construction.Passes.Lift.Lift1J.spellC p s b l :=
  old_fixed (old_station p s b l)

private theorem old_routeBase (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : LR) (hl : l ≠ .launch) : Old (Tile.Construction.Passes.Lift.Lift1RouteJ.baseR p k l) := by
  cases l <;> (try exact (hl rfl).elim) <;>
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.baseR,
        Tile.Construction.Passes.Lift.Lft1Route.resetStart,
      Tile.Construction.Passes.Lift.Lft1Route.tailEdge,
          Tile.Construction.Passes.Lift.Lft1Route.tailFork,
          Tile.Construction.Passes.Lift.Lft1Route.lowerStart,
      Tile.Construction.Passes.Lift.Lft1Route.lowerEdge,
          Tile.Construction.Passes.Lift.Lft1Route.westIn,
          Tile.Construction.Passes.Lift.Lft1Route.westEdge,
      Tile.Construction.Passes.Lift.Lft1Route.westArrive,
          Tile.Construction.Passes.Lift.Lft1Route.upperStart,
          Tile.Construction.Passes.Lift.Lft1Route.headEdge,
      Tile.Construction.Passes.Lift.Lft1Route.routeLabel,
          Tile.Construction.Passes.Lift.Lft1Route.keyed,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
      Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
          Tile.Construction.Passes.Lift.SpellFaithful.intercalate4] <;> old_source_tac

private theorem old_route (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (l : LR)
    (hl : SourceWord.NoLaunch l) : Old (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k
        l) := by
  induction l
  case launch => exact hl.elim
  case shear l n ih => exact old_shear _ n (ih hl)
  case missing =>
    change Old "<missing-crossing>"
    exact old_cold _ (by simp [NoHot]) (by simp [NoR])
  all_goals
    dsimp only [Tile.Construction.Passes.Lift.Lift1RouteJ.spellR,
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR]
    apply old_routeBase p k _
    intro h
    cases h

theorem unpaint_route (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) (l : LR)
    (hl : SourceWord.NoLaunch l) :
    unpaint (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l) =
        Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l :=
  old_fixed (old_route p k l hl)

/-- Both original launch keys decode into the same identity-state LO3. -/
theorem unpaint_launch (p : Parity) (k : Tile.Construction.Passes.Lift.Lft1Route.RouteKey) :
    unpaint (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) =
      Tile.Construction.Passes.Lift.Lft1Spelling.northPortSpell
          (.lo p.flip Tile.Construction.Passes.Lift.CopyFamily.identityState 3) := by
  have hs := Tile.Construction.Passes.Lift.Lift1J.lift1_launch_eq_lift2_lu p k (fun _ => 0) false
  change some (Tile.Construction.Passes.Lift.CopyFamily.copySpell 0 (decide (k = .T))
    (northPortSpell (.lo p.flip Tile.Construction.Passes.Lift.CopyFamily.identityState 3))) =
      some (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) at hs
  have hd := unpaint_station_local p.flip 0 (decide (k = .T)) false (.lo false 3)
  change unpaint (Tile.Construction.Passes.Lift.CopyFamily.copySpell 0 (decide (k = .T))
    (northPortSpell (.lo p.flip Tile.Construction.Passes.Lift.CopyFamily.identityState 3))) =
      northPortSpell (.lo p.flip Tile.Construction.Passes.Lift.CopyFamily.identityState 3) at hd
  simpa only [Option.some.inj hs] using hd


end Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource
namespace Tile.Construction.Passes.Lift.LftCopyGrammar
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.CopyFamily (identityState)
open Tile.Construction.Passes.Lift.Lift1J
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)
open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe fs_append)

/-- Source support for all original LIFT1 station contexts. -/
def LiftStationFace (gamma : GLab) : Prop :=
  ∃ p s b en, en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s b) ∧ ∃ e,
    relabel (tag p s b) en.t e = some gamma

/-- Original LIFT1 receiving labels with internally witnessed source faces. -/
def RecvLift (L : String) (d : Direction 3) : Prop :=
  (∃ gamma, LiftStationFace gamma ∧ Tile.Construction.Passes.Lift.Lift1J.spellG gamma = L ∧
      dirG gamma = d) ∨
  (∃ p k l, RouteFace l ∧ Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k l = L ∧
      dirR (p,k,l) = d)

private theorem liftStation_canon {gamma : GLab} (h : LiftStationFace gamma) :
    Tile.Construction.Passes.Delay.SpellFaithful2.CanonB gamma = true := by
  obtain ⟨p,s,b,en,hen,e,he⟩ := h
  exact Tile.Construction.Passes.Lift.Lft1StationOrient.face_canon p s b en hen e gamma he

private theorem liftStation_fixed {gamma : GLab} (h : LiftStationFace gamma) :
    unpaint (Tile.Construction.Passes.Lift.Lift1J.spellG gamma) =
        Tile.Construction.Passes.Lift.Lift1J.spellG gamma := by
  obtain ⟨p,s,b,en,hen,e,he⟩ := h
  obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp he
  rw [Tile.Construction.Passes.Lift.Lift1J.spellG_tag]
  exact OldSource.unpaint_station p s b l

private theorem recvLift_old {L : String} {d : Direction 3} (h : RecvLift L d) :
    Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL L d := by
  rcases h with ⟨gamma,hgamma,rfl,rfl⟩ | ⟨p,k,l,hl,rfl,rfl⟩
  · exact Or.inl ⟨gamma,liftStation_canon hgamma,rfl,rfl⟩
  · exact Or.inr ⟨p,k,l,RouteFace_shallow hl,rfl,rfl⟩

theorem recvLift_unpaint {L : String} {d : Direction 3} (h : RecvLift L d) :
    Tile.Construction.Passes.Lift.Lft1LabelDir.RecvL (unpaint L) d := by
  rcases h with ⟨gamma,hgamma,rfl,rfl⟩ | ⟨p,k,l,hl,rfl,rfl⟩
  · exact Or.inl ⟨gamma,liftStation_canon hgamma,(liftStation_fixed hgamma).symm,rfl⟩
  · by_cases he : l = .launch
    · subst l
      refine Or.inl ⟨.rdr p.flip Tile.Construction.Passes.Lift.CopyFamily.identityState
          (.lo false 3),rfl,?_,?_⟩
      · exact (OldSource.unpaint_launch p k).symm
      · change zm = dirR (p,k,.launch)
        exact (dirR_launch p).symm
    · have hn := SourceWord.noLaunch_of_shallow l (RouteFace_shallow hl) he
        (fun n he => RouteDomain.RouteFace_not_shear_launch n (he ▸ hl))
      exact Or.inr ⟨p,k,l,RouteFace_shallow hl,(OldSource.unpaint_route p k l hn).symm,rfl⟩

private theorem lift_station_oriented (p : Parity)
    (s : Tile.Construction.Passes.Lift.Lft1Control.State)
    (b : Bool) (en : Ent) (hen : en ∈ ents p b (Tile.Construction.Passes.Lift.Lft1Control.written s
        b)) :
    OrientedBy RecvLift (Tile.Construction.Passes.Lift.Lft1StationOrient.strTile p s b en)
        en.ind := by
  constructor
  · intro L h
    rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq] at h
    obtain ⟨gamma,hgamma,rfl⟩ := Option.map_eq_some_iff.mp h
    have hin := inFace_some ((allShapes p b (Tile.Construction.Passes.Lift.Lft1Control.written s
        b)).ent en hen).1
    have he : gamma = tag p s b (inLab en) := by
      simp only [relabel,hin,Option.map_some,Option.some.injEq] at hgamma
      exact hgamma.symm
    subst gamma
    exact Or.inl ⟨_,⟨p,s,b,en,hen,en.ind,by simp only [relabel,hin,Option.map_some]⟩,
      rfl,(recv_in p s b (allShapes p b (Tile.Construction.Passes.Lift.Lft1Control.written s b)) en
          hen).2⟩
  · intro e L h he
    rw [Tile.Construction.Passes.Lift.Lft1StationOrient.strTile_eq] at h
    obtain ⟨gamma,hgamma,rfl⟩ := Option.map_eq_some_iff.mp h
    refine Or.inl ⟨gamma,⟨p,s,b,en,hen,e,hgamma⟩,rfl,?_⟩
    rw [Tile.Construction.Passes.Lift.Lft1StationOrient.face_out p s b en hen e gamma hgamma he,
      Direction.opposite_opposite]

private theorem lift_route_oriented (p : Parity) (k :
    Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (en : EntR) (hen : en ∈ allE) :
    OrientedBy RecvLift (Tile.Construction.Passes.Lift.Lft1RouteOrient.rTile p k en) en.ind := by
  constructor
  · intro L h
    change (en.t en.ind).map (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k) = some L at h
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp h
    have hd := (Tile.Construction.Passes.Lift.Lift1RouteJ.recvR_in p k en hen).2
    have hil : Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR en = l := by
      simp only [Tile.Construction.Passes.Lift.Lift1RouteJ.inLabR,hl,Option.getD_some]
    rw [hil] at hd
    exact Or.inr ⟨p,k,l,⟨en,hen,en.ind,hl⟩,rfl,hd⟩
  · intro e L h he
    change (en.t e).map (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k) = some L at h
    obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp h
    have ho := Tile.Construction.Passes.Lift.Lft1RouteOrient.face_outR p k en hen e (p,k,l)
      (by simp only [Tile.Construction.Passes.Lift.Lift1J.relabel,hl,Option.map_some,
          Tile.Construction.Passes.Lift.Lift1RouteJ.tagR]) he
    refine Or.inr ⟨p,k,l,⟨en,hen,e,hl⟩,rfl,?_⟩
    rw [ho,Direction.opposite_opposite]

theorem lift1_source_oriented (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.Lft1Shear.lift1Family.stock) :
    ∃ d, OrientedBy RecvLift t d ∧ (t d).isSome = true := by
  rw [Tile.Construction.Passes.Lift.Lft1Shear.lift1Family,
      Tile.Construction.Family.Family.stock_union,Finset.mem_union] at ht
  rcases ht with hs | hr
  · obtain ⟨p,s,b,en,hen,rfl⟩ := Tile.Construction.Passes.Lift.Lft1StationOrient.mem_station_cases t
      hs
    exact ⟨en.ind,lift_station_oriented p s b en hen,
      Tile.Construction.Passes.Lift.Lft1StationOrient.in_some p s b en hen⟩
  · obtain ⟨p,k,en,hen,rfl⟩ := Tile.Construction.Passes.Lift.Lft1RouteOrient.mem_route_cases t hr
    refine ⟨en.ind,lift_route_oriented p k en hen,?_⟩
    change ((en.t en.ind).map (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k)).isSome = true
    rw [Option.isSome_map]
    exact (Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all en hen).1

/-- Receiving directions on the full original LIFT1/COPY union. -/
def RecvLft (L : String) (d : Direction 3) : Prop := RecvLift L d ∨ RecvCopy L d

theorem recvLft_functional : Functional RecvLft := by
  intro L d d' h h'
  apply Tile.Construction.Passes.Lift.Lft1LabelDir.recvL_functional
  · exact h.elim recvLift_unpaint recvCopy_unpaint
  · exact h'.elim recvLift_unpaint recvCopy_unpaint

theorem recvLft_safe : Safe RecvLft := by
  intro L d h
  rcases h with hl | hc
  · exact Tile.Construction.Passes.Lift.Lft1ComponentOrient.recvL_safe _ _ (recvLift_old hl)
  · exact recvCopy_safe _ _ hc

private theorem oriented_union {t : PhysicalTile 3 String} {d : Direction 3}
    {R : String → Direction 3 → Prop} (h : OrientedBy R t d)
    (hi : ∀ L e, R L e → RecvLft L e) : OrientedBy RecvLft t d := by
  exact ⟨fun L hL => hi _ _ (h.1 L hL),fun e L hL he => hi _ _ (h.2 e L hL he)⟩

theorem lftFamily_oriented (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Lift.CopyFamily.lftFamily.stock) :
    ∃ d, OrientedBy RecvLft t d ∧ (t d).isSome = true := by
  rw [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.stock_union,Finset.mem_union] at ht
  rcases ht with hl | hc
  · obtain ⟨d,hd,hs⟩ := lift1_source_oriented t hl
    exact ⟨d,oriented_union hd (fun _ _ h => Or.inl h),hs⟩
  · obtain ⟨d,hd,hs⟩ := copyFamily_oriented t hc
    exact ⟨d,oriented_union hd (fun _ _ h => Or.inr h),hs⟩

end Tile.Construction.Passes.Lift.LftCopyGrammar

#check @ Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint_station_local
#print axioms Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint_station_local
#check @ Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint_route_nonlaunch
#print axioms Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint_route_nonlaunch
#check @ Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint_nextLaunch
#print axioms Tile.Construction.Passes.Lift.LftCopyGrammar.unpaint_nextLaunch
#check @ Tile.Construction.Passes.Lift.LftCopyGrammar.recvCopy_safe
#print axioms Tile.Construction.Passes.Lift.LftCopyGrammar.recvCopy_safe
#check @ Tile.Construction.Passes.Lift.LftCopyGrammar.copyFamily_oriented
#print axioms Tile.Construction.Passes.Lift.LftCopyGrammar.copyFamily_oriented

#check @ Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.unpaint_station
#print axioms Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.unpaint_station

#check @ Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.unpaint_route
#print axioms Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.unpaint_route

#check @ Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.unpaint_launch
#print axioms Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource.unpaint_launch

#check @ Tile.Construction.Passes.Lift.LftCopyGrammar.recvLift_unpaint
#print axioms Tile.Construction.Passes.Lift.LftCopyGrammar.recvLift_unpaint

#check @ Tile.Construction.Passes.Lift.LftCopyGrammar.lift1_source_oriented
#print axioms Tile.Construction.Passes.Lift.LftCopyGrammar.lift1_source_oriented

#check @ Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_functional
#print axioms Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_functional

#check @ Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe
#print axioms Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_safe

#check @ Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented
#print axioms Tile.Construction.Passes.Lift.LftCopyGrammar.lftFamily_oriented
