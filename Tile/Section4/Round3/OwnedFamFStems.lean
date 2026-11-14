/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedG2Split
import Tile.Section4.Round3.R5FamilyAlphabetPresenter
import Lean.Elab.Tactic

/-!
# Family `f` against the odd Q6SER heads: the stem predicate and its leaf tactic

`H = ln0H :: Hrest` is the head list of the odd typed Q6SER station labels other than the launch
port (`OwnedG2Split`).  `Stem ℓ`: the label `ℓ` begins with a literal `p` that is
prefix-incomparable with every head of `H` (`OwnedCore.Sep p H`); such a label is outside
`HeadIn H` (`Stem.not_headIn`), and stems survive appending on the right (`Stem.append`).

`fStems` is the literal stem table of the family: role and parity, and at parity `o` the first
letter of the state-name root (`T` for `TRV`/`TDM.`/`TDN.`, `D` for `DLY.`, `L` for `LFT`),
against the root `Q6SER.` of every head.  The separation facts `sep_k` (one per stem, decided
between literals) live in the modules `OwnedFamFSep*`.

`stem_lit` closes `Pre "literal"`: it looks the literal up in the table (in the elaborator; no
kernel search) and emits the one decided prefix fact between two literals.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.OwnedFamF

open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedG2Split

/-- The odd Q6SER heads other than the launch port. -/
abbrev H : List String := ln0H :: Hrest

/-- The literal stem table of family `f` (documentation of the `sep_k` facts; stem `k` is the
`k`-th entry). -/
def fStems : List String :=
  ["c43-r1-north[north17[base,lo[e",
   "c43-r1-north[north17[base,ln[e",
   "c43-r1-north[north17[base,bi[e",
   "c43-r1-north[north17[base,cp[e",
   "c43-r1-north[north17[base,branch[e",
   "c43-r1-north[north17[base,q[e",
   "c43-r1-north[north17[base,d[e",
   "c43-r1-north[north17[base,sa[e",
   "c43-r1-north[north17[base,store[e",
   "c43-r1-north[north17[base,np[e",
   "c43-r1-north[north17[base,even-jog[e",
   "c43-r1-north[north17[base,even-drop[e",
   "c43-r1-north[north17[base,odd-repair[e",
   "c43-r1-north[north17[base,return[e",
   "c43-r1-north[north17[bridge,e",
   "c43-r1-guide-in[e",
   "c43-r1-edge[guide,e",
   "c43-r1-guide-fork[e",
   "c43-r1-reset-start[e",
   "c43-r1-north[north17[base,lo[o,o:kT",
   "c43-r1-north[north17[base,ln[o,o:kT",
   "c43-r1-north[north17[base,bi[o,o:kT",
   "c43-r1-north[north17[base,cp[o,o:kT",
   "c43-r1-north[north17[base,branch[o,o:kT",
   "c43-r1-north[north17[base,q[o,o:kT",
   "c43-r1-north[north17[base,d[o,o:kT",
   "c43-r1-north[north17[base,sa[o,o:kT",
   "c43-r1-north[north17[base,store[o,o:kT",
   "c43-r1-north[north17[base,np[o,o:kT",
   "c43-r1-north[north17[base,even-jog[o,o:kT",
   "c43-r1-north[north17[base,even-drop[o,o:kT",
   "c43-r1-north[north17[base,odd-repair[o,o:kT",
   "c43-r1-north[north17[base,return[o,o:kT",
   "c43-r1-north[north17[bridge,o,o:kT",
   "c43-r1-guide-in[o,T",
   "c43-r1-edge[guide,o,T",
   "c43-r1-guide-fork[o,T",
   "c43-r1-north[north17[base,lo[o,o:kD",
   "c43-r1-north[north17[base,ln[o,o:kD",
   "c43-r1-north[north17[base,bi[o,o:kD",
   "c43-r1-north[north17[base,cp[o,o:kD",
   "c43-r1-north[north17[base,branch[o,o:kD",
   "c43-r1-north[north17[base,q[o,o:kD",
   "c43-r1-north[north17[base,d[o,o:kD",
   "c43-r1-north[north17[base,sa[o,o:kD",
   "c43-r1-north[north17[base,store[o,o:kD",
   "c43-r1-north[north17[base,np[o,o:kD",
   "c43-r1-north[north17[base,even-jog[o,o:kD",
   "c43-r1-north[north17[base,even-drop[o,o:kD",
   "c43-r1-north[north17[base,odd-repair[o,o:kD",
   "c43-r1-north[north17[base,return[o,o:kD",
   "c43-r1-north[north17[bridge,o,o:kD",
   "c43-r1-guide-in[o,D",
   "c43-r1-edge[guide,o,D",
   "c43-r1-guide-fork[o,D",
   "c43-r1-north[north17[base,lo[o,o:kL",
   "c43-r1-north[north17[base,ln[o,o:kL",
   "c43-r1-north[north17[base,bi[o,o:kL",
   "c43-r1-north[north17[base,cp[o,o:kL",
   "c43-r1-north[north17[base,branch[o,o:kL",
   "c43-r1-north[north17[base,q[o,o:kL",
   "c43-r1-north[north17[base,d[o,o:kL",
   "c43-r1-north[north17[base,sa[o,o:kL",
   "c43-r1-north[north17[base,store[o,o:kL",
   "c43-r1-north[north17[base,np[o,o:kL",
   "c43-r1-north[north17[base,even-jog[o,o:kL",
   "c43-r1-north[north17[base,even-drop[o,o:kL",
   "c43-r1-north[north17[base,odd-repair[o,o:kL",
   "c43-r1-north[north17[base,return[o,o:kL",
   "c43-r1-north[north17[bridge,o,o:kL",
   "c43-r1-guide-in[o,L",
   "c43-r1-edge[guide,o,L",
   "c43-r1-guide-fork[o,L",
   "c43-r1-reset-start[o,T",
   "c43-r1-reset-start[o,D",
   "c43-r1-reset-start[o,L",
   "c43-r1-reset-start[o,I",
   "c43-r1-reset-start[o,Q6SER-l",
   "c43-r1-reset-start[o,dormant-b",
   "c43-r1-reset-start[o,dormant-T",
   "c43-r1-reset-start[o,dormant-L",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,",
   "c43-r1-edge[t",
   "c43-r1-edge[l",
   "c43-r1-edge[w",
   "c43-r1-edge[h",
   "c43-r1-edge[d",
   "c43-r1-reset-t",
   "c43-r1-reset-l",
   "c43-r1-reset-w",
   "c43-r1-reset-a",
   "c43-r1-reset-u",
   "c43-r1-shear[",
   "UNUSED-EXCURSION-LABEL"]

/-- `ℓ` has a literal prefix separated from every head of `H`. -/
def Pre (ℓ : String) : Prop := ∃ p, Sep p H ∧ p.toList <+: ℓ.toList

theorem Pre.intro {p ℓ : String} (hs : Sep p H) (hp : p.toList <+: ℓ.toList) : Pre ℓ :=
  ⟨p, hs, hp⟩

/-- `ℓ` begins with a literal stem separated from every head of `H`. -/
def Stem (ℓ : String) : Prop := ∃ p rest, Sep p H ∧ ℓ = p ++ rest

theorem Stem.lit {ℓ : String} (h : Pre ℓ) : Stem ℓ := by
  obtain ⟨p, hs, t, ht⟩ := h
  refine ⟨p, String.ofList t, hs, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem Stem.pre {ℓ : String} (h : Stem ℓ) : Pre ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact List.prefix_append _ _⟩

/-- **A stemmed label is outside the odd Q6SER namespace.** -/
theorem Stem.not_headIn {ℓ : String} (h : Stem ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

open Lean Elab Tactic Meta in
/-- Close `Pre "literal"`: find a stem of the table that is a prefix of the literal and emit
the decided prefix fact against the separation theorem `sep_k` of that stem. -/
elab "stem_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Tile.Section4.Round3.OwnedFamF.Pre 1 do
    throwError "stem_lit: the goal is not `Pre _`"
  let arg := t.appArg!
  let .lit (.strVal s) := arg | throwError "stem_lit: not a literal: {arg}"
  let table : Array String := #[
   "c43-r1-north[north17[base,lo[e",
   "c43-r1-north[north17[base,ln[e",
   "c43-r1-north[north17[base,bi[e",
   "c43-r1-north[north17[base,cp[e",
   "c43-r1-north[north17[base,branch[e",
   "c43-r1-north[north17[base,q[e",
   "c43-r1-north[north17[base,d[e",
   "c43-r1-north[north17[base,sa[e",
   "c43-r1-north[north17[base,store[e",
   "c43-r1-north[north17[base,np[e",
   "c43-r1-north[north17[base,even-jog[e",
   "c43-r1-north[north17[base,even-drop[e",
   "c43-r1-north[north17[base,odd-repair[e",
   "c43-r1-north[north17[base,return[e",
   "c43-r1-north[north17[bridge,e",
   "c43-r1-guide-in[e",
   "c43-r1-edge[guide,e",
   "c43-r1-guide-fork[e",
   "c43-r1-reset-start[e",
   "c43-r1-north[north17[base,lo[o,o:kT",
   "c43-r1-north[north17[base,ln[o,o:kT",
   "c43-r1-north[north17[base,bi[o,o:kT",
   "c43-r1-north[north17[base,cp[o,o:kT",
   "c43-r1-north[north17[base,branch[o,o:kT",
   "c43-r1-north[north17[base,q[o,o:kT",
   "c43-r1-north[north17[base,d[o,o:kT",
   "c43-r1-north[north17[base,sa[o,o:kT",
   "c43-r1-north[north17[base,store[o,o:kT",
   "c43-r1-north[north17[base,np[o,o:kT",
   "c43-r1-north[north17[base,even-jog[o,o:kT",
   "c43-r1-north[north17[base,even-drop[o,o:kT",
   "c43-r1-north[north17[base,odd-repair[o,o:kT",
   "c43-r1-north[north17[base,return[o,o:kT",
   "c43-r1-north[north17[bridge,o,o:kT",
   "c43-r1-guide-in[o,T",
   "c43-r1-edge[guide,o,T",
   "c43-r1-guide-fork[o,T",
   "c43-r1-north[north17[base,lo[o,o:kD",
   "c43-r1-north[north17[base,ln[o,o:kD",
   "c43-r1-north[north17[base,bi[o,o:kD",
   "c43-r1-north[north17[base,cp[o,o:kD",
   "c43-r1-north[north17[base,branch[o,o:kD",
   "c43-r1-north[north17[base,q[o,o:kD",
   "c43-r1-north[north17[base,d[o,o:kD",
   "c43-r1-north[north17[base,sa[o,o:kD",
   "c43-r1-north[north17[base,store[o,o:kD",
   "c43-r1-north[north17[base,np[o,o:kD",
   "c43-r1-north[north17[base,even-jog[o,o:kD",
   "c43-r1-north[north17[base,even-drop[o,o:kD",
   "c43-r1-north[north17[base,odd-repair[o,o:kD",
   "c43-r1-north[north17[base,return[o,o:kD",
   "c43-r1-north[north17[bridge,o,o:kD",
   "c43-r1-guide-in[o,D",
   "c43-r1-edge[guide,o,D",
   "c43-r1-guide-fork[o,D",
   "c43-r1-north[north17[base,lo[o,o:kL",
   "c43-r1-north[north17[base,ln[o,o:kL",
   "c43-r1-north[north17[base,bi[o,o:kL",
   "c43-r1-north[north17[base,cp[o,o:kL",
   "c43-r1-north[north17[base,branch[o,o:kL",
   "c43-r1-north[north17[base,q[o,o:kL",
   "c43-r1-north[north17[base,d[o,o:kL",
   "c43-r1-north[north17[base,sa[o,o:kL",
   "c43-r1-north[north17[base,store[o,o:kL",
   "c43-r1-north[north17[base,np[o,o:kL",
   "c43-r1-north[north17[base,even-jog[o,o:kL",
   "c43-r1-north[north17[base,even-drop[o,o:kL",
   "c43-r1-north[north17[base,odd-repair[o,o:kL",
   "c43-r1-north[north17[base,return[o,o:kL",
   "c43-r1-north[north17[bridge,o,o:kL",
   "c43-r1-guide-in[o,L",
   "c43-r1-edge[guide,o,L",
   "c43-r1-guide-fork[o,L",
   "c43-r1-reset-start[o,T",
   "c43-r1-reset-start[o,D",
   "c43-r1-reset-start[o,L",
   "c43-r1-reset-start[o,I",
   "c43-r1-reset-start[o,Q6SER-l",
   "c43-r1-reset-start[o,dormant-b",
   "c43-r1-reset-start[o,dormant-T",
   "c43-r1-reset-start[o,dormant-L",
   "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,",
   "c43-r1-edge[t",
   "c43-r1-edge[l",
   "c43-r1-edge[w",
   "c43-r1-edge[h",
   "c43-r1-edge[d",
   "c43-r1-reset-t",
   "c43-r1-reset-l",
   "c43-r1-reset-w",
   "c43-r1-reset-a",
   "c43-r1-reset-u",
   "c43-r1-shear[",
   "UNUSED-EXCURSION-LABEL"]
  let some k := table.findIdx? (fun p => p.isPrefixOf s) | throwError "NOSTEM {s}"
  let nm := Name.mkStr `_root_.Tile.Section4.Round3.OwnedFamF s!"sep_{k}"
  evalTactic (← `(tactic| exact Pre.intro $(mkIdent nm) (by decide)))

/-- `Pre` of a concatenation of literals: fold, then look up. -/
macro "pre_tac" : tactic =>
  `(tactic| ((try simp only [String.reduceAppend]); stem_lit))

/-- Peel a left-associated spelling down to a head literal that has a stem. -/
macro "np_stem_tac" : tactic =>
  `(tactic| repeat (first | exact Stem.lit (by stem_lit) | apply Stem.append))

/-- Fold the literal pieces of an unfolded spelling and peel. -/
macro "fold_stem" : tactic =>
  `(tactic| ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
      String.reduceAppend]); np_stem_tac))

/-- `String.intercalate` with a literal first field: the first field leads. -/
theorem intercalate_head (a : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: fs) = a ++ r := by
  cases fs with
  | nil => exact ⟨"", by simp⟩
  | cons b t => exact ⟨"," ++ String.intercalate "," (b :: t), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

/-- Two leading fields. -/
theorem intercalate_head2 (a b : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: b :: fs) = a ++ "," ++ b ++ r := by
  obtain ⟨r, hr⟩ := intercalate_head b fs
  exact ⟨r, by rw [String.intercalate_cons_cons, hr, String.append_assoc, String.append_assoc,
    String.append_assoc]⟩

end Tile.Section4.Round3.OwnedFamF

#print axioms Tile.Section4.Round3.OwnedFamF.Stem.lit
#print axioms Tile.Section4.Round3.OwnedFamF.Stem.not_headIn
#print axioms Tile.Section4.Round3.OwnedFamF.intercalate_head2
