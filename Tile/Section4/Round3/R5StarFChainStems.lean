/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5TChainPrivateClass
import Tile.Section4.Round3.R5FamilyAlphabetPresenter
import Tile.Section4.Round3.P5TFSourceTransport
import Lean.Elab.Tactic

/-!
# Family `f` against the four private CHAIN heads: the stem predicate and its leaf tactic

`chainHeads` (`P5TChainPrivateClass`) are the four private namespaces of the odd CHAIN
script: working reset, periodic return, direct return and the odd seal.  All four begin with
`c43-r1-Q6SE`.  Every face label of the five F components begins with one of six coarse roots
(`fRoots`): `c43-r1-north[`, `c43-r1-guide-`, `c43-r1-edge[`, `c43-r1-reset-`, `c43-r1-shear[`
and the unused excursion literal; each root is prefix-incomparable with every CHAIN head
(`sep_0` .. `sep_5`, literal comparisons).

`Stem ℓ`: `ℓ` begins with a literal separated from every CHAIN head.  This is exactly
`P5TFSourceTransport.SepStem chainHeads` (`stem_sepStem`).  The leaf tactic
`fc_stem_lit` closes `Pre "literal"` by looking up a root of the literal in the elaborator and
emitting one decided prefix fact.  The component walks (`R5StarFChainTrv`, `…Tdm`, `…Tdn`)
follow the structural walks of `OwnedFamFTrv`/`Tdm`/`Tdn` with this predicate.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFChain

open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.P5TChainPrivateClass (chainHeads)

/-- The private CHAIN heads. -/
abbrev H : List String := chainHeads

/-- The coarse roots of the F alphabet (documentation of `sep_k`). -/
def fRoots : List String :=
  ["c43-r1-north[", "c43-r1-guide-", "c43-r1-edge[", "c43-r1-reset-", "c43-r1-shear[",
   "UNUSED-EXCURSION-LABEL"]

theorem sep_0 : Sep "c43-r1-north[" H := by decide
theorem sep_1 : Sep "c43-r1-guide-" H := by decide
theorem sep_2 : Sep "c43-r1-edge[" H := by decide
theorem sep_3 : Sep "c43-r1-reset-" H := by decide
theorem sep_4 : Sep "c43-r1-shear[" H := by decide
theorem sep_5 : Sep "UNUSED-EXCURSION-LABEL" H := by decide

/-- `ℓ` has a literal prefix separated from every CHAIN head. -/
def Pre (ℓ : String) : Prop := ∃ p, Sep p H ∧ p.toList <+: ℓ.toList

theorem Pre.intro {p ℓ : String} (hs : Sep p H) (hp : p.toList <+: ℓ.toList) : Pre ℓ :=
  ⟨p, hs, hp⟩

/-- `ℓ` begins with a literal stem separated from every CHAIN head. -/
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

/-- **A stemmed label is outside the private CHAIN namespaces.** -/
theorem Stem.not_headIn {ℓ : String} (h : Stem ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact not_headIn_of_sep hp

/-- The stem predicate is the separating-prefix invariant of the F source transport. -/
theorem stem_sepStem {ℓ : String} (h : Stem ℓ) :
    P5TFSourceTransport.SepStem chainHeads ℓ := h

open Lean Elab Tactic Meta in
/-- Close `Pre "literal"`: find a root that is a prefix of the literal and emit the decided
prefix fact against the separation theorem `sep_k` of that root. -/
elab "fc_stem_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Tile.Section4.Round3.R5StarFChain.Pre 1 do
    throwError "fc_stem_lit: the goal is not `Pre _`"
  let arg := t.appArg!
  let .lit (.strVal s) := arg | throwError "fc_stem_lit: not a literal: {arg}"
  let table : Array String := #["c43-r1-north[", "c43-r1-guide-", "c43-r1-edge[",
    "c43-r1-reset-", "c43-r1-shear[", "UNUSED-EXCURSION-LABEL"]
  let some k := table.findIdx? (fun p => p.isPrefixOf s) | throwError "NOSTEM {s}"
  let nm := Name.mkStr `_root_.Tile.Section4.Round3.R5StarFChain s!"sep_{k}"
  evalTactic (← `(tactic| exact Pre.intro $(mkIdent nm) (by decide)))

/-- `Pre` of a concatenation of literals: fold, then look up. -/
macro "fc_pre_tac" : tactic =>
  `(tactic| ((try simp only [String.reduceAppend]); fc_stem_lit))

/-- Peel a left-associated spelling down to a head literal that has a root. -/
macro "fc_np_stem_tac" : tactic =>
  `(tactic| repeat (first | exact Stem.lit (by fc_stem_lit) | apply Stem.append))

/-- Fold the literal pieces of an unfolded spelling and peel. -/
macro "fc_fold_stem" : tactic =>
  `(tactic| ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
      String.reduceAppend]); fc_np_stem_tac))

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

end Tile.Section4.Round3.R5StarFChain

#print axioms Tile.Section4.Round3.R5StarFChain.Stem.lit
#print axioms Tile.Section4.Round3.R5StarFChain.Stem.not_headIn
#print axioms Tile.Section4.Round3.R5StarFChain.stem_sepStem
