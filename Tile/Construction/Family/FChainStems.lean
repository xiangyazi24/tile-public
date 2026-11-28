/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.ProbeTailChainPrivateClass
import Tile.Construction.Family.AlphabetPresenter
import Tile.Construction.Family.ProbeTailFSourceTransport
import Lean.Elab.Tactic

/-!
# Family `f` against the four private CHAIN heads: the stem predicate and its leaf tactic

`chainHeads` (`Tile.Construction.Family.ProbeTailChainPrivateClass`) are the four private namespaces
of the odd CHAIN script: working reset, periodic return, direct return and the odd seal.  All four
begin with `c43-r1-Q6SE`.  Every face label of the five F components begins with one of six coarse
roots (`fRoots`): `c43-r1-north[`, `c43-r1-guide-`, `c43-r1-edge[`, `c43-r1-reset-`, `c43-r1-shear[`
and the unused excursion literal; each root is prefix-incomparable with every CHAIN head
(`sep_0` .. `sep_5`, literal comparisons).

`Stem ℓ`: `ℓ` begins with a literal separated from every CHAIN head.  This is exactly
`Tile.Construction.Family.ProbeTailFSourceTransport.SepStem chainHeads` (`stem_sepStem`).  The leaf
tactic `fc_stem_lit` closes `Pre "literal"` by looking up a root of the literal in the elaborator
and emitting one decided prefix fact.  The component walks (`Tile.Construction.Family.FChainTrv`,
`…Tdm`, `…Tdn`) follow the structural walks of `Tile.Construction.Family.OwnedFamFTrv`/`Tdm`/`Tdn`
with this predicate.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.FChain

open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.ProbeTailChainPrivateClass (chainHeads)

/-- The private CHAIN heads. -/
abbrev H : List String := chainHeads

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

set_option hygiene false in
/-- Close `Pre "literal"`: find a root that is a prefix of the literal and emit the decided
prefix fact against the separation theorem `sep_k` of that root. -/
macro "fc_stem_lit" : tactic => `(tactic| first
  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_0
      (by decide)
  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_1
      (by decide)
  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_2
      (by decide)
  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_3
      (by decide)
  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_4
      (by decide)
  | exact Tile.Construction.Family.FChain.Pre.intro Tile.Construction.Family.FChain.sep_5
      (by decide))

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

end Tile.Construction.Family.FChain

#print axioms Tile.Construction.Family.FChain.Stem.lit
#print axioms Tile.Construction.Family.FChain.Stem.not_headIn
