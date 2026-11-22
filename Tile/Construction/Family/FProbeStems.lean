/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.FChainStems
import Tile.Construction.Family.ProbeTailFCombinedTransport
import Tile.Construction.Family.ProbeTailFSourceLeaves

/-!
# Family `f` against the combined PROBE/reset/CHAIN heads: stems and the leaf tactic

`Tile.Construction.Family.ProbeTailFCombinedTransport.heads = HP5 ++ chainHeads` are the query heads
of every closed PROBE station label, PROBE reset port and private CHAIN wire.  The F source
exclusion (`Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK heads`) holds for a label
that begins with a literal prefix-incomparable with every head (`Stem`, the `SepStem` branch) or
that is unframed and not closed (the keyed and mode-tagged route labels,
`Tile.Construction.Family.ProbeTailFSourceLeaves`).

The leaf tactic `fp_stem_lit` closes `Pre "literal"` by one kernel decision of `Sep` of that
literal against the finite head list (the same check as
`Tile.Construction.Family.ProbeTailOwnLftSource.lft_stem_tac`). The component walks
(`Tile.Construction.Family.FProbeTrv`, `…Tdm`, `…Tdn`) follow
`Tile.Construction.Family.FChainTrv`/`Tdm`/`Tdn` with this predicate.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.FProbe

open Tile.Construction.Family.OwnedCore

/-- The combined heads. -/
abbrev H : List String := Tile.Construction.Family.ProbeTailFCombinedTransport.heads

/-- `ℓ` has a literal prefix separated from every combined head. -/
def Pre (ℓ : String) : Prop := ∃ p, Sep p H ∧ p.toList <+: ℓ.toList

theorem Pre.intro {p ℓ : String} (hs : Sep p H) (hp : p.toList <+: ℓ.toList) : Pre ℓ :=
  ⟨p, hs, hp⟩

/-- `ℓ` begins with a literal stem separated from every combined head. -/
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

/-- The F source-exclusion predicate for the combined heads. -/
abbrev OK (ℓ : String) : Prop := Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK H ℓ

theorem Stem.ok {ℓ : String} (h : Stem ℓ) : OK ℓ := Or.inl h

open Lean Elab Tactic Meta in
/-- Close `Pre "literal"` by one kernel decision of `Sep literal H`. -/
elab "fp_stem_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Tile.Construction.Family.FProbe.Pre 1 do
    throwError "fp_stem_lit: the goal is not `Pre _`"
  let arg := t.appArg!
  let .lit (.strVal s) := arg | throwError "fp_stem_lit: not a literal: {arg}"
  evalTactic (← `(tactic| exact Pre.intro (p := $(Syntax.mkStrLit s)) (by decide +kernel)
    (List.prefix_refl _)))

/-- `Pre` of a concatenation of literals: fold, then decide. -/
macro "fp_pre_tac" : tactic =>
  `(tactic| ((try simp only [String.reduceAppend]); fp_stem_lit))

/-- Peel a left-associated spelling down to a head literal separated from the heads. -/
macro "fp_np_stem_tac" : tactic =>
  `(tactic| repeat (first | exact Stem.lit (by fp_stem_lit) | apply Stem.append))

/-- Fold the literal pieces of an unfolded spelling and peel. -/
macro "fp_fold_stem" : tactic =>
  `(tactic| ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
      String.reduceAppend]); fp_np_stem_tac))

/-- Two leading fields. -/
theorem intercalate_head2 (a b : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: b :: fs) = a ++ "," ++ b ++ r :=
  Tile.Construction.Family.FChain.intercalate_head2 a b fs

end Tile.Construction.Family.FProbe

#print axioms Tile.Construction.Family.FProbe.Stem.lit
#print axioms Tile.Construction.Family.FProbe.Stem.ok
