/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarFChainStems
import Tile.Section4.Round3.P5TFCombinedTransport
import Tile.Section4.Round3.P5TFSourceLeaves

/-!
# Family `f` against the combined heads, side-tag aware: stems, leaves and the leaf tactic

A copy of `R5StarFProbeStems` with a finer leaf predicate.  `R5StarFProbe.OK` (=
`P5TFSourceExclusion.SourceOK heads`) puts the keyed and mode-tagged F route labels on its
"unframed and not closed" branch, which does not separate them from a side-tagged RACE55 label
such as the terminal seam key `Race55Source.spell (s, .resetTerminal p)` (unframed, not
closed).  Here `OK` keeps, on that branch, that the label is **not side-tagged** (`NotSide`: it
is not `a ++ "#side" ++ k` for any side `k`):

* `suffix_okS`: a suffix of length at least two whose penultimate character is neither `F` (a
  frame tag) nor `e` (the `e` of `#side`) gives the branch, whatever precedes it (the F route
  keys `#TRV…`, `#TDN…`, `#Q6SER-land`, `#LFT1D`, `#LFT1T`);
* `mode_okS`: a label ending in a mode letter `D`/`T` gives the branch (a side tag ends in a
  digit);
* `Stem.ok`: a separated literal prefix, as before.

The component walks (`R5StarFSideTrv`, `…Tdm`, `…Tdn`, `…Dly`, `…Lft`) are those of
`R5StarFProbe*` / `P5TOwnLftSource` with this predicate.

No `sorry`, `axiom` or `native_decide`; no stock or generated table is inspected.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFSide

open Tile.Section4.Round3.OwnedCore

/-- The combined heads. -/
abbrev H : List String := P5TFCombinedTransport.heads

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

/-- `ℓ` is not side-tagged. -/
def NotSide (ℓ : String) : Prop := ∀ (a : String) (k : Fin 4), ℓ ≠ a ++ ("#side" ++ toString k.val)

/-- The side-tag aware F source predicate for the combined heads. -/
abbrev OK (ℓ : String) : Prop :=
  P5TFSourceTransport.SepStem H ℓ ∨ (P5TOwnStrings.Unframed ℓ ∧ NotSide ℓ)

theorem Stem.ok {ℓ : String} (h : Stem ℓ) : OK ℓ := Or.inl h

/-- A key suffix whose penultimate character is neither `F` nor `e` gives the second branch. -/
theorem suffix_okS (a b : String) (hlen : 2 ≤ b.toList.length)
    (hp : P5TOwnStrings.penult b ≠ some 'F')
    (he : P5TOwnStrings.penult b ≠ some 'e') : OK (a ++ b) := by
  right
  constructor
  · intro j hj l hl
    have hh := congrArg P5TOwnStrings.penult hl
    rw [P5TOwnStrings.penult_append a hlen, P5TOwnStrings.penult_label hj] at hh
    exact hp hh
  · intro c k hc
    have hh := congrArg P5TOwnStrings.penult hc
    rw [P5TOwnStrings.penult_append a hlen, P5TOwnStrings.penult_side] at hh
    exact he hh

/-- A label ending in a mode letter gives the second branch. -/
theorem mode_okS (s : String)
    (hm : P5TOwnStrings.lastChar s = some 'D' ∨ P5TOwnStrings.lastChar s = some 'T') :
    OK s := by
  right
  constructor
  · intro j hj l he
    have hh := congrArg P5TOwnStrings.lastChar he
    rw [P5TOwnStrings.lastChar_label hj] at hh
    rcases hm with hm | hm <;> rw [hm] at hh <;>
      fin_cases j <;> simp [P5TOwnStrings.digit] at hh hj
  · intro c k hc
    have hh := congrArg P5TOwnStrings.lastChar hc
    rw [P5TOwnStrings.lastChar_append _ (by fin_cases k <;> decide)] at hh
    rcases hm with hm | hm <;> rw [hm] at hh <;> revert hh <;> fin_cases k <;> decide

open Lean Elab Tactic Meta in
/-- Close `Pre "literal"` by one kernel decision of `Sep literal H`. -/
elab "fs_stem_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Tile.Section4.Round3.R5StarFSide.Pre 1 do
    throwError "fs_stem_lit: the goal is not `Pre _`"
  let arg := t.appArg!
  let .lit (.strVal s) := arg | throwError "fs_stem_lit: not a literal: {arg}"
  evalTactic (← `(tactic| exact Pre.intro (p := $(Syntax.mkStrLit s)) (by decide +kernel)
    (List.prefix_refl _)))

/-- `Pre` of a concatenation of literals: fold, then decide. -/
macro "fs_pre_tac" : tactic =>
  `(tactic| ((try simp only [String.reduceAppend]); fs_stem_lit))

/-- Peel a left-associated spelling down to a head literal separated from the heads. -/
macro "fs_np_stem_tac" : tactic =>
  `(tactic| repeat (first | exact Stem.lit (by fs_stem_lit) | apply Stem.append))

/-- Fold the literal pieces of an unfolded spelling and peel. -/
macro "fs_fold_stem" : tactic =>
  `(tactic| ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
      String.reduceAppend]); fs_np_stem_tac))

/-- `String.intercalate` with a literal first field: the first field leads. -/
theorem intercalate_head (a : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: fs) = a ++ r :=
  R5StarFChain.intercalate_head a fs

/-- Two leading fields. -/
theorem intercalate_head2 (a b : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: b :: fs) = a ++ "," ++ b ++ r :=
  R5StarFChain.intercalate_head2 a b fs

end Tile.Section4.Round3.R5StarFSide

#print axioms Tile.Section4.Round3.R5StarFSide.Stem.lit
#print axioms Tile.Section4.Round3.R5StarFSide.Stem.ok
#print axioms Tile.Section4.Round3.R5StarFSide.suffix_okS
#print axioms Tile.Section4.Round3.R5StarFSide.mode_okS
