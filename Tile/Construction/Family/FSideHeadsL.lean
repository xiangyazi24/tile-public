/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.FSideStems
import Tile.Construction.Family.FProbeHeadsL

/-!
# The combined PROBE/reset/CHAIN heads as character lists

`HL` is the list of the 57 heads `Tile.Construction.Family.ProbeTailFCombinedTransport.heads`
written as character lists; it is `Tile.Construction.Family.FProbe.HL`, and `H_toList` is the PROBE
copy's check against the string heads.  A literal stem is then separated from the heads by a
comparison of character lists (`sep_of_list`), which decodes only the stem.  The leaf tactic
`fsl_stem_lit` closes `Pre "literal"` this way (the pattern of `OwnedFamFHeadsL`).

No `sorry`, `axiom` or `native_decide`.
-/

/-! Copy of `Tile.Construction.Family.FProbeHeadsL` with the side-tag aware leaf predicate
`Tile.Construction.Family.FSide.OK` (`Tile.Construction.Family.FSideStems`): keyed suffixes use
`suffix_okS`, mode suffixes `mode_okS`. -/

set_option autoImplicit false

namespace Tile.Construction.Family.FSide

open Tile.Construction.Family.OwnedCore

/-- The combined heads as character lists (the same list as
`Tile.Construction.Family.FProbe.HL`). -/
def HL : List (List Char) := Tile.Construction.Family.FProbe.HL

/-- The character-list heads, from the PROBE copy's check
(`Tile.Construction.Family.FProbe.H_toList`): both modules read the same head list
`Tile.Construction.Family.ProbeTailFCombinedTransport.heads`. -/
theorem H_toList : H.map String.toList = HL := Tile.Construction.Family.FProbe.H_toList

/-- Prefix-incomparability with every head, on character lists. -/
def SepL (a : List Char) (L : List (List Char)) : Prop :=
  ∀ h ∈ L, ¬ a <+: h ∧ ¬ h <+: a

instance (a : List Char) (L : List (List Char)) : Decidable (SepL a L) := by
  unfold SepL; infer_instance

/-- Separation of a stem from the heads, read on character lists. -/
theorem sep_of_list {p : String} {a : List Char} (hp : p.toList = a) (hs : SepL a HL) :
    Sep p H := by
  intro h hh
  have hm : h.toList ∈ HL := by
    rw [← H_toList]
    exact List.mem_map_of_mem hh
  rw [hp]
  exact hs _ hm

open Lean Elab Tactic Meta in
/-- Close `Pre "literal"`: the literal is written out as a character list in the elaborator,
its decoding is checked by the kernel, and the comparison with `HL` is decided. -/
elab "fsl_stem_lit" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Tile.Construction.Family.FSide.Pre 1 do
    throwError "fsl_stem_lit: the goal is not `Pre _`"
  let arg := t.appArg!
  let .lit (.strVal s) := arg | throwError "fsl_stem_lit: not a literal: {arg}"
  let cs : Array (TSyntax `term) := s.toList.toArray.map fun c => ⟨Syntax.mkCharLit c⟩
  evalTactic (← `(tactic| exact Pre.intro (p := $(Syntax.mkStrLit s))
    (sep_of_list (a := [$cs,*]) (by decide +kernel) (by decide +kernel))
    (List.prefix_refl _)))

/-- `Pre` of a concatenation of literals: fold, then decide on character lists. -/
macro "fsl_pre_tac" : tactic =>
  `(tactic| ((try simp only [String.reduceAppend]); fsl_stem_lit))

end Tile.Construction.Family.FSide

#print axioms Tile.Construction.Family.FSide.H_toList
#print axioms Tile.Construction.Family.FSide.sep_of_list
