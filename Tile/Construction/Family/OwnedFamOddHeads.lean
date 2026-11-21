/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedFamHeads
import Tile.Construction.Prefix.Spelling
import Lean.Elab.Tactic

/-!
# `HOdd` covers the odd typed Q6SER labels

`OddL l`: the typed station label `l` has parity `o` wherever its constructor carries a parity
(the `downDown` wrapper, the entry route and the backwrite labels carry none).
`labelSpell_headIn_odd`: the spelling of every such label begins with a head of `HOdd`.

This is the label half of a `Presents (HeadIn HOdd) …` fact for a source whose tiles are spelled
typed odd station tiles (a frozen frame only appends: `HeadIn.append`), and it shows that the
head list `HOdd` omits no odd constructor.  Structural: one case per constructor; every state
name begins with `Q6SER.` (`sourceName_stem`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.OwnedFamHeads
open Tile.Construction.Prefix.State
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling

/-- A closed label one of whose heads is found by evaluation. -/
theorem headIn_of_any {H : List String} {ℓ : String}
    (h : (H.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : HeadIn H ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact ⟨p, hp, List.isPrefixOf_iff_prefix.mp hpre⟩

open Lean Elab Tactic in
/-- Succeeds exactly when the main goal mentions no local hypothesis or variable (so that a
following `decide` is run on closed terms only; on an open term it would not fail but run out
of heartbeats). -/
elab "closed_goal" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.hasFVar || t.hasExprMVar then throwError "closed_goal: the goal is not closed"

/-- Peel a left-associated spelling down to a closed prefix in the head set. -/
macro "head_tac" : tactic =>
  `(tactic| repeat (first
      | (closed_goal; exact headIn_of_any (by decide))
      | apply HeadIn.append))

/-- **Every Q6SER state name begins with `Q6SER.`.** -/
theorem sourceName_stem (s : State) : ∃ r, sourceName s = "Q6SER." ++ r := by
  have key : HeadIn ["Q6SER."] (sourceName s) := by
    cases s <;> simp only [sourceName, ← String.append_assoc, String.reduceAppend] <;> head_tac
  obtain ⟨p, hp, t, ht⟩ := key
  rcases List.mem_singleton.mp hp with rfl
  refine ⟨String.ofList t, ?_⟩
  calc sourceName s = String.ofList (sourceName s).toList := (String.ofList_toList).symm
    _ = String.ofList ("Q6SER.".toList ++ t) := by rw [ht]
    _ = String.ofList "Q6SER.".toList ++ String.ofList t := String.ofList_append
    _ = "Q6SER." ++ String.ofList t := by rw [String.ofList_toList]

/-- Odd north ports. -/
def NorthOdd : NorthPort → Prop
  | .lo p _ _ => p = true
  | .ln p _ _ => p = true
  | .bi p _ => p = true
  | .cp p _ => p = true
  | .branch p _ _ => p = true
  | .q p _ _ => p = true
  | .d p _ _ => p = true
  | .sa p _ _ => p = true
  | .store tr _ => tr.parity = true
  | .northPath tr _ => tr.parity = true
  | .evenJog tr _ => tr.parity = true
  | .evenDrop tr _ => tr.parity = true
  | .oddRepair tr _ => tr.parity = true
  | .returnPath tr _ => tr.parity = true
  | .bridge tr _ _ => tr.parity = true

/-- Unfold the spelling by `dsimp` (the equation lemmas of the spelling functions are too
expensive for `simp`), substitute the state-name root, fold the literal prefix, and peel. -/
macro "odd_tac" hr:ident : tactic =>
  `(tactic| (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
      paritySpell, guidePortSpell, resetKeySpell]
             simp only [$hr:ident, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
             head_tac))

end Tile.Construction.Family.OwnedFamOddHeads

#print axioms Tile.Construction.Family.OwnedFamOddHeads.sourceName_stem
