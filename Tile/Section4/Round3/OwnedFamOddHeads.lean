/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedFamHeads
import Tile.Section4.Round3.Q6StructuralSpelling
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

namespace Tile.Section4.Round3.OwnedFamOddHeads

open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.OwnedFamHeads
open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralReader
open Tile.Section4.Round3.Q6StructuralSpelling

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

/-- Odd typed station labels. -/
def OddL : Label → Prop
  | .north g => NorthOdd g
  | .downDown _ => True
  | .entryRoute => True
  | .guide p _ _ => p = true
  | .resetStart p _ => p = true
  | .doubleIn p _ _ => p = true
  | .doubleOut p _ _ => p = true
  | .doubleEdge p _ _ _ => p = true
  | .markIn p _ => p = true
  | .markEdge p _ _ => p = true
  | .backwriteIn => True
  | .backwriteEdge _ => True
  | .backwriteResume => True

/-- Unfold the spelling by `dsimp` (the equation lemmas of the spelling functions are too
expensive for `simp`), substitute the state-name root, fold the literal prefix, and peel. -/
macro "odd_tac" hr:ident : tactic =>
  `(tactic| (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
      paritySpell, guidePortSpell, resetKeySpell]
             simp only [$hr:ident, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
             head_tac))

theorem northPort_headIn (g : NorthPort) (h : NorthOdd g) : HeadIn HOdd (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    dsimp only [NorthOdd] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem s
    odd_tac hr
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    dsimp only [NorthOdd] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem c
    odd_tac hr

/-- **Every odd typed Q6SER station label is spelled in the namespace of `HOdd`.** -/
theorem labelSpell_headIn_odd (l : Label) (h : OddL l) : HeadIn HOdd (labelSpell l) := by
  cases l with
  | north g => exact northPort_headIn g h
  | downDown g =>
    dsimp only [labelSpell]
    head_tac
  | entryRoute => exact headIn_of_any (by decide)
  | guide p s port =>
    dsimp only [OddL] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem s
    cases port <;> odd_tac hr
  | resetStart p key =>
    dsimp only [OddL] at h
    subst h
    cases key with
    | complete => exact headIn_of_any (by decide)
    | dormant s =>
      obtain ⟨r, hr⟩ := sourceName_stem s
      odd_tac hr
  | doubleIn p s b | doubleOut p s b | doubleEdge p s b i | markIn p s | markEdge p s i =>
    dsimp only [OddL] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem s
    odd_tac hr
  | backwriteIn => exact headIn_of_any (by decide)
  | backwriteEdge i =>
    dsimp only [labelSpell]
    head_tac
  | backwriteResume => exact headIn_of_any (by decide)

/-- The same through a frozen frame. -/
theorem framed_headIn_odd (j : Fin 4) (l : Label) (h : OddL l) :
    HeadIn HOdd (Tile.Section4.U4.FrozenFrames.label j (labelSpell l)) :=
  (labelSpell_headIn_odd l h).append _

end Tile.Section4.Round3.OwnedFamOddHeads

#print axioms Tile.Section4.Round3.OwnedFamOddHeads.sourceName_stem
#print axioms Tile.Section4.Round3.OwnedFamOddHeads.labelSpell_headIn_odd
