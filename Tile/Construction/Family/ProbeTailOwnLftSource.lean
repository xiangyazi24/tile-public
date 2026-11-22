/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.ApexSeamF0GuideFree
import Tile.Construction.Family.ProbeTailFSourceLeaves
import Tile.Construction.Family.ProbeTailFCombinedTransport
import Tile.Construction.FrameZero.ProbeTailOwnClass
import Tile.Construction.Family.OwnedCore

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.ProbeTailOwnLftSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Passes.Lift.Lft1Control
open Tile.Construction.Passes.Lift.Lft1Spelling
open Tile.Construction.Passes.Lift.Lft1Reader
open Tile.Construction.Passes.Lift.Lft1Store
open Tile.Construction.Passes.Lift.Lft1Return
open Tile.Construction.Passes.Lift.Lft1Guide
open Tile.Construction.Passes.Lift.Lft1Station
open Tile.Construction.Passes.Lift.Lft1Route
open Tile.Construction.Passes.Lift.Lft1Shear

private abbrev H : List String := Tile.Construction.Family.ProbeTailFCombinedTransport.heads

private abbrev PStem (s : String) : Prop :=
  Tile.Construction.Family.ProbeTailFSourceTransport.SepStem H s

private abbrev Mixed (s : String) : Prop :=
  Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK H s

private theorem stem_lit {s : String}
    (h : Tile.Construction.Family.OwnedCore.Sep s H) : PStem s :=
  ⟨s, "", h, String.append_empty.symm⟩

private theorem stem_append {s : String} (h : PStem s) (x : String) :
    PStem (s ++ x) := by
  obtain ⟨pre, rest, hp, rfl⟩ := h
  exact ⟨pre, rest ++ x, hp, String.append_assoc ..⟩

private theorem stem_mixed {s : String} (h : PStem s) : Mixed s :=
  Or.inl h

/-- The heads `H` as character lists, written out once.  A closed stem is then checked against
these lists, so the kernel decodes only the stem's own literal, not every head string again
for every stem. -/
private def HL : List (List Char) :=
  [['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
      '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B',
      'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'n', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'b', 'i', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'c', 'p', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'b', 'r', 'a', 'n', 'c', 'h', '[', 'o', ',', 'o', ':',
       'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'q', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B',
       'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'd', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B',
       'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 's', 'a', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'o', ',', 'o', ':', 'k',
       'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'n', 'p', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'o', ',',
       'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'o',
       ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'o', 'd', 'd', '-', 'r', 'e', 'p', 'a', 'i', 'r', '[',
       'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'o', ',', 'o', ':',
       'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B',
       'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'o', ',', 'P',
       'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'o',
       ',', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'o',
       ',', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[',
       'o', ',', 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e', ']'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[',
       'o', ',', 't', 'e', 'r', 'm', 'i', 'n', 'a', 'l', ']'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[',
       'o', ',', 'd', 'o', 'r', 'm', 'a', 'n', 't', '-', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'n', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'b', 'i', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'c', 'p', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'b', 'r', 'a', 'n', 'c', 'h', '[', 'e', ',', 'e', ':',
       'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'q', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B',
       'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'd', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B',
       'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 's', 'a', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k',
       'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O',
       'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',',
       'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e',
       ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'o', 'd', 'd', '-', 'r', 'e', 'p', 'a', 'i', 'r', '[',
       'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'a', 's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':',
       'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
       '7', '[', 'b', 'r', 'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B',
       'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'e', ',', 'P',
       'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e',
       ',', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'e',
       ',', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[',
       'e', ',', 'c', 'o', 'n', 't', 'i', 'n', 'u', 'e', ']'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[',
       'e', ',', 't', 'e', 'r', 'm', 'i', 'n', 'a', 'l', ']'],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[',
       'e', ',', 'd', 'o', 'r', 'm', 'a', 'n', 't', '-', 'P', 'R', 'O', 'B', 'E', '6', '.'],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'l', 'o', 'w', 'e', 'r', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'w', 'e', 's', 't', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'h', 'e', 'a', 'd', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'b', 'r', 'i', 'd', 'g', 'e', ','],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 't', 'a', 'i', 'l', '-', 'f',
       'o', 'r', 'k', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'l', 'o', 'w', 'e', 'r', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'w', 'e', 's', 't', '-', 'i',
       'n', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'a', 'r', 'r', 'i', 'v', 'e',
       '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'u', 'p', 'p', 'e', 'r', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'r', '2', '-', 'p', 'o', 'r', 't', '[', ']'],
   ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'w', 'o', 'r', 'k', 'i', 'n',
       'g', '-', 'r', 'e', 's', 'e', 't', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'p', 'e', 'r', 'i', 'o', 'd',
       'i', 'c', '-', 'r', 'e', 't', 'u', 'r', 'n', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'i', 'r', 'e', 'c', 't',
       '-', 'r', 'e', 't', 'u', 'r', 'n', '['],
   ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'o', 'd', 'd', '[']]

private theorem HL_eq : H.map String.toList = HL := by decide +kernel

/-- `Sep` against `H` from the character-list form of the heads. -/
private theorem sep_of_HL {s : String}
    (h : ∀ c ∈ HL, ¬ s.toList <+: c ∧ ¬ c <+: s.toList) :
        Tile.Construction.Family.OwnedCore.Sep s H := by
  intro hd hm
  apply h
  rw [← HL_eq]
  exact List.mem_map_of_mem hm

open Lean Elab Tactic in
/-- Guard literal `decide` calls: no state, route, role, or table variable may remain. -/
elab "lft_closed_goal" : tactic => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.hasFVar || t.hasExprMVar then
    throwError "lft_closed_goal: the goal is not closed"

/-- Peel a left-associated spelling to a closed literal prefix and compare only that prefix
with the finite list `HProbe`. -/
macro "lft_stem_tac" : tactic =>
  `(tactic| repeat (first
      | (lft_closed_goal; exact stem_lit (sep_of_HL (by decide +kernel)))
      | apply stem_append))



/-- The source-name root is structural; this is not an enumeration of the 161 states. -/
theorem lft_stateName_head (s : Tile.Construction.Passes.Lift.Lft1Control.State) :
    ∃ r, Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s = "LFT1." ++ r := by
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  cases Tile.Construction.Passes.Lift.Lft1Control.stateName s with
  | q c =>
      exact ⟨"q" ++ toString c, by
        rw [← String.append_assoc]
        exact congrArg (· ++ toString c) (by decide)⟩
  | header => exact ⟨"H", by decide⟩
  | final k =>
      exact ⟨"END." ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k, by
        rw [← String.append_assoc]
        exact congrArg (· ++ Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey k)
            (by decide)⟩

/-! ## LIFT_1 source spellings -/

/-- Every north17 label separates from `HProbe`: at the shared role/parity prefix the source
state root is `LFT1.`, whereas every matching PROBE head has root `PROBE6.`. -/
private theorem northPort_stem (g : NorthPort) : PStem (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
      obtain ⟨r, hr⟩ := lft_stateName_head s
      cases p <;>
        (dsimp only [northPortSpell, northBase,
          Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
         simp only [hr, ← String.append_assoc, String.reduceAppend]
         lft_stem_tac)
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
      | returnPath tr e | bridge tr e o =>
      obtain ⟨p, current, readBit, writtenBit, next⟩ := tr
      obtain ⟨r, hr⟩ := lft_stateName_head current
      cases p <;>
        (dsimp only [northPortSpell, northBase, transitionTuple,
          Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
         simp only [hr, ← String.append_assoc, String.reduceAppend]
         lft_stem_tac)

private theorem guidePort_stem (p : Parity) (q : State) (g : GuidePort) :
    PStem (guidePortSpell p q g) := by
  obtain ⟨r, hr⟩ := lft_stateName_head q
  cases g <;> cases p <;>
    (dsimp only [guidePortSpell, paritySpell]
     simp only [hr, ← String.append_assoc, String.reduceAppend]
     lft_stem_tac)

/-- The four reset-token forms are `LFT1D`, `LFT1T`, `dormant-bad`, or
`dormant-LFT1.…`; all separate from the corresponding PROBE reset heads. -/
private theorem resetStartSpell_stem (p : Parity) (q : State) :
    PStem (resetStartSpell p q) := by
  obtain ⟨r, hr⟩ := lft_stateName_head q
  cases p <;>
    (dsimp only [resetStartSpell, paritySpell]
     simp only [← String.append_assoc, String.reduceAppend]
     apply stem_append
     dsimp only [resetTokenSpell]
     split <;> (try rw [hr]) <;>
       simp only [← String.append_assoc, String.reduceAppend] <;>
       lft_stem_tac)

private theorem resetStart_stem (p : Parity) (k : RouteKey) :
    PStem (resetStart p k) := by
  cases p <;> cases k <;>
    (dsimp only [resetStart, routeKeyName, paritySpell]
     simp only [← String.append_assoc, String.reduceAppend]
     lft_stem_tac)

/-- The complete source key is a nonclosed, unframed suffix, regardless
    of the possibly colliding reset/edge prefix or the parameter fields. -/
private theorem keyed_source (k : RouteKey) (base : String) :
    Mixed (keyed k base) := by
  cases k with
  | D =>
      simpa only [keyed, routeKeyName, String.append_assoc,
        String.reduceAppend] using
        (Tile.Construction.Family.ProbeTailFSourceLeaves.suffix_sourceOK H base "#LFT1D"
          (by decide) (by decide) (by decide))
  | T =>
      simpa only [keyed, routeKeyName, String.append_assoc,
        String.reduceAppend] using
        (Tile.Construction.Family.ProbeTailFSourceLeaves.suffix_sourceOK H base "#LFT1T"
          (by decide) (by decide) (by decide))

/-- No unfolding of fields or intercalation is required. -/
private theorem routeLabel_source (k : RouteKey)
    (family : String) (fields : List String) :
    Mixed (routeLabel k family fields) := by
  unfold routeLabel
  exact keyed_source k _

private theorem tailEdge_source (p : Parity) (k : RouteKey) (i : Nat) :
    Mixed (tailEdge p k i) := routeLabel_source k _ _

private theorem tailFork_source (p : Parity) (k : RouteKey) :
    Mixed (tailFork p k) := routeLabel_source k _ _

private theorem lowerStart_source (p : Parity) (k : RouteKey) (first : Bool) :
    Mixed (lowerStart p k first) := routeLabel_source k _ _

private theorem lowerEdge_source (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) :
    Mixed (lowerEdge p k first i) := routeLabel_source k _ _

private theorem westIn_source (p : Parity) (k : RouteKey) :
    Mixed (westIn p k) := routeLabel_source k _ _

private theorem westEdge_source (p : Parity) (k : RouteKey) (i : Nat) :
    Mixed (westEdge p k i) := routeLabel_source k _ _

private theorem westArrive_source (p : Parity) (k : RouteKey) :
    Mixed (westArrive p k) := routeLabel_source k _ _

private theorem upperStart_source (p : Parity) (k : RouteKey) :
    Mixed (upperStart p k) := routeLabel_source k _ _

private theorem headEdge_source (p : Parity) (k : RouteKey) (i : Nat) :
    Mixed (headEdge p k i) := routeLabel_source k _ _

/-- The LIFT_1 route launch is an LFT.2 native root and therefore uses the prefix branch. -/
private theorem route_nextLaunch_stem (p : Parity) (k : RouteKey) :
    PStem (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]
  generalize p.flip = q
  cases q <;>
    (dsimp only [paritySpell]
     simp only [← String.append_assoc, String.reduceAppend]
     lft_stem_tac)

private theorem shearLabel_stem (g : String) (k : Nat) :
    PStem (shearLabel g k) := by
  dsimp only [shearLabel]
  try simp only [← String.append_assoc, String.reduceAppend]
  lft_stem_tac

/-! ## Generic tile/list/shear traversal -/

private def TileIn (P : String → Prop) (t : PhysicalTile 3 String) : Prop :=
  ∀ e l, t e = some l → P l

private def AllIn (P : String → Prop) (xs : List Move) : Prop :=
  ∀ x ∈ xs, TileIn P x.2

section Generic

variable {P : String → Prop}

private theorem allIn_nil : AllIn P [] := by simp [AllIn]

private theorem allIn_cons {x : Move} {xs : List Move} :
    AllIn P (x :: xs) ↔ TileIn P x.2 ∧ AllIn P xs := by
  simp [AllIn]

private theorem allIn_append {xs ys : List Move} :
    AllIn P (xs ++ ys) ↔ AllIn P xs ∧ AllIn P ys := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

private theorem allIn_map {α : Type} (f : α → Move) (xs : List α) :
    AllIn P (xs.map f) ↔ ∀ a ∈ xs, TileIn P (f a).2 := by
  simp [AllIn]

private theorem allIn_flatMap {α : Type} (f : α → List Move) (xs : List α) :
    AllIn P (xs.flatMap f) ↔ ∀ a ∈ xs, AllIn P (f a) := by
  simp only [AllIn, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩,
    fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

private theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String)
    (d₂ : Direction 3) (g₂ : String) (h₁ : P g₁) (h₂ : P g₂) :
    TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

private theorem tileIn_setFace (t : PhysicalTile 3 String) (d : Direction 3)
    (g : Option String) (ht : TileIn P t)
    (hg : ∀ l, g = some l → P l) : TileIn P (setFace t d g) := by
  intro e l h
  simp only [setFace] at h
  split_ifs at h
  · exact hg l h
  · exact ht e l h

variable (hsh : ∀ g k, P (shearLabel g k))
include hsh

private theorem tileIn_bridgeTile (g : String) (up : Bool) (k : Fin 7) :
    TileIn P (bridgeTile g up k) := by
  intro e l h
  simp only [bridgeTile] at h
  split_ifs at h <;> cases h <;> exact hsh _ _

private theorem allIn_bridgeMoves (a b : Move) (g : String) (up : Bool) :
    AllIn P (bridgeMoves a b g up) := by
  simp only [bridgeMoves, allIn_map]
  intro k _
  exact tileIn_bridgeTile hsh g up k

private theorem tileIn_beforeBridge (a : Move) (g : String) (up : Bool)
    (ha : TileIn P a.2) : TileIn P (beforeBridge a g up).2 :=
  tileIn_setFace _ _ _ ha (by rintro l ⟨⟩; exact hsh _ _)

private theorem tileIn_afterBridge (b : Move) (g : String) (up : Bool)
    (hb : TileIn P b.2) : TileIn P (afterBridge b g up).2 :=
  tileIn_setFace _ _ _ (tileIn_setFace _ _ _ hb (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hsh _ _)

private theorem allIn_shearGo (oldPrev shiftedPrev : Move) (xs : List Move)
    (hprev : TileIn P shiftedPrev.2) (hxs : AllIn P xs) :
    AllIn P (shearGo oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGo, AllIn] using hprev
  | cons cur rest ih =>
      rw [allIn_cons] at hxs
      have hnext : TileIn P (shifted cur).2 := hxs.1
      simp only [shearGo]
      split
      · rw [allIn_append, allIn_cons]
        exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev,
          allIn_bridgeMoves hsh _ _ _ _⟩,
          ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
      · split
        · rw [allIn_append, allIn_cons]
          exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev,
            allIn_bridgeMoves hsh _ _ _ _⟩,
            ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
        · rw [allIn_cons]
          exact ⟨hprev, ih _ _ hnext hxs.2⟩

private theorem allIn_shearMoves (xs : List Move) (hxs : AllIn P xs) :
    AllIn P (shearMoves xs) := by
  cases xs with
  | nil => exact allIn_nil
  | cons first rest =>
      rw [allIn_cons] at hxs
      exact allIn_shearGo hsh _ _ _ hxs.1 hxs.2

end Generic

/-! ## LIFT_1 station traversal -/

macro "lft_north2_tac" : tactic =>
  `(tactic| exact tileIn_tile2 _ _ _ _ (northPort_stem _) (northPort_stem _))

private theorem tileIn_readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    TileIn PStem (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_stem _

private theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn PStem (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

private theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn PStem (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | exact tileIn_tile2 _ _ _ _ (northPort_stem _) (northPort_stem _)
      | (intro i _; exact tileIn_tile2 _ _ _ _ (northPort_stem _) (northPort_stem _))

private theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileIn PStem t) :
    TileIn PStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_stem _
  · cases h; exact northPort_stem _
  · exact ht e l h

private theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn PStem (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn PStem t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; lft_north2_tac,
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

private theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn PStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_stem _

private theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn PStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_stem _
  · cases h; exact northPort_stem _
  · exact tileIn_returnTile p s b i e l h

private theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileIn PStem t) :
    TileIn PStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_stem _ _ _) | exact ht e l h

private theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn PStem (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; lft_north2_tac, allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by lft_north2_tac)

private theorem tileIn_guideTile (p : Parity) (q : State) (i : Fin 63) :
    TileIn PStem (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_stem _ _ _

private theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn PStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_stem _ _ _
  · cases h; exact northPort_stem _
  · cases h; exact resetStartSpell_stem _ _

private theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn PStem (stationPiece p s b) := by
  simp only [stationPiece, nativeStationPiece, allIn_append, allIn_cons, allIn_nil,
    and_true]
  refine ⟨⟨⟨⟨allIn_readerPiece p s b, allIn_nativeStorePiece p s b⟩,
    allIn_nativeReturnPiece p s b⟩, ?_⟩, tileIn_forkTile p s b⟩
  simp only [guidePiece, allIn_map]
  intro i _
  exact tileIn_guideTile p _ i

/-! ## LIFT_1 keyed-route traversal -/

private theorem tileIn_serialTile {P : String → Prop}
    (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String)
    (finalPort : Option (Direction 3 × String)) (i : Fin xs.length)
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    TileIn P (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hof
      split at h
      · cases h
        split at hof
        · cases hof; exact hedge _
        · exact hfinal _ _ hof
      · cases h
    · cases h

private theorem allIn_serialPiece {P : String → Prop}
    (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
        (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String)
    (finalPort : Option (Direction 3 × String))
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    AllIn P (serialPiece xs producer incoming edge finalPort) := by
  simp only [serialPiece, allIn_map]
  intro i _
  exact tileIn_serialTile xs producer incoming edge finalPort i hin hedge hfinal

private theorem allIn_routePieceN (p : Parity) (k : RouteKey) (n : Nat) :
    AllIn Mixed (routePieceN p k n) := by
  simp only [routePieceN, allIn_append, allIn_cons, allIn_nil, and_true,
    allIn_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply allIn_serialPiece
    · exact stem_mixed (resetStart_stem p k)
    · exact tailEdge_source p k
    · intro d g hdg; cases hdg; exact tailFork_source p k
  · intro e l h
    simp only [tailForkTile] at h
    split_ifs at h <;> cases h
    · exact tailFork_source p k
    · exact lowerStart_source p k true
    · exact upperStart_source p k
  · intro i _
    simp only [segmentPiece, allIn_append, allIn_cons, allIn_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply allIn_serialPiece
      · exact lowerStart_source p k _
      · exact lowerEdge_source p k _
      · intro d g hdg; cases hdg; exact westIn_source p k
    · simp only [westPiece, allIn_map]
      intro w _ e l h
      have hin : Mixed
          (if w.val = 0 then westIn p k else westEdge p k (w.val - 1)) := by
        split
        · exact westIn_source p k
        · exact westEdge_source p k _
      have hout : Mixed
          (if _h : w.val + 1 < 30 then westEdge p k w.val else westArrive p k) := by
        split
        · exact westEdge_source p k _
        · exact westArrive_source p k
      unfold westTile at h
      dsimp only at h
      split at h
      · cases h; exact hin
      · split at h
        · cases h; exact hout
        · cases h
    · intro e l h
      simp only [middleForkTile] at h
      split_ifs at h <;> cases h
      · exact westArrive_source p k
      · exact lowerStart_source p k false
      · exact upperStart_source p k
  · apply allIn_serialPiece
    · exact upperStart_source p k
    · exact headEdge_source p k
    · intro d g hdg; cases hdg; exact stem_mixed (route_nextLaunch_stem p k)

/-! ## Copy passes: use only the whole-word mode suffix, except the restored launch -/

private theorem mode_last (x : String) (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
    Tile.Construction.Family.ProbeTailOwnStrings.lastChar
        (Tile.Construction.Passes.Lift.CopyFamily.modeSpell mu x) =
      some (if mu then 'T' else 'D') := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.modeSpell
      Tile.Construction.Passes.Lift.CopyFamily.modeName
  rw [Tile.Construction.Family.ProbeTailOwnStrings.lastChar_append _ (by cases mu <;> decide)]
  cases mu <;> decide

private theorem mode_mixed (x : String) (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
    Mixed (Tile.Construction.Passes.Lift.CopyFamily.modeSpell mu x) := by
  apply Tile.Construction.Family.ProbeTailFSourceLeaves.mode_sourceOK H _
  cases mu with
  | false => exact Or.inl (by simpa using mode_last x false)
  | true => exact Or.inr (by simpa using mode_last x true)

private theorem copySpell_mixed (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (l : String) :
    Mixed (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu l) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.copySpell
  exact mode_mixed _ mu

private theorem tileIn_copyTile (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (t : PhysicalTile 3 String) :
    TileIn Mixed (Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu t) := by
  intro e l h
  unfold Tile.Construction.Passes.Lift.CopyFamily.copyTile at h
  obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact copySpell_mixed j mu a

private theorem allIn_copyMap (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (xs : List Move) :
    AllIn Mixed (xs.map fun (q, t) => (q, Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu
                                        t)) := by
  rw [allIn_map]
  rintro ⟨q, t⟩ _
  exact tileIn_copyTile j mu t

private theorem allIn_setLastLaunch {P : String → Prop} (xs : List Move)
    (launch : String) (hxs : AllIn P xs) (hl : P launch) :
    AllIn P (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch xs launch) := by
  induction xs with
  | nil => exact allIn_nil
  | cons a rest ih =>
      rw [allIn_cons] at hxs
      cases rest with
      | nil =>
          simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
          exact allIn_cons.mpr
            ⟨tileIn_setFace _ _ _ hxs.1 (by rintro l ⟨⟩; exact hl), allIn_nil⟩
      | cons b tail =>
          simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
          exact allIn_cons.mpr ⟨hxs.1, ih hxs.2⟩

/-- The restored LFT.3 launch is a native TRV north17 label. Only this one launch uses the
prefix branch; no TRV family traversal is assumed. -/
private theorem trvLaunch_stem (p : Parity)
    (mu : Tile.Construction.Travel.TrvKey.Mode) :
    PStem (Tile.Construction.Travel.TrvRoute.trvLaunch p mu) := by
  obtain ⟨r, hr⟩ :=
    Tile.Construction.Family.ApexSeamF0GuideFree.trv_stateName_head
      (Tile.Construction.Travel.TrvControl.initial mu)
  cases p <;>
    (dsimp only [Tile.Construction.Travel.TrvRoute.trvLaunch,
      Tile.Construction.Travel.TrvSpelling.northPortSpell,
          Tile.Construction.Travel.TrvSpelling.northBase,
      Tile.Construction.Travel.TrvSpelling.sourceStateName,
          Tile.Construction.Travel.TrvSpelling.paritySpell]
     simp only [hr, ← String.append_assoc, String.reduceAppend]
     lft_stem_tac)

private theorem copy_nextLaunch_mixed (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
        Mixed (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · exact mode_mixed _ mu
  · exact Or.inl (trvLaunch_stem p.flip (if mu then .T else .D))

private theorem allIn_copyOrderedPass (p : Parity)
    (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool) :
    AllIn Mixed (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j mu bits) := by
  simp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass, allIn_append, allIn_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, i⟩ _
    have hc : AllIn Mixed (Tile.Construction.Passes.Lift.CopyFamily.copyStationPiece p j mu b) :=
      allIn_copyMap j mu _
    rw [allIn_map]
    rintro ⟨q, t⟩ hmem
    exact hc (q, t) hmem
  · exact allIn_setLastLaunch _ _ (allIn_copyMap j mu _)
      (copy_nextLaunch_mixed p j mu)

/-! ## Exact producer interface -/

/-- **LIFT source exclusion for the P5 WorldShape bridge.** Every present face of the actual
R5 LFT source family meets the exact combined PROBE/reset/CHAIN source grammar.
Native keyed route faces and copied faces use the mixed nonclosed branch; the
LFT1 station and restored TRV launch use separated literal prefixes. -/
theorem lft_source_exclusion :
    Tile.Construction.Passes.Lift.CopyFamily.lftFamily.FaceLabelsIn
      (fun _ s => Tile.Construction.Family.ProbeTailFSourceExclusion.SourceOK
        Tile.Construction.Family.ProbeTailFCombinedTransport.heads s) := by
  rintro ((⟨⟨p, s, b⟩, i⟩ | ⟨⟨p, k, n0⟩, i⟩) |
      ⟨⟨p, j, mu, n0, u, v⟩, i⟩) e l h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      shearedStationFamily] at h
    exact Or.inl (allIn_shearMoves shearLabel_stem _ (allIn_stationPiece p s b) _
      (List.getElem_mem i.isLt) e l h)
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      Sum.elim_inr, shearedRouteFamily] at h
    exact allIn_shearMoves
      (fun g k => stem_mixed (shearLabel_stem g k)) _ (allIn_routePieceN p k _) _
      (List.getElem_mem i.isLt) e l h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.union, Sum.elim_inr,
      Tile.Construction.Passes.Lift.CopyFamily.copyFamily] at h
    rw [List.getD_eq_getElem _ _ i.isLt] at h
    exact allIn_shearMoves
      (fun g k => show Mixed (shearLabel g k) from stem_mixed (shearLabel_stem g k)) _
      (allIn_copyOrderedPass p j mu _) _ (List.getElem_mem i.isLt) e l h

end Tile.Construction.Family.ProbeTailOwnLftSource

#print axioms Tile.Construction.Family.ProbeTailOwnLftSource.lft_source_exclusion
