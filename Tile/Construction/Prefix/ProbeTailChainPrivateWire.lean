/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.ProbeTailChainPrivateClass
import Tile.Construction.Prefix.ProbeTailRouteChainWire

/-! Constructor-level coverage of the actual CHAIN wire grammar.
Private labels have one of the four installed ownership heads. The original
completed-Q6 reset entry and the final PROBE launch are explicit exceptions.
Every spelling, including those two boundary labels, is closed. -/
set_option autoImplicit false
namespace Tile.Construction.Prefix.ProbeTailChainPrivateWire
open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)
open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls chainHeads)
open Tile.Construction.Family.ProbeTailOwnStrings
open Tile.Construction.Prefix.EvenSourceLabels (Closed)

private theorem private_head (w : W) (hr : w ≠ .resetEntry) (hl : w ≠ .launch) :
    ChainCls (spellW w) := by
  change HeadIn chainHeads (spellW w)
  cases w with
  | resetEntry => exact False.elim (hr rfl)
  | launch => exact False.elim (hl rfl)
  | rLower first =>
    cases first <;>
      dsimp only [spellW, Tile.Construction.Prefix.WorkingReset.firstLabel,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> p5_head_tac
  | rEdge ph n =>
    dsimp only [spellW, Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]
    p5_head_tac
  | sEdge ph n =>
    dsimp only [spellW, Tile.Construction.Prefix.SealLN.spell,
        Tile.Construction.Prefix.SealLN.oddNamespace]
    p5_head_tac
  | retE n | retM n | retT n =>
    dsimp only [spellW, Tile.Construction.Prefix.Return.spell, Tile.Construction.Prefix.Return.lab]
    p5_head_tac
  | rWestIn | rUpper | rTailFork | rArrive | fromHead | toQ0
  | retFork | retCont | retStop | sFork | sCont | sStop =>
    exact headIn_of_any (by decide)

/-- Every actual CHAIN wire is private, the completed-Q6 input, or the final
PROBE launch. The alternatives retain the exact semantic wire constructors. -/
theorem wire_classification (w : W) :
    ChainCls (spellW w) ∨ w = .resetEntry ∨ w = .launch := by
  by_cases hr : w = .resetEntry
  · exact Or.inr (Or.inl hr)
  by_cases hl : w = .launch
  · exact Or.inr (Or.inr hl)
  exact Or.inl (private_head w hr hl)

/-- Each real wire spelling ends with a closing bracket, irrespective of index. -/
theorem wire_closed (w : W) : Closed (spellW w) := by
  cases w with
  | rEdge ph n =>
    exact Closed.of_append _ (by closed_lit)
  | rLower first => cases first <;> exact Closed.of_append _ (by closed_lit)
  | sEdge ph n => exact Closed.of_append _ (by closed_lit)
  | retE n | retM n | retT n => exact Closed.of_append _ (by closed_lit)
  | _ => unfold Closed; decide

end Tile.Construction.Prefix.ProbeTailChainPrivateWire
#print axioms Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_classification
#print axioms Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed
