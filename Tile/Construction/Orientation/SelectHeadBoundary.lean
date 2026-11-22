/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.SelectExtras
import Tile.Construction.Orientation.SelectHeadSeparation
import Tile.Construction.Orientation.SelectKeyedTail

/-!
# Exact remaining whole-U* boundary at actual SELECT head outputs

Every actual head-output receiver is an actual odd station receiver or an
actual keyed tailRest-zero constructor. No odd exclusion is assumed, and
this disjunction is not a closed head contact theorem or a certificate.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectHeadBoundary

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Select.Select Tile.Construction.Labels.SelExhaustion
open Tile.Construction.Native.SelectClassifier
open Tile.Construction.Orientation.SelectExtras Tile.Construction.Orientation.SelectKeyedFibre
open Tile.Construction.Orientation.SelectKeyedTail
open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

def keyClass (key : Key) : Fin 4 :=
  ⟨keyCode key, by cases key <;> simp [keyCode]⟩

/-- The four semantic head outputs are precisely their even keyed tail-zero
spellings. Only the four fixed template constructors and frame parameter are
projected, not the station or physical stock. -/
theorem output_spelling (k : Fin 4) (key : Key) :
    Tile.Construction.Family.SelectSpelling.spell k (false, (keyCode key, [])) =
      Tile.Construction.Family.SelectKeyedRoute.spell k false key (.tailEdge 0) := by
  change Tile.Construction.Family.SelectSpelling.spell k (false, ((keyClass key).val, [])) = _
  rw [Tile.Construction.Orientation.SelectHeadSeparation.output_spell k (keyClass key)]
  cases key <;> fin_cases k <;> rfl

theorem output_label (k : Fin 4) (key : Key) :
    outputLabel k key = Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)
      (Tile.Construction.Family.SelectKeyedRoute.spell k false key (.tailEdge 0)) := by
  exact congrArg (Tile.Construction.Frames.Frozen.label
      (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k)) (output_spelling k key)

end Tile.Construction.Orientation.SelectHeadBoundary
