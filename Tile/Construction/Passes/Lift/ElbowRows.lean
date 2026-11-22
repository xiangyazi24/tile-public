/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Odd.PaintBoundary
import Tile.Construction.Native.DispDataPB

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ElbowRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Select.Select
open Tile.Construction.Passes.Choice
open Tile.Construction.Odd.PaintBoundary (correctedOddData)

noncomputable section

def sourceData (side : Fin 4) (odd : Bool) : Data :=
  if odd then correctedOddData side else Tile.Construction.Family.Select.evenData side

theorem data_even (side : Fin 4) :
    sourceData side false = Tile.Construction.Family.Select.evenData side := rfl

theorem data_odd (side : Fin 4) :
    sourceData side true = correctedOddData side := rfl

theorem data_odd_stock (side : Fin 4) :
    (sourceData side true).stock =
      (Tile.Construction.Family.Select.oddData side).elbow.stock :=
  Tile.Construction.Odd.PaintBoundary.corrected_stock side

def sourceString (side : Fin 4) (odd : Bool) (t : PTile) :
    PhysicalTile 3 String :=
  GlueLift.liftTile (Tile.Construction.Family.SelectSpelling.spell side)
    (GlueLift.liftTile (fun l => (odd, l)) t)

def render (side : Fin 4) (odd : Bool) (t : PTile) :
    PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (sourceString side odd t)

theorem sourceString_mem (side : Fin 4) (odd : Bool) (t : PTile)
    (ht : t ∈ (sourceData side odd).stock) :
    sourceString side odd t ∈
      (Tile.Construction.Family.Select.stationStringFamily side).stock := by
  have hp : GlueLift.liftTile (fun l => (odd, l)) t ∈
      (Tile.Construction.Passes.Cbp.Elbow.cbp side).stock := by
    rw [Tile.Construction.Family.Select.cbp_data,
        Tile.Construction.Passes.Cbp.Elbow.stock_cbpFamily]
    cases odd with
    | false =>
        exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_image.mpr ⟨t, ht, rfl⟩))
    | true =>
        exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_image.mpr ⟨t, ht, rfl⟩))
  rw [Tile.Construction.Family.Select.stationStringFamily,
      Tile.Construction.Family.Family.stock_lift]
  exact Finset.mem_image.mpr ⟨_, hp, rfl⟩

end

end Tile.Construction.Passes.Lift.ElbowRows

#print axioms Tile.Construction.Passes.Lift.ElbowRows.data_odd_stock
