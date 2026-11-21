/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Align.Chain
public import Tile.Construction.Family.AlphabetPresenter

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Dispatch.PresenterChainA

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Labels.Inventory (r5Inventory)
open Tile.Construction.Seed.RootedNative
  (CBPCodebookNamespaced seedClosure)
open Tile.Construction.Family.AlphabetPresenter
  (cbp_noZFace fup_noZFace fan_noZFace)

noncomputable section

/-! Source renderings. None of these definitions enumerates an alphabet. -/

def cbpStationTile (side : Fin 4)
    (i : (Tile.Construction.Family.Select.stationStringFamily side).Index) :
    PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    ((Tile.Construction.Family.Select.stationStringFamily side).gen i)

def cbpKeyTile (side : Fin 4)
    (i : Tile.Construction.Family.SelectKeyedRoute.Index) :
    PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (Tile.Construction.Family.SelectKeyedRoute.sourceTile side i)

def fupRender (side : Fin 4)
    (t : PhysicalTile 3
      Tile.Construction.Passes.Fup.PieceGenerated.Label) :
    PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Fup.String.outerFrame side)
    (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side) t)

theorem cbpStationTile_mem (side : Fin 4)
    (i : (Tile.Construction.Family.Select.stationStringFamily side).Index) :
    cbpStationTile side i ∈
      (r5Inventory.family (.cbp side)).stock := by
  change cbpStationTile side i ∈
    (Tile.Construction.Family.Select.physicalFamily side).stock
  exact Tile.Construction.Family.Family.mem_stock.mpr ⟨Sum.inl i, rfl⟩

theorem cbpKeyTile_mem (side : Fin 4)
    (i : Tile.Construction.Family.SelectKeyedRoute.Index) :
    cbpKeyTile side i ∈
      (r5Inventory.family (.cbp side)).stock := by
  change cbpKeyTile side i ∈
    (Tile.Construction.Family.Select.physicalFamily side).stock
  exact Tile.Construction.Family.Family.mem_stock.mpr ⟨Sum.inr i, rfl⟩

theorem fupRender_mem (side : Fin 4)
    (t : PhysicalTile 3
      Tile.Construction.Passes.Fup.PieceGenerated.Label)
    (ht : t ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock) :
    fupRender side t ∈
      (r5Inventory.family (.fup side)).stock := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change fupRender side (Tile.Construction.Passes.Fup.Restrict.fupFamily.gen i) ∈
    (Tile.Construction.Passes.Fup.String.family side).stock
  exact Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩

/-! General schedule composition, independent of the native alphabets. -/

/-! The exact native-piece hypotheses. -/



/-! A data wrapper for instantiating the native board without repeating
    the dependent telescope at every block and dispatch argument. -/

end

end Tile.Construction.Dispatch.PresenterChainA