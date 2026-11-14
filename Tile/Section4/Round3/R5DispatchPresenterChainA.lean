/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5AlignChain
public import Tile.Section4.Round3.R5FamilyAlphabetPresenter

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.R5DispatchPresenterChainA

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.U4.R5Inventory (r5Inventory)
open Tile.Section4.Round3.R5FanStructuralJ (fanRenderS placeAt)
open Tile.Section4.Round3.R5SeedRootedNative
  (CBPCodebookNamespaced presenter seedClosure)
open Tile.Section4.Round3.R5FamilyAlphabetPresenter
  (not_presenter_of_noZFace cbp_noZFace fup_noZFace fan_noZFace)

noncomputable section

/-! Source renderings. None of these definitions enumerates an alphabet. -/

def cbpStationTile (side : Fin 4)
    (i : (FamilySelect.stationStringFamily side).Index) :
    PhysicalTile 3 String :=
  FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
    ((FamilySelect.stationStringFamily side).gen i)

def cbpKeyTile (side : Fin 4)
    (i : FamilySelectKeyedRouteStructural.Index) :
    PhysicalTile 3 String :=
  FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
    (FamilySelectKeyedRouteStructural.sourceTile side i)

def fupRender (side : Fin 4)
    (t : PhysicalTile 3
      Tile.Section4.Round3.PassDriverFUPPieceGenerated.Label) :
    PhysicalTile 3 String :=
  FrozenFrames.tile (FupString.outerFrame side)
    (GlueLift.liftTile (FupString.labelName side) t)

/-- An actual station-source or keyed-route-source generator, rendered
    in its installed CBP frame. The first tail cell uses the first branch. -/
def CbpSourceTile (t : PhysicalTile 3 String) : Prop :=
  (∃ (side : Fin 4)
      (i : (FamilySelect.stationStringFamily side).Index),
      t = cbpStationTile side i) ∨
  (∃ (side : Fin 4)
      (i : FamilySelectKeyedRouteStructural.Index),
      t = cbpKeyTile side i)

/-- The three installed alphabets, allowing each occurrence its own side. -/
def DispatchStock (t : PhysicalTile 3 String) : Prop :=
  (∃ side : Fin 4,
    t ∈ (r5Inventory.family (.cbp side)).stock) ∨
  (∃ side : Fin 4,
    t ∈ (r5Inventory.family (.fup side)).stock) ∨
  (∃ side : Fin 4,
    t ∈ (r5Inventory.family (.fan side)).stock)

theorem cbpStationTile_mem (side : Fin 4)
    (i : (FamilySelect.stationStringFamily side).Index) :
    cbpStationTile side i ∈
      (r5Inventory.family (.cbp side)).stock := by
  change cbpStationTile side i ∈
    (FamilySelect.physicalFamily side).stock
  exact Family.mem_stock.mpr ⟨Sum.inl i, rfl⟩

theorem cbpKeyTile_mem (side : Fin 4)
    (i : FamilySelectKeyedRouteStructural.Index) :
    cbpKeyTile side i ∈
      (r5Inventory.family (.cbp side)).stock := by
  change cbpKeyTile side i ∈
    (FamilySelect.physicalFamily side).stock
  exact Family.mem_stock.mpr ⟨Sum.inr i, rfl⟩

theorem cbpSourceTile_mem {t : PhysicalTile 3 String}
    (h : CbpSourceTile t) :
    ∃ side : Fin 4,
      t ∈ (r5Inventory.family (.cbp side)).stock := by
  rcases h with ⟨side, i, rfl⟩ | ⟨side, i, rfl⟩
  · exact ⟨side, cbpStationTile_mem side i⟩
  · exact ⟨side, cbpKeyTile_mem side i⟩

theorem fupRender_mem (side : Fin 4)
    (t : PhysicalTile 3
      Tile.Section4.Round3.PassDriverFUPPieceGenerated.Label)
    (ht : t ∈ FupRestrict.fupFamily.stock) :
    fupRender side t ∈
      (r5Inventory.family (.fup side)).stock := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  change fupRender side (FupRestrict.fupFamily.gen i) ∈
    (FupString.family side).stock
  exact Family.mem_stock.mpr ⟨i, rfl⟩

theorem fanRenderS_mem (side : Fin 4)
    (t : PhysicalTile 3 FanStructuralCore.Label)
    (ht : t ∈ FanString.ownFamily.stock) :
    fanRenderS side t ∈
      (r5Inventory.family (.fan side)).stock := by
  obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
  change fanRenderS side (FanString.ownFamily.gen i) ∈
    (FanString.family side).stock
  exact Family.mem_stock.mpr ⟨i, rfl⟩

theorem dispatchStock_not_presenter
    (hcb : CBPCodebookNamespaced) (U : System 3 String)
    (t : PhysicalTile 3 String) (ht : DispatchStock t) :
    ¬ presenter U seedClosure t := by
  rcases ht with ⟨side, ht⟩ | ⟨side, ht⟩ | ⟨side, ht⟩
  · exact not_presenter_of_noZFace (cbp_noZFace hcb side) U t ht
  · exact not_presenter_of_noZFace (fup_noZFace side) U t ht
  · exact not_presenter_of_noZFace (fan_noZFace side) U t ht

/-! General schedule composition, independent of the native alphabets. -/

def ScheduleIn (U : System 3 String)
    (K : PhysicalTile 3 String → Prop)
    (xs : List U.Placement) : Prop :=
  ∀ pl ∈ xs, K pl.tile

theorem scheduleIn_append (U : System 3 String)
    {K : PhysicalTile 3 String → Prop}
    {xs ys : List U.Placement}
    (hx : ScheduleIn U K xs) (hy : ScheduleIn U K ys) :
    ScheduleIn U K (xs ++ ys) := by
  intro pl hp
  exact (List.mem_append.mp hp).elim (hx pl) (hy pl)

/-! The exact native-piece hypotheses. -/



/-! A data wrapper for instantiating the native board without repeating
    the dependent telescope at every block and dispatch argument. -/

end

end Tile.Section4.Round3.R5DispatchPresenterChainA