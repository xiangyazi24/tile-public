/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OddPaintBoundary
import Tile.Section4.Round3.R5NativeDispDataPB

set_option autoImplicit false

namespace Tile.Section4.Round3.ElbowRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.PassDriverChoice
open Tile.Section4.Round3.OddPaintBoundary (correctedOddData)

noncomputable section

def sourceData (side : Fin 4) (odd : Bool) : Data :=
  if odd then correctedOddData side else FamilySelect.evenData side

theorem data_even (side : Fin 4) :
    sourceData side false = FamilySelect.evenData side := rfl

theorem data_odd (side : Fin 4) :
    sourceData side true = correctedOddData side := rfl

theorem data_odd_stock (side : Fin 4) :
    (sourceData side true).stock =
      (FamilySelect.oddData side).elbow.stock :=
  Tile.Section4.Round3.OddPaintBoundary.corrected_stock side

private theorem even_wf (side : Fin 4) :
    (FamilySelect.evenData side).WF := by
  fin_cases side
  · exact BF.data_wf
  · exact BF1e.data_wf
  · exact BF2e.data_wf
  · exact BF3e.data_wf

private theorem odd_wf (side : Fin 4) :
    (FamilySelect.oddData side).WF := by
  fin_cases side
  · exact BF0o.data_wf
  · exact BF1o.data_wf
  · exact BF2o.data_wf
  · exact BF3o.data_wf

theorem rowOf_mem (side : Fin 4) (odd : Bool)
    (s : Fin (sourceData side odd).n) (b a : Bool) :
    (sourceData side odd).rowOf s b a ∈
      (sourceData side odd).rows := by
  cases odd with
  | false => exact (even_wf side).rowOf_mem s s.isLt b a
  | true =>
      change (FamilySelect.oddData side).rowOf s b a ∈
        (FamilySelect.oddData side).rows
      exact (odd_wf side).rowOf_mem s s.isLt b a

abbrev sourcePass (side : Fin 4) (odd : Bool)
    (s : Fin (sourceData side odd).n)
    (w : List (Bool × Bool)) : List (Entry 3 Label) :=
  (sourceData side odd).driver.passSchedule s w

theorem pass_tile_mem (side : Fin 4) (odd : Bool)
    (s : Fin (sourceData side odd).n) (w : List (Bool × Bool))
    (e : Entry 3 Label) (he : e ∈ sourcePass side odd s w) :
    e.1.2 ∈ (sourceData side odd).stock := by
  induction w generalizing s e with
  | nil => simp [sourcePass, Driver.passSchedule] at he
  | cons a w ih =>
      simp only [sourcePass] at he
      rw [Driver.passSchedule_cons] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he₀
        exact (sourceData side odd).tile_mem_stock _
          (rowOf_mem side odd s a.1 a.2) x hx
      · exact ih _ _ he

def sourceString (side : Fin 4) (odd : Bool) (t : PTile) :
    PhysicalTile 3 String :=
  GlueLift.liftTile (FamilySelectSpelling.spell side)
    (GlueLift.liftTile (fun l => (odd, l)) t)

def render (side : Fin 4) (odd : Bool) (t : PTile) :
    PhysicalTile 3 String :=
  FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
    (sourceString side odd t)

theorem sourceString_mem (side : Fin 4) (odd : Bool) (t : PTile)
    (ht : t ∈ (sourceData side odd).stock) :
    sourceString side odd t ∈
      (FamilySelect.stationStringFamily side).stock := by
  have hp : GlueLift.liftTile (fun l => (odd, l)) t ∈
      (CBPElbow.cbp side).stock := by
    rw [FamilySelect.cbp_data, CBPElbow.stock_cbpFamily]
    cases odd with
    | false =>
        exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_image.mpr ⟨t, ht, rfl⟩))
    | true =>
        exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_image.mpr ⟨t, ht, rfl⟩))
  rw [FamilySelect.stationStringFamily, Family.stock_lift]
  exact Finset.mem_image.mpr ⟨_, hp, rfl⟩

theorem colour_exists (side : Fin 4) (odd : Bool) (t : PTile)
    (ht : t ∈ (sourceData side odd).stock) :
    ∃ i : (FamilySelect.stationStringFamily side).Index,
      R5DispatchPresenterChainA.cbpStationTile side i =
        render side odd t := by
  obtain ⟨i, hi⟩ := Family.mem_stock.mp
    (sourceString_mem side odd t ht)
  exact ⟨i,
    congrArg (FrozenFrames.tile (CBPElbow.cbpFrameIndex side)) hi⟩

def points (side : Fin 4) (odd : Bool)
    (s : Fin (sourceData side odd).n) (w : List (Bool × Bool))
    (Φ : Position 3 → Position 3) : List (Position 3) :=
  (sourcePass side odd s w).map fun e => Φ e.1.1

def physicalRow (U : System 3 String) (side : Fin 4)
    (odd : Bool) (s : Fin (sourceData side odd).n)
    (w : List (Bool × Bool))
    (Φ : Position 3 → Position 3) : List U.Placement :=
  (sourcePass side odd s w).map fun e =>
    ⟨Φ e.1.1, render side odd e.1.2⟩

def outStart (side : Fin 4) (odd : Bool) :
    Fin (sourceData side odd).n :=
  ⟨1, by fin_cases side <;> cases odd <;> decide⟩

theorem raw_odd_slot9 (side : Fin 4) (b bp : Bool) :
    (((FamilySelect.oddData side).slots b bp)[9]?).map Prod.fst =
      some (PassDriverSelect.pos (-1) (if b then 3 else -1) 0) := by
  fin_cases side <;> cases b <;> cases bp <;> rfl

theorem elbow_odd_slot9 (side : Fin 4) (b bp : Bool) :
    (((sourceData side true).slots b bp)[9]?).map Prod.fst =
      some (PassDriverSelect.pos 0 (if b then 3 else -1) 1) := by
  fin_cases side <;> cases b <;> cases bp <;> decide +kernel

end

end Tile.Section4.Round3.ElbowRows

#print axioms Tile.Section4.Round3.ElbowRows.data_odd_stock
#print axioms Tile.Section4.Round3.ElbowRows.pass_tile_mem
#print axioms Tile.Section4.Round3.ElbowRows.raw_odd_slot9
#print axioms Tile.Section4.Round3.ElbowRows.elbow_odd_slot9
