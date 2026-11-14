/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5NativeSelectClassifierSourceWrite
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Init.Prelude
import all Init.Core

@[expose] public section


/-! Source-row coverage of the installed even and elbowed-odd SELECT leaves.
Stock membership follows constructors and images, without stock evaluation.
The q0 choice row supplies a concrete source-row witness in every leaf. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5NativeSelectClassifier
open Tile.ATAM Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.R5CommonSelectSourceDecoder

/-- Every valid read-zero row contributes its actual commit tile to the
corresponding source leaf, including the odd elbow transformation. -/
theorem commitTile_mem_source (d : Fin 4) (odd bp : Bool) (r : Row)
    (hr : r ∈ (selectData d odd).rows) (hread : r.b = false) (hwrite : r.bp = bp) :
    commitTile d odd bp r ∈
      (if odd then (FamilySelect.oddData d).elbow else FamilySelect.evenData d).stock := by
  cases odd with
  | false =>
    apply (FamilySelect.evenData d).tile_mem_stock r hr
      (pos 0 (-1) 0, commitKind d false bp, Mode.choice)
    rw [hread,hwrite]
    exact List.mem_iff_getElem?.mpr ⟨8, even_commit_getElem d bp⟩
  | true =>
    apply (FamilySelect.oddData d).elbow.tile_mem_stock r hr
      (pos 0 (-1) 0, commitKind d true bp, Mode.choice)
    rw [hread,hwrite]
    exact odd_commit_mem d bp

/-- The tagged actual commit lies in the CBP side family for every source row. -/
theorem commitTile_tagged_mem (d : Fin 4) (odd bp : Bool) (r : Row)
    (hr : r ∈ (selectData d odd).rows) (hread : r.b = false) (hwrite : r.bp = bp) :
    GlueLift.liftTile (fun l => (odd,l)) (commitTile d odd bp r) ∈ (CBPElbow.cbp d).stock := by
  rw [FamilySelect.cbp_data, CBPElbow.stock_cbpFamily]
  have hm := commitTile_mem_source d odd bp r hr hread hwrite
  cases odd with
  | false => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,hm,rfl⟩)
  | true => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hm,rfl⟩)

/-- Every valid source row renders into the exact installed physical SELECT
family. This proves family coverage before any write-bit decoding claim. -/
theorem renderedCommit_mem_physical (d : Fin 4) (odd bp : Bool) (r : Row)
    (hr : r ∈ (selectData d odd).rows) (hread : r.b = false) (hwrite : r.bp = bp) :
    renderedCommit d odd bp r ∈ (FamilySelect.physicalFamily d).stock := by
  rw [FamilySelect.stock_physicalFamily]
  refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
  change _ ∈ ((FamilySelect.stationStringFamily d).union
    (FamilySelectKeyedRouteStructural.stringFamily d)).stock
  rw [Family.stock_union]
  apply Finset.mem_union_left
  rw [FamilySelect.stationStringFamily, Family.stock_lift]
  refine Finset.mem_image.mpr ⟨_, commitTile_tagged_mem d odd bp r hr hread hwrite, ?_⟩
  funext q
  simp only [GlueLift.liftTile_apply, Option.map_map]
  rfl

/-- The two read-zero source q0 options, present in every side/parity table. -/
def choiceRow (bp : Bool) : Row := ⟨4,false,bp,if bp then 1430 else 1737⟩

/-- This is a source-row constructor check at option index eight, not a stock
or arbitrary-label census. -/
theorem choiceRow_valid (d : Fin 4) (odd bp : Bool) :
    choiceRow bp ∈ (selectData d odd).rows := by
  rw [Data.mem_rows]
  fin_cases d <;> cases odd <;> cases bp <;> decide +kernel

end Tile.Section4.Round3.R5NativeSelectClassifier
#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.commitTile_mem_source
#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.renderedCommit_mem_physical
#print axioms Tile.Section4.Round3.R5NativeSelectClassifier.choiceRow_valid
