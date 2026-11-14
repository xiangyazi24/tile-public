/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFUPStockBase
public import Tile.Section4.U4.FupRestrictCodeCore
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated

@[expose] public section


/-! Transfer source-checked numeric FUP anchors to physical tiles. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FupRestrictPhysicalCore

open Tile.Geometry
open Tile.Section4.Round3.PassDriverFUPPieceGenerated
open Tile.Section4.U4.FupRestrictCodeCore

/-- Recover the six numeric face codes through the actual physical tile ABI. -/
def codesOfPhysical (t : PhysicalTile) : TileRow :=
  ⟨faceCode (t xm), faceCode (t xp), faceCode (t ym),
    faceCode (t yp), faceCode (t zm), faceCode (t zp)⟩

/-- Every generated code decodes and recovers without overflow. -/
def sourceRowsRecoverB : Bool :=
  tileRows.all fun r => decide (codesOfPhysical r.toPhysical = r)

theorem sourceRowsRecover_checked : sourceRowsRecoverB = true := by
  decide +kernel

theorem sourceRowsRecover (r : TileRow) (hr : r ∈ tileRows) :
    codesOfPhysical r.toPhysical = r := by
  have h := List.all_eq_true.mp sourceRowsRecover_checked r hr
  exact of_decide_eq_true h

def physicalAnchor (t : PhysicalTile) : Nat := anchorCode (codesOfPhysical t)

private theorem nodup_of_map_nodup {α β : Type} (xs : List α) (f : α → β)
    (h : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
      simp only [List.map_cons, List.nodup_cons] at h ⊢
      constructor
      · intro hx
        exact h.1 (List.mem_map.mpr ⟨x, hx, rfl⟩)
      · exact ih h.2

theorem physicalAnchor_toPhysical (r : TileRow) (hr : r ∈ tileRows) :
    physicalAnchor r.toPhysical = anchorCode r := by
  rw [physicalAnchor, sourceRowsRecover r hr]

theorem physicalRows_nodup
    (hanchors : (tileRows.map anchorCode).Nodup) :
    (tileRows.map TileRow.toPhysical).Nodup := by
  have hmap : (tileRows.map TileRow.toPhysical).map physicalAnchor =
      tileRows.map anchorCode := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro r hr
    exact physicalAnchor_toPhysical r hr
  have hphysical :
      ((tileRows.map TileRow.toPhysical).map physicalAnchor).Nodup := by
    rw [hmap]
    exact hanchors
  exact nodup_of_map_nodup _ _ hphysical

end Tile.Section4.U4.FupRestrictPhysicalCore

#print axioms Tile.Section4.U4.FupRestrictPhysicalCore.sourceRowsRecover_checked
#print axioms Tile.Section4.U4.FupRestrictPhysicalCore.physicalRows_nodup
