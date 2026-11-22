/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.StockBase
public import Tile.Construction.Passes.Fup.RestrictCodeCore
import all Tile.Construction.Passes.Fup.PieceGenerated

@[expose] public section


/-! Transfer source-checked numeric FUP anchors to physical tiles. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RestrictPhysicalCore

open Tile.Geometry
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.RestrictCodeCore

/-- Recover the six numeric face codes through the actual physical tile ABI. -/
def codesOfPhysical (t : PhysicalTile) : TileRow :=
  ⟨faceCode (t xm), faceCode (t xp), faceCode (t ym),
    faceCode (t yp), faceCode (t zm), faceCode (t zp)⟩

/-- Every generated code decodes and recovers without overflow. -/
def sourceRowsRecoverB : Bool :=
  tileRows.all fun r => decide (codesOfPhysical r.toPhysical = r)

private theorem faceCode_decodePort (c : Nat) (h : c < 7889) : faceCode (decodePort c) = c := by
  cases c with
  | zero => rfl
  | succ n =>
    simp only [decodePort, dif_pos (show n < 7888 by omega)]
    rfl

/-- Every stock row's codes are below `7889` (`Tile.Construction.Passes.Fup.G4Rows.codeG_lt`), so
each decodes and recovers; no row is evaluated. -/
theorem sourceRowsRecover_checked : sourceRowsRecoverB = true := by
  unfold sourceRowsRecoverB
  rw [List.all_eq_true]
  intro r hr
  rw [decide_eq_true_eq]
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hr
  have hs' : s < 7886 := by
    have hl : tileRows.length = 7886 := Tile.Construction.Passes.Fup.G4Rows.tileRowsG_length
    omega
  have h := Tile.Construction.Passes.Fup.G4Rows.tileRowsG_get? s hs'
  change tileRows[s]? = _ at h
  rw [List.getElem?_eq_getElem hs] at h
  rw [Option.some.inj h]
  show (⟨faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 0)),
    faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 1)),
    faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 2)),
    faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 3)),
    faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 4)),
    faceCode (decodePort (Tile.Construction.Passes.Fup.G4Rows.codeG s 5))⟩ : TileRow) = _
  simp only [faceCode_decodePort _ (Tile.Construction.Passes.Fup.G4Rows.codeG_lt s _)]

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

end Tile.Construction.Passes.Fup.RestrictPhysicalCore

#print axioms Tile.Construction.Passes.Fup.RestrictPhysicalCore.sourceRowsRecover_checked
#print axioms Tile.Construction.Passes.Fup.RestrictPhysicalCore.physicalRows_nodup
