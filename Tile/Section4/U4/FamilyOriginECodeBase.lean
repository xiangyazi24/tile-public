/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FamilyOriginEProbeData
public import Tile.Section4.U4.Frames

@[expose] public section

set_option autoImplicit false
namespace Tile.Section4.U4.FamilyOriginECodeBase
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.IndexTree Tile.Checker.TreeStock
open Tile.Section4.U4.FamilyOriginEProbeData

/-- The native six-face row before spelling its glue labels. -/
def codedTileAt (i : Nat) : PhysicalTile 3 (Fin labelCount) :=
  ((nativeRowsTree.get? i).getD blankRow).toPhysical labelCount

def codedTile (i : Fin 17842) : PhysicalTile 3 (Fin labelCount) := codedTileAt i.val

/-- The source's positional radix fingerprint of six numeric face codes. -/
def codedHash (t : PhysicalTile 3 (Fin labelCount)) : Nat :=
  let h := faceCode labelCount (t xm)
  let h := h * 17932 + faceCode labelCount (t xp)
  let h := h * 17932 + faceCode labelCount (t ym)
  let h := h * 17932 + faceCode labelCount (t yp)
  let h := h * 17932 + faceCode labelCount (t zm)
  h * 17932 + faceCode labelCount (t zp)

def ordered (lo n : Nat) : Bool :=
  (List.range n).all fun k =>
    decide (codedHash (codedTileAt (lo + k)) < codedHash (codedTileAt (lo + k + 1)))

theorem adjacent_of_ordered (lo n i : Nat) (h : ordered lo n = true)
    (hlo : lo ≤ i) (hhi : i < lo + n) :
    codedHash (codedTileAt i) < codedHash (codedTileAt (i + 1)) := by
  have hb := List.all_eq_true.mp h (i - lo) (List.mem_range.mpr (by omega : i - lo < n))
  have heq : lo + (i - lo) = i := by omega
  simpa only [heq] using (of_decide_eq_true hb)
end Tile.Section4.U4.FamilyOriginECodeBase
