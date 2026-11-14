/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.ReturnRoleData
public import Tile.Section4.U4.Inventory
public import Tile.ATAM.GlueLift

@[expose] public section


/-!
RET source decomposition at frame zero. `ReturnRoleData` contains only the
generator-owned row classification and label spelling; every tile's six faces
come from the existing `PassDriverReturnGenerated.tileRows`. The 50 synthetic
C/D rows are removed from the native stock. The side-zero repair is the
source `walk(1,1)` continuation with its repeated AIN boundary type removed,
then the real C and D source roles.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.ReturnStructural

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3

def sourceTile? (i : Fin 305) :
    Option (PhysicalTile 3 Tile.Section4.Round3.PassDriverReturnGenerated.Label) :=
  (Tile.Section4.Round3.PassDriverReturnGenerated.tileRows[i.val]?).map
    Tile.Section4.Round3.PassDriverReturnGenerated.TileRow.toPhysical

def sourceName (i : Tile.Section4.Round3.PassDriverReturnGenerated.Label) : String :=
  Tile.Section4.U4.ReturnRoleData.labelName i

def stripDriver (s : String) : String :=
  if s = "c43-r1-PRB:win-climb[in]" then "c43-r1-win-climb[in]"
  else s.replace "c43-r1-RET:" "c43-r1-"

def repairName (i : Tile.Section4.Round3.PassDriverReturnGenerated.Label) : String := stripDriver (sourceName i) ++ "#side0"

def nativeTile? (i : Fin 305) : Option (PhysicalTile 3 String) :=
  (sourceTile? i).map (GlueLift.liftTile sourceName)

def repairTile? (i : Fin 305) : Option (PhysicalTile 3 String) :=
  (sourceTile? i).map (GlueLift.liftTile repairName)

def syntheticCDTiles : Finset (PhysicalTile 3 Tile.Section4.Round3.PassDriverReturnGenerated.Label) :=
  (Tile.Section4.U4.ReturnRoleData.syntheticCD.filterMap sourceTile?).toFinset

def nativeSet : Finset (PhysicalTile 3 Tile.Section4.Round3.PassDriverReturnGenerated.Label) :=
  Tile.Section4.Round3.PassDriverReturnGenerated.tileSet \ syntheticCDTiles

def nativeTyped : Family Tile.Section4.Round3.PassDriverReturnGenerated.Label := Family.ofFinset nativeSet

def native255 : Family String :=
  nativeTyped.map (GlueLift.liftTile sourceName)

def walk11Continuation : Family String :=
  Family.ofList (Tile.Section4.U4.ReturnRoleData.walk11Continuation.filterMap repairTile?)

def retAin0? : Option (PhysicalTile 3 String) :=
  repairTile? Tile.Section4.U4.ReturnRoleData.ain0

def walk11ContinuationNoAin0 : Family String :=
  walk11Continuation.restrict fun i => some (walk11Continuation.gen i) ≠ retAin0?

def realC : Family String :=
  Family.ofList (Tile.Section4.U4.ReturnRoleData.realC.filterMap repairTile?)

def realD : Family String :=
  Family.ofList (Tile.Section4.U4.ReturnRoleData.realD.filterMap repairTile?)

def repair194 : Family String :=
  (walk11ContinuationNoAin0.union realC).union realD

def base : Family String := native255.union repair194

theorem native_stock : nativeTyped.stock = Tile.Section4.Round3.PassDriverReturnGenerated.tileSet \ syntheticCDTiles := by
  exact Family.stock_ofFinset nativeSet

theorem native_string_stock :
    native255.stock = nativeSet.image (GlueLift.liftTile sourceName) := by
  rw [native255, Family.stock_map]
  exact congrArg (fun s => s.image (GlueLift.liftTile sourceName)) native_stock

theorem walk_no_ain_mem_iff (t : PhysicalTile 3 String) :
    t ∈ walk11ContinuationNoAin0.stock ↔
      t ∈ walk11Continuation.stock ∧ some t ≠ retAin0? := by
  rw [walk11ContinuationNoAin0, Family.mem_stock_restrict]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Family.gen_mem_stock _ i, hi⟩
  · rintro ⟨ht, hne⟩
    obtain ⟨i, rfl⟩ := Family.mem_stock.mp ht
    exact ⟨i, hne, rfl⟩

theorem repair_stock :
    repair194.stock =
      (walk11ContinuationNoAin0.stock ∪ realC.stock) ∪ realD.stock := by
  simp only [repair194, Family.stock_union]

theorem base_stock : base.stock = native255.stock ∪ repair194.stock := by
  exact Family.stock_union native255 repair194

theorem repair_mem_iff (t : PhysicalTile 3 String) :
    t ∈ repair194.stock ↔
      (t ∈ walk11Continuation.stock ∧ some t ≠ retAin0?) ∨
      t ∈ realC.stock ∨ t ∈ realD.stock := by
  rw [repair_stock, Finset.mem_union, Finset.mem_union,
    walk_no_ain_mem_iff]
  simp only [or_assoc]

theorem base_mem_iff (t : PhysicalTile 3 String) :
    t ∈ base.stock ↔
      t ∈ native255.stock ∨
        (t ∈ walk11Continuation.stock ∧ some t ≠ retAin0?) ∨
        t ∈ realC.stock ∨ t ∈ realD.stock := by
  rw [base_stock, Finset.mem_union, repair_mem_iff]

#print axioms native_stock
#print axioms native_string_stock
#print axioms walk_no_ain_mem_iff
#print axioms repair_stock
#print axioms repair_mem_iff
#print axioms base_mem_iff

end Tile.Section4.U4.ReturnStructural
