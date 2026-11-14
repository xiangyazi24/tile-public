/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarRetContact

/-!
# RET and RET_SIDE: whole-U* contact of every repaired RET row

One kernel evaluation of the linear checker `R5StarRetContact.retCheck`; soundness is
`R5StarRetContact.ret_contact`.  The result `ret_positive_contact` covers every repaired RET row
(`w11 ++ realC ++ realD`, row `199` excluded), every outer frame `j` and every side `s`
(side `0` is the RET family, sides `1 … 3` RET_SIDE).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarRetContactRun

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriverReturnGenerated (inventoryTileAt)
open Tile.Section4.Round3.R5RetNativeJ (rotD fN)
open Tile.Section4.Round3.RetRows (w11 realC realD)
open Tile.Section4.Round3.R5StarRaceLabels (raceTile theta)
open Tile.Section4.Round3.R5StarRetContact
open DelayDepositRepairStock DelayDepositRepairInternal DelayDepositCatalogForeign

/-- The one kernel run of the checker. -/
theorem retCheck_true : retCheck = true := by decide +kernel

/-- Every repaired row other than `199` has an input assignment. -/
theorem pred_of_repaired (i : Fin 305) (hi : i ∈ w11 ++ realC ++ realD) (h199 : i.val ≠ 199) :
    ∃ p, predOf i.val = some p := by
  have hc := retCheck_true
  simp only [retCheck, Bool.and_eq_true, List.all_eq_true] at hc
  have h := hc.1 i hi
  simp only [beq_iff_eq, Bool.or_eq_true, Option.isSome_iff_exists] at h
  rcases h with h | h
  · exact absurd h h199
  · exact h

attribute [local irreducible] R5Inventory.r5Inventory P5SeamRepair.r5InventorySeam
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] E N starInventory retCheck

set_option linter.constructorNameAsVariable false in
/-- **Whole-U* contact of the RET and RET_SIDE families.** For every repaired RET row `i`,
outer frame `j` and side `s`, a positive bond of `fN j s (row i)` is its assigned input face,
or its successor on the successor's input face: an assigned RET row, RACE55 `ain0`, or the side
gate. -/
theorem ret_positive_contact (i : Fin 305) (hi : i ∈ w11 ++ realC ++ realD) (h199 : i.val ≠ 199)
    (j s : Fin 4) (tile : PhysicalTile 3 String) (e : Direction 3)
    (ht : tile ∈ DelayDepositRepairStock.starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (fN j s (inventoryTileAt i.val))
      tile e) :
    ∃ p, predOf i.val = some p ∧
      ((e = rotD j s p ∧ ∃ label : String, fN j s (inventoryTileAt i.val) (rotD j s p) =
          some label ∧ tile (rotD j s p).opposite = some label) ∨
        (∃ k q, predOf k = some q ∧ tile = fN j s (inventoryTileAt k) ∧
          e.opposite = rotD j s q) ∨
        (tile = raceTile j s .ain0 ∧ e.opposite = theta j s Race55Source.xp) ∨
        (tile = FrozenBgateSideFrames.key s j ∧
          e.opposite = FrozenBgateSideFrames.inputDir s j)) := by
  obtain ⟨p, hp⟩ := pred_of_repaired i hi h199
  exact ⟨p, hp, ret_contact retCheck_true i.val p hp j s tile e ht hpos⟩

end Tile.Section4.Round3.R5StarRetContactRun

#print axioms Tile.Section4.Round3.R5StarRetContactRun.retCheck_true
#print axioms Tile.Section4.Round3.R5StarRetContactRun.ret_positive_contact
