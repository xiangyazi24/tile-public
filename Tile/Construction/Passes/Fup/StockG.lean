/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.StockCodes
public import Tile.Construction.Passes.Fup.G4Faces
public import Tile.Construction.Passes.Fup.CheckBase
import all Tile.Construction.Passes.Fup.StockCodes
import all Tile.Construction.Passes.Fup.RouteShiftBase
import all Tile.Construction.Passes.Fup.StockBase
import all Tile.Construction.Passes.Fup.RowType
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Passes.Fup.CheckBase
import all Tile.Construction.Passes.Fup.G4Faces
import all Tile.Construction.Passes.Fup.G4Rows
import all Init.Prelude
import all Init.Core
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas
import all Init.Data.Array.Basic
import all Init.GetElem

@[expose] public section

/-!
# The FUP stock read through the generator encoding

Since the stage-1 swap the stock is `Tile.Construction.Passes.Fup.G4Rows.tileRowsG`, the generator's
typed rows encoded face by face.  So the code of row `s` on direction `d` is `codeG s (idx d)`
(`fcode_eq_codeG`), and the receivers of a face are the generator buckets (`stockR_toList`: `stockR
s d` lists `recvG s (idx d)`).  The row condition of the pass shift (`RowShiftDir`) is G4's
`RowShiftG` (`rowShiftDir_of_G`), and the census of every pass-`0` face is
`Tile.Construction.Passes.Fup.G4Faces.rowShiftG_census` in the consumers' form (`rowShift_censusG`):
no row of the stock is read.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.StockG

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.RouteShift
open Tile.Construction.Passes.Fup.Check (idx)
open Tile.Construction.Passes.Fup.G4Rows (codeG labG faceAt portCode codeG_lt stockRowsT_out
    tileRowsG
  tileRowsG_get? tileRowsG_length bucketG mem_bucketG bucketG_sorted)
open Tile.Construction.Passes.Fup.G4Faces (oppI recvG RowShiftG rowShiftG_census)

theorem faceCode_decodePort (c : ℕ) (h : c < 7889) : faceCode (decodePort c) = c := by
  cases c with
  | zero => rfl
  | succ n =>
    simp only [decodePort, dif_pos (show n < 7888 by omega)]
    rfl

theorem codeG_out (s i : ℕ) (hs : 7886 ≤ s) : codeG s i = 0 := by
  unfold codeG labG
  rw [stockRowsT_out s hs]
  cases i <;> rfl

/-- **The stock code of row `s` on `d` is the generator's code.** -/
theorem fcode_eq_codeG (s : ℕ) (d : Direction 3) : fcode s d = codeG s (idx d) := by
  unfold fcode inventoryTileAt tileRowArray
  rw [List.getElem?_toArray]
  by_cases hs : s < 7886
  · rw [tileRows, tileRowsG_get? s hs, Option.getD_some]
    unfold TileRow.toPhysical mk idx
    try dsimp only
    split_ifs <;> exact faceCode_decodePort _ (codeG_lt _ _)
  · rw [List.getElem?_eq_none (by rw [tileRows, tileRowsG_length]; omega),
      Option.getD_none, codeG_out s _ (by omega)]
    unfold TileRow.toPhysical mk blankTileRow
    try dsimp only
    split_ifs <;> rfl

theorem oppI_idx : ∀ d : Direction 3, oppI (idx d) = idx d.opposite := by decide

theorem idx_four : ∀ d : Direction 3, idx d = 4 → d = zm := by decide

/-- **The receivers of a face are the generator bucket.** -/
theorem stockR_toList (s : ℕ) (d : Direction 3) : (stockR s d).toList = recvG s (idx d) := by
  rw [stockR_fcode, fcode_eq_codeG]
  unfold recvG
  by_cases h : codeG s (idx d) = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    apply eq_of_mem_iff (bucket_inc _ _) (bucketG_sorted _ _)
    intro x
    rw [mem_bucket, mem_bucketG, fcode_eq_codeG, oppI_idx]

/-- `RowShiftG` on the face index is the stock's `RowShiftDir`. -/
theorem rowShiftDir_of_G (n r : ℕ) (d : Direction 3) (h : RowShiftG n r (idx d)) :
    RowShiftDir n r d := by
  unfold RowShiftDir
  apply Array.toList_inj.mp
  rw [Array.toList_map, stockR_toList, stockR_toList]
  exact h

/-- **The row condition of every pass-`0` face**, from the generator (`rowShiftG_census`): the
launch tile's `zm` face is the designed exception; the head's last `zp` face keeps its receivers
before the last pass. -/
theorem rowShift_censusG (j r : ℕ) (hr : r < 876) (hj : j ≤ 7 ∨ (j ≤ 8 ∧ r ≠ 432 ∧ r ≠ 875))
    (d : Direction 3) : launchZmB r d = true ∨ RowShiftDir (876 * j) r d := by
  rcases rowShiftG_census j r hr hj (idx d) with ⟨h4, hr0⟩ | h
  · left
    have hd := idx_four d h4
    subst hd
    rcases hr0 with rfl | rfl <;> rfl
  · exact Or.inr (rowShiftDir_of_G _ _ _ h)

end Tile.Construction.Passes.Fup.StockG
