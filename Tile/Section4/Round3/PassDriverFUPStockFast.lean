/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFUPStock
public import Tile.Section4.Round3.PassDriverFUPStockTrees

@[expose] public section


/-!
# Logarithmic row lookups for the kernel route checks

`rawRouteCheck` reads `inventoryTileAt` (a lookup in the 7886-row list `tileRows`) and
`receiverIndices` (a bucket computed from the row codes, `PassDriverFUPStock`).  `fastTileAt`
reads a row through the index trees of the row parts (`PassDriverFUPStockTrees`); it is the same
function as `inventoryTileAt` (`fastTileAt_eq`), proved for a variable list of trees
(`partsGet?_eq`) and specialised once.  `routeCheckWith` is the route check with the two lookups
as parameters; `rawRouteCheck` is it at `inventoryTileAt` and `receiverIndices`
(`rawRouteCheck_eq_with`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFUPPieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.IndexTree

/-- Lookup by position in the concatenation of a list of trees. -/
def partsGet? {α : Type} : List (T α) → Nat → Option α
  | [], _ => none
  | t :: ts, i => if i < t.size then t.get? i else partsGet? ts (i - t.size)

/-- **Lookup in a list of trees is lookup in the concatenation.** -/
theorem partsGet?_eq {α : Type} : ∀ (ts : List (T α)), (∀ t ∈ ts, t.wfB = true) → ∀ i,
    partsGet? ts i = (ts.flatMap T.toList)[i]?
  | [], _, i => by simp [partsGet?]
  | t :: ts, h, i => by
      have ht := h t (by simp)
      have hl := T.size_eq_length t ht
      simp only [partsGet?, List.flatMap_cons]
      split_ifs with hi
      · rw [T.get?_eq t ht i, List.getElem?_append_left (by omega)]
      · rw [partsGet?_eq ts (fun s hs => h s (by simp [hs])),
          List.getElem?_append_right (by omega), hl]

/-- A stock row read through the index trees. -/
noncomputable def fastTileAt (i : Nat) : PhysicalTile :=
  ((partsGet? stockRowParts i).getD blankTileRow).toPhysical

theorem fastTileAt_eq : fastTileAt = inventoryTileAt := by
  funext i
  unfold fastTileAt inventoryTileAt tileRowArray
  rw [partsGet?_eq _ stockRowParts_wf, stockRowParts_toList, List.getElem?_toArray]

/-- `rawRouteCheck` with the tile lookup and the receiver lookup as parameters. -/
def routeCheckWith (tileAt : Nat → PhysicalTile) (recv : PhysicalTile → Direction 3 → Array Nat) :
    List Cell → List Entry → Bool
  | _, [] => true
  | _, [_] => true
  | occupied, current :: next :: rest =>
      decide (cellNbr current.cell (cellDir current.cell next.cell) = next.cell) &&
      decide (next.cell ∉ occupied) &&
      decide (recv (tileAt current.row) (cellDir current.cell next.cell) = #[next.row]) &&
      ((directions 3).all fun d => decide (d = cellDir current.cell next.cell) ||
        decide (cellNbr current.cell d ∈ occupied) ||
        decide (recv (tileAt current.row) d = #[])) &&
      routeCheckWith tileAt recv (current.cell :: occupied) (next :: rest)

theorem rawRouteCheck_eq_with : ∀ (occupied : List Cell) (route : List Entry),
    rawRouteCheck occupied route = routeCheckWith inventoryTileAt receiverIndices occupied route
  | _, [] => rfl
  | _, [_] => rfl
  | occupied, current :: next :: rest => by
      simp only [rawRouteCheck, routeCheckWith]
      rw [rawRouteCheck_eq_with (current.cell :: occupied) (next :: rest)]

end Tile.Section4.Round3.PassDriverFUPPieceGenerated
