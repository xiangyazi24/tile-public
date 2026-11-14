/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFUPStock
public import Tile.Section4.U4.Inventory
public import Tile.Section4.U4.FupRestrictAnchorCert
public import Tile.Section4.U4.FupRestrictPhysicalCore
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated

@[expose] public section


/-!
# The FUP restrict: dropping the two FAN launch receivers (U4-LEAN-PLAN §8)

`PassDriverFUPPieceGenerated.tileSet` (7,886 rows) is the FUP.1-9 route/station
leaf **plus** two bonus rows the generator adds only to state a periodicity
cross-check (`fanLaunchE`, `fanLaunchO`, its docstring: "FAN side 0's launch
tile ..., the receiver of FUP.9's handoff"). Those two rows are genuinely
members of the `FAN0` family in the v7f census, not of `FUP0` (verified
directly against the sha256-pinned `u4_global_v7f.pkl`: stripping the
`FUP0:`/`FAN0:` family-name prefixes v7e bakes into every label and comparing
key sets, the only mismatch between the leaf and the census `FUP0` family is
exactly these two rows, at exactly the leaf's last two indices, `7884` and
`7885` -- the same indices `fanLaunchE : List Entry := [((-1), 1, 1, 7884)]`
and `fanLaunchO := [((-1), 1, 1, 7885)]` already name).  Restricting them out
gives the leaf's own genuine 7,884-row `FUP0` content, matching the v7f
census count for `FUP0-3` exactly (7,884 each).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FupRestrict

open Tile.ATAM Tile.Geometry
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriverFUPPieceGenerated (tileRows tileSet stockCount TileRow)

/-- The two excluded rows: the last two of `tileRows`, exactly `fanLaunchE`'s
and `fanLaunchO`'s row (`7884`, `7885`). -/
def excludedRows : List TileRow := tileRows.drop 7884

/-- **The two excluded rows, as physical tiles.** -/
def excludedTiles : Finset Tile.Section4.Round3.PassDriverFUPPieceGenerated.PhysicalTile :=
  (excludedRows.map TileRow.toPhysical).toFinset

theorem excludedTiles_card : excludedTiles.card = 2 := by decide +kernel

/-- **The genuine FUP0 stock**: the leaf with the two foreign FAN0 rows
dropped. -/
def fupRestricted : Finset Tile.Section4.Round3.PassDriverFUPPieceGenerated.PhysicalTile :=
  tileSet \ excludedTiles

/-- **The restricted family.** The wrapper keeps the generated stock opaque
to type inspection; `fupFamily_eq` exposes its unchanged definition in proofs. -/
@[irreducible] def fupFamily :
    Family Tile.Section4.Round3.PassDriverFUPPieceGenerated.Label :=
  Family.ofFinset fupRestricted

theorem fupFamily_eq : fupFamily = Family.ofFinset fupRestricted := by
  unfold fupFamily
  rfl

#print axioms excludedTiles_card
end Tile.Section4.U4.FupRestrict
