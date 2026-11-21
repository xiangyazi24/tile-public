/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED FUP STAGE DATA. DO NOT EDIT BY HAND. -/
/- Generator: .tilecc/rebuild/tables/gen_round5_fup_lean.py -/
module
public import Mathlib.Data.Fin.VecNotation
public import Tile.Checker.FiniteSeedCertificate
public import Tile.Construction.Passes.Fup.RowType
public import Tile.Construction.Passes.Fup.G4Rows
public import Tile.Construction.Passes.Fup.TypedTables

public section


set_option autoImplicit false
set_option linter.style.longLine false

/-!
# FUP, the physical stage: canonical station and route templates (BOARD P11)

Nine serial R1 passes `FUP.1 .. FUP.9` (`.tilecc/rebuild/R5/FUP-PHYSICAL.md`,
`design-round5/fup/fup_stock.py`), between the BF PACE-final OUT handoff
(`headFUP`, `PassDriverBFFixture.keyHead_OUT`) and FAN.  Every piece below is
cut from ONE whole, tagged, unsheared `FUP.{j}` pass (`n = 3` stations,
bits `(0, 1, 0)`), sheared exactly once with `fup_stock.py`'s own
`lift.shear` and re-split by walking the sheared output in lockstep with the
pre-shear tag list (`gen_round5_fup_lean.py`, `whole_pass_tagged` /
`shear_and_split`) — **not** by shearing each canonical piece in isolation,
which cannot see a bridge `lift.shear` inserts between two different pieces
(the source analysis correction, 2026-09-24): `stationB0`/`stationB1` are the native+guide
+fork template reading bit 0/1; `first` is `continue_tail`+fork; `segEast` is
the `j = n` (eastmost) reset segment; `segWest` is an interior (`j = 2`)
`first = False` reset segment; `segWestAtHead` is the same `first = False`
segment at the westmost index (`j = 1`, the one that actually precedes
`head_path`), kept as its own row precisely so the periodicity check below
can catch a cross-piece bridge if one exists; `head` is `head_path`.

Stock: 7886 tile types over 7888 labels (self-contained; not the shared
BF/DELAY stock).

Periodicity / cross-piece-bridge checks (must all be `true` for `segWest` to
be usable as a single translation-invariant `Tile.Construction.Passes.Driver.Driver` template
regardless of what follows it):
-- FAN launch receiver parity e: zm = launch_of(9, o): True
-- FAN launch receiver parity o: zm = launch_of(9, e): True
-- j=1 pi=e segWest periodic (interior vs westmost-into-head): True
-- j=1 pi=e station b=0 periodic (i=0 vs i=2): True
-- j=1 pi=o segWest periodic (interior vs westmost-into-head): True
-- j=1 pi=o station b=0 periodic (i=0 vs i=2): True
-- j=2 pi=e segWest periodic (interior vs westmost-into-head): True
-- j=2 pi=e station b=0 periodic (i=0 vs i=2): True
-- j=2 pi=o segWest periodic (interior vs westmost-into-head): True
-- j=2 pi=o station b=0 periodic (i=0 vs i=2): True
-- j=3 pi=e segWest periodic (interior vs westmost-into-head): True
-- j=3 pi=e station b=0 periodic (i=0 vs i=2): True
-- j=3 pi=o segWest periodic (interior vs westmost-into-head): True
-- j=3 pi=o station b=0 periodic (i=0 vs i=2): True
-- j=4 pi=e segWest periodic (interior vs westmost-into-head): True
-- j=4 pi=e station b=0 periodic (i=0 vs i=2): True
-- j=4 pi=o segWest periodic (interior vs westmost-into-head): True
-- j=4 pi=o station b=0 periodic (i=0 vs i=2): True
-- j=5 pi=e segWest periodic (interior vs westmost-into-head): True
-- j=5 pi=e station b=0 periodic (i=0 vs i=2): True
-- j=5 pi=o segWest periodic (interior vs westmost-into-head): True
-- j=5 pi=o station b=0 periodic (i=0 vs i=2): True
-- j=6 pi=e segWest periodic (interior vs westmost-into-head): True
-- j=6 pi=e station b=0 periodic (i=0 vs i=2): True
-- j=6 pi=o segWest periodic (interior vs westmost-into-head): True
-- j=6 pi=o station b=0 periodic (i=0 vs i=2): True
-- j=7 pi=e segWest periodic (interior vs westmost-into-head): True
-- j=7 pi=e station b=0 periodic (i=0 vs i=2): True
-- j=7 pi=o segWest periodic (interior vs westmost-into-head): True
-- j=7 pi=o station b=0 periodic (i=0 vs i=2): True
-- j=8 pi=e segWest periodic (interior vs westmost-into-head): True
-- j=8 pi=e station b=0 periodic (i=0 vs i=2): True
-- j=8 pi=o segWest periodic (interior vs westmost-into-head): True
-- j=8 pi=o station b=0 periodic (i=0 vs i=2): True
-- j=9 pi=e segWest periodic (interior vs westmost-into-head): True
-- j=9 pi=e station b=0 periodic (i=0 vs i=2): True
-- j=9 pi=o segWest periodic (interior vs westmost-into-head): True
-- j=9 pi=o station b=0 periodic (i=0 vs i=2): True
All checks pass: true

Shear bridge diagnostic (per tag as attributed by `shear_and_split`; a
nonzero count means `lift.shear`'s vertical bridge falls at or inside that
piece, so the piece as emitted already includes it):
-- j=1 pi=e tag=('head',): 7 extra tile(s)
-- j=1 pi=e tag=('segEast', 3): 14 extra tile(s)
-- j=1 pi=e tag=('segWest', 1): 14 extra tile(s)
-- j=1 pi=e tag=('segWest', 2): 14 extra tile(s)
-- j=1 pi=e tag=('station', 0, 0): 14 extra tile(s)
-- j=1 pi=e tag=('station', 1, 1): 14 extra tile(s)
-- j=1 pi=e tag=('station', 2, 0): 14 extra tile(s)
-- j=1 pi=o tag=('head',): 7 extra tile(s)
-- j=1 pi=o tag=('segEast', 3): 14 extra tile(s)
-- j=1 pi=o tag=('segWest', 1): 14 extra tile(s)
-- j=1 pi=o tag=('segWest', 2): 14 extra tile(s)
-- j=1 pi=o tag=('station', 0, 0): 14 extra tile(s)
-- j=1 pi=o tag=('station', 1, 1): 14 extra tile(s)
-- j=1 pi=o tag=('station', 2, 0): 14 extra tile(s)
-- j=2 pi=e tag=('head',): 7 extra tile(s)
-- j=2 pi=e tag=('segEast', 3): 14 extra tile(s)
-- j=2 pi=e tag=('segWest', 1): 14 extra tile(s)
-- j=2 pi=e tag=('segWest', 2): 14 extra tile(s)
-- j=2 pi=e tag=('station', 0, 0): 14 extra tile(s)
-- j=2 pi=e tag=('station', 1, 1): 14 extra tile(s)
-- j=2 pi=e tag=('station', 2, 0): 14 extra tile(s)
-- j=2 pi=o tag=('head',): 7 extra tile(s)
-- j=2 pi=o tag=('segEast', 3): 14 extra tile(s)
-- j=2 pi=o tag=('segWest', 1): 14 extra tile(s)
-- j=2 pi=o tag=('segWest', 2): 14 extra tile(s)
-- j=2 pi=o tag=('station', 0, 0): 14 extra tile(s)
-- j=2 pi=o tag=('station', 1, 1): 14 extra tile(s)
-- j=2 pi=o tag=('station', 2, 0): 14 extra tile(s)
-- j=3 pi=e tag=('head',): 7 extra tile(s)
-- j=3 pi=e tag=('segEast', 3): 14 extra tile(s)
-- j=3 pi=e tag=('segWest', 1): 14 extra tile(s)
-- j=3 pi=e tag=('segWest', 2): 14 extra tile(s)
-- j=3 pi=e tag=('station', 0, 0): 14 extra tile(s)
-- j=3 pi=e tag=('station', 1, 1): 14 extra tile(s)
-- j=3 pi=e tag=('station', 2, 0): 14 extra tile(s)
-- j=3 pi=o tag=('head',): 7 extra tile(s)
-- j=3 pi=o tag=('segEast', 3): 14 extra tile(s)
-- j=3 pi=o tag=('segWest', 1): 14 extra tile(s)
-- j=3 pi=o tag=('segWest', 2): 14 extra tile(s)
-- j=3 pi=o tag=('station', 0, 0): 14 extra tile(s)
-- j=3 pi=o tag=('station', 1, 1): 14 extra tile(s)
-- j=3 pi=o tag=('station', 2, 0): 14 extra tile(s)
-- j=4 pi=e tag=('head',): 7 extra tile(s)
-- j=4 pi=e tag=('segEast', 3): 14 extra tile(s)
-- j=4 pi=e tag=('segWest', 1): 14 extra tile(s)
-- j=4 pi=e tag=('segWest', 2): 14 extra tile(s)
-- j=4 pi=e tag=('station', 0, 0): 14 extra tile(s)
-- j=4 pi=e tag=('station', 1, 1): 14 extra tile(s)
-- j=4 pi=e tag=('station', 2, 0): 14 extra tile(s)
-- j=4 pi=o tag=('head',): 7 extra tile(s)
-- j=4 pi=o tag=('segEast', 3): 14 extra tile(s)
-- j=4 pi=o tag=('segWest', 1): 14 extra tile(s)
-- j=4 pi=o tag=('segWest', 2): 14 extra tile(s)
-- j=4 pi=o tag=('station', 0, 0): 14 extra tile(s)
-- j=4 pi=o tag=('station', 1, 1): 14 extra tile(s)
-- j=4 pi=o tag=('station', 2, 0): 14 extra tile(s)
-- j=5 pi=e tag=('head',): 7 extra tile(s)
-- j=5 pi=e tag=('segEast', 3): 14 extra tile(s)
-- j=5 pi=e tag=('segWest', 1): 14 extra tile(s)
-- j=5 pi=e tag=('segWest', 2): 14 extra tile(s)
-- j=5 pi=e tag=('station', 0, 0): 14 extra tile(s)
-- j=5 pi=e tag=('station', 1, 1): 14 extra tile(s)
-- j=5 pi=e tag=('station', 2, 0): 14 extra tile(s)
-- j=5 pi=o tag=('head',): 7 extra tile(s)
-- j=5 pi=o tag=('segEast', 3): 14 extra tile(s)
-- j=5 pi=o tag=('segWest', 1): 14 extra tile(s)
-- j=5 pi=o tag=('segWest', 2): 14 extra tile(s)
-- j=5 pi=o tag=('station', 0, 0): 14 extra tile(s)
-- j=5 pi=o tag=('station', 1, 1): 14 extra tile(s)
-- j=5 pi=o tag=('station', 2, 0): 14 extra tile(s)
-- j=6 pi=e tag=('head',): 7 extra tile(s)
-- j=6 pi=e tag=('segEast', 3): 14 extra tile(s)
-- j=6 pi=e tag=('segWest', 1): 14 extra tile(s)
-- j=6 pi=e tag=('segWest', 2): 14 extra tile(s)
-- j=6 pi=e tag=('station', 0, 0): 14 extra tile(s)
-- j=6 pi=e tag=('station', 1, 1): 14 extra tile(s)
-- j=6 pi=e tag=('station', 2, 0): 14 extra tile(s)
-- j=6 pi=o tag=('head',): 7 extra tile(s)
-- j=6 pi=o tag=('segEast', 3): 14 extra tile(s)
-- j=6 pi=o tag=('segWest', 1): 14 extra tile(s)
-- j=6 pi=o tag=('segWest', 2): 14 extra tile(s)
-- j=6 pi=o tag=('station', 0, 0): 14 extra tile(s)
-- j=6 pi=o tag=('station', 1, 1): 14 extra tile(s)
-- j=6 pi=o tag=('station', 2, 0): 14 extra tile(s)
-- j=7 pi=e tag=('head',): 7 extra tile(s)
-- j=7 pi=e tag=('segEast', 3): 14 extra tile(s)
-- j=7 pi=e tag=('segWest', 1): 14 extra tile(s)
-- j=7 pi=e tag=('segWest', 2): 14 extra tile(s)
-- j=7 pi=e tag=('station', 0, 0): 14 extra tile(s)
-- j=7 pi=e tag=('station', 1, 1): 14 extra tile(s)
-- j=7 pi=e tag=('station', 2, 0): 14 extra tile(s)
-- j=7 pi=o tag=('head',): 7 extra tile(s)
-- j=7 pi=o tag=('segEast', 3): 14 extra tile(s)
-- j=7 pi=o tag=('segWest', 1): 14 extra tile(s)
-- j=7 pi=o tag=('segWest', 2): 14 extra tile(s)
-- j=7 pi=o tag=('station', 0, 0): 14 extra tile(s)
-- j=7 pi=o tag=('station', 1, 1): 14 extra tile(s)
-- j=7 pi=o tag=('station', 2, 0): 14 extra tile(s)
-- j=8 pi=e tag=('head',): 7 extra tile(s)
-- j=8 pi=e tag=('segEast', 3): 14 extra tile(s)
-- j=8 pi=e tag=('segWest', 1): 14 extra tile(s)
-- j=8 pi=e tag=('segWest', 2): 14 extra tile(s)
-- j=8 pi=e tag=('station', 0, 0): 14 extra tile(s)
-- j=8 pi=e tag=('station', 1, 1): 14 extra tile(s)
-- j=8 pi=e tag=('station', 2, 0): 14 extra tile(s)
-- j=8 pi=o tag=('head',): 7 extra tile(s)
-- j=8 pi=o tag=('segEast', 3): 14 extra tile(s)
-- j=8 pi=o tag=('segWest', 1): 14 extra tile(s)
-- j=8 pi=o tag=('segWest', 2): 14 extra tile(s)
-- j=8 pi=o tag=('station', 0, 0): 14 extra tile(s)
-- j=8 pi=o tag=('station', 1, 1): 14 extra tile(s)
-- j=8 pi=o tag=('station', 2, 0): 14 extra tile(s)
-- j=9 pi=e tag=('head',): 7 extra tile(s)
-- j=9 pi=e tag=('segEast', 3): 14 extra tile(s)
-- j=9 pi=e tag=('segWest', 1): 14 extra tile(s)
-- j=9 pi=e tag=('segWest', 2): 14 extra tile(s)
-- j=9 pi=e tag=('station', 0, 0): 14 extra tile(s)
-- j=9 pi=e tag=('station', 1, 1): 14 extra tile(s)
-- j=9 pi=e tag=('station', 2, 0): 14 extra tile(s)
-- j=9 pi=o tag=('head',): 7 extra tile(s)
-- j=9 pi=o tag=('segEast', 3): 14 extra tile(s)
-- j=9 pi=o tag=('segWest', 1): 14 extra tile(s)
-- j=9 pi=o tag=('segWest', 2): 14 extra tile(s)
-- j=9 pi=o tag=('station', 0, 0): 14 extra tile(s)
-- j=9 pi=o tag=('station', 1, 1): 14 extra tile(s)
-- j=9 pi=o tag=('station', 2, 0): 14 extra tile(s)

This file is data only.  The drivers, their `Obligations` and the stage
theorem are `Tile.Construction.Passes.Fup.All`, `Tile.Construction.Passes.Fup.Route`, `PassDriverFupPass`,
`Tile.Construction.Passes.Fup.Seam`, `Tile.Construction.Passes.Fup.Stage` and `PassDriverFupFan` (BOARD P11).
`fanLaunchE`/`fanLaunchO` are FAN side 0's launch tiles, the receivers of
`FUP.9`'s handoff.
-/

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

/-- The number of labels of the stock. -/
abbrev labelCount : Nat := 7888
def physics : GluePhysics Label where strength := fun _ => 1
def pos (x y z : ℤ) : Position 3 := ![x, y, z]

/-- The number of stock rows. -/
abbrev stockCount : Nat := 7886

/-- The stock, one row per tile type. -/
def tileRows : List TileRow :=
  Tile.Construction.Passes.Fup.G4Rows.tileRowsG

/-- The stock as a finite set of physical tiles. -/
def tileSet : Finset PhysicalTile := (tileRows.map TileRow.toPhysical).toFinset

/-- `(x, y, z, stock row)`. -/
abbrev Entry := ℤ × ℤ × ℤ × Nat

/-! ## Canonical station and route piece templates -/

-- Shift the stock row of every entry by `n`: pass `j` is pass 1 with rows `+ 876 (j - 1)`.
def shiftEntry (n : Nat) (e : Entry) : Entry := (e.1, e.2.1, e.2.2.1, e.2.2.2 + n)

def shiftEntries (n : Nat) (l : List Entry) : List Entry := l.map (shiftEntry n)

/-- FUP.1, parity e, piece `stationB0`. -/
def j1EStationB0 : List Entry := Tile.Construction.Passes.Fup.TypedTables.stationT .even false
/-- FUP.1, parity e, piece `stationB1`. -/
def j1EStationB1 : List Entry := Tile.Construction.Passes.Fup.TypedTables.stationT .even true
/-- FUP.1, parity e, piece `first`. -/
def j1EFirst : List Entry := Tile.Construction.Passes.Fup.TypedTables.firstT .even
/-- FUP.1, parity e, piece `segEast`. -/
def j1ESegEast : List Entry := Tile.Construction.Passes.Fup.TypedTables.segT .even true
/-- FUP.1, parity e, piece `segWest`. -/
def j1ESegWest : List Entry := Tile.Construction.Passes.Fup.TypedTables.segT .even false
/-- FUP.1, parity e, piece `head`. -/
def j1EHead : List Entry := Tile.Construction.Passes.Fup.TypedTables.headT .even
/-- FUP.1, parity o, piece `stationB0`. -/
def j1OStationB0 : List Entry := Tile.Construction.Passes.Fup.TypedTables.stationT .odd false
/-- FUP.1, parity o, piece `stationB1`. -/
def j1OStationB1 : List Entry := Tile.Construction.Passes.Fup.TypedTables.stationT .odd true
/-- FUP.1, parity o, piece `first`. -/
def j1OFirst : List Entry := Tile.Construction.Passes.Fup.TypedTables.firstT .odd
/-- FUP.1, parity o, piece `segEast`. -/
def j1OSegEast : List Entry := Tile.Construction.Passes.Fup.TypedTables.segT .odd true
/-- FUP.1, parity o, piece `segWest`. -/
def j1OSegWest : List Entry := Tile.Construction.Passes.Fup.TypedTables.segT .odd false
/-- FUP.1, parity o, piece `head`. -/
def j1OHead : List Entry := Tile.Construction.Passes.Fup.TypedTables.headT .odd
-- FUP.2, parity e, piece `stationB0`: FUP.1's, rows shifted by 876.
def j2EStationB0 : List Entry := shiftEntries 876 j1EStationB0
-- FUP.2, parity e, piece `stationB1`: FUP.1's, rows shifted by 876.
def j2EStationB1 : List Entry := shiftEntries 876 j1EStationB1
-- FUP.2, parity e, piece `first`: FUP.1's, rows shifted by 876.
def j2EFirst : List Entry := shiftEntries 876 j1EFirst
-- FUP.2, parity e, piece `segEast`: FUP.1's, rows shifted by 876.
def j2ESegEast : List Entry := shiftEntries 876 j1ESegEast
-- FUP.2, parity e, piece `segWest`: FUP.1's, rows shifted by 876.
def j2ESegWest : List Entry := shiftEntries 876 j1ESegWest
-- FUP.2, parity e, piece `segWestAtHead`: FUP.1's, rows shifted by 876.
-- FUP.2, parity e, piece `head`: FUP.1's, rows shifted by 876.
def j2EHead : List Entry := shiftEntries 876 j1EHead
-- FUP.2, parity o, piece `stationB0`: FUP.1's, rows shifted by 876.
def j2OStationB0 : List Entry := shiftEntries 876 j1OStationB0
-- FUP.2, parity o, piece `stationB1`: FUP.1's, rows shifted by 876.
def j2OStationB1 : List Entry := shiftEntries 876 j1OStationB1
-- FUP.2, parity o, piece `first`: FUP.1's, rows shifted by 876.
def j2OFirst : List Entry := shiftEntries 876 j1OFirst
-- FUP.2, parity o, piece `segEast`: FUP.1's, rows shifted by 876.
def j2OSegEast : List Entry := shiftEntries 876 j1OSegEast
-- FUP.2, parity o, piece `segWest`: FUP.1's, rows shifted by 876.
def j2OSegWest : List Entry := shiftEntries 876 j1OSegWest
-- FUP.2, parity o, piece `segWestAtHead`: FUP.1's, rows shifted by 876.
-- FUP.2, parity o, piece `head`: FUP.1's, rows shifted by 876.
def j2OHead : List Entry := shiftEntries 876 j1OHead
-- FUP.3, parity e, piece `stationB0`: FUP.1's, rows shifted by 1752.
def j3EStationB0 : List Entry := shiftEntries 1752 j1EStationB0
-- FUP.3, parity e, piece `stationB1`: FUP.1's, rows shifted by 1752.
def j3EStationB1 : List Entry := shiftEntries 1752 j1EStationB1
-- FUP.3, parity e, piece `first`: FUP.1's, rows shifted by 1752.
def j3EFirst : List Entry := shiftEntries 1752 j1EFirst
-- FUP.3, parity e, piece `segEast`: FUP.1's, rows shifted by 1752.
def j3ESegEast : List Entry := shiftEntries 1752 j1ESegEast
-- FUP.3, parity e, piece `segWest`: FUP.1's, rows shifted by 1752.
def j3ESegWest : List Entry := shiftEntries 1752 j1ESegWest
-- FUP.3, parity e, piece `segWestAtHead`: FUP.1's, rows shifted by 1752.
-- FUP.3, parity e, piece `head`: FUP.1's, rows shifted by 1752.
def j3EHead : List Entry := shiftEntries 1752 j1EHead
-- FUP.3, parity o, piece `stationB0`: FUP.1's, rows shifted by 1752.
def j3OStationB0 : List Entry := shiftEntries 1752 j1OStationB0
-- FUP.3, parity o, piece `stationB1`: FUP.1's, rows shifted by 1752.
def j3OStationB1 : List Entry := shiftEntries 1752 j1OStationB1
-- FUP.3, parity o, piece `first`: FUP.1's, rows shifted by 1752.
def j3OFirst : List Entry := shiftEntries 1752 j1OFirst
-- FUP.3, parity o, piece `segEast`: FUP.1's, rows shifted by 1752.
def j3OSegEast : List Entry := shiftEntries 1752 j1OSegEast
-- FUP.3, parity o, piece `segWest`: FUP.1's, rows shifted by 1752.
def j3OSegWest : List Entry := shiftEntries 1752 j1OSegWest
-- FUP.3, parity o, piece `segWestAtHead`: FUP.1's, rows shifted by 1752.
-- FUP.3, parity o, piece `head`: FUP.1's, rows shifted by 1752.
def j3OHead : List Entry := shiftEntries 1752 j1OHead
-- FUP.4, parity e, piece `stationB0`: FUP.1's, rows shifted by 2628.
def j4EStationB0 : List Entry := shiftEntries 2628 j1EStationB0
-- FUP.4, parity e, piece `stationB1`: FUP.1's, rows shifted by 2628.
def j4EStationB1 : List Entry := shiftEntries 2628 j1EStationB1
-- FUP.4, parity e, piece `first`: FUP.1's, rows shifted by 2628.
def j4EFirst : List Entry := shiftEntries 2628 j1EFirst
-- FUP.4, parity e, piece `segEast`: FUP.1's, rows shifted by 2628.
def j4ESegEast : List Entry := shiftEntries 2628 j1ESegEast
-- FUP.4, parity e, piece `segWest`: FUP.1's, rows shifted by 2628.
def j4ESegWest : List Entry := shiftEntries 2628 j1ESegWest
-- FUP.4, parity e, piece `segWestAtHead`: FUP.1's, rows shifted by 2628.
-- FUP.4, parity e, piece `head`: FUP.1's, rows shifted by 2628.
def j4EHead : List Entry := shiftEntries 2628 j1EHead
-- FUP.4, parity o, piece `stationB0`: FUP.1's, rows shifted by 2628.
def j4OStationB0 : List Entry := shiftEntries 2628 j1OStationB0
-- FUP.4, parity o, piece `stationB1`: FUP.1's, rows shifted by 2628.
def j4OStationB1 : List Entry := shiftEntries 2628 j1OStationB1
-- FUP.4, parity o, piece `first`: FUP.1's, rows shifted by 2628.
def j4OFirst : List Entry := shiftEntries 2628 j1OFirst
-- FUP.4, parity o, piece `segEast`: FUP.1's, rows shifted by 2628.
def j4OSegEast : List Entry := shiftEntries 2628 j1OSegEast
-- FUP.4, parity o, piece `segWest`: FUP.1's, rows shifted by 2628.
def j4OSegWest : List Entry := shiftEntries 2628 j1OSegWest
-- FUP.4, parity o, piece `segWestAtHead`: FUP.1's, rows shifted by 2628.
-- FUP.4, parity o, piece `head`: FUP.1's, rows shifted by 2628.
def j4OHead : List Entry := shiftEntries 2628 j1OHead
-- FUP.5, parity e, piece `stationB0`: FUP.1's, rows shifted by 3504.
def j5EStationB0 : List Entry := shiftEntries 3504 j1EStationB0
-- FUP.5, parity e, piece `stationB1`: FUP.1's, rows shifted by 3504.
def j5EStationB1 : List Entry := shiftEntries 3504 j1EStationB1
-- FUP.5, parity e, piece `first`: FUP.1's, rows shifted by 3504.
def j5EFirst : List Entry := shiftEntries 3504 j1EFirst
-- FUP.5, parity e, piece `segEast`: FUP.1's, rows shifted by 3504.
def j5ESegEast : List Entry := shiftEntries 3504 j1ESegEast
-- FUP.5, parity e, piece `segWest`: FUP.1's, rows shifted by 3504.
def j5ESegWest : List Entry := shiftEntries 3504 j1ESegWest
-- FUP.5, parity e, piece `segWestAtHead`: FUP.1's, rows shifted by 3504.
-- FUP.5, parity e, piece `head`: FUP.1's, rows shifted by 3504.
def j5EHead : List Entry := shiftEntries 3504 j1EHead
-- FUP.5, parity o, piece `stationB0`: FUP.1's, rows shifted by 3504.
def j5OStationB0 : List Entry := shiftEntries 3504 j1OStationB0
-- FUP.5, parity o, piece `stationB1`: FUP.1's, rows shifted by 3504.
def j5OStationB1 : List Entry := shiftEntries 3504 j1OStationB1
-- FUP.5, parity o, piece `first`: FUP.1's, rows shifted by 3504.
def j5OFirst : List Entry := shiftEntries 3504 j1OFirst
-- FUP.5, parity o, piece `segEast`: FUP.1's, rows shifted by 3504.
def j5OSegEast : List Entry := shiftEntries 3504 j1OSegEast
-- FUP.5, parity o, piece `segWest`: FUP.1's, rows shifted by 3504.
def j5OSegWest : List Entry := shiftEntries 3504 j1OSegWest
-- FUP.5, parity o, piece `segWestAtHead`: FUP.1's, rows shifted by 3504.
-- FUP.5, parity o, piece `head`: FUP.1's, rows shifted by 3504.
def j5OHead : List Entry := shiftEntries 3504 j1OHead
-- FUP.6, parity e, piece `stationB0`: FUP.1's, rows shifted by 4380.
def j6EStationB0 : List Entry := shiftEntries 4380 j1EStationB0
-- FUP.6, parity e, piece `stationB1`: FUP.1's, rows shifted by 4380.
def j6EStationB1 : List Entry := shiftEntries 4380 j1EStationB1
-- FUP.6, parity e, piece `first`: FUP.1's, rows shifted by 4380.
def j6EFirst : List Entry := shiftEntries 4380 j1EFirst
-- FUP.6, parity e, piece `segEast`: FUP.1's, rows shifted by 4380.
def j6ESegEast : List Entry := shiftEntries 4380 j1ESegEast
-- FUP.6, parity e, piece `segWest`: FUP.1's, rows shifted by 4380.
def j6ESegWest : List Entry := shiftEntries 4380 j1ESegWest
-- FUP.6, parity e, piece `segWestAtHead`: FUP.1's, rows shifted by 4380.
-- FUP.6, parity e, piece `head`: FUP.1's, rows shifted by 4380.
def j6EHead : List Entry := shiftEntries 4380 j1EHead
-- FUP.6, parity o, piece `stationB0`: FUP.1's, rows shifted by 4380.
def j6OStationB0 : List Entry := shiftEntries 4380 j1OStationB0
-- FUP.6, parity o, piece `stationB1`: FUP.1's, rows shifted by 4380.
def j6OStationB1 : List Entry := shiftEntries 4380 j1OStationB1
-- FUP.6, parity o, piece `first`: FUP.1's, rows shifted by 4380.
def j6OFirst : List Entry := shiftEntries 4380 j1OFirst
-- FUP.6, parity o, piece `segEast`: FUP.1's, rows shifted by 4380.
def j6OSegEast : List Entry := shiftEntries 4380 j1OSegEast
-- FUP.6, parity o, piece `segWest`: FUP.1's, rows shifted by 4380.
def j6OSegWest : List Entry := shiftEntries 4380 j1OSegWest
-- FUP.6, parity o, piece `segWestAtHead`: FUP.1's, rows shifted by 4380.
-- FUP.6, parity o, piece `head`: FUP.1's, rows shifted by 4380.
def j6OHead : List Entry := shiftEntries 4380 j1OHead
-- FUP.7, parity e, piece `stationB0`: FUP.1's, rows shifted by 5256.
def j7EStationB0 : List Entry := shiftEntries 5256 j1EStationB0
-- FUP.7, parity e, piece `stationB1`: FUP.1's, rows shifted by 5256.
def j7EStationB1 : List Entry := shiftEntries 5256 j1EStationB1
-- FUP.7, parity e, piece `first`: FUP.1's, rows shifted by 5256.
def j7EFirst : List Entry := shiftEntries 5256 j1EFirst
-- FUP.7, parity e, piece `segEast`: FUP.1's, rows shifted by 5256.
def j7ESegEast : List Entry := shiftEntries 5256 j1ESegEast
-- FUP.7, parity e, piece `segWest`: FUP.1's, rows shifted by 5256.
def j7ESegWest : List Entry := shiftEntries 5256 j1ESegWest
-- FUP.7, parity e, piece `segWestAtHead`: FUP.1's, rows shifted by 5256.
-- FUP.7, parity e, piece `head`: FUP.1's, rows shifted by 5256.
def j7EHead : List Entry := shiftEntries 5256 j1EHead
-- FUP.7, parity o, piece `stationB0`: FUP.1's, rows shifted by 5256.
def j7OStationB0 : List Entry := shiftEntries 5256 j1OStationB0
-- FUP.7, parity o, piece `stationB1`: FUP.1's, rows shifted by 5256.
def j7OStationB1 : List Entry := shiftEntries 5256 j1OStationB1
-- FUP.7, parity o, piece `first`: FUP.1's, rows shifted by 5256.
def j7OFirst : List Entry := shiftEntries 5256 j1OFirst
-- FUP.7, parity o, piece `segEast`: FUP.1's, rows shifted by 5256.
def j7OSegEast : List Entry := shiftEntries 5256 j1OSegEast
-- FUP.7, parity o, piece `segWest`: FUP.1's, rows shifted by 5256.
def j7OSegWest : List Entry := shiftEntries 5256 j1OSegWest
-- FUP.7, parity o, piece `segWestAtHead`: FUP.1's, rows shifted by 5256.
-- FUP.7, parity o, piece `head`: FUP.1's, rows shifted by 5256.
def j7OHead : List Entry := shiftEntries 5256 j1OHead
-- FUP.8, parity e, piece `stationB0`: FUP.1's, rows shifted by 6132.
def j8EStationB0 : List Entry := shiftEntries 6132 j1EStationB0
-- FUP.8, parity e, piece `stationB1`: FUP.1's, rows shifted by 6132.
def j8EStationB1 : List Entry := shiftEntries 6132 j1EStationB1
-- FUP.8, parity e, piece `first`: FUP.1's, rows shifted by 6132.
def j8EFirst : List Entry := shiftEntries 6132 j1EFirst
-- FUP.8, parity e, piece `segEast`: FUP.1's, rows shifted by 6132.
def j8ESegEast : List Entry := shiftEntries 6132 j1ESegEast
-- FUP.8, parity e, piece `segWest`: FUP.1's, rows shifted by 6132.
def j8ESegWest : List Entry := shiftEntries 6132 j1ESegWest
-- FUP.8, parity e, piece `segWestAtHead`: FUP.1's, rows shifted by 6132.
-- FUP.8, parity e, piece `head`: FUP.1's, rows shifted by 6132.
def j8EHead : List Entry := shiftEntries 6132 j1EHead
-- FUP.8, parity o, piece `stationB0`: FUP.1's, rows shifted by 6132.
def j8OStationB0 : List Entry := shiftEntries 6132 j1OStationB0
-- FUP.8, parity o, piece `stationB1`: FUP.1's, rows shifted by 6132.
def j8OStationB1 : List Entry := shiftEntries 6132 j1OStationB1
-- FUP.8, parity o, piece `first`: FUP.1's, rows shifted by 6132.
def j8OFirst : List Entry := shiftEntries 6132 j1OFirst
-- FUP.8, parity o, piece `segEast`: FUP.1's, rows shifted by 6132.
def j8OSegEast : List Entry := shiftEntries 6132 j1OSegEast
-- FUP.8, parity o, piece `segWest`: FUP.1's, rows shifted by 6132.
def j8OSegWest : List Entry := shiftEntries 6132 j1OSegWest
-- FUP.8, parity o, piece `segWestAtHead`: FUP.1's, rows shifted by 6132.
-- FUP.8, parity o, piece `head`: FUP.1's, rows shifted by 6132.
def j8OHead : List Entry := shiftEntries 6132 j1OHead
-- FUP.9, parity e, piece `stationB0`: FUP.1's, rows shifted by 7008.
def j9EStationB0 : List Entry := shiftEntries 7008 j1EStationB0
-- FUP.9, parity e, piece `stationB1`: FUP.1's, rows shifted by 7008.
def j9EStationB1 : List Entry := shiftEntries 7008 j1EStationB1
-- FUP.9, parity e, piece `first`: FUP.1's, rows shifted by 7008.
def j9EFirst : List Entry := shiftEntries 7008 j1EFirst
-- FUP.9, parity e, piece `segEast`: FUP.1's, rows shifted by 7008.
def j9ESegEast : List Entry := shiftEntries 7008 j1ESegEast
-- FUP.9, parity e, piece `segWest`: FUP.1's, rows shifted by 7008.
def j9ESegWest : List Entry := shiftEntries 7008 j1ESegWest
-- FUP.9, parity e, piece `segWestAtHead`: FUP.1's, rows shifted by 7008.
-- FUP.9, parity e, piece `head`: FUP.1's, rows shifted by 7008.
def j9EHead : List Entry := shiftEntries 7008 j1EHead
-- FUP.9, parity o, piece `stationB0`: FUP.1's, rows shifted by 7008.
def j9OStationB0 : List Entry := shiftEntries 7008 j1OStationB0
-- FUP.9, parity o, piece `stationB1`: FUP.1's, rows shifted by 7008.
def j9OStationB1 : List Entry := shiftEntries 7008 j1OStationB1
-- FUP.9, parity o, piece `first`: FUP.1's, rows shifted by 7008.
def j9OFirst : List Entry := shiftEntries 7008 j1OFirst
-- FUP.9, parity o, piece `segEast`: FUP.1's, rows shifted by 7008.
def j9OSegEast : List Entry := shiftEntries 7008 j1OSegEast
-- FUP.9, parity o, piece `segWest`: FUP.1's, rows shifted by 7008.
def j9OSegWest : List Entry := shiftEntries 7008 j1OSegWest
-- FUP.9, parity o, piece `segWestAtHead`: FUP.1's, rows shifted by 7008.
-- FUP.9, parity o, piece `head`: FUP.1's, rows shifted by 7008.
def j9OHead : List Entry := shiftEntries 7008 j1OHead
/-- FAN side 0's launch tile at parity e, frame cell `(-1,1,1)`: the receiver
of `FUP.9`'s handoff (its `zm` is the label `FUP.9`'s head exposes on `zp`). -/
def fanLaunchE : List Entry := [
  ((-1), 1, 1, 7884)
]
/-- FAN side 0's launch tile at parity o, frame cell `(-1,1,1)`: the receiver
of `FUP.9`'s handoff (its `zm` is the label `FUP.9`'s head exposes on `zp`). -/
def fanLaunchO : List Entry := [
  ((-1), 1, 1, 7885)
]


end Tile.Construction.Passes.Fup.PieceGenerated
