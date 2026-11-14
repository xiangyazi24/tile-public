/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarGridNodup
public import Tile.Section4.Round3.R5StarOutgoingSource
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData

@[expose] public section


/-!
# The CBP rows as grid levels (colored one-step proof §4.6, CBP part)

A CBP row (the SELECT row, every ALIGN/PACE phase) of a word of length `L` is, in its own
frame, the level `cbpLevel odd` of `R5StarGridNodup`:

* station of column `a`: the slot positions of `(cbpData side odd).slots b bp` (read bit `b`,
  written bit `bp`; the positions do not depend on the side, `slotPts_side`);
* last column: the exit extra `(31,2,0)`, the keyed-return tail and its first lower segment;
* not-last columns: a middle lower segment of the keyed return;
* first column: the keyed-return head (without the next row's LU).

`cbpLevel_ok`: every check of one CBP level passes.  `cbp_cbp_ok`: two consecutive rows
(parities `odd`, `!odd`) pass the pair checks when the written bit of a column of the lower row
is the read bit of the same column of the upper row.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarCbpLevel

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.R5StarGridNodup
open Tile.Section4.Round3.R5StarOutgoingSource (cbpData)

/-- Lattice point of a position. -/
def toPt (p : Position 3) : Pt := (p 0, p 1, p 2)

/-- The slot points of a CBP station. -/
def slotPts (side : Fin 4) (odd b bp : Bool) : List Pt :=
  ((cbpData side odd).slots b bp).map fun s => toPt s.1

/-- **The slot points do not depend on the side.** -/
theorem slotPts_side (side : Fin 4) (odd b bp : Bool) :
    slotPts side odd b bp = slotPts 0 odd b bp := by
  fin_cases side <;> cases odd <;> cases b <;> cases bp <;> decide +kernel

/-- The keyed-return pieces in column coordinates (`sh k` puts piece `k` at column `k - 1`
plus `x = 31`). -/
def retShift : Pt := (31, 0, 0)

/-- The last-column component: extra, tail, first lower segment. -/
def cbpLst : List Pt :=
  (31, 2, 0) :: (R5OutBtermLiftJ.tailC.map (· + retShift) ++
    (R5OutBtermLiftJ.segC .first).map (· + retShift))

/-- The not-last component: a middle lower segment. -/
def cbpNL : List Pt := (R5OutBtermLiftJ.segC .middle).map (· + retShift)

/-- The first-column component: the head path (`sh 0 = (-1,0,0)`). -/
def cbpFst : List Pt := (R5OutBtermLiftJ.headPiece.map Prod.fst).map (· + (-1, 0, 0))

/-- The bits of a CBP column: read bit, written bit. -/
def cbpDom : List Bits :=
  [(false, false, 0), (false, true, 0), (true, false, 0), (true, true, 0)]

/-- **A CBP row as a level.** -/
def cbpLevel (odd : Bool) : LevelData where
  dom := cbpDom
  S := fun d => slotPts 0 odd d.1 d.2.1
  Lst := cbpLst
  NL := cbpNL
  Fst := cbpFst

theorem cbpLevel_ok_false : (cbpLevel false).ok = true := by decide +kernel

theorem cbpLevel_ok_true : (cbpLevel true).ok = true := by decide +kernel

theorem cbpLevel_ok (odd : Bool) : (cbpLevel odd).OK := by
  cases odd
  · exact LevelData.ok_sound cbpLevel_ok_false
  · exact LevelData.ok_sound cbpLevel_ok_true

/-- The column coupling of two consecutive CBP rows: written bit below = read bit above. -/
def writeRead (d d' : Bits) : Bool := d.2.1 == d'.1

theorem cbp_cbp_ok_false : pairOK (cbpLevel false) (cbpLevel true) 0 writeRead = true := by
  decide +kernel

theorem cbp_cbp_ok_true : pairOK (cbpLevel true) (cbpLevel false) 0 writeRead = true := by
  decide +kernel

theorem cbp_cbp_ok (odd : Bool) : pairOK (cbpLevel odd) (cbpLevel (!odd)) 0 writeRead = true := by
  cases odd
  · exact cbp_cbp_ok_false
  · exact cbp_cbp_ok_true

end Tile.Section4.Round3.R5StarCbpLevel

#print axioms Tile.Section4.Round3.R5StarCbpLevel.slotPts_side
#print axioms Tile.Section4.Round3.R5StarCbpLevel.cbpLevel_ok
#print axioms Tile.Section4.Round3.R5StarCbpLevel.cbp_cbp_ok
