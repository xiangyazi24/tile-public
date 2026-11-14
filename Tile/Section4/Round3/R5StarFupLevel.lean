/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarCbpLevel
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
# The FUP passes as grid levels (colored one-step proof §4.6, FUP part)

FUP pass `j` at parity `p` of a word of length `L` is, in its own frame, the level
`fupLevel j p` of `R5StarGridNodup`:

* station of column `a`: the cells of `PassDriverFupTables.stationTable j p b` (read bit `b`;
  `stationOrigin` of the FUP driver puts column `a` at `(32 a, 0, 0)`);
* last column: the return prefix `prefixTable j p` and the east segment `segTable j p true`;
* not-last columns: the west segment `segTable j p false`;
* first column: the head `headTable j p`.

`fupLevel_ok`: all checks of one pass.  `fup_fup_ok`: pass `j` and pass `j + 1` (opposite
parity, offset `(0,17,7)`, same read word) pass the pair checks (the template comparison of
`PassDriverFupSeam.seam_apart`, here for the source tables).  `cbp_fup_ok`: the last CBP phase
and the first FUP pass (offset `(0,17,0)`) under written-bit = read-bit coupling (the §5.3
boundary slice).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarFupLevel

open Tile.ATAM Tile.Geometry
open Tile.Section4.Round3.R5StarGridNodup
open Tile.Section4.Round3.R5StarCbpLevel (toPt cbpLevel writeRead)

/-- The cells of a FUP entry table. -/
def entryPts (t : List PassDriverFUPPieceGenerated.Entry) : List Pt :=
  t.map fun e => toPt (PassDriverFUPPieceGenerated.decodeEntry e).1

/-- The bits of a FUP column: its read bit. -/
def fupDom : List Bits := [(false, false, 0), (true, false, 0)]

/-- **FUP pass `j` at parity `p` as a level.** -/
def fupLevel (j : Fin 9) (p : Bool) : LevelData where
  dom := fupDom
  S := fun d => entryPts (PassDriverFupTables.stationTable j p d.1)
  Lst := entryPts (PassDriverFupRouteTables.prefixTable j p) ++
    entryPts (PassDriverFupRouteTables.segTable j p true)
  NL := entryPts (PassDriverFupRouteTables.segTable j p false)
  Fst := entryPts (PassDriverFupRouteTables.headTable j p)

/-- The column coupling of two passes: the same read bit. -/
def readRead (d d' : Bits) : Bool := d.1 == d'.1

/-! ## Passes `1..8` are pass `0` on the grid

A level reads only the cells of the pass tables. The tables of pass `j + 1` are those of pass `1`
with every stock row shifted by `876 j` (`shiftEntries`, generated that way), and a row shift
does not move a cell. So every pass is the same level as pass `0`, and the checks of all passes
reduce to the checks of pass `0`: two level checks and two pair checks instead of thirty-four. -/

/-- A row shift does not move the cells of a table. -/
theorem entryPts_shiftEntries (n : ℕ) (t : List PassDriverFUPPieceGenerated.Entry) :
    entryPts (PassDriverFUPPieceGenerated.shiftEntries n t) = entryPts t := by
  simp only [entryPts, PassDriverFUPPieceGenerated.shiftEntries, List.map_map]
  rfl

/-- Nor does it after a column shift. -/
theorem entryPts_shiftX_shiftEntries (dx : ℤ) (n : ℕ) (t : List PassDriverFUPPieceGenerated.Entry) :
    entryPts ((PassDriverFUPPieceGenerated.shiftEntries n t).map (PassDriverFupRouteTables.shiftX dx)) =
      entryPts (t.map (PassDriverFupRouteTables.shiftX dx)) := by
  simp only [entryPts, PassDriverFUPPieceGenerated.shiftEntries, List.map_map]
  rfl

/-- The cells of the pass-`0` station table (the representative for every pass). -/
def stationPts0 (p b : Bool) : List Pt := entryPts (PassDriverFupTables.stationTable 0 p b)

/-- The cells of the pass-`0` return prefix. -/
def prefixPts0 (p : Bool) : List Pt := entryPts (PassDriverFupRouteTables.prefixTable 0 p)

/-- The cells of the pass-`0` segments. -/
def segPts0 (p east : Bool) : List Pt := entryPts (PassDriverFupRouteTables.segTable 0 p east)

/-- The cells of the pass-`0` head. -/
def headPts0 (p : Bool) : List Pt := entryPts (PassDriverFupRouteTables.headTable 0 p)

theorem stationPts_eq (j : Fin 9) (p b : Bool) :
    entryPts (PassDriverFupTables.stationTable j p b) = stationPts0 p b := by
  unfold stationPts0
  fin_cases j <;> cases p <;> cases b <;>
    first | exact entryPts_shiftEntries _ _ | rfl

theorem prefixPts_eq (j : Fin 9) (p : Bool) :
    entryPts (PassDriverFupRouteTables.prefixTable j p) = prefixPts0 p := by
  unfold prefixPts0 PassDriverFupRouteTables.prefixTable
  fin_cases j <;> cases p <;>
    first | exact entryPts_shiftX_shiftEntries _ _ _ | rfl

theorem segPts_eq (j : Fin 9) (p east : Bool) :
    entryPts (PassDriverFupRouteTables.segTable j p east) = segPts0 p east := by
  unfold segPts0 PassDriverFupRouteTables.segTable
  fin_cases j <;> cases p <;> cases east <;>
    first | exact entryPts_shiftX_shiftEntries _ _ _ | rfl

theorem headPts_eq (j : Fin 9) (p : Bool) :
    entryPts (PassDriverFupRouteTables.headTable j p) = headPts0 p := by
  unfold headPts0 PassDriverFupRouteTables.headTable
  fin_cases j <;> cases p <;>
    first | exact entryPts_shiftX_shiftEntries _ _ _ | rfl

/-- **Every FUP pass is the pass-`0` level.** -/
theorem fupLevel_eq (j : Fin 9) (p : Bool) : fupLevel j p = fupLevel 0 p := by
  simp only [fupLevel, stationPts_eq, prefixPts_eq, segPts_eq, headPts_eq]

theorem fupLevel_ok_0_false : (fupLevel 0 false).ok = true := by decide +kernel

theorem fupLevel_ok_0_true : (fupLevel 0 true).ok = true := by decide +kernel

theorem fupLevel_ok (j : Fin 9) (p : Bool) : (fupLevel j p).OK := by
  apply LevelData.ok_sound
  rw [fupLevel_eq]
  cases p
  · exact fupLevel_ok_0_false
  · exact fupLevel_ok_0_true

theorem fup_fup_ok_0_false : pairOK (fupLevel 0 false) (fupLevel 1 true) 7 readRead = true := by
  decide +kernel

theorem fup_fup_ok_0_true : pairOK (fupLevel 0 true) (fupLevel 1 false) 7 readRead = true := by
  decide +kernel

theorem fup_fup_ok (j : Fin 9) (hj : j.val < 8) (p : Bool) :
    pairOK (fupLevel j p) (fupLevel (j + 1) (!p)) 7 readRead = true := by
  rw [fupLevel_eq j, fupLevel_eq (j + 1)]
  cases p
  · have h := fup_fup_ok_0_false
    rwa [fupLevel_eq 1] at h
  · have h := fup_fup_ok_0_true
    rwa [fupLevel_eq 1] at h

theorem cbp_fup_ok_false : pairOK (cbpLevel false) (fupLevel 0 true) 0 writeRead = true := by
  decide +kernel

theorem cbp_fup_ok_true : pairOK (cbpLevel true) (fupLevel 0 false) 0 writeRead = true := by
  decide +kernel


theorem cbp_fup_ok (odd : Bool) : pairOK (cbpLevel odd) (fupLevel 0 (!odd)) 0 writeRead = true := by
  cases odd
  · exact cbp_fup_ok_false
  · exact cbp_fup_ok_true

end Tile.Section4.Round3.R5StarFupLevel

#print axioms Tile.Section4.Round3.R5StarFupLevel.fupLevel_ok
#print axioms Tile.Section4.Round3.R5StarFupLevel.fup_fup_ok
#print axioms Tile.Section4.Round3.R5StarFupLevel.cbp_fup_ok
