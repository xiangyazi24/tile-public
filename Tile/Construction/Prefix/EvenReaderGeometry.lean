/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Prefix.EvenRoute
import Tile.Construction.Prefix.ReaderSchedule

/-! # Geometry and face support of the original even reader prefix

The eight reader entries retain the actual even station's restored HEAD LU.
The seven internal reader edges have their original positions and directions;
all source faces lie on the input/output, except the explicit other EN branch.
This module does not assume or prove whole-family receiver uniqueness.
-/
set_option autoImplicit false
namespace Tile.Construction.Prefix.EvenReaderGeometry
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.EvenRoute
open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole ordinal out)

/-- Exact original reader entry at every one of its eight ordinals. -/
theorem reader_cell (s : State) (b : Bool) (i : Fin 8) :
    cell s b i.val =
      (readerPos b (readerRoles[i.val]),
        Tile.Construction.Prefix.EvenStation.spellTile
          (Tile.Construction.Prefix.EvenStation.reader s b (readerRoles[i.val]))) := by
  have bound : i.val < (seg s b .reader).length := by
    simpa only [seg, spellMoves, List.length_map, readerRoles, List.length_cons,
      List.length_nil] using i.isLt
  have entry := cell_seg s b .reader i.val bound
  simpa only [segStart, before, List.length_nil, Nat.zero_add, seg, spellMoves,
    List.getElem_map] using entry

private theorem source_ordinal (k : Edge) : ordinal k < 8 := by cases k <;> decide
private theorem next_ordinal (k : Edge) : ordinal k + 1 < 8 := by cases k <;> decide

/-- The source edge's current cell is the same full emitted reader move. -/
theorem reader_current (s : State) (b : Bool) (k : Edge) :
    cell s b (ordinal k) =
      (readerPos b (sourceRole k), Tile.Construction.Prefix.EvenStation.spellTile
        (Tile.Construction.Prefix.EvenStation.reader s b (sourceRole k))) := by
  have entry := reader_cell s b ⟨ordinal k, source_ordinal k⟩
  cases k <;> exact entry

/-- The next cell is the original chronological reader successor. -/
theorem reader_next (s : State) (b : Bool) (k : Edge) :
    cell s b (ordinal k + 1) =
      (readerPos b (targetRole k), Tile.Construction.Prefix.EvenStation.spellTile
        (Tile.Construction.Prefix.EvenStation.reader s b (targetRole k))) := by
  have entry := reader_cell s b ⟨ordinal k + 1, next_ordinal k⟩
  cases k <;> exact entry

/-- The reader's source positions step along the reader's own output faces. -/
theorem readerPos_step (b : Bool) (k : Edge) :
    nbr (readerPos b (sourceRole k)) (out b k) = readerPos b (targetRole k) := by
  cases k <;> cases b <;> decide

/-- Source constructor geometry, independent of semantic-state enumeration. -/
theorem reader_step (s : State) (b : Bool) (k : Edge) :
    nbr (cell s b (ordinal k)).1 (out b k) = (cell s b (ordinal k + 1)).1 := by
  rw [reader_current, reader_next]
  exact readerPos_step b k

/-- The interface's geometrically chosen output is the original source output. -/
theorem reader_outDir (s : State) (b : Bool) (k : Edge) :
    outDir s b (ordinal k) = out b k := outDir_eq (reader_step s b k)

/-- The original source input of a reader edge. -/
def readerInput (b : Bool) : Edge → Direction 3
  | .lu => zm
  | .ln | .pb | .en => xm
  | .bl => zp
  | .branch => if b then ym else yp
  | .back => xp

/-- The chronological input is induced by the actual preceding reader edge. -/
theorem reader_inDir (s : State) (b : Bool) (k : Edge) :
    inDir s b (ordinal k) = readerInput b k := by
  cases k with
  | lu => rfl
  | ln =>
    change (outDir s b (ordinal .lu)).opposite = xm
    rw [reader_outDir]
    rfl
  | pb =>
    change (outDir s b (ordinal .ln)).opposite = xm
    rw [reader_outDir]
    rfl
  | bl =>
    change (outDir s b (ordinal .pb)).opposite = zp
    rw [reader_outDir]
    rfl
  | en =>
    change (outDir s b (ordinal .bl)).opposite = xm
    rw [reader_outDir]
    rfl
  | branch =>
    change (outDir s b (ordinal .en)).opposite = (if b then ym else yp)
    rw [reader_outDir]
    cases b <;> rfl
  | back =>
    change (outDir s b (ordinal .branch)).opposite = xp
    rw [reader_outDir]
    rfl

/-- Restoring the actual HEAD LU removes the artificial entry patch; every
nonblank face of an actual even reader was present in its original raw tile. -/
theorem reader_raw (s : State) (b : Bool) (r : Role) (d : Direction 3)
    (face : Tile.Construction.Prefix.EvenStation.reader s b r d ≠ none) :
    rawTile false s b r d ≠ none := by
  intro blank
  apply face
  by_cases head : s = .head <;> by_cases lu : r = .lu <;>
    simp_all [Tile.Construction.Prefix.EvenStation.reader, readerTile]

/-- The full spelled source move has exactly the designated support, retaining
EN's second read branch as the explicit exception. -/
theorem reader_support (s : State) (b : Bool) (k : Edge) :
    Support s b (ordinal k) := by
  intro d face
  rw [reader_current] at face
  have typed : Tile.Construction.Prefix.EvenStation.reader s b (sourceRole k) d ≠ none :=
    (spellTile_blank _ _).not.mp face
  have raw := reader_raw s b (sourceRole k) d typed
  rw [reader_inDir, reader_outDir]
  by_contra outside
  push Not at outside
  apply raw
  cases k <;> cases b <;>
    simp_all [sourceRole, ordinal, readerInput, out, enOther, rawTile]

/-- The first original even reader exposes the original incoming zm face. -/
theorem reader_lu_input (s : State) (b : Bool) :
    (cell s b 0).2 zm ≠ none := by
  change (cell s b (ordinal .lu)).2 zm ≠ none
  rw [reader_current]
  apply (spellTile_blank _ _).not.mpr
  by_cases head : s = .head <;>
    simp [Tile.Construction.Prefix.EvenStation.reader, readerTile, rawTile, sourceRole, head, zm,
        xp]

#check reader_support
#print axioms reader_support
#check reader_lu_input
#print axioms reader_lu_input

end Tile.Construction.Prefix.EvenReaderGeometry
