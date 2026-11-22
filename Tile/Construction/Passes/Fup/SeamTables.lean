/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.PassTables
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Init.Prelude

@[expose] public section


/-!
# FUP pass-to-pass seam tables (BOARD P11)

Pass `FUP.(j+2)` (state `j + 1`) at the flipped parity sits `(0,17,7)` above
pass `FUP.(j+1)` (the source analysis, verified against the instrumented `fup_replay.py`
trace).  This module holds the finite facts of the seam between them:

* `nextLU j p`: the next pass's first launch `(-1,18,8)` in the westmost
  station frame of this pass (`(-1,1,1) + (0,17,7)`), the tile the head's
  last tile hands off to;
* the next pass's carried blockers are cells this pass places
  (`readGuard_placed`, `exitGuard_placed`, `parent_placed`,
  `headGuard_placed`);
* `seamOK j p`: no cell of this pass's pieces meets a cell of the next pass's
  pieces at pitch offset `d ∈ {-1,0,1}`, except for the piece/offset pairs in
  `exList`, which cannot occur in a real row
  (`Tile.Construction.Passes.Fup.Seam.role_not_excluded`). Checked on keys (`nkey`), like
  `Tile.Construction.Passes.Fup.PassTables.disjB`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.SeamTables

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.Fup
open Tile.Construction.Passes.Fup.Tables
open Tile.Construction.Passes.Fup.RouteTables
open Tile.Construction.Passes.Fup.PassTables

/-! ## The next pass's launch -/

/-- The next pass's first launch, in the westmost station frame of this
pass: the launch tile of state `j + 1` at the flipped parity. -/
def nextLU (j : Fin 9) (p : Bool) : Entry := (-1, 18, 8, launchRow (j + 1) (!p))

theorem nextLU_cell (j : Fin 9) (p : Bool) : (nextLU j p).cell = (nextLU 0 p).cell := (rfl)

/-! ## Translated cells -/

/-- A cell translated by `v`. -/
def shiftV (v : Cell) (c : Cell) : Cell := (c.1 + v.1, c.2.1 + v.2.1, c.2.2 + v.2.2)

/-! ## Pieces -/

/-- The six piece kinds of a pass. -/
inductive PieceId
  | st0 | st1 | pre | segW | segE | head
  deriving DecidableEq, Repr

/-- The zero-origin table of a piece kind. -/
def pieceOf (j : Fin 9) (p : Bool) : PieceId → List Entry
  | .st0 => stationTable j p false
  | .st1 => stationTable j p true
  | .pre => prefixTable j p
  | .segW => segTable j p false
  | .segE => segTable j p true
  | .head => headTable j p

/-! ## The next pass's blockers are cells of this pass -/

private theorem readGuard_placed_one : ∀ (p b : Bool),
    ∃ e ∈ stationTable 0 p b, e.cell = shiftV (0, 17, 7) (readGuardCell b) := by
  intro p b
  refine exists_of_cells (stationTable_cells0 p b) ?_
  have e : shiftV (0, 17, 7) (readGuardCell b) =
      Tile.Geometry.Shear.shP (Tile.Geometry.Shear.nsP
        (Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY b)
        (2, Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY b, 0)) := by
    cases b <;> decide
  rw [e]
  exact Tile.Construction.Passes.Fup.Cells.station_store_end _ b b

theorem readGuard_placed : ∀ (j : Fin 9) (p b : Bool),
    ∃ e ∈ stationTable j p b, e.cell = shiftV (0, 17, 7) (readGuardCell b) := by
  intro j p b
  rw [stationTable_shift j p b]
  exact exists_shiftEntries (P := fun c => c = shiftV (0, 17, 7) (readGuardCell b))
    (readGuard_placed_one p b)

private theorem exitGuard_placed_one : ∀ (p final : Bool),
    ∃ e ∈ segTable 0 p final, e.cell = shiftV (0, 17, 7) (exitGuardCell final) := by
  intro p final
  refine exists_of_cells (segTable_cells0 p final) ?_
  have e : shiftV (0, 17, 7) (exitGuardCell final) = Tile.Geometry.Shear.shP
      (31, (if final then 18 else 19 : ℤ), (if final then 1 else 0 : ℤ)) := by
    cases final <;> decide
  rw [e, List.map_append]
  exact List.mem_append_left _ (Tile.Construction.Passes.Fup.Cells.LoR_marker final)

theorem exitGuard_placed : ∀ (j : Fin 9) (p final : Bool),
    ∃ e ∈ segTable j p final, e.cell = shiftV (0, 17, 7) (exitGuardCell final) := by
  intro j p final
  rw [segTable_shift j p final]
  exact exists_shiftEntries (P := fun c => c = shiftV (0, 17, 7) (exitGuardCell final))
    (exitGuard_placed_one p final)

private theorem headGuard_placed_one : ∀ (p : Bool),
    ∃ e ∈ headTable 0 p, e.cell = shiftV (0, 17, 7) ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) := by
  intro p
  refine exists_of_cells (headTable_cells0 p) ?_
  have e : shiftV (0, 17, 7) ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) = ((-1 : ℤ), (25 : ℤ), (11 : ℤ)) := by
    decide
  rw [e]
  exact Tile.Construction.Passes.Fup.Cells.HR_guard

theorem headGuard_placed : ∀ (j : Fin 9) (p : Bool),
    ∃ e ∈ headTable j p, e.cell = shiftV (0, 17, 7) ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) := by
  intro j p
  rw [headTable_shift j p]
  exact exists_shiftEntries (P := fun c => c = shiftV (0, 17, 7) ((-1 : ℤ), (8 : ℤ), (4 : ℤ)))
    (headGuard_placed_one p)

/-! ## Extents -/

theorem pieceOf_x (j : Fin 9) (p : Bool) (a : PieceId) :
    ∀ e ∈ pieceOf j p a, -3 ≤ e.cell.1 ∧ e.cell.1 ≤ 32 := by
  intro e he
  cases a with
  | st0 => have := stationTable_extent j p false e he; omega
  | st1 => have := stationTable_extent j p true e he; omega
  | pre => have := prefix_x j p e (List.mem_append_left _ he); omega
  | segW => have := segTable_x j p false e he; omega
  | segE => have := segTable_x j p true e he; omega
  | head => have := head_x j p e he; omega

end Tile.Construction.Passes.Fup.SeamTables
