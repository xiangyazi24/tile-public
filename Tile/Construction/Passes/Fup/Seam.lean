/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.Route
public import Tile.Construction.Passes.Shift
public import Tile.Construction.Passes.Fup.SeamTables
public import Tile.Construction.Passes.Fup.HandoffCheck

@[expose] public section


/-!
# The seam between two FUP passes (BOARD P11)

Pass `FUP.(j+1)` at parity `p` and base offset `u` is followed by pass
`FUP.(j+2)` at parity `!p` and base offset `u + (0,17,7)` (the source analysis, verified
against the instrumented `fup_replay.py` trace).  This module proves:

* `fup_pass_handoff`: the whole pass, including the head's last tile, is
  forced, and ends with the next pass's first launch the unique enabled
  move.  The handoff is the `zp` face of the head's last tile, which carries
  the next pass's launch label since the generator correction
  (`gen_round5_fup_lean.py`, `relabel_route`, 2026-09-28).
* `fup_seam`: at the end of that run the next pass's whole hypothesis
  `FullCut` holds.  Its blockers are cells this pass placed: the read guard
  of bit `b` is this pass's station reading `b` at the same slot (the row is
  copied unchanged, `lift.copy_driver`), the nonfinal exit guard a west
  segment, the final exit guard the east segment, the launch parent and the
  head guard `(-1,8,4)` this pass's head.  Its vacancy is carried over from
  the start (`Vac`, the next pass's footprint vacant) because no cell this
  pass places is a cell of the next pass's footprint (`seam_apart`, from the
  kernel check `seamOK` and the slot bookkeeping `Role`).

The only hypotheses of `fup_seam` are this pass's `FullCut` and the next
pass's footprint being vacant at the start; the latter is the stage-level
reservation a stage theorem carries from pass to pass.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Seam

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Driver
open Tile.Construction.Passes.Fup.PieceGenerated
open Tile.Construction.Passes.Fup.Fup
open Tile.Construction.Passes.Fup.Tables
open Tile.Construction.Passes.Fup.All
open Tile.Construction.Passes.Fup.RouteTables
open Tile.Construction.Passes.Fup.Route
open Tile.Construction.Passes.Fup.PassTables

open Tile.Construction.Passes.Fup.SeamTables

/-! ## The vertical offset between passes -/

/-- The offset from one pass to the next. -/
def V : Position 3 := pos 0 17 7

/-! ## Bits of a row -/

/-! ## Slot bookkeeping -/

/-! ## The seam check, both parities -/

variable {S : System 3 Label} {p : Bool} {j : Fin 9} {b : Bool} {w : List Bool} {u : Position 3}

/-! ## The placements of a whole pass -/

variable (S p j b w u) in
/-! ## The next pass's footprint -/

/-! ## The whole pass and the handoff -/

/-! ## The seam -/

end Tile.Construction.Passes.Fup.Seam
