/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.WindowRunAppend

@[expose] public section


/-!
# Effects and chronological runs of a window run

These facts use the legal recorded placements and their raw state updates.
Scoped frontier uniqueness is not needed for occupancy, vacancy, support, or
the existence of the canonical finite production run.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.CrossBlock.WindowRun

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable {S : System d Label} {W : Set (Position d)} {N : ℕ}
variable (R : WindowRun S W N)

/-- Drop the first placement while retaining the same canonical states. -/
def tail (P : WindowRun S W (N + 1)) : WindowRun S W N where
  state i := P.state i.succ
  pos i := P.pos i.succ
  tile i := P.tile i.succ
  legal i := by
    rw [Fin.succ_castSucc]
    exact P.legal i.succ
  next_raw i := by
    rw [Fin.succ_castSucc]
    exact P.next_raw i.succ
  unique i p hp t := by
    rw [Fin.succ_castSucc]
    exact P.unique i.succ p hp t

end Tile.Construction.Probe.CrossBlock.WindowRun
