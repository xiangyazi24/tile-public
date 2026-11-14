/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.CrossBlock

@[expose] public section


/-!
# Structural constructors for window runs

The empty run and one-step prepend mirror the constructors for `ForcedPrefix`.
They record legality and uniqueness only inside the chosen window; attachments
outside it remain unrestricted. The caller separately establishes that planned
route positions lie in the window.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.CrossBlock.WindowRun

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable {U : System d Label} {W : Set (Position d)} {N : ℕ}

/-- The empty window run has one state and no placements. -/
def nil (start : U.State) : WindowRun U W 0 where
  state := fun _ => start
  pos := Fin.elim0
  tile := Fin.elim0
  legal := fun i => i.elim0
  next_raw := fun i => i.elim0
  unique := fun i => i.elim0

/-- Prepend one attachment whose frontier is unique inside `W`. -/
def prepend
    (tail : WindowRun U W N)
    (start : U.State)
    (pos : Position d)
    (tile : TileType d (GluePort Label))
    (enabled : U.CanAttach start pos tile)
    (unique : ∀ p ∈ W, ∀ t,
      U.CanAttach start p t ↔ (p = pos ∧ t = tile))
    (next : U.attachState start pos tile enabled = tail.state 0) :
    WindowRun U W (N + 1) where
  state := Fin.cons start tail.state
  pos := Fin.cons pos tail.pos
  tile := Fin.cons tile tail.tile
  legal i := by
    cases i using Fin.cases with
    | zero => exact enabled
    | succ j => exact tail.legal j
  next_raw i := by
    cases i using Fin.cases with
    | zero =>
        change (tail.state 0).1 = start.1.place pos tile
        rw [← next]
        exact U.attachState_val start pos tile enabled
    | succ j => simpa using tail.next_raw j
  unique i p hp t := by
    cases i using Fin.cases with
    | zero => simpa using unique p hp t
    | succ j => simpa using tail.unique j p hp t

end Tile.Section4.Round3.CrossBlock.WindowRun
