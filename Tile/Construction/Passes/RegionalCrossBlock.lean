/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.SpatialBlock
public import Tile.Construction.Passes.Declared
public import Tile.Construction.Probe.Probe
public import Tile.Checker.FiniteSingletonRouteEffect

@[expose] public section


/-!
# Regional pass safety and chronological projection

The CrossBlock locality and block-family theorems supply all attachment
reasoning. This module records the actual joint placement subsequence, scopes
the entry frontier, and adapts a probe pass to its finite physical view.
Projection is a safety statement; reaching the completed phase is separate.
The probe adapter retains an explicit bound on the isolated initial support.
Neither a PassCut nor the joint block invariant supplies that bound.
-/

set_option autoImplicit false
open Tile.ATAM Tile.Geometry

namespace Tile.Construction.Probe.CrossBlock

variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable {U : System d Label} {N : ℕ}

/-- Chronological placements of a window run. -/
def WindowRun.placements {W : Set (Position d)} (R : WindowRun U W N) :
    List U.Placement :=
  List.ofFn fun i => ⟨R.pos i, R.tile i⟩

end Tile.Construction.Probe.CrossBlock

namespace Tile.ATAM.ForcedPrefix

open Tile.Construction.Probe.CrossBlock
variable {d : ℕ} {Label : Type*} [DecidableEq Label]
variable {U : System d Label} {N : ℕ} {ι : Type*} {blk : ι → Block d Label}

end Tile.ATAM.ForcedPrefix
