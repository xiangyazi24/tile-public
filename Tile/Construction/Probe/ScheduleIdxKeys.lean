/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderProbeTemplates

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx
open Tile.Geometry Tile.Construction.Prefix.Q6serGen

abbrev Key := ℤ × ℤ × ℤ
def keyPos (p : Position 3) : Key := (p 0, p 1, p 2)

/-- The station geometries with coordinates decoded to keys. -/
def pgeomK (g : Nat) : List Key := (pgeom g).map keyPos

theorem pgeom_key (g : Nat) : (pgeom g).map keyPos = pgeomK g := rfl

end Tile.Construction.Probe.ScheduleIdx
