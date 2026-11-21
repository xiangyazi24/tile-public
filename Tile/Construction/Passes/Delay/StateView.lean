/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Control

@[expose] public section


/-! Semantic control view for the source DELAY spelling. The primary state,
transition and key rules live in `Tile.Construction.Passes.Delay.Control`; this view contains
no generated ordinal names or physical row table. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StateView

open Tile.Construction.Passes.Delay.Control

abbrev StateView := Tile.Construction.Passes.Delay.Control.StateView

def view (s : DState) : StateView := s.val

abbrev stateName := Tile.Construction.Passes.Delay.Control.stateName

end Tile.Construction.Passes.Delay.StateView
