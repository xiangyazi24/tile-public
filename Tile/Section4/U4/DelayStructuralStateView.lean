/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.DelayStructuralControl

@[expose] public section


/-! Semantic control view for the source DELAY spelling. The primary state,
transition and key rules live in `DelayStructuralControl`; this view contains
no generated ordinal names or physical row table. -/

set_option autoImplicit false

namespace Tile.Section4.U4.DelayStructuralStateView

open Tile.Section4.U4.DelayStructuralControl

abbrev StateView := DelayStructuralControl.StateView

def view (s : DState) : StateView := s.val

abbrev stateName := DelayStructuralControl.stateName
abbrev sourceStateName := DelayStructuralControl.sourceStateName

end Tile.Section4.U4.DelayStructuralStateView
