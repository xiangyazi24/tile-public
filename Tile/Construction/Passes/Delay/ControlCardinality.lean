/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Control
public import Mathlib.Data.Fintype.Card

@[expose] public section


/-! Source control-domain cardinalities from the17-point output-phase formula.
No phase lookup table is used: strict spacing proves distinct output phases,
and the defining range supplies every output phase. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.Control

abbrev LiveControlState := {s : DState // (keyOf s).live = true}

end Tile.Construction.Passes.Delay.Control
