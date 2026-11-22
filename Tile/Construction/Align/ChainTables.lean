/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Align.PaceParity
public import Tile.Construction.Family.FamNativeSelected2Even
public import Tile.Construction.Select.SelectTable
public import Tile.Construction.Select.BF0oSelect
public import Tile.Construction.Select.BF1oSelect
public import Tile.Construction.Select.BF2oSelect
public import Tile.Construction.Select.BF3oSelect

@[expose] public section

/-!
# The BF tables of the post-SELECT passes

`oddTable`, `sideTable`, `phaseT`, moved out of `Tile.Construction.Align.Chain` (same namespace,
same full names).
-/

set_option autoImplicit false

namespace Tile.Construction.Align.Chain

open Tile.Construction.Select.Select
open Tile.Construction.Align.PaceJ (passParity)

/-- The four odd SELECT tables of the installed sides (`BF{d}o`). -/
def oddTable : Fin 4 → BFSelectTable
  | 0 => Tile.Construction.Select.Select.BF0o.selTable
  | 1 => Tile.Construction.Select.Select.BF1o.selTable
  | 2 => Tile.Construction.Select.Select.BF2o.selTable
  | 3 => Tile.Construction.Select.Select.BF3o.selTable

/-- The certified BF table of side `side` at parity `odd`. -/
def sideTable (side : Fin 4) (odd : Bool) : BFTable :=
  if odd then (oddTable side).base else (Tile.Construction.Family.FamNativeSelected2.evenTable
                                          side).base

/-- **The table of post-SELECT pass `i`**: side `side`, parity `passParity p₀ i` (`p₀` SELECT's
parity), so consecutive passes have opposite parity by construction, as the keyed returns spell
(`launchSpell … parity` targets `parityName (!parity)`). -/
def phaseT (side : Fin 4) (p₀ : Bool) (i : ℕ) : BFTable := sideTable side (passParity p₀ i)

end Tile.Construction.Align.Chain
