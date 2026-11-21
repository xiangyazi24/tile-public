/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.SelectTable
public import Tile.Construction.Select.PhysicalCarriedWord
public import Tile.Construction.Select.BF1eSelect
public import Tile.Construction.Select.BF2eSelect
public import Tile.Construction.Select.BF3eSelect

@[expose] public section

/-!
# The even SELECT tables of the installed sides

`evenTable`, moved out of `Tile.Construction.Family.FamNativeSelected2` (same namespace, same full name).
-/

set_option autoImplicit false

namespace Tile.Construction.Family.FamNativeSelected2

/-- The even SELECT table of installed side `d` (`Tile.Construction.Family.Select.evenData d`). -/
def evenTable : Fin 4 → Tile.Construction.Select.Select.BFSelectTable
  | 0 => Tile.Construction.Select.Select.BF.selTable
  | 1 => Tile.Construction.Select.Select.BF1e.selTable
  | 2 => Tile.Construction.Select.Select.BF2e.selTable
  | 3 => Tile.Construction.Select.Select.BF3e.selTable

end Tile.Construction.Family.FamNativeSelected2
