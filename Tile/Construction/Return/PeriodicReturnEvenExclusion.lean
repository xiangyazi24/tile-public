/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Cross-parity exclusion for the actual periodic-return production family.
No enumeration of roles, physical tiles or source-port natural indices.
-/
module
public import Tile.Construction.Return.PeriodicReturnFibres

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Return.PeriodicReturnFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.Index
open Tile.Construction.Prefix.Return

theorem prefix_char (head tail : String) (i : Nat) (h : i < head.toList.length) :
    (head ++ tail).toList[i]? = head.toList[i]? := by
  rw [String.toList_append]
  exact List.getElem?_append_left h

/-- Direct adapter to the production family-fibre API. -/
theorem family_fibre_eq (e : Direction 3) (p : Port) :
    family.fibre e (some (spell p)) =
      recipe.stock.filter (fun t => t e = some (spell p)) := by
  simp only [family, Tile.Construction.Family.Family.fibre, Recipe.family_stock]

theorem family_entrance_fibre (i : Fin 34) :
    family.fibre (entranceNextInDir i) (some (spell (.entrance (i.val + 1)))) =
      {faces (.entrance ⟨i.val + 1, by omega⟩)} := by
  rw [family_fibre_eq]
  exact entrance_stock_fibre i

end Tile.Construction.Return.PeriodicReturnFibres

#print axioms Tile.Construction.Return.PeriodicReturnFibres.family_entrance_fibre
