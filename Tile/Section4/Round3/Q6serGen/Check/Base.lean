/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- GENERATED Q6SER STOCK CHECK. DO NOT EDIT BY HAND. -/
module
public import Tile.Section4.Round3.Q6serGen.Stock

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

theorem stock_rows_wf : stock.rows.wfB = true :=
  Tile.Checker.LocatedTree.render_wf (fun _ => Tile.Checker.ReaderStock.Row.render) rowsDescTree

theorem stock_count : stock.count = 107216 := rfl

end Tile.Section4.Round3.Q6serGen
