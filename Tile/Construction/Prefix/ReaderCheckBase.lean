/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Q6SER STOCK CHECK, BY RULE (refactor F1). -/
module
public import Tile.Construction.Prefix.ReaderStock

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Checker.IndexTree Tile.Checker.TreeStock

/-- The stock is the rule-generated stock. -/
theorem stock_eq_gen : stock = Tile.Construction.Prefix.Stock.stock := rfl

/-- **The stock certificate, by rule** (`GenStock.ok` at a variable rule; no table is evaluated). -/
theorem stock_ok_gen : stock.OK (N := labelCount) := stock_eq_gen ▸ Tile.Construction.Prefix.Stock.stock_ok

theorem stock_rows_wf : stock.rows.wfB = true := stock_ok_gen.rows_wf

end Tile.Construction.Prefix.Q6serGen
