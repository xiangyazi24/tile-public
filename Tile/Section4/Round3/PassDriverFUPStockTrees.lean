/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverFUPPieceGenerated
public import Tile.Checker.IndexTree
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated

@[expose] public section

/-!
# Index trees of the FUP stock rows

The lookup trees of `PassDriverFUPStockFast`, one per list part of `tileRows`, built by
`T.ofList`. Their `wfB` and `toList` facts are the generic `T.ofList_mem_wf` and
`T.flatMap_ofList`; no literal tree and no per-part kernel check is needed (they replace the
generated module `PassDriverFUPStockTreeRows`).  The receiver buckets are computed from the row
codes in `PassDriverFUPStock` and need no tree.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.PassDriverFUPPieceGenerated

open Tile.Checker.IndexTree

/-- The trees of `tileRows`, one per list part. -/
noncomputable def stockRowParts : List (T TileRow) :=
  [tileRowsPart000, tileRowsPart001, tileRowsPart002, tileRowsPart003, tileRowsPart004, tileRowsPart005, tileRowsPart006, tileRowsPart007].map T.ofList

theorem stockRowParts_wf : ∀ t ∈ stockRowParts, t.wfB = true := T.ofList_mem_wf _

theorem stockRowParts_toList : stockRowParts.flatMap T.toList = tileRows := by
  rw [stockRowParts, T.flatMap_ofList]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, tileRows, List.append_assoc]

end Tile.Section4.Round3.PassDriverFUPPieceGenerated
