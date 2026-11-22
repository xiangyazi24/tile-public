/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Native.SelectClassifierRowNames
public import Tile.Construction.Select.SkipRows

@[expose] public section


/-!
# Source SELECT row names for native skip-row classification

The source classifier and skip-row decoder express the same state-name lookup
under separate `RowNames` predicates. This module transfers the generic data
certificate to the decoder and applies its take classification.
-/
set_option autoImplicit false

namespace Tile.Construction.Select.RowNamesTransfer

open Tile.Construction.Select.Select
open Tile.Construction.Native.SelectClassifier (selectData renderedCommit)

/-- Every row in source SELECT data supplies the two names required by the
skip-row decoder, by unfolding the identical lookup predicates. -/
theorem selectData_skipRowNames (d : Fin 4) (odd : Bool) (r : Row)
    (hr : r ∈ (selectData d odd).rows) : Tile.Construction.Select.SkipRows.RowNames r := by
  simpa [Tile.Construction.Select.SkipRows.RowNames,
      Tile.Construction.Native.SelectClassifier.RowNames] using
    Tile.Construction.Native.SelectClassifier.selectData_rowNames d odd r hr

end Tile.Construction.Select.RowNamesTransfer

#print axioms Tile.Construction.Select.RowNamesTransfer.selectData_skipRowNames
