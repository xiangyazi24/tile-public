/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5NativeSelectClassifierRowNames
public import Tile.Section4.Round3.R5SelectSkipRows

@[expose] public section


/-!
# Source SELECT row names for native skip-row classification

The source classifier and skip-row decoder express the same state-name lookup
under separate `RowNames` predicates. This module transfers the generic data
certificate to the decoder and applies its take classification.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5SelectRowNamesBridge

open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.R5NativeSelectClassifier (selectData renderedCommit)

/-- Every row in source SELECT data supplies the two names required by the
skip-row decoder, by unfolding the identical lookup predicates. -/
theorem selectData_skipRowNames (d : Fin 4) (odd : Bool) (r : Row)
    (hr : r ∈ (selectData d odd).rows) : R5SelectSkipRows.RowNames r := by
  simpa [R5SelectSkipRows.RowNames, R5NativeSelectClassifier.RowNames] using
    R5NativeSelectClassifier.selectData_rowNames d odd r hr

/-- An actual read-zero, write-one SELECT row renders to installed stock and
the native take class at every geometric station. -/
theorem selectData_renderedCommit_isTake (d : Fin 4) (odd : Bool) (k : ℕ)
    (r : Row) (hr : r ∈ (selectData d odd).rows)
    (hread : r.b = false) (hwrite : r.bp = true) :
    renderedCommit d odd true r ∈
        (Tile.Section4.U4.FamilySelect.physicalFamily d).stock ∧
      Tile.Section4.Round3.R5CommonSelectSourceDecoder.IsTake d k
        (renderedCommit d odd true r) :=
  Tile.Section4.Round3.R5SelectSkipRows.renderedCommit_isTake d odd k r hr hread hwrite
    (selectData_skipRowNames d odd r hr)

end Tile.Section4.Round3.R5SelectRowNamesBridge

#print axioms Tile.Section4.Round3.R5SelectRowNamesBridge.selectData_skipRowNames
#print axioms Tile.Section4.Round3.R5SelectRowNamesBridge.selectData_renderedCommit_isTake
