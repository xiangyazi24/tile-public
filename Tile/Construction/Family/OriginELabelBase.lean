/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.OriginEProbeData

@[expose] public section


/-! The pinned origin-e codebook, read through a balanced index tree. -/

set_option autoImplicit false

namespace Tile.Construction.Family.OriginELabelBase

open Tile.Checker.IndexTree
open Tile.Construction.Family.OriginEProbeData

/-- The string spelled by a native label code. -/
def labelAt (i : Nat) : String := (nativeLabelsTree.get? i).getD ""

end Tile.Construction.Family.OriginELabelBase
