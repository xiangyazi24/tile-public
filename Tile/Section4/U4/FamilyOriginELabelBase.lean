/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FamilyOriginEProbeData

@[expose] public section


/-! The pinned origin-e codebook, read through a balanced index tree. -/

set_option autoImplicit false

namespace Tile.Section4.U4.FamilyOriginELabelBase

open Tile.Checker.IndexTree
open Tile.Section4.U4.FamilyOriginEProbeData

/-- The string spelled by a native label code. -/
def labelAt (i : Nat) : String := (nativeLabelsTree.get? i).getD ""

/-- A bounded kernel check of strict neighboring codebook order. -/
def ordered (lo n : Nat) : Bool :=
  (List.range n).all fun k => decide (labelAt (lo + k) < labelAt (lo + k + 1))

/-- Extract any individual neighboring inequality from one checked segment. -/
theorem adjacent_of_ordered (lo n i : Nat) (h : ordered lo n = true)
    (hlo : lo ≤ i) (hhi : i < lo + n) : labelAt i < labelAt (i + 1) := by
  have hb := List.all_eq_true.mp h (i - lo) (List.mem_range.mpr (by omega : i - lo < n))
  have heq : lo + (i - lo) = i := by omega
  simpa only [heq] using (of_decide_eq_true hb)

end Tile.Section4.U4.FamilyOriginELabelBase
