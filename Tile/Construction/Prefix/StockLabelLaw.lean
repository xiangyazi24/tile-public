/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.StockNumbering

@[expose] public section


/-!
# Law of the pinned label tables

A rule label code found by `Tile.Construction.Prefix.StockNumbering.labOld` has a pinned code `c <
107720` with `labNew c` equal to it (`labOld_some`). `labOld` keeps the pinned code its search finds
only when `labNew` takes it back to the rule code, so the law is read off the definition; no entry
of the generated tables is checked. The binary search is sound by induction (`searchIn_some`).
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockNumbering

open Tile.Checker.IndexTree

/-- **Label law.** The pinned code `labOld` finds for a rule code maps back to it. -/
theorem labOld_some {x c : Nat} (h : labOld x = some c) : c < 107720 ∧ labNew c = x := by
  unfold labOld at h
  dsimp only at h
  obtain ⟨m, -, hm⟩ := Option.bind_eq_some_iff.mp h
  split at hm
  next hc => cases hm; exact hc
  next => cases hm

end Tile.Construction.Prefix.StockNumbering
