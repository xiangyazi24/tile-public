/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# The parity of a post-SELECT pass

`passParity`, moved out of `Tile.Construction.Align.PaceJ` (same namespace, same full name) so that
the outgoing-source dispatch vocabulary need not import `Tile.Construction.Align.PaceJ`.
-/

set_option autoImplicit false

namespace Tile.Construction.Align.PaceJ

/-- The parity of post-SELECT pass `i`: `p₀` (SELECT's parity) flipped `i + 1` times, one flip
per keyed return. -/
def passParity (p₀ : Bool) : ℕ → Bool
  | 0 => !p₀
  | i + 1 => !(passParity p₀ i)

end Tile.Construction.Align.PaceJ
