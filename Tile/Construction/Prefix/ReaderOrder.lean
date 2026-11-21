/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderTemplates
import all Init.Prelude

@[expose] public section


/-! The existing Q6SER driver order check, independent of station routes. -/

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

/-- **The order facts hold at every station.** -/
theorem qorderOK_all (s : QState) : ∀ b, qorderOK s b = true := by
  cases s <;> intro b <;> cases b <;> decide

#print axioms qorderOK_all

end Tile.Construction.Prefix.Q6serGen
