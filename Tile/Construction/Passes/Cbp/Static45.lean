/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.SpellStoreClassProved

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Static45

theorem q6eBF : Tile.Construction.Labels.BFNamespaceCensus.Q6ECodebookBF :=
  Tile.Construction.Family.CodebookPremisesProved.q6eCodebookBF

theorem retBF : Tile.Construction.Labels.BFNamespaceCensus.RetCodebookBF :=
  Tile.Construction.Family.CodebookPremisesProved.retCodebookBF

theorem cbp : Tile.Construction.Seed.RootedNative.CBPCodebookNamespaced :=
  Tile.Construction.Family.CodebookPremisesProved.cbpCodebookNamespaced

end Tile.Construction.Passes.Cbp.Static45

#print axioms Tile.Construction.Passes.Cbp.Static45.q6eBF
#print axioms Tile.Construction.Passes.Cbp.Static45.retBF
#print axioms Tile.Construction.Passes.Cbp.Static45.cbp
