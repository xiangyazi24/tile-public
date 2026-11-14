/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5SpellStoreClassProved

set_option autoImplicit false

namespace Tile.Section4.Round3.Static45

theorem q6eBF : R5BFNamespaceCensus.Q6ECodebookBF :=
  R5CodebookPremisesProved.q6eCodebookBF

theorem retBF : R5BFNamespaceCensus.RetCodebookBF :=
  R5CodebookPremisesProved.retCodebookBF

theorem cbp : R5SeedRootedNative.CBPCodebookNamespaced :=
  R5CodebookPremisesProved.cbpCodebookNamespaced

theorem spellEven : R5TakeLastClosed.SpellStoreClass false :=
  R5SpellStoreClassProved.spellStoreClass false

theorem spellOdd : R5TakeLastClosed.SpellStoreClass true :=
  R5SpellStoreClassProved.spellStoreClass true

/-- The entire original five-field StaticFacts is now a native term,
    with neither a data hypothesis nor an arbitrary family choice. -/
theorem native_staticFacts : R5TakeLastClosed.StaticFacts :=
  ⟨q6eBF, retBF, cbp, spellEven, spellOdd⟩

end Tile.Section4.Round3.Static45

#print axioms Tile.Section4.Round3.Static45.q6eBF
#print axioms Tile.Section4.Round3.Static45.retBF
#print axioms Tile.Section4.Round3.Static45.cbp
#print axioms Tile.Section4.Round3.Static45.spellEven
#print axioms Tile.Section4.Round3.Static45.spellOdd
#print axioms Tile.Section4.Round3.Static45.native_staticFacts
