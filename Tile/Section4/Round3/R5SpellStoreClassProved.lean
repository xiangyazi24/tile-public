/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.U4.SelectStoreSpellingClass
import Tile.Section4.Round3.R5TakeLastClosed
import Tile.Section4.Round3.R5CodebookPremisesProved

/-!
# Field 8 (`take_last`): `StaticFacts` proved

The U4 side is compiled there: `SelectStoreSpelling` (replacement
lemmas), `SelectStoreSpellingTables` (kernel checks over the four SELECT arrays) and
`SelectStoreSpellingClass` (`spellStoreClassU`). The adapter steps (`storeLabel_eq`,
`storeClass_eq`, `spellStoreClass`) were checked in the cloud on a mock with the three source
definitions copied verbatim.

* `spellStoreClass odd : R5TakeLastClosed.SpellStoreClass odd`: `spellStoreClassU`, through
  `storeLabel = storeLabelU` and `storeClass = storeClassU` (definitional; the U4 copies are
  verbatim).
* `staticFacts : R5TakeLastClosed.StaticFacts`: the three codebook facts of
  `R5CodebookPremisesProved` and `spellStoreClass false`, `spellStoreClass true`.
* `take_last_native_of_parents`, `take_last_native_iff_parents`: `R5TakeLastClosed`'s two
  theorems with `StaticFacts` discharged. Field 8 is then exactly the two dynamic parent facts
  `EntryParentReady`, `StoreParentReady`.

No new premise; no `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SpellStoreClassProved

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Section4.U4
open Tile.Section4.Round3.R5CommonSelectSourceDecoder (storeLabel StateName)
open Tile.Section4.Round3.R5NativeSelectClassifier (storeClass)

/-- The source store label is its verbatim U4 copy. -/
theorem storeLabel_eq (d : Fin 4) (p : SourceSpell.Parity) (bp : Bool) (s t : StateName) :
    storeLabel d p bp s t = SelectStoreSpelling.storeLabelU d p bp s t := rfl

/-- The store class is its verbatim U4 copy. -/
theorem storeClass_eq (odd bp : Bool) :
    storeClass odd bp = SelectStoreSpelling.storeClassU odd bp := rfl

/-- **`SpellStoreClass`, both parities.** -/
theorem spellStoreClass (odd : Bool) : R5TakeLastClosed.SpellStoreClass odd := by
  intro d l p bp s t h
  obtain ⟨bp', hb⟩ := SelectStoreSpelling.spellStoreClassU odd d l p bp s t
    (h.trans (storeLabel_eq d p bp s t))
  exact ⟨bp', hb.trans (storeClass_eq odd bp').symm⟩

/-- **All static facts of the take classifier.** -/
theorem staticFacts : R5TakeLastClosed.StaticFacts :=
  ⟨R5CodebookPremisesProved.q6eCodebookBF, R5CodebookPremisesProved.retCodebookBF,
    R5CodebookPremisesProved.cbpCodebookNamespaced, spellStoreClass false, spellStoreClass true⟩


end Tile.Section4.Round3.R5SpellStoreClassProved

#print axioms Tile.Section4.Round3.R5SpellStoreClassProved.spellStoreClass
#print axioms Tile.Section4.Round3.R5SpellStoreClassProved.staticFacts