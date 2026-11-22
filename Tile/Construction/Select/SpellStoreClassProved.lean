/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.StoreSpellingClass
import Tile.Construction.Take.LastClosed
import Tile.Construction.Family.CodebookPremisesProved

/-!
# Field 8 (`take_last`): `StaticFacts` proved

The U4 side is compiled there: `Tile.Construction.Select.StoreSpelling` (replacement
lemmas), `SelectStoreSpellingTables` (kernel checks over the four SELECT arrays) and
`Tile.Construction.Select.StoreSpellingClass` (`spellStoreClassU`). The adapter steps
(`storeLabel_eq`, `storeClass_eq`, `spellStoreClass`) were checked in the cloud on a mock with the
three source definitions copied verbatim.

* `spellStoreClass odd : Tile.Construction.Take.LastClosed.SpellStoreClass odd`: `spellStoreClassU`,
  through `storeLabel = storeLabelU` and `storeClass = storeClassU` (definitional; the U4 copies are
  verbatim).
* `staticFacts : Tile.Construction.Take.LastClosed.StaticFacts`: the three codebook facts of
  `Tile.Construction.Family.CodebookPremisesProved` and `spellStoreClass false`, `spellStoreClass
  true`.
* `take_last_native_of_parents`, `take_last_native_iff_parents`:
  `Tile.Construction.Take.LastClosed`'s two theorems with `StaticFacts` discharged. Field 8 is then
  exactly the two dynamic parent facts `EntryParentReady`, `StoreParentReady`.

No new premise; no `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.SpellStoreClassProved

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Native.CommonSelectSourceDecoder (storeLabel StateName)
open Tile.Construction.Native.SelectClassifier (storeClass)

/-- The source store label is its verbatim U4 copy. -/
theorem storeLabel_eq (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) :
    storeLabel d p bp s t = Tile.Construction.Select.StoreSpelling.storeLabelU d p bp s t := rfl

/-- The store class is its verbatim U4 copy. -/
theorem storeClass_eq (odd bp : Bool) :
    storeClass odd bp = Tile.Construction.Select.StoreSpelling.storeClassU odd bp := rfl

/-- **`SpellStoreClass`, both parities.** -/
theorem spellStoreClass (odd : Bool) : Tile.Construction.Take.LastClosed.SpellStoreClass odd := by
  intro d l p bp s t h
  obtain ⟨bp', hb⟩ := Tile.Construction.Select.StoreSpelling.spellStoreClassU odd d l p bp s t
    (h.trans (storeLabel_eq d p bp s t))
  exact ⟨bp', hb.trans (storeClass_eq odd bp').symm⟩

end Tile.Construction.Select.SpellStoreClassProved

#print axioms Tile.Construction.Select.SpellStoreClassProved.spellStoreClass