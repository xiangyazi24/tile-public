/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_defs
import Tile.MW17.Setup

/-!
# Frozen/native MW17 zones and constants

The frozen source at 7b72466be00a4979047e2512c7d0009c2e150126
keeps a list-path vocabulary and stores doubled line coordinates in integers.
The native setup stores the line coordinate in rationals.  The comparisons
below preserve this factor of two and compare the actual threshold expression
consumed by frozen `drafts/CapA_Thm61.lean.txt:12`.

The height comparison is already `MW17.TypedToList.hHeight_eq`, imported from
`Tile.MW17.Lemmas.TypedToList` by its consumers.  There is no separate frozen
`columnCount` declaration: its occurrences in the pinned MW17 package are in
the reused native `port/Tile/MW17/Setup.lean.txt` itself.
-/

set_option autoImplicit false

namespace MW17.Compatibility.Vocabulary

open Tile Tile.ATAM

universe u

/-- The frozen simulation zone and the native zone have the same three rectangles. -/
theorem simulationZone_eq (m : ℕ+) (N : ℕ) :
    _root_.MW17.simulationZone m N = Tile.MW17.zone N (Blocks.scaleInt m) := rfl

/-- The frozen doubled integer line coordinate is twice the native rational coordinate. -/
theorem ell2_eq {Label : Type u} [DecidableEq Label]
    (S : System 2 Label) (m : ℕ+) :
    (_root_.MW17.ell2 S m : ℚ) =
      2 * Tile.MW17.ellX S.tileSet.card m.val := by
  unfold _root_.MW17.ell2 Tile.MW17.ellX
  push_cast
  ring

/-- The literal width bound consumed by frozen Theorem 6.1 is the native threshold. -/
theorem consumed_threshold_eq {Label : Type u} [DecidableEq Label]
    (S : System 2 Label) :
    20 * (S.tileSet.card + 1) = Tile.MW17.threshold S.tileSet.card := rfl

end MW17.Compatibility.Vocabulary

#print axioms MW17.Compatibility.Vocabulary.simulationZone_eq
#print axioms MW17.Compatibility.Vocabulary.ell2_eq
#print axioms MW17.Compatibility.Vocabulary.consumed_threshold_eq
