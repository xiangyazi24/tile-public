/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.ShapeFacts
import Tile.MW17.Lemmas.WholeSeedCage
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# F5 (frozen target): SeedBelow for the source seed

`hbelow` of the combination theorem (ANSWER §15 L3) in the frozen vocabulary: under the frozen
`thm_6_1` binders, every source seed cell is below `hHeight m = 10m`, and also strictly below
`hHeight m - 1` (the batch1 form `y(q) + 1 < h`).  Obtained from the whole-seed cage
`MW17.WholeSeedCage.core_whole_original_seed_support_cage` (p2m, compiled clean), which gives
`p 1 < 2m`; no singleton-seed fact is needed.

Consumers: F17 (`hbelow`), F18/F19 (`hseed`), F22.
-/

namespace MW17.SeedBelow

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v
variable {Label : Type v} [DecidableEq Label]

theorem seed_below (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m) :
    ∀ q, S.seed q ≠ none → q 1 + 1 < hHeight m := by
  intro q hq
  have hc := hEP.cage q hq
  have hm := scaleInt_pos m
  have hh : hHeight m = 10 * scaleInt m := rfl
  omega

/-- The form `hbelow` of the combination theorem. -/
theorem seed_lt_hHeight (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m) :
    ∀ q, S.seed q ≠ none → q 1 < hHeight m := fun q hq => by
  have := seed_below S N m hEP q hq
  omega

/-- The form `hseed` of F18/F19 (`Lemmas.NoHighExtension`, `Lemmas.LowTerminal`). -/
theorem seed_support_lt_hHeight (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m) :
    ∀ p ∈ S.seed.support, p 1 < hHeight m :=
  fun p hp => seed_lt_hHeight S N m hEP p hp

end MW17.SeedBelow
