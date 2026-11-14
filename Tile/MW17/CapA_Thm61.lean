/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_defs
import Tile.MW17.Thm_MW17_shape
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MW17

open Tile Tile.ATAM Tile.Blocks

/-- **Theorem 6.1**, fixed-target form (repaired shape statement, E3), at the printed threshold
`N ≥ 10 |S.tileSet|`: for every planar temperature-1 system `S`, every scale `m` and every valid
`m`-block representation `R`, if the represented seed has the support of the target seed and the seed
and every producible terminal assembly map cleanly, then the represented terminal supports differ from
the terminal supports of the flipped-L system `T_N`.  The printed statement omits the clean clauses and
is false (`Errata.LatentRail.printed_thm_6_1_shape_only_false`).  The production-equivalence negation and
the global-clean form are corollaries (`Thm_MW17_ten.lean`). Target and simulator label universes are
independent. -/
theorem thm_6_1.{u, v}
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 10 * S.tileSet.card ≤ N) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hseed : SeedShapeMatches S N m R)
    (hseedClean : R.MapsCleanly (SliceEmbedding.sameDimension 2) S.seed)
    (hterminalClean : ∀ a : S.State,
      S.Producible a → S.Terminal a →
        R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1) :
    ¬ EquivalentTerminalShapes S N m R := by
  intro hshapes
  exact shapeFacts_false_of_printed_threshold S htemp N hN m
    (shapeFacts_of_clean_terminal_shapes S htemp N m R
      hshapes hseed hseedClean hterminalClean)

end MW17
