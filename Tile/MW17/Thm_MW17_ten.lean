/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.CapA_Thm61
import Tile.MW17.Errata.Thm61Shape
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Corollaries of Theorem 6.1 at the printed inventory threshold

Theorem 6.1 itself is `MW17.thm_6_1` (`CapA_Thm61`).  Here: the global-clean form and the full
production-equivalence form, both consequences of it.
-/

namespace MW17

open Tile Tile.ATAM Tile.Blocks

/-- Corollary of `MW17.thm_6_1`: the printed shape data (seed shape match and equal terminal
shapes) cannot hold at `10 |U|` when every producible simulator assembly maps cleanly. -/
theorem not_printedShapeData_of_globalClean.{u, v}
    {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 10 * S.tileSet.card ≤ N) (m : ℕ+)
    (R : Representation 2 2 m
      (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hclean : ∀ a : S.State, S.Producible a →
      R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1) :
    ¬ (SeedShapeMatches S N m R ∧ EquivalentTerminalShapes S N m R) := by
  rintro ⟨hseed, hshapes⟩
  exact thm_6_1 S htemp N hN m R hseed
    (hclean S.seedState (System.seed_producible S))
    (fun a ha _ => hclean a ha) hshapes

/-- Corollary of `MW17.thm_6_1`: fixed-target production-equivalence form with the printed
`10 |U|` threshold.  `EquivalentProductions` carries the clean mapping and (bridge) the printed shape
data, so no clean clause appears among the hypotheses. -/
theorem not_equivalentProductions_flippedL.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 10 * S.tileSet.card ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N)))) :
    ¬ Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N) := by
  intro hEP
  exact not_printedShapeData_of_globalClean S htemp N hN m R hEP.clean
    (Tile.MW17.ErrataProofSteps.equivalentProductions_implies_printed_shape_data
      S N m R hEP)

end MW17
