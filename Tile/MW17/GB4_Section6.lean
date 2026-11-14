/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_defs
import Tile.MW17.Lemmas.GB4Proof
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace MW17

/-- **Section 6 blocking assembly** (PLAN §3 row GB4, the open node; F r01 §3.10 G5; MW17
L1903-1918): under the fixed-target setup there is a producible assembly with no tile at height
`h = 10m` that conflicts with every h-successful path. -/
theorem section6_blocker.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight m) ∧
      ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1 := by
  exact MW17.GB4.section6_blocker_proof S htemp N hN m R hEP

end MW17
