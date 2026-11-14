/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.CombInst
import Tile.MW17.Lemmas.F13Records
import Tile.MW17.Lemmas.F9PUFinite
import Tile.MW17.Lemmas.SeedBelow
import Tile.MW17.Lemmas.ShapeFacts
import Tile.MW17.Lemmas.ShapeFactsOfEP
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# GB4 (`MW17.section6_blocker`): the Section 6 blocking assembly

Under the fixed-target setup of `thm_6_1` there is a producible assembly with no tile at height
`h = 10m` that conflicts with every h-successful path.  This is exactly the conclusion of Theorem C
(`MW17.Comb.combination`), whose three premises are discharged by F5 (`SeedBelow`), F9
(`pu_finite_instance`) and F13 (`record_exists`), as in `Lemmas.Thm61Core`; the `.ne` step turns
"below `hHeight m`" into "not at `hHeight m`".
-/

namespace MW17.GB4

open Tile Tile.ATAM Tile.Blocks MW17

universe u v

theorem section6_blocker_shape {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (hEP : MW17.ShapeFacts S N m) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight m) ∧
      ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1 := by
  obtain ⟨α, hα, hlow, hblock⟩ := MW17.Comb.combination S htemp m
    (MW17.SeedBelow.seed_lt_hHeight S N m hEP)
    (MW17.F9.pu_finite_instance S htemp N hN m hEP)
    (MW17.F13.record_exists S htemp N hN m hEP)
  exact ⟨α, hα, fun p hp => (hlow p hp).ne, hblock⟩

theorem section6_blocker_proof {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    ∃ α : S.State, S.Producible α ∧ (∀ p ∈ α.1.support, p 1 ≠ hHeight m) ∧
      ∀ P : List (PTile Label), HSuccessful S m P → ConflictsWith P α.1 :=
  section6_blocker_shape S htemp N hN m
    (MW17.shapeFacts_of_equivalentProductions S htemp N hN m R hEP)

end MW17.GB4
