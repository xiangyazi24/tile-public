/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Definitions.Def_MW17_defs
import Tile.MW17.Lemmas.RepLemma58
import Tile.MW17.Lemmas.ShapeFactsOfEP
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace MW17

/-- **Lemma 5.8, repaired** (PLAN §3 row REP; F r01 §3.7; MW17 L1196-1206): for an
h-successful path whose visible glue on `ℓ` (abscissa `|S|(3m+1) + 2m + 3/2`) is in `V^s_P`,
there are `v < i < j` with the properties recorded in `Lemma58Pair`. -/
theorem lemma_5_8.{u, v} {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N))
    (P : List (PTile Label)) (hP : HSuccessful S m P)
    (s : Side) (hvis : VisibleOnEllIn S m P s) :
    ∃ i j, Lemma58Pair S m P s i j :=
  Rep58.lemma_5_8_proof S htemp N hN m
    (MW17.shapeFacts_of_equivalentProductions S htemp N hN m R hEP) P hP s hvis

end MW17
