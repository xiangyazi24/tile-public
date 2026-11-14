/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.ShapeFactsOfEP
import Tile.MW17.Lemmas.F13Records
import Tile.MW17.Lemmas.LemmaT
import Tile.MW17.Lemmas.GrowsProduced
import Tile.MW17.Lemmas.SeedBelow
import Tile.MW17.Lemmas.RepKey
import Tile.MW17.Lemmas.ClaimU
import Tile.ATAM.Paths.Compatible
set_option autoImplicit false
set_option relaxedAutoImplicit false


namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

/-! ## Observation A.2 -/

theorem observation_A2_general {d e : ℕ} {Label : Type*} {TLabel : Type*}
    [DecidableEq Label] [DecidableEq TLabel] {m : ℕ+}
    (S : System d Label) (T : System e TLabel)
    (R : Representation d e m (TileType d (GluePort Label)) (TileType e (GluePort TLabel)))
    (slice : SliceEmbedding e d)
    (hEP : Tile.Simulation.EquivalentProductions R slice S T) :
    {D : Set (Position e) | ∃ a : S.State, S.Producible a ∧ S.Terminal a ∧
        (R.represented slice a.1).support = D} =
      {D | ∃ b : T.State, T.Producible b ∧ T.Terminal b ∧ b.1.support = D} := by
  ext D
  constructor
  · rintro ⟨a, ha, hterm, rfl⟩
    obtain ⟨b, hb, hbt, hbv⟩ := hEP.terminal_sound ha hterm
    exact ⟨b, hb, hbt, by rw [hbv]⟩
  · rintro ⟨b, hb, hbt, rfl⟩
    obtain ⟨a, ha, hat, hav⟩ := hEP.terminal_complete hb hbt
    exact ⟨a, ha, hat, by rw [hav]⟩

theorem observation_A2 {Label : Type v} [DecidableEq Label]
    (S : System 2 Label) (N : ℕ) (m : ℕ+)
    (R : Representation 2 2 m (TTy Label) (TTy (FlippedL.Label.{u} N)))
    (hEP : Tile.Simulation.EquivalentProductions R (SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    EquivalentTerminalShapes.{u} S N m R :=
  observation_A2_general S (FlippedL.system.{u} N) R (SliceEmbedding.sameDimension 2) hEP

end MW17
