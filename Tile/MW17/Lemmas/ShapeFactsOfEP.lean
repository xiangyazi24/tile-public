/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Lemmas.ShapeFacts
import Tile.MW17.Lemmas.Term
import Tile.MW17.Lemmas.Z3Zone
import Tile.MW17.Lemmas.WholeSeedCage
set_option autoImplicit false
set_option relaxedAutoImplicit false


/-!
# `shapeFacts_of_equivalentProductions`

The frozen hypothesis `EquivalentProductions R _ S (FlippedL.system N)` yields the three consequences
packaged in `MW17.ShapeFacts`:
* `zone`: `MW17.zone_of_producible` (Z3, uses `hEP.clean` and `hEP.image_sound`);
* `seedCage`: `WholeSeedCage.core_whole_original_seed_support_cage` (uses `hEP.productionCore`);
* `terminalTop`: `hEP.terminal_sound`, `FlippedL.terminal_full_all` (the terminal `T_N` image
  contains the cell `(N+1, 10)`), and `empty_undefined` (the block of a represented cell is nonempty).
-/

namespace MW17

open Tile Tile.ATAM Tile.Geometry Tile.Blocks

universe u v

theorem shapeFacts_of_equivalentProductions {Label : Type v} [DecidableEq Label]
    (S : Tile.ATAM.System 2 Label) (htemp : S.TemperatureOne)
    (N : ℕ) (hN : 20 * (S.tileSet.card + 1) ≤ N) (m : ℕ+)
    (R : Tile.Blocks.Representation 2 2 m (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort Label))
      (Tile.ATAM.TileType 2 (Tile.ATAM.GluePort (FlippedL.Label.{u} N))))
    (hEP : Tile.Simulation.EquivalentProductions R (Tile.Blocks.SliceEmbedding.sameDimension 2)
      S (FlippedL.system.{u} N)) :
    ShapeFacts S N m where
  zone := fun α hα p hp => zone_of_producible S htemp N hN m R hEP α hα p hp
  seedCage := fun p hp =>
    WholeSeedCage.core_whole_original_seed_support_cage S N m R hEP.productionCore p hp
  terminalTop := fun β hβ hterm => by
    have hcore := hEP.productionCore
    obtain ⟨τ, hτ, hτterm, hτv⟩ := hEP.terminal_sound hβ hterm
    have hfull := FlippedL.terminal_full_all N hτ hτterm (N + 11)
    have hq : FlippedL.lpos N (N + 11) = ![(N : ℤ) + 1, 10] := by
      apply pos_ext
      · rcases FlippedL.lpos_coords N (N + 11) with ⟨a, _, _⟩ | ⟨_, b, _⟩
        · omega
        · rw [b]
          rfl
      · rcases FlippedL.lpos_coords N (N + 11) with ⟨a, _, _⟩ | ⟨_, _, c⟩
        · omega
        · rw [c, vec2_one]
          push_cast
          ring
    rw [hτv, hq] at hfull
    have hdec : R.decode (extract m β.1 ![(N : ℤ) + 1, 10]) ≠ none := by
      rw [Representation.represented_apply, SliceEmbedding.sameDimension_embed] at hfull
      simpa using hfull
    by_contra h
    rw [extract_eq_empty_of_not_occupiedBlock (show ¬ OccupiedBlock m β.1 ![(N : ℤ) + 1, 10] from h), empty_undefined hcore] at hdec
    exact hdec rfl

end MW17
