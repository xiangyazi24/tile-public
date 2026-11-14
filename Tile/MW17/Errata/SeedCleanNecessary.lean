/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Errata.LatentRail

/-!
# Seed cleanliness cannot be dropped from the repaired shape theorem

The installed latent-rail family has a fixed six-tile inventory. Every
producible terminal assembly maps cleanly at scale two, but its seed does not.
Together with the existing exact seed-shape and terminal-shape theorems this
refutes deleting seed cleanliness at every N >= 60. The family, decoder and
all existing declarations are unchanged.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile.MW17.Errata.SeedCleanNecessary

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.MW17.Errata.LatentRail

private theorem allowed_block_in_shape (N : ℕ) (p : Position 2) (r : Role)
    (hr : AllowedRole N p r) :
    blockIndex 2 p ∈ _root_.MW17.FlippedL.shape N := by
  change
    (p 1 / (2 : ℤ) = 0 ∧ 0 ≤ p 0 / (2 : ℤ) ∧
      p 0 / (2 : ℤ) ≤ (N : ℤ) + 1) ∨
    (p 0 / (2 : ℤ) = (N : ℤ) + 1 ∧ 0 ≤ p 1 / (2 : ℤ))
  cases r <;> simp only [AllowedRole] at hr <;> omega

private theorem terminal_maps_cleanly (N : ℕ) {a : (system N).State}
    (ha : (system N).Producible a) (ht : (system N).Terminal a) :
    (representation N).MapsCleanly (SliceEmbedding.sameDimension 2) a.1 := by
  refine Or.inr ?_
  intro q hq
  obtain ⟨p, hpq, hp⟩ := (occupiedBlock_iff_exists_physical a.1 q).mp hq
  obtain ⟨t, hpt⟩ := Option.ne_none_iff_exists'.mp hp
  obtain ⟨r, rfl, hr⟩ := producible_role N ha hpt
  have hblock : blockIndex 2 p = q := (mem_cells_iff 2 q p).mp hpq
  refine ⟨q, ?_, ?_⟩
  · rw [represented_terminal_support N ha ht, ← hblock]
    exact allowed_block_in_shape N p r hr
  · simpa only [SliceEmbedding.sameDimension_embed] using WithinOneFace.refl q

private theorem seed_not_clean (N : ℕ) (hN : 1 ≤ N) :
    ¬ (representation N).MapsCleanly (SliceEmbedding.sameDimension 2)
      (system N).seed := by
  have hrail := seed_at_rail N 4 (by omega) (by omega)
  have hocc : OccupiedBlock 2 (system N).seed (point 2 0) := by
    apply (occupiedBlock_iff_exists_physical (system N).seed (point 2 0)).mpr
    refine ⟨point 4 0, ?_, ?_⟩
    · apply (mem_cells_iff 2 (point 2 0) (point 4 0)).mpr
      funext i
      fin_cases i <;> rfl
    · change (system N).seed (point 4 0) ≠ none
      rw [hrail]
      exact Option.some_ne_none _
  have himage :
      ((representation N).represented (SliceEmbedding.sameDimension 2)
        (system N).seed).support = {Position.origin} :=
    marker_seed_support VisibleTile (_root_.MW17.FlippedL.seedTile.{0} N)
      (system N).seed (seed_markers N)
  intro hclean
  rcases hclean with hpin | hnear
  · have hzero := hpin (point 2 0) hocc
    have hx := congrFun hzero 0
    change (2 : ℤ) = 0 at hx
    omega
  · obtain ⟨q, hq, hface⟩ := hnear (point 2 0) hocc
    rw [himage] at hq
    have hqzero : q = Position.origin := Set.mem_singleton_iff.mp hq
    subst q
    have hdist := hface.manhattanDist_le_one
    simp only [SliceEmbedding.sameDimension_embed] at hdist
    change (2 : ℕ) ≤ 1 at hdist
    omega

/-- A fixed six-tile counterexample family preserves all other shape-theorem
premises, including cleanliness of every producible terminal state, while the
seed is unclean. The bound N >= 60 is exactly N >= 10 times the inventory size. -/
theorem seed_clean_necessary :
    ∃ (Label : Type) (_ : DecidableEq Label)
      (U : Finset (TileType 2 (GluePort Label))),
      U.card = 6 ∧ ∀ N : ℕ, 60 ≤ N →
        ∃ (S : System 2 Label)
          (R : Representation 2 2 2 (TileType 2 (GluePort Label))
            (TileType 2 (GluePort (_root_.MW17.FlippedL.Label.{0} N)))),
          S.tileSet = U ∧ S.TemperatureOne ∧
            _root_.MW17.SeedShapeMatches S N 2 R ∧
            (∀ a : S.State, S.Producible a → S.Terminal a →
              R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1) ∧
            ¬ R.MapsCleanly (SliceEmbedding.sameDimension 2) S.seed ∧
            _root_.MW17.EquivalentTerminalShapes S N 2 R := by
  refine ⟨LatentRail.Label, inferInstance, inventory, inventory_card, ?_⟩
  intro N hN
  exact ⟨system N, representation N, system_inventory N, system_temperature N,
    seed_shape_matches N, (fun a ha ht => terminal_maps_cleanly N ha ht),
    seed_not_clean N (by omega), equivalent_terminal_shapes N⟩

end Tile.MW17.Errata.SeedCleanNecessary
