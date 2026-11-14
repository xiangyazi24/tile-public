/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.MW17.Errata.SeedFuzz
import Tile.MW17.Lemmas.Sec7E3
import Tile.MW17.Thm_MW17_ten

/-!
# A joint witness for the positive premises of the MW17 shape headlines

The existing inert singleton `SeedFuzz.targetSystem` has one all-blank tile
at the origin. At scale one, the existing constant-occupancy decoder sends
nonempty blocks to the seed tile of the flipped-L target with N = 10.
The witness satisfies all positive premises jointly; it does not assume
equivalence of terminal shapes, which is the negated conclusion.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Tile.MW17.Errata.ShapePremiseWitness

open Tile.ATAM Tile.Geometry Tile.Blocks
open Tile.MW17.Errata.SeedFuzz

/-- Reuse the checked monotone constant-occupancy decoder, without changing it. -/
noncomputable def witnessRepresentation :
    Representation 2 2 1 (_root_.MW17.TTy Unit)
      (_root_.MW17.TTy (_root_.MW17.FlippedL.Label.{0} 10)) :=
  _root_.MW17.Sec7.constDecoder 1 (_root_.MW17.TTy Unit)
    (_root_.MW17.TTy (_root_.MW17.FlippedL.Label.{0} 10))
    (_root_.MW17.FlippedL.seedTile.{0} 10)

/-- The singleton source occupies precisely the origin macroblock at scale one. -/
theorem occupied_seed_iff (q : Position 2) :
    OccupiedBlock 1 targetSystem.seed q ↔ q = Position.origin := by
  rw [occupiedBlock_iff_exists_physical]
  constructor
  · rintro ⟨p, hpBlock, hpSupport⟩
    have hp : p = Position.origin := by
      rw [target_seed_support] at hpSupport
      exact Set.mem_singleton_iff.mp hpSupport
    have hblock : blockIndex 1 p = q := (mem_cells_iff 1 q p).mp hpBlock
    subst p
    calc
      q = blockIndex 1 (Position.origin : Position 2) := hblock.symm
      _ = Position.origin := by funext i; rfl
  · rintro rfl
    refine ⟨Position.origin, ?_, ?_⟩
    · apply (mem_cells_iff 1 Position.origin Position.origin).mpr
      funext i
      rfl
    · rw [target_seed_support]
      exact Set.mem_singleton _

/-- The decoder represents exactly the actual flipped-L seed support. -/
theorem seed_shape_matches :
    _root_.MW17.SeedShapeMatches targetSystem 10 1 witnessRepresentation :=
  _root_.MW17.Sec7.seedShape_of targetSystem 10 1 occupied_seed_iff

/-- Every occupied block decodes at the same coordinate, even for arbitrary
raw configurations. Thus the stronger all-producible-state premise holds. -/
theorem mapsCleanly_everywhere (a : RawAssembly 2 (GluePort Unit)) :
    witnessRepresentation.MapsCleanly (SliceEmbedding.sameDimension 2) a := by
  refine Or.inr ?_
  intro q hq
  refine ⟨q, ?_, ?_⟩
  · exact (_root_.MW17.Sec7.mem_represented_const 1 (_root_.MW17.TTy Unit)
      (_root_.MW17.TTy (_root_.MW17.FlippedL.Label.{0} 10))
      (_root_.MW17.FlippedL.seedTile.{0} 10) a q).mpr hq
  · simpa only [SliceEmbedding.sameDimension_embed] using WithinOneFace.refl q

/-- One joint instance supplies the temperature, numerical bound, seed-shape
match, seed cleanliness, terminal cleanliness and global cleanliness required
by both shape headlines. No terminal-shape equivalence is included. -/
theorem shape_ten_premises_satisfiable :
    ∃ (Label : Type) (inst : DecidableEq Label),
      letI : DecidableEq Label := inst;
      ∃ (S : System 2 Label) (N : ℕ) (m : ℕ+)
        (R : Representation 2 2 m (_root_.MW17.TTy Label)
          (_root_.MW17.TTy (_root_.MW17.FlippedL.Label.{0} N))),
        S.TemperatureOne ∧ 10 * S.tileSet.card ≤ N ∧
          _root_.MW17.SeedShapeMatches S N m R ∧
          R.MapsCleanly (SliceEmbedding.sameDimension 2) S.seed ∧
          (∀ a : S.State, S.Producible a → S.Terminal a →
            R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1) ∧
          (∀ a : S.State, S.Producible a →
            R.MapsCleanly (SliceEmbedding.sameDimension 2) a.1) ∧
          S.Producible S.seedState ∧ S.Terminal S.seedState := by
  refine ⟨Unit, inferInstance, targetSystem, 10, 1, witnessRepresentation,
    target_temperature_one, ?_, seed_shape_matches,
    mapsCleanly_everywhere targetSystem.seed, ?_, ?_,
    targetSystem.seed_producible, target_seed_terminal⟩
  · change 10 * ({targetTile} : Finset (TileType 2 (GluePort Unit))).card ≤ 10
    simp
  · intro a _ _
    exact mapsCleanly_everywhere a.1
  · intro a _
    exact mapsCleanly_everywhere a.1

end Tile.MW17.Errata.ShapePremiseWitness
