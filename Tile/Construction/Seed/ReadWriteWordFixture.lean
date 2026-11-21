/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Seed.ReadWriteWordInventory

/-!
# Fixed masks for the corrected read/write word fixture

This file freezes the eleven physical fixture values needed by the corrected
comb design and audits their inventory seams.  The final hook mask
`zSouthTap` permits a connected final support while leaving the advertised
`done` target vacant.

No coordinate manifest or seed is defined here.  Consequently the theorems
below do not establish collision freedom, boundary passivity, connectivity,
stability, frontier uniqueness, or word dynamics.  Those claims require the
actual corrected coordinate manifest rather than a carrier-level argument.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.ReadWriteWordFixture

open Tile.ATAM
open Tile.Construction.Seed.ReadWriteWordInventory

abbrev Glue := Tile.Construction.Seed.Alphabet.Glue
abbrev FixtureRole := Tile.Construction.Seed.Alphabet.FixtureRole

namespace Glue

abbrev bond : Glue := .fixture .bond

end Glue

/-- Eleven fixed local face masks.  Every unlisted face is blank. -/
def fixtureTile : FixtureRole → TileType 3 (GluePort Glue)
  | .roofStart => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xp then some .bond
      else if direction = Tile.Construction.Seed.ReadWriteBit.ym then some .bond
      else none
  | .roofMid => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xm then some .bond
      else if direction = Tile.Construction.Seed.ReadWriteBit.xp then some .bond
      else none
  | .roofTee => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xm then some .bond
      else if direction = Tile.Construction.Seed.ReadWriteBit.xp then some .bond
      else if direction = Tile.Construction.Seed.ReadWriteBit.ym then some .bond
      else none
  | .roofEndTee => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xm then some .bond
      else if direction = Tile.Construction.Seed.ReadWriteBit.ym then some .bond
      else none
  | .vStraight => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.ym then some .bond
      else if direction = Tile.Construction.Seed.ReadWriteBit.yp then some .bond
      else none
  | .vTap => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.ym then some .bond
      else if direction = Tile.Construction.Seed.ReadWriteBit.yp then some .bond
      else if direction = Tile.Construction.Seed.ReadWriteBit.zm then some .bond
      else none
  | .vEnd => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.yp then some .bond
      else none
  | .vEndTap => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.yp then some .bond
      else if direction = Tile.Construction.Seed.ReadWriteBit.zm then some .bond
      else none
  | .seedSupport => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.ym then some .bond
      else if direction = Tile.Construction.Seed.ReadWriteBit.yp then some .bond
      else if direction = Tile.Construction.Seed.ReadWriteBit.zm then
        some Tile.Construction.Seed.ReadWriteWordInventory.Glue.seedBond
      else none
  | .zLeaf => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.zp then some .bond
      else none
  | .zSouthTap => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.ym then some .bond
      else if direction = Tile.Construction.Seed.ReadWriteBit.zp then some .bond
      else none

theorem fixtureTile_injective : Function.Injective fixtureTile := by
  decide

def fixtureTileSet : Finset (TileType 3 (GluePort Glue)) :=
  Finset.univ.image fixtureTile

@[simp]
theorem fixtureTile_mem_fixtureTileSet (role : FixtureRole) :
    fixtureTile role ∈ fixtureTileSet := by
  exact Finset.mem_image.mpr ⟨role, Finset.mem_univ _, rfl⟩

theorem fixtureTileSet_card : fixtureTileSet.card = 11 := by
  rw [fixtureTileSet, Finset.card_image_of_injective _ fixtureTile_injective]
  exact Tile.Construction.Seed.Alphabet.fixtureRole_card

/-- The only word label on a fixture value is the intended vertical bond from
the first `seedFork` to its occupied support. -/
theorem fixtureTile_uses_wordGlue_iff
    (role : FixtureRole) (glue : Tile.Construction.Seed.Alphabet.WordGlue) :
    usesGlueB (fixtureTile role) (.word glue) = true ↔
      role = .seedSupport ∧ glue = .seedBond := by
  cases role <;> cases glue <;> decide

/-- Fixture masks carry no File 3 private label. -/
theorem fixtureTile_not_uses_readWriteGlue
    (role : FixtureRole) (glue : Tile.Construction.Seed.Alphabet.ReadWriteGlue) :
    usesGlueB (fixtureTile role) (.readWrite glue) = false := by
  cases role <;> cases glue <;> decide

theorem readWriteTile_ne_fixtureTile
    (readWrite : Tile.Construction.Seed.Alphabet.ReadWriteRole) (fixture : FixtureRole) :
    Tile.Construction.Seed.ReadWriteBit.tile readWrite ≠ fixtureTile fixture := by
  cases readWrite <;> cases fixture <;> decide

theorem wordTile_ne_fixtureTile
    (word : Tile.Construction.Seed.Alphabet.WordRole) (fixture : FixtureRole) :
    Tile.Construction.Seed.ReadWriteWordInventory.wordTile word ≠ fixtureTile fixture := by
  cases word <;> cases fixture <;> decide

/-- The eleven fixture masks add eleven genuinely new physical values to the
33-value dynamic stock. -/
theorem productionDynamic_disjoint_fixture :
    Disjoint productionDynamicTileSet fixtureTileSet := by
  rw [Finset.disjoint_left]
  intro tileValue hdynamic hfixture
  obtain ⟨fixture, _, rfl⟩ := Finset.mem_image.mp hfixture
  rw [productionDynamicTileSet, Finset.mem_union] at hdynamic
  rcases hdynamic with hreadWrite | hword
  · obtain ⟨readWrite, _, heq⟩ := Finset.mem_image.mp hreadWrite
    exact readWriteTile_ne_fixtureTile readWrite fixture heq
  · obtain ⟨word, _, heq⟩ := Finset.mem_image.mp hword
    exact wordTile_ne_fixtureTile word fixture heq

def scopedWordStock : Finset (TileType 3 (GluePort Glue)) :=
  productionDynamicTileSet ∪ fixtureTileSet

theorem scopedWordStock_card : scopedWordStock.card = 44 := by
  rw [scopedWordStock,
    Finset.card_union_of_disjoint productionDynamic_disjoint_fixture,
    productionDynamicTileSet_card, fixtureTileSet_card]

#print axioms fixtureTile_injective
#print axioms fixtureTile_uses_wordGlue_iff
#print axioms fixtureTile_not_uses_readWriteGlue
#print axioms productionDynamic_disjoint_fixture
#print axioms scopedWordStock_card

end Tile.Construction.Seed.ReadWriteWordFixture
