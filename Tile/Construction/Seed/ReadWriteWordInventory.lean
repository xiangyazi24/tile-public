/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.GlueOccurrence
import Tile.Construction.Seed.ReadWriteBit

/-!
# Dynamic inventory for the one-direction read/write handoff kernel

This file defines only the fixed dynamic stock used to refine the File 3 atom
into an ordered east-going handoff kernel.  Four File 3 harness values are
excluded: the two singleton roots and the two successful terminal values.
Production adapters replace their interfaces while retaining the fourteen
internal File 3 values.

The resulting 33 values are not a complete File 4 system inventory.  A later
file must add concrete selector obstacles, corridor walls, endpoint blockers,
and connected stable support values, then prove that their exposed faces add no
unclassified attachment.  This file also does not prove arbitrary-word
dynamics, accumulated bit-prefix state, or the paper's back-and-forth zig-zag.
-/

set_option autoImplicit false

namespace Tile.Construction.Seed.ReadWriteWordInventory

open Tile.ATAM

abbrev Glue := Tile.Construction.Seed.Alphabet.Glue
abbrev WordRole := Tile.Construction.Seed.Alphabet.WordRole
abbrev ReadWriteRole := Tile.Construction.Seed.Alphabet.ReadWriteRole

namespace Glue

abbrev run0 : Glue := .word .run0
abbrev run1 : Glue := .word .run1
abbrev merge0 : Glue := .word .merge0
abbrev merge1 : Glue := .word .merge1
abbrev bridge : Glue := .word .bridge
abbrev forkIn : Glue := .word .forkIn
abbrev armN : Glue := .word .armN
abbrev armS : Glue := .word .armS
abbrev nTurn : Glue := .word .nTurn
abbrev sTurn : Glue := .word .sTurn
abbrev nLane : Glue := .word .nLane
abbrev sLane : Glue := .word .sLane
abbrev start0In : Glue := .word .start0In
abbrev start1In : Glue := .word .start1In
abbrev endIn : Glue := .word .endIn
abbrev done : Glue := .word .done
abbrev seedBond : Glue := .word .seedBond

end Glue

/-- Fixed production adapters and serial handoff values.  Every unlisted face
is blank. -/
def wordTile : WordRole → TileType 3 (GluePort Glue)
  | .out0 => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xp then some .run0
      else if direction = Tile.Construction.Seed.ReadWriteBit.yp then
              some Tile.Construction.Seed.ReadWriteBit.Glue.d0
      else none
  | .out1 => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xp then some .run1
      else if direction = Tile.Construction.Seed.ReadWriteBit.ym then
              some Tile.Construction.Seed.ReadWriteBit.Glue.u1
      else none
  | .wire0 => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xm then some .run0
      else if direction = Tile.Construction.Seed.ReadWriteBit.xp then some .run0
      else if direction = Tile.Construction.Seed.ReadWriteBit.yp then some .merge0
      else none
  | .wire1 => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xm then some .run1
      else if direction = Tile.Construction.Seed.ReadWriteBit.xp then some .run1
      else if direction = Tile.Construction.Seed.ReadWriteBit.ym then some .merge1
      else none
  | .mergeFrom0 => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xp then some .bridge
      else if direction = Tile.Construction.Seed.ReadWriteBit.ym then some .merge0
      else if direction = Tile.Construction.Seed.ReadWriteBit.zp then some .endIn
      else none
  | .mergeFrom1 => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xp then some .bridge
      else if direction = Tile.Construction.Seed.ReadWriteBit.yp then some .merge1
      else if direction = Tile.Construction.Seed.ReadWriteBit.zp then some .endIn
      else none
  | .bridge => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xm then some .bridge
      else if direction = Tile.Construction.Seed.ReadWriteBit.xp then some .forkIn
      else none
  | .fork => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xm then some .forkIn
      else if direction = Tile.Construction.Seed.ReadWriteBit.ym then some .armS
      else if direction = Tile.Construction.Seed.ReadWriteBit.yp then some .armN
      else none
  | .seedFork => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.ym then some .armS
      else if direction = Tile.Construction.Seed.ReadWriteBit.yp then some .armN
      else if direction = Tile.Construction.Seed.ReadWriteBit.zp then some .seedBond
      else none
  | .northStep => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.ym then some .armN
      else if direction = Tile.Construction.Seed.ReadWriteBit.yp then some .nTurn
      else none
  | .northTurn => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xp then some .nLane
      else if direction = Tile.Construction.Seed.ReadWriteBit.ym then some .nTurn
      else none
  | .northLane => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xm then some .nLane
      else if direction = Tile.Construction.Seed.ReadWriteBit.xp then some .start0In
      else none
  | .start0 => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xm then some .start0In
      else if direction = Tile.Construction.Seed.ReadWriteBit.zp then
              some Tile.Construction.Seed.ReadWriteBit.Glue.w0a
      else none
  | .southStep => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.ym then some .sTurn
      else if direction = Tile.Construction.Seed.ReadWriteBit.yp then some .armS
      else none
  | .southTurn => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xp then some .sLane
      else if direction = Tile.Construction.Seed.ReadWriteBit.yp then some .sTurn
      else none
  | .southLane => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xm then some .sLane
      else if direction = Tile.Construction.Seed.ReadWriteBit.xp then some .start1In
      else none
  | .start1 => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xm then some .start1In
      else if direction = Tile.Construction.Seed.ReadWriteBit.zp then
              some Tile.Construction.Seed.ReadWriteBit.Glue.w1a
      else none
  | .wordEnd => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.xp then some .done
      else if direction = Tile.Construction.Seed.ReadWriteBit.zm then some .endIn
      else none
  | .emptyDone => fun direction =>
      if direction = Tile.Construction.Seed.ReadWriteBit.zp then some .endIn
      else none

/-- The empty-word start exposes only the common final `endIn` seam. -/
theorem emptyDone_interface :
    wordTile .emptyDone Tile.Construction.Seed.ReadWriteBit.zp = some .endIn ∧
      wordTile .emptyDone Tile.Construction.Seed.ReadWriteBit.xp = none := by
  decide

theorem wordTile_injective : Function.Injective wordTile := by
  decide

def wordTileSet : Finset (TileType 3 (GluePort Glue)) :=
  Finset.univ.image wordTile

@[simp]
theorem wordTile_mem_wordTileSet (role : WordRole) :
    wordTile role ∈ wordTileSet := by
  exact Finset.mem_image.mpr ⟨role, Finset.mem_univ _, rfl⟩

theorem wordTileSet_card : wordTileSet.card = 19 := by
  rw [wordTileSet, Finset.card_image_of_injective _ wordTile_injective]
  exact Tile.Construction.Seed.Alphabet.wordRole_card

/-- A retained File 3 value cannot equal a word-adapter value.  The proof
checks the closed face tables, including all losing branch values. -/
theorem readWriteTile_ne_wordTile
    (readWrite : ReadWriteRole) (word : WordRole) :
    Tile.Construction.Seed.ReadWriteBit.tile readWrite ≠ wordTile word := by
  cases readWrite <;> cases word <;> decide

/-- Executable check that a glue occurs on some face of a physical tile value. -/
def usesGlueB (tileValue : TileType 3 (GluePort Glue)) (glue : Glue) : Bool :=
  (System.allDirections 3).any fun direction =>
    decide (tileValue direction = some glue)

/-- The word summand consumes or produces exactly four File 3 labels.  These
are the two replacement starts and the two replacement successful outputs; no
internal writer/reader seam crosses the summand boundary. -/
theorem wordTile_uses_readWriteGlue_iff
    (role : WordRole) (glue : Tile.Construction.Seed.Alphabet.ReadWriteGlue) :
    usesGlueB (wordTile role) (.readWrite glue) = true ↔
      (role = .out0 ∧ glue = .d0) ∨
      (role = .out1 ∧ glue = .u1) ∨
      (role = .start0 ∧ glue = .w0a) ∨
      (role = .start1 ∧ glue = .w1a) := by
  cases role <;> cases glue <;> decide

/-- File 3 values never carry a word-summand label.  All deliberate crossings
are therefore exposed by the preceding four consumers/producers. -/
theorem readWriteTile_not_uses_wordGlue
    (role : ReadWriteRole) (glue : Tile.Construction.Seed.Alphabet.WordGlue) :
    usesGlueB (Tile.Construction.Seed.ReadWriteBit.tile role) (.word glue) = false := by
  cases role <;> cases glue <;> decide

/-- The four cross-summand faces are oriented as exact opposing pairs. -/
theorem replacement_interfaces :
    wordTile .out0 Tile.Construction.Seed.ReadWriteBit.yp =
        Tile.Construction.Seed.ReadWriteBit.tile .branch0 Tile.Construction.Seed.ReadWriteBit.ym ∧
      wordTile .out1 Tile.Construction.Seed.ReadWriteBit.ym =
        Tile.Construction.Seed.ReadWriteBit.tile .branch1 Tile.Construction.Seed.ReadWriteBit.yp ∧
      wordTile .start0 Tile.Construction.Seed.ReadWriteBit.zp =
        Tile.Construction.Seed.ReadWriteBit.tile .rise0 Tile.Construction.Seed.ReadWriteBit.zm ∧
      wordTile .start1 Tile.Construction.Seed.ReadWriteBit.zp =
        Tile.Construction.Seed.ReadWriteBit.tile .rise1 Tile.Construction.Seed.ReadWriteBit.zm := by
  decide

/-- The two merge values retain the common bridge/end interfaces but carry
only the lane label that selected them.  In particular, a completed zero merge
cannot seed `wire1` on its north face, and a completed one merge cannot seed
`wire0` on its south face. -/
theorem merge_interfaces :
    wordTile .mergeFrom0 Tile.Construction.Seed.ReadWriteBit.ym = some .merge0 ∧
      wordTile .mergeFrom0 Tile.Construction.Seed.ReadWriteBit.yp = none ∧
      wordTile .mergeFrom1 Tile.Construction.Seed.ReadWriteBit.ym = none ∧
      wordTile .mergeFrom1 Tile.Construction.Seed.ReadWriteBit.yp = some .merge1 ∧
      wordTile .mergeFrom0 Tile.Construction.Seed.ReadWriteBit.xp = some .bridge ∧
      wordTile .mergeFrom1 Tile.Construction.Seed.ReadWriteBit.xp = some .bridge ∧
      wordTile .mergeFrom0 Tile.Construction.Seed.ReadWriteBit.zp = some .endIn ∧
      wordTile .mergeFrom1 Tile.Construction.Seed.ReadWriteBit.zp = some .endIn := by
  decide

/-- Both repaired merges preserve their intended incoming lane and the common
bridge/end consumers. -/
theorem merge_bond_interfaces :
    wordTile .wire0 Tile.Construction.Seed.ReadWriteBit.yp =
        wordTile .mergeFrom0 Tile.Construction.Seed.ReadWriteBit.ym ∧
      wordTile .wire1 Tile.Construction.Seed.ReadWriteBit.ym =
        wordTile .mergeFrom1 Tile.Construction.Seed.ReadWriteBit.yp ∧
      wordTile .mergeFrom0 Tile.Construction.Seed.ReadWriteBit.xp =
        wordTile .bridge Tile.Construction.Seed.ReadWriteBit.xm ∧
      wordTile .mergeFrom1 Tile.Construction.Seed.ReadWriteBit.xp =
        wordTile .bridge Tile.Construction.Seed.ReadWriteBit.xm ∧
      wordTile .mergeFrom0 Tile.Construction.Seed.ReadWriteBit.zp =
        wordTile .wordEnd Tile.Construction.Seed.ReadWriteBit.zm ∧
      wordTile .mergeFrom1 Tile.Construction.Seed.ReadWriteBit.zp =
        wordTile .wordEnd Tile.Construction.Seed.ReadWriteBit.zm := by
  decide

/-- The repaired merge selected by one lane contributes zero strength to the
other lane's wire consumer.  This is a mask theorem, not yet a global
`CanAttach` classification. -/
theorem merge_opposite_lane_bond_zero :
    Tile.Construction.Seed.Alphabet.physics.bond
        (wordTile .mergeFrom0 Tile.Construction.Seed.ReadWriteBit.yp)
        (wordTile .wire1 Tile.Construction.Seed.ReadWriteBit.ym) = 0 ∧
      Tile.Construction.Seed.Alphabet.physics.bond
        (wordTile .mergeFrom1 Tile.Construction.Seed.ReadWriteBit.ym)
        (wordTile .wire0 Tile.Construction.Seed.ReadWriteBit.yp) = 0 := by
  decide

/-- The four File 3 values whose singleton-harness behavior is not a production
interface. -/
def harnessOnlyReadWriteRoles : Finset ReadWriteRole :=
  {.root0, .root1, .down0, .up1}

theorem harnessOnlyReadWriteRoles_card :
    harnessOnlyReadWriteRoles.card = 4 := by
  decide

/-- The internal File 3 values retained by the production handoff kernel. -/
def productionReadWriteRoles : Finset ReadWriteRole :=
  Finset.univ \ harnessOnlyReadWriteRoles

theorem productionReadWriteRoles_card :
    productionReadWriteRoles.card = 14 := by
  decide

def productionReadWriteTileSet :
    Finset (TileType 3 (GluePort Glue)) :=
  productionReadWriteRoles.image Tile.Construction.Seed.ReadWriteBit.tile

theorem productionReadWriteTileSet_card :
    productionReadWriteTileSet.card = 14 := by
  rw [productionReadWriteTileSet,
    Finset.card_image_of_injective _ Tile.Construction.Seed.ReadWriteBit.tile_injective]
  exact productionReadWriteRoles_card

@[simp]
theorem readWriteTile_mem_production_iff (role : ReadWriteRole) :
    Tile.Construction.Seed.ReadWriteBit.tile role ∈ productionReadWriteTileSet ↔
      role ∈ productionReadWriteRoles := by
  constructor
  · intro hrole
    obtain ⟨source, hsource, heq⟩ := Finset.mem_image.mp hrole
    exact (Tile.Construction.Seed.ReadWriteBit.tile_injective heq).symm ▸ hsource
  · intro hrole
    exact Finset.mem_image.mpr ⟨role, hrole, rfl⟩

/-- The fixed dynamic stock before fixture/support values are added. -/
def productionDynamicTileSet :
    Finset (TileType 3 (GluePort Glue)) :=
  productionReadWriteTileSet ∪ wordTileSet

theorem productionReadWrite_disjoint_word :
    Disjoint productionReadWriteTileSet wordTileSet := by
  rw [Finset.disjoint_left]
  intro tileValue hreadWrite hword
  obtain ⟨readWrite, _, rfl⟩ := Finset.mem_image.mp hreadWrite
  obtain ⟨word, _, heq⟩ := Finset.mem_image.mp hword
  exact readWriteTile_ne_wordTile readWrite word heq.symm

theorem productionDynamicTileSet_card :
    productionDynamicTileSet.card = 33 := by
  rw [productionDynamicTileSet,
    Finset.card_union_of_disjoint productionReadWrite_disjoint_word,
    productionReadWriteTileSet_card, wordTileSet_card]

/-- No singleton root or old successful sink leaks back into the dynamic
production stock through equality of physical tile values. -/
theorem harnessOnly_tile_not_mem_productionDynamic
    (role : ReadWriteRole) (hharness : role ∈ harnessOnlyReadWriteRoles) :
    Tile.Construction.Seed.ReadWriteBit.tile role ∉ productionDynamicTileSet := by
  intro hproduction
  rw [productionDynamicTileSet, Finset.mem_union] at hproduction
  rcases hproduction with hreadWrite | hword
  · have hrole := (readWriteTile_mem_production_iff role).mp hreadWrite
    exact (Finset.mem_sdiff.mp hrole).2 hharness
  · obtain ⟨word, _, heq⟩ := Finset.mem_image.mp hword
    exact readWriteTile_ne_wordTile role word heq.symm

#print axioms wordTile_injective
#print axioms wordTile_uses_readWriteGlue_iff
#print axioms readWriteTile_not_uses_wordGlue
#print axioms replacement_interfaces
#print axioms merge_interfaces
#print axioms merge_bond_interfaces
#print axioms merge_opposite_lane_bond_zero
#print axioms productionReadWrite_disjoint_word
#print axioms harnessOnly_tile_not_mem_productionDynamic
#print axioms productionDynamicTileSet_card

end Tile.Construction.Seed.ReadWriteWordInventory
