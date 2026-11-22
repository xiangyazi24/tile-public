/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Seed.Seed
public import Tile.Construction.Take.PrimeLayout
public import Tile.Construction.Seed.CodeBuilderSeed
public import Tile.Construction.Seed.CodeBuilderSeedFields
public import Tile.Construction.Take.PrimeRecognition

@[expose] public section


/-! The fixed repaired construction. The singleton input determines the native
origin, productive-side mask and words. The emitted program uses the repaired
platform's own index; its decoder is the prime native decoder. -/
set_option autoImplicit false
namespace Tile.Construction.Platform.Construction
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace (PhysicalTile)
open Tile.Construction.Model.Witness
open Tile.Construction.Native.CommitDecoder
open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- The registered repaired data, built from the actual singleton native input
and the generic emitted-seed constructor. No dynamical fields are imported. -/
noncomputable def codeData (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat)) :
    R5CodeData Tile.Construction.Platform.Platform.platform
        Tile.Construction.Platform.Platform.tileIndex code hcode :=
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  Tile.Construction.Seed.CodeBuilderSeed.codeDataOfSeed code hcode
      Tile.Construction.Platform.Platform.tileIndex
    (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed)
        Tile.Construction.Seed.Inventory.runtimeLabel
    scalePred decoder input.origin (input.mask hcode) (input.words hcode)
    (input.words_length hcode) (Tile.Construction.Seed.Seed.centre_stock (input.mask hcode))
    (Tile.Construction.Seed.Seed.productive_side_stock (input.mask hcode))
        Tile.Construction.Seed.Seed.runtime_glue_pos

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

/-- The fixed simulator S* initialized by the newly numbered native seed. -/
noncomputable def simulator : System 3 String :=
  (codeData code hcode hseed scalePred decoder).simulator

/-- The positional prime layout L'. -/
noncomputable def layout : CommitLayout
    (Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
    (PhysicalTile 3 String) (Fin 4) (TileType 2 (GluePort code.Label)) :=
  (codeData code hcode hseed scalePred decoder).layout

/-- The representation R' of the registered repaired construction. -/
noncomputable def representation : Blocks.Representation 3 2
    (Tile.Construction.Model.Repr.blockScale code.tiles.length) (PhysicalTile 3 String)
    (TileType 2 (GluePort code.Label)) :=
  (codeData code hcode hseed scalePred decoder).representation

/-- Numeric ids are supplied by the repaired platform's actual index. -/
theorem program_eq :
    (codeData code hcode hseed scalePred decoder).program =
      let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
      Tile.Construction.Seed.Seed.program scalePred decoder code.tiles.length input.origin
        (input.mask hcode) (input.words hcode) := rfl

/-- The installed emitted program is valid at temperature one. -/
theorem seed_valid :
    (codeData code hcode hseed scalePred decoder).program.SeedValid
        Tile.Construction.Platform.Platform.tileIndex 1 :=
  (codeData code hcode hseed scalePred decoder).seedValid

theorem simulator_stock :
    (simulator code hcode hseed scalePred decoder).tileSet =
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  change Tile.Construction.Platform.Platform.platform.tileSet =
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock
  exact Tile.Construction.Platform.Platform.platform_stock

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

theorem simulator_temperature : (simulator code hcode hseed scalePred decoder).temperature = 1 :=
  (codeData code hcode hseed scalePred decoder).temperatureOne

/-- The new index decodes exactly the unchanged physical native manifest. -/
theorem simulator_seed_raw :
    (simulator code hcode hseed scalePred decoder).seed =
      let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
      (fullM Tile.Construction.Seed.Inventory.runtimeLabel code.tiles.length input.origin
        (input.mask hcode) (input.words hcode)).raw := by
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  change (Tile.Construction.Seed.Seed.program scalePred decoder code.tiles.length input.origin
      (input.mask hcode) (input.words hcode)).decodeSeed
          Tile.Construction.Platform.Platform.tileIndex = _
  exact Tile.Construction.Seed.Seed.decodeSeed_eq_raw scalePred decoder code.tiles.length
      input.origin
    (input.mask hcode) (input.words hcode) (input.words_length hcode)

/-- Physical seed equality does not assert equality of indices, ids or systems. -/
theorem simulator_seed_eq_native :
    (simulator code hcode hseed scalePred decoder).seed =
      (Tile.Construction.Take.LastNative.ND code hcode hseed scalePred decoder).simulator.seed := by
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  change (Tile.Construction.Seed.Seed.program scalePred decoder code.tiles.length input.origin
      (input.mask hcode) (input.words hcode)).decodeSeed
          Tile.Construction.Platform.Platform.tileIndex =
    (r5ValidProgram scalePred decoder Tile.Construction.Platform.TileNumbering.tileIndex
        Tile.Construction.Seed.Inventory.runtimeLabel
      code.tiles.length input.origin (input.mask hcode) (input.words hcode)).decodeSeed
          Tile.Construction.Platform.TileNumbering.tileIndex
  exact Tile.Construction.Seed.Seed.decodeSeed_eq_old scalePred decoder code.tiles.length
      input.origin
    (input.mask hcode) (input.words hcode) (input.words_length hcode)

/-- All decoder tables are the prime tables, with the unchanged positional reader. -/
theorem layout_eq_positional : layout code hcode hseed scalePred decoder =
    Tile.Construction.Native.CommitLegal.positionalLayout
        (Tile.Construction.Model.Repr.centerOff code.tiles.length)
      (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).seedOf
      (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).sideOf
      (fun _ => Tile.Construction.Select.Sites.siteCount code.tiles.length)
          (Tile.Construction.Select.Sites.station code.tiles.length)
      (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).IsTake
      (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).IsPass
      (Tile.Construction.Take.PrimeLayout.primeDecodeTables code hcode hseed).take_not_pass
      (Tile.Construction.Select.Sites.cand code code.tiles.length) := by
  simp only [layout, codeData, Tile.Construction.Seed.CodeBuilderSeed.codeDataOfSeed,
    Tile.Construction.Model.CodeBuilderTables.R5DecodeTables.toCodeData,
        Tile.Construction.Seed.CodeBuilderGeometry.ofCanonicalGeometry,
    R5CodeData.layout]

theorem representation_eq : representation code hcode hseed scalePred decoder =
    (layout code hcode hseed scalePred decoder).toRepresentation :=
  R5CodeData.representation.eq_1 (D := codeData code hcode hseed scalePred decoder)

/-- Physical side d uses the actual source index sideIdx d. -/
theorem take_iff (d : Fin 4) (k : Nat) (t : PhysicalTile 3 String) :
    (layout code hcode hseed scalePred decoder).IsTake d k t ↔
      Tile.Construction.Take.Prime.TakePrime (Tile.Construction.Seed.MacroSeedLane.sideIdx d) k t :=
          Iff.rfl

theorem pass_iff (d : Fin 4) (k : Nat) (t : PhysicalTile 3 String) :
    (layout code hcode hseed scalePred decoder).IsPass d k t ↔
      Tile.Construction.Native.CommonSelectSourceDecoder.SourceWrite
          (Tile.Construction.Seed.MacroSeedLane.sideIdx d) false t := Iff.rfl

theorem entry_eq (d : Fin 4) (k : Nat)
    (B : Configuration (Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
        (PhysicalTile 3 String)) :
    (layout code hcode hseed scalePred decoder).entry d k B =
      Tile.Construction.Select.Sites.cand code code.tiles.length d k := by
  simp only [layout_eq_positional, Tile.Construction.Native.CommitLegal.positionalLayout]

theorem rangeIn : (representation code hcode hseed scalePred decoder).RangeIn
    (code.system hcode).tileSet :=
  (codeData code hcode hseed scalePred decoder).rangeIn

/-- The exact new constructor supplies only the proved emitted-seed fields. -/
theorem seed_fields :
    (representation code hcode hseed scalePred decoder).represented
        Tile.Construction.Encoding.GridLayout.slice
        (simulator code hcode hseed scalePred decoder).seed = (code.system hcode).seed ∧
    (representation code hcode hseed scalePred decoder).AnchorDecoded
        Tile.Construction.Encoding.GridLayout.slice
        (codeData code hcode hseed scalePred decoder).anchor
        (simulator code hcode hseed scalePred decoder).seed ∧
    System.StatewiseHolds (simulator code hcode hseed scalePred decoder)
      (Tile.Blocks.DynamicalObligations.BlockNearRepresented
        (representation code hcode hseed scalePred decoder)
            Tile.Construction.Encoding.GridLayout.slice
        (simulator code hcode hseed scalePred decoder))
      (simulator code hcode hseed scalePred decoder).seedState := by
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  let D := codeData code hcode hseed scalePred decoder
  have hcenter : ∀ i, ((D.center i : Fin D.scale) : Nat) =
      ((Tile.Construction.Model.Repr.centerOff D.n i : Fin _) : Nat) := by intro i; rfl
  have hprog : D.program.seed = Tile.Construction.Seed.MacroSeedProgram.r5SeedList D.n
      (input.entry.1.decode 2)
      (input.mask hcode) (input.words hcode)
      (r5Tid Tile.Construction.Platform.Platform.tileIndex
          Tile.Construction.Seed.Inventory.runtimeLabel D.n (input.entry.1.decode 2)
        (input.mask hcode) (input.words hcode) Tile.Construction.Seed.MacroSeedProgram.centreRel)
      (r5Tid Tile.Construction.Platform.Platform.tileIndex
          Tile.Construction.Seed.Inventory.runtimeLabel D.n (input.entry.1.decode 2)
        (input.mask hcode) (input.words hcode)) := by
    simp only [D, input, codeData, Tile.Construction.Seed.CodeBuilderSeed.codeDataOfSeed,
      Tile.Construction.Model.CodeBuilderTables.R5DecodeTables.toCodeData,
          Tile.Construction.Seed.CodeBuilderGeometry.ofCanonicalGeometry,
      Tile.Construction.Seed.CodeBuilderSeed.codeSeedProgram, r5ValidProgram,
          Tile.Construction.Seed.MacroSeedProgram.r5Program,
      Tile.Construction.Seed.CodeBuilderSeedInput.Input.origin]
  have hseedC : D.seedOf (Tile.Construction.Seed.CodeBuilderSeedDecoder.seedCTile
      Tile.Construction.Seed.Inventory.runtimeLabel) =
      some (code.tileOfId input.entry.2) :=
    Tile.Construction.Native.SeedFields.seed_names_input code hcode hseed
  exact Tile.Construction.Seed.CodeBuilderSeedFields.seedFields_of_emitted D input.seed_eq
      Tile.Construction.Seed.Inventory.runtimeLabel
    (input.mask hcode) (input.words hcode) (input.words_length hcode)
    (Tile.Construction.Seed.Seed.centre_stock (input.mask hcode)) hcenter hprog hseedC

theorem seed_represented :
    (representation code hcode hseed scalePred decoder).represented
        Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed scalePred decoder).seed = (code.system hcode).seed :=
  (seed_fields code hcode hseed scalePred decoder).1

theorem seed_blockNear :
    System.StatewiseHolds (simulator code hcode hseed scalePred decoder)
      (Tile.Blocks.DynamicalObligations.BlockNearRepresented
        (representation code hcode hseed scalePred decoder)
            Tile.Construction.Encoding.GridLayout.slice
        (simulator code hcode hseed scalePred decoder))
      (simulator code hcode hseed scalePred decoder).seedState :=
  (seed_fields code hcode hseed scalePred decoder).2.2

#print axioms codeData
#print axioms simulator
#print axioms layout
#print axioms representation
#print axioms program_eq
#print axioms seed_valid
#print axioms simulator_stock
#print axioms simulator_glue
#print axioms simulator_temperature
#print axioms simulator_seed_raw
#print axioms simulator_seed_eq_native
#print axioms layout_eq_positional
#print axioms representation_eq
#print axioms take_iff
#print axioms pass_iff
#print axioms entry_eq
#print axioms rangeIn
#print axioms seed_fields
#print axioms seed_represented
#print axioms seed_blockNear

#check @codeData
#check @simulator_seed_eq_native
#check @layout_eq_positional
#check @take_iff
#check @seed_valid
#check @seed_represented
end Tile.Construction.Platform.Construction
