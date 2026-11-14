/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarSeed
public import Tile.Section4.Round3.R5PrimeLayout
public import Tile.Section4.Round3.R5CodeBuilderSeed
public import Tile.Section4.Round3.R5CodeBuilderSeedFields
public import Tile.Section4.Round3.R5TakePrimeRecognition

@[expose] public section


/-! The fixed repaired construction. The singleton input determines the native
origin, productive-side mask and words. The emitted program uses the repaired
platform's own index; its decoder is the prime native decoder. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarConstruction
open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Section4.U4
open Tile.Checker.FiniteSingletonTrace (PhysicalTile)
open Tile.Section4.Round3.R5Witness
open Tile.Section4.Round3.CommitDecoder
open Tile.Section4.Round3.MacroSeedR5Valid

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M

/-- The registered repaired data, built from the actual singleton native input
and the generic emitted-seed constructor. No dynamical fields are imported. -/
noncomputable def codeData (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat)) :
    R5CodeData R5StarPlatform.platform R5StarPlatform.tileIndex code hcode :=
  let input := R5CodeBuilderSeedInput.ofSingleton code hseed
  R5CodeBuilderSeed.codeDataOfSeed code hcode R5StarPlatform.tileIndex
    (R5PrimeLayout.primeDecodeTables code hcode hseed) R5SeedInventory.runtimeLabel
    scalePred decoder input.origin (input.mask hcode) (input.words hcode)
    (input.words_length hcode) (R5StarSeed.centre_stock (input.mask hcode))
    (R5StarSeed.productive_side_stock (input.mask hcode)) R5StarSeed.runtime_glue_pos

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

/-- The fixed simulator S* initialized by the newly numbered native seed. -/
noncomputable def simulator : System 3 String :=
  (codeData code hcode hseed scalePred decoder).simulator

/-- The positional prime layout L'. -/
noncomputable def layout : CommitLayout
    (Blocks.Offset 3 (ReprR5.blockScale code.tiles.length))
    (PhysicalTile 3 String) (Fin 4) (TileType 2 (GluePort code.Label)) :=
  (codeData code hcode hseed scalePred decoder).layout

/-- The representation R' of the registered repaired construction. -/
noncomputable def representation : Blocks.Representation 3 2
    (ReprR5.blockScale code.tiles.length) (PhysicalTile 3 String)
    (TileType 2 (GluePort code.Label)) :=
  (codeData code hcode hseed scalePred decoder).representation

/-- Numeric ids are supplied by the repaired platform's actual index. -/
theorem program_eq :
    (codeData code hcode hseed scalePred decoder).program =
      let input := R5CodeBuilderSeedInput.ofSingleton code hseed
      R5StarSeed.program scalePred decoder code.tiles.length input.origin
        (input.mask hcode) (input.words hcode) := rfl

/-- The installed emitted program is valid at temperature one. -/
theorem seed_valid :
    (codeData code hcode hseed scalePred decoder).program.SeedValid R5StarPlatform.tileIndex 1 :=
  (codeData code hcode hseed scalePred decoder).seedValid

/-- Target size and all geometric fields come from the existing R5 geometry. -/
theorem geometry_exact :
    (codeData code hcode hseed scalePred decoder).n = code.tiles.length ∧
    (codeData code hcode hseed scalePred decoder).scale = ReprR5.blockScale code.tiles.length ∧
    (codeData code hcode hseed scalePred decoder).center = ReprR5.centerOff code.tiles.length ∧
    (codeData code hcode hseed scalePred decoder).entryCount =
      (fun _ => R5SelectSites.siteCount code.tiles.length) ∧
    (codeData code hcode hseed scalePred decoder).station = R5SelectSites.station code.tiles.length :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem simulator_stock :
    (simulator code hcode hseed scalePred decoder).tileSet = DelayDepositRepairStock.starInventory.stock := by
  change R5StarPlatform.platform.tileSet = DelayDepositRepairStock.starInventory.stock
  exact R5StarPlatform.platform_stock

/-- The physical stock is exactly the prescribed global subtraction/union. -/
theorem simulator_stock_eq :
    (simulator code hcode hseed scalePred decoder).tileSet =
      (P5SeamRepair.r5InventorySeam.stock \ DelayDepositRepairStock.E) ∪ DelayDepositRepairStock.N := by
  rw [simulator_stock,DelayDepositRepairStock.stock_star]

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue = R5Platform.glue := by
  change R5StarPlatform.platform.glue = R5Platform.glue
  exact R5StarPlatform.platform_glue

theorem simulator_temperature : (simulator code hcode hseed scalePred decoder).temperature = 1 := rfl

/-- The new index decodes exactly the unchanged physical native manifest. -/
theorem simulator_seed_raw :
    (simulator code hcode hseed scalePred decoder).seed =
      let input := R5CodeBuilderSeedInput.ofSingleton code hseed
      (fullM R5SeedInventory.runtimeLabel code.tiles.length input.origin
        (input.mask hcode) (input.words hcode)).raw := by
  let input := R5CodeBuilderSeedInput.ofSingleton code hseed
  change (R5StarSeed.program scalePred decoder code.tiles.length input.origin
      (input.mask hcode) (input.words hcode)).decodeSeed R5StarPlatform.tileIndex = _
  exact R5StarSeed.decodeSeed_eq_raw scalePred decoder code.tiles.length input.origin
    (input.mask hcode) (input.words hcode) (input.words_length hcode)

/-- Physical seed equality does not assert equality of indices, ids or systems. -/
theorem simulator_seed_eq_native :
    (simulator code hcode hseed scalePred decoder).seed =
      (R5TakeLastNative.ND code hcode hseed scalePred decoder).simulator.seed := by
  let input := R5CodeBuilderSeedInput.ofSingleton code hseed
  change (R5StarSeed.program scalePred decoder code.tiles.length input.origin
      (input.mask hcode) (input.words hcode)).decodeSeed R5StarPlatform.tileIndex =
    (r5ValidProgram scalePred decoder R5Platform.tileIndex R5SeedInventory.runtimeLabel
      code.tiles.length input.origin (input.mask hcode) (input.words hcode)).decodeSeed R5Platform.tileIndex
  exact R5StarSeed.decodeSeed_eq_old scalePred decoder code.tiles.length input.origin
    (input.mask hcode) (input.words hcode) (input.words_length hcode)

/-- All decoder tables are the prime tables, with the unchanged positional reader. -/
theorem layout_eq_positional : layout code hcode hseed scalePred decoder =
    R5CommitLegal.positionalLayout (ReprR5.centerOff code.tiles.length)
      (R5PrimeLayout.primeDecodeTables code hcode hseed).seedOf
      (R5PrimeLayout.primeDecodeTables code hcode hseed).sideOf
      (fun _ => R5SelectSites.siteCount code.tiles.length) (R5SelectSites.station code.tiles.length)
      (R5PrimeLayout.primeDecodeTables code hcode hseed).IsTake
      (R5PrimeLayout.primeDecodeTables code hcode hseed).IsPass
      (R5PrimeLayout.primeDecodeTables code hcode hseed).take_not_pass
      (R5SelectSites.cand code code.tiles.length) := rfl

theorem representation_eq : representation code hcode hseed scalePred decoder =
    (layout code hcode hseed scalePred decoder).toRepresentation := rfl

/-- Physical side d uses the actual source index sideIdx d. -/
theorem take_iff (d : Fin 4) (k : Nat) (t : PhysicalTile 3 String) :
    (layout code hcode hseed scalePred decoder).IsTake d k t ↔
      R5TakePrime.TakePrime (MacroSeedR5Lane.sideIdx d) k t := Iff.rfl

theorem pass_iff (d : Fin 4) (k : Nat) (t : PhysicalTile 3 String) :
    (layout code hcode hseed scalePred decoder).IsPass d k t ↔
      R5CommonSelectSourceDecoder.SourceWrite (MacroSeedR5Lane.sideIdx d) false t := Iff.rfl

theorem entry_eq (d : Fin 4) (k : Nat)
    (B : Configuration (Blocks.Offset 3 (ReprR5.blockScale code.tiles.length)) (PhysicalTile 3 String)) :
    (layout code hcode hseed scalePred decoder).entry d k B = R5SelectSites.cand code code.tiles.length d k := rfl

theorem rangeIn : (representation code hcode hseed scalePred decoder).RangeIn (code.system hcode).tileSet :=
  (codeData code hcode hseed scalePred decoder).rangeIn

theorem emptyUndefined : (representation code hcode hseed scalePred decoder).EmptyUndefined :=
  (layout code hcode hseed scalePred decoder).toRepresentation_emptyUndefined

/-- The exact new constructor supplies only the proved emitted-seed fields. -/
theorem seed_fields :
    (representation code hcode hseed scalePred decoder).represented Paper.GridLayout.slice
        (simulator code hcode hseed scalePred decoder).seed = (code.system hcode).seed ∧
    (representation code hcode hseed scalePred decoder).AnchorDecoded Paper.GridLayout.slice
        (codeData code hcode hseed scalePred decoder).anchor
        (simulator code hcode hseed scalePred decoder).seed ∧
    System.StatewiseHolds (simulator code hcode hseed scalePred decoder)
      (Tile.Section4.Rebuild.DynamicalObligations.BlockNearRepresented
        (representation code hcode hseed scalePred decoder) Paper.GridLayout.slice
        (simulator code hcode hseed scalePred decoder))
      (simulator code hcode hseed scalePred decoder).seedState := by
  let input := R5CodeBuilderSeedInput.ofSingleton code hseed
  let D := codeData code hcode hseed scalePred decoder
  have hcenter : ∀ i, ((D.center i : Fin D.scale) : Nat) =
      ((ReprR5.centerOff D.n i : Fin _) : Nat) := by intro i; rfl
  have hprog : D.program.seed = MacroSeedR5Program.r5SeedList D.n (input.entry.1.decode 2)
      (input.mask hcode) (input.words hcode)
      (r5Tid R5StarPlatform.tileIndex R5SeedInventory.runtimeLabel D.n (input.entry.1.decode 2)
        (input.mask hcode) (input.words hcode) MacroSeedR5Program.centreRel)
      (r5Tid R5StarPlatform.tileIndex R5SeedInventory.runtimeLabel D.n (input.entry.1.decode 2)
        (input.mask hcode) (input.words hcode)) := rfl
  have hseedC : D.seedOf (R5CodeBuilderSeedDecoder.seedCTile R5SeedInventory.runtimeLabel) =
      some (code.tileOfId input.entry.2) :=
    R5NativeSeedFields.seed_names_input code hcode hseed
  exact R5CodeBuilderSeedFields.seedFields_of_emitted D input.seed_eq R5SeedInventory.runtimeLabel
    (input.mask hcode) (input.words hcode) (input.words_length hcode)
    (R5StarSeed.centre_stock (input.mask hcode)) hcenter hprog hseedC

theorem seed_represented :
    (representation code hcode hseed scalePred decoder).represented Paper.GridLayout.slice
      (simulator code hcode hseed scalePred decoder).seed = (code.system hcode).seed :=
  (seed_fields code hcode hseed scalePred decoder).1

theorem seed_anchorDecoded :
    (representation code hcode hseed scalePred decoder).AnchorDecoded Paper.GridLayout.slice
      (codeData code hcode hseed scalePred decoder).anchor
      (simulator code hcode hseed scalePred decoder).seed :=
  (seed_fields code hcode hseed scalePred decoder).2.1

theorem seed_blockNear :
    System.StatewiseHolds (simulator code hcode hseed scalePred decoder)
      (Tile.Section4.Rebuild.DynamicalObligations.BlockNearRepresented
        (representation code hcode hseed scalePred decoder) Paper.GridLayout.slice
        (simulator code hcode hseed scalePred decoder))
      (simulator code hcode hseed scalePred decoder).seedState :=
  (seed_fields code hcode hseed scalePred decoder).2.2

#print axioms codeData
#print axioms simulator
#print axioms layout
#print axioms representation
#print axioms program_eq
#print axioms seed_valid
#print axioms geometry_exact
#print axioms simulator_stock
#print axioms simulator_stock_eq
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
#print axioms emptyUndefined
#print axioms seed_fields
#print axioms seed_represented
#print axioms seed_anchorDecoded
#print axioms seed_blockNear

#check @codeData
#check @simulator_stock_eq
#check @simulator_seed_eq_native
#check @layout_eq_positional
#check @take_iff
#check @seed_valid
#check @seed_represented
end Tile.Section4.Round3.R5StarConstruction
