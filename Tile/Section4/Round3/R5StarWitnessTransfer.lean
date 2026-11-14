/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarAdm0

/-! Transfer of exact TakePrime decoder witnesses between assemblies,
`docs/r5-m3-tower-limit-proof.md` Lemma 2.7 (also HSE S7/S8 in
`docs/r5-m3-hse-audit.md`). An exact witness consists of presence facts at its
own finite cells, the seed lookup of the centre, and the installed entry
reader. That reader is positional (`R5StarConstruction.layout_eq_positional`),
so it ignores the block content. Hence a witness carries over to any assembly
that agrees on its cells, keeping its branch, side, index, cells and target. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarWitnessTransfer
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarDecoderWitness R5StarAdm0
noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The installed prime entry reader does not read the block content. -/
theorem layout_entry_extract (side : Fin 4) (index : Nat)
    (A B : (simulator code hcode hseed).State) (block : Position 2) :
    (R5StarConstruction.layout code hcode hseed 0 []).entry side index
        (Blocks.extract (ReprR5.blockScale code.tiles.length) B.1
          (Paper.GridLayout.slice.embed block)) =
      (R5StarConstruction.layout code hcode hseed 0 []).entry side index
        (Blocks.extract (ReprR5.blockScale code.tiles.length) A.1
          (Paper.GridLayout.slice.embed block)) := by
  rw [R5StarConstruction.layout_eq_positional]
  rfl

/-- Lemma 2.7: an exact witness at `A` gives one at every `B` that keeps the
tiles of the witness's own cells. -/
def transfer {A B : (simulator code hcode hseed).State} {block : Position 2}
    {targetTile : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed A block targetTile)
    (keep : ∀ cell ∈ w.cells, ∀ τ,
      Blocks.extract (ReprR5.blockScale code.tiles.length) A.1
          (Paper.GridLayout.slice.embed block) cell = some τ →
        Blocks.extract (ReprR5.blockScale code.tiles.length) B.1
          (Paper.GridLayout.slice.embed block) cell = some τ) :
    ExactDecoderWitness code hcode hseed B block targetTile :=
  match w, keep with
  | .seed centerTile present seed_eq, keep =>
      .seed centerTile (keep _ (Finset.mem_singleton_self _) _ present) seed_eq
  | .commit centerTile present nonseed side index side_eq bound takeTile take_present
      take_class passTiles pass_present pass_class entry_eq, keep =>
      .commit centerTile (keep _ (Finset.mem_insert_self _ _) _ present) nonseed side index
        side_eq bound takeTile
        (keep _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_range.mpr (Nat.lt_succ_self index)))) _ take_present)
        take_class passTiles
        (fun j => keep _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt j.isLt)))) _ (pass_present j))
        pass_class ((layout_entry_extract side index A B block).trans entry_eq)

/-- The transferred witness has exactly the same finite cells. -/
theorem transfer_cells {A B : (simulator code hcode hseed).State} {block : Position 2}
    {targetTile : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed A block targetTile)
    (keep : ∀ cell ∈ w.cells, ∀ τ,
      Blocks.extract (ReprR5.blockScale code.tiles.length) A.1
          (Paper.GridLayout.slice.embed block) cell = some τ →
        Blocks.extract (ReprR5.blockScale code.tiles.length) B.1
          (Paper.GridLayout.slice.embed block) cell = some τ) :
    (transfer w keep).cells = w.cells := by
  cases w <;> rfl

/-- The transferred witness keeps the decoder branch and TAKE index. -/
theorem transfer_selection {A B : (simulator code hcode hseed).State} {block : Position 2}
    {targetTile : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed A block targetTile)
    (keep : ∀ cell ∈ w.cells, ∀ τ,
      Blocks.extract (ReprR5.blockScale code.tiles.length) A.1
          (Paper.GridLayout.slice.embed block) cell = some τ →
        Blocks.extract (ReprR5.blockScale code.tiles.length) B.1
          (Paper.GridLayout.slice.embed block) cell = some τ) :
    witnessSelection (transfer w keep) = witnessSelection w := by
  cases w <;> rfl

/-- The special case of a raw extension: every witness persists. -/
def transferSub {A B : (simulator code hcode hseed).State} {block : Position 2}
    {targetTile : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed A block targetTile)
    (sub : Configuration.IsSubconfiguration A.1 B.1) :
    ExactDecoderWitness code hcode hseed B block targetTile :=
  transfer w (fun cell _ τ present => by
    rw [Blocks.extract_apply] at present ⊢
    exact sub _ _ present)

/-- An exact witness in any substate of `B` makes the block decode in `B`. -/
theorem decode_of_sub {A B : (simulator code hcode hseed).State} {block : Position 2}
    {targetTile : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed A block targetTile)
    (sub : Configuration.IsSubconfiguration A.1 B.1) :
    (R5StarConstruction.layout code hcode hseed 0 []).decode
      (Blocks.extract (ReprR5.blockScale code.tiles.length) B.1
        (Paper.GridLayout.slice.embed block)) = some targetTile :=
  (transferSub w sub).decode

end
end Tile.Section4.Round3.R5StarWitnessTransfer

#print axioms Tile.Section4.Round3.R5StarWitnessTransfer.layout_entry_extract
#print axioms Tile.Section4.Round3.R5StarWitnessTransfer.transfer
#print axioms Tile.Section4.Round3.R5StarWitnessTransfer.transfer_cells
#print axioms Tile.Section4.Round3.R5StarWitnessTransfer.transfer_selection
#print axioms Tile.Section4.Round3.R5StarWitnessTransfer.transferSub
#print axioms Tile.Section4.Round3.R5StarWitnessTransfer.decode_of_sub
