/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Cbp.Adm0

/-! Transfer of exact TakePrime decoder witnesses between assemblies,
`docs/r5-m3-tower-limit-proof.md` Lemma 2.7 (also HSE S7/S8 in
`docs/r5-m3-hse-audit.md`). An exact witness consists of presence facts at its
own finite cells, the seed lookup of the centre, and the installed entry
reader. That reader is positional (`Tile.Construction.Platform.Construction.layout_eq_positional`),
so it ignores the block content. Hence a witness carries over to any assembly
that agrees on its cells, keeping its branch, side, index, cells and target. -/
set_option autoImplicit false
namespace Tile.Construction.Tower.WitnessTransfer
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness
open Tile.Construction.Passes.Cbp.Adm0
noncomputable section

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
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The installed prime entry reader does not read the block content. -/
theorem layout_entry_extract (side : Fin 4) (index : Nat)
    (A B : (simulator code hcode hseed).State) (block : Position 2) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entry side index
        (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) B.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block)) =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entry side index
        (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) A.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block)) := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]
  rfl

/-- Lemma 2.7: an exact witness at `A` gives one at every `B` that keeps the
tiles of the witness's own cells. -/
def transfer {A B : (simulator code hcode hseed).State} {block : Position 2}
    {targetTile : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed A block targetTile)
    (keep : ∀ cell ∈ w.cells, ∀ τ,
      Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) A.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block) cell = some τ →
        Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) B.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block) cell = some τ) :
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
      Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) A.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block) cell = some τ →
        Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) B.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block) cell = some τ) :
    (transfer w keep).cells = w.cells := by
  cases w <;> rfl

/-- The transferred witness keeps the decoder branch and TAKE index. -/
theorem transfer_selection {A B : (simulator code hcode hseed).State} {block : Position 2}
    {targetTile : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed A block targetTile)
    (keep : ∀ cell ∈ w.cells, ∀ τ,
      Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) A.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block) cell = some τ →
        Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) B.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block) cell = some τ) :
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
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).decode
      (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) B.1
        (Tile.Construction.Encoding.GridLayout.slice.embed block)) = some targetTile :=
  (transferSub w sub).decode

end
end Tile.Construction.Tower.WitnessTransfer

#print axioms Tile.Construction.Tower.WitnessTransfer.layout_entry_extract
#print axioms Tile.Construction.Tower.WitnessTransfer.transfer
#print axioms Tile.Construction.Tower.WitnessTransfer.transfer_cells
#print axioms Tile.Construction.Tower.WitnessTransfer.transfer_selection
#print axioms Tile.Construction.Tower.WitnessTransfer.transferSub
#print axioms Tile.Construction.Tower.WitnessTransfer.decode_of_sub
