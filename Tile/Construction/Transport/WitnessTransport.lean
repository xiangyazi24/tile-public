/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.DecoderWitness

@[expose] public section


/-!
# Transport of exact decoder witnesses between states

`docs/r5-transport-proof.md` §4.3 (WitnessPersist): an `ExactDecoderWitness` reads the state only at
its finitely many cells (`cells`), and its positional entry (`layout_entry`) does not read the state
at all.  So a witness moves to any state that agrees with its own state on those cells; in
particular from the final assembly of a history to any producible substate in which the cells are
occupied (`of_present`).  `represented_eq` turns a witness into the exact represented value
(`Tile.Construction.Platform.Construction.representation_eq`).
-/

set_option autoImplicit false

namespace Tile.Construction.Transport.WitnessTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {block : Position 2} {target : TileType 2 (GluePort code.Label)}

/-- The positional entry does not read the block content. -/
theorem layout_entry (d : Fin 4) (k : Nat)
    (B : Configuration (Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
      (TileType 3 (GluePort String))) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entry d k B =
      Tile.Construction.Select.Sites.cand code code.tiles.length d k := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]; rfl

/-- The physical cell of a witness cell. -/
abbrev cellPos (block : Position 2)
    (cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length)) :
        Position 3 :=
  Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed block) cell

/-- **WitnessPersist.** A witness moves to every state agreeing with its state on its cells. -/
def _root_.Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.transport
    {s : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed s block target)
    (s' : (simulator code hcode hseed).State)
    (h : ∀ cell ∈ w.cells, s'.1 (cellPos block cell) = s.1 (cellPos block cell)) :
    ExactDecoderWitness code hcode hseed s' block target :=
  match w, h with
  | .seed centerTile present seed_eq, h =>
      .seed centerTile (by
        rw [Blocks.extract_apply]
        rw [h _ (by simp [ExactDecoderWitness.cells])]
        exact present) seed_eq
  | .commit centerTile present nonseed side index side_eq bound takeTile take_present take_class
      passTiles pass_present pass_class entry_eq, h =>
      .commit centerTile (by
          rw [Blocks.extract_apply]
          rw [h _ (by simp [ExactDecoderWitness.cells])]
          exact present) nonseed side index side_eq bound takeTile (by
          rw [Blocks.extract_apply]
          rw [h _ (by
            simp only [ExactDecoderWitness.cells, Finset.mem_insert, Finset.mem_image,
              Finset.mem_range]
            exact Or.inr ⟨index, Nat.lt_succ_self _, rfl⟩)]
          exact take_present) take_class passTiles (fun j => by
          rw [Blocks.extract_apply]
          rw [h _ (by
            simp only [ExactDecoderWitness.cells, Finset.mem_insert, Finset.mem_image,
              Finset.mem_range]
            exact Or.inr ⟨j.val, Nat.lt_succ_of_lt j.isLt, rfl⟩)]
          exact pass_present j) pass_class (by
          rw [layout_entry] at entry_eq ⊢
          exact entry_eq)

/-- Transport keeps the cells. -/
theorem _root_.Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.cells_transport
    {s : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed s block target)
    (s' : (simulator code hcode hseed).State)
    (h : ∀ cell ∈ w.cells, s'.1 (cellPos block cell) = s.1 (cellPos block cell)) :
    (w.transport s' h).cells = w.cells := by
  cases w <;> rfl

/-- **A witness of the final assembly moves to every substate in which its cells are occupied.** -/
def _root_.Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.of_present
    {finish : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed finish block target)
    (st : (simulator code hcode hseed).State)
    (hsub : Configuration.IsSubconfiguration st.1 finish.1)
    (hpres : ∀ cell ∈ w.cells, st.1 (cellPos block cell) ≠ none) :
    ExactDecoderWitness code hcode hseed st block target :=
  w.transport st (fun cell hcell => by
    cases hst : st.1 (cellPos block cell) with
    | none => exact absurd hst (hpres cell hcell)
    | some t => exact (hsub _ _ hst).symm)

theorem _root_.Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.cells_of_present
    {finish : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed finish block target)
    (st : (simulator code hcode hseed).State)
    (hsub : Configuration.IsSubconfiguration st.1 finish.1)
    (hpres : ∀ cell ∈ w.cells, st.1 (cellPos block cell) ≠ none) :
    (w.of_present st hsub hpres).cells = w.cells :=
  w.cells_transport st _

/-- **ReprDecode.** A witness in a state is the exact represented value of its block. -/
theorem _root_.Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.represented_eq
    {st : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed st block target) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        block = some target := by
  have hR : representation code hcode hseed =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).toRepresentation
          (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [hR]
  exact w.decode

end

#print axioms layout_entry
#print axioms Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.transport
#print axioms Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.cells_transport
#print axioms Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.of_present
#print axioms Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.represented_eq

end Tile.Construction.Transport.WitnessTransport
