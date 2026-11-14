/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarDecoderWitness

@[expose] public section


/-!
# Transport of exact decoder witnesses between states

`docs/r5-transport-proof.md` §4.3 (WitnessPersist): an `ExactDecoderWitness` reads the state only at
its finitely many cells (`cells`), and its positional entry (`layout_entry`) does not read the state
at all.  So a witness moves to any state that agrees with its own state on those cells; in
particular from the final assembly of a history to any producible substate in which the cells are
occupied (`of_present`).  `represented_eq` turns a witness into the exact represented value
(`R5StarConstruction.representation_eq`).
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarWitnessTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarDecoderWitness

noncomputable section

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {block : Position 2} {target : TileType 2 (GluePort code.Label)}

/-- The positional entry does not read the block content. -/
theorem layout_entry (d : Fin 4) (k : Nat)
    (B : Configuration (Blocks.Offset 3 (ReprR5.blockScale code.tiles.length))
      (TileType 3 (GluePort String))) :
    (R5StarConstruction.layout code hcode hseed 0 []).entry d k B =
      R5SelectSites.cand code code.tiles.length d k := by
  rw [R5StarConstruction.layout_eq_positional]; rfl

/-- The physical cell of a witness cell. -/
abbrev cellPos (block : Position 2)
    (cell : Blocks.Offset 3 (ReprR5.blockScale code.tiles.length)) : Position 3 :=
  Blocks.cellOf (ReprR5.blockScale code.tiles.length) (Paper.GridLayout.slice.embed block) cell

/-- **WitnessPersist.** A witness moves to every state agreeing with its state on its cells. -/
def _root_.Tile.Section4.Round3.R5StarDecoderWitness.ExactDecoderWitness.transport {s : (simulator code hcode hseed).State}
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
theorem _root_.Tile.Section4.Round3.R5StarDecoderWitness.ExactDecoderWitness.cells_transport {s : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed s block target)
    (s' : (simulator code hcode hseed).State)
    (h : ∀ cell ∈ w.cells, s'.1 (cellPos block cell) = s.1 (cellPos block cell)) :
    (w.transport s' h).cells = w.cells := by
  cases w <;> rfl

/-- **A witness of the final assembly moves to every substate in which its cells are occupied.** -/
def _root_.Tile.Section4.Round3.R5StarDecoderWitness.ExactDecoderWitness.of_present {finish : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed finish block target)
    (st : (simulator code hcode hseed).State)
    (hsub : Configuration.IsSubconfiguration st.1 finish.1)
    (hpres : ∀ cell ∈ w.cells, st.1 (cellPos block cell) ≠ none) :
    ExactDecoderWitness code hcode hseed st block target :=
  w.transport st (fun cell hcell => by
    cases hst : st.1 (cellPos block cell) with
    | none => exact absurd hst (hpres cell hcell)
    | some t => exact (hsub _ _ hst).symm)

theorem _root_.Tile.Section4.Round3.R5StarDecoderWitness.ExactDecoderWitness.cells_of_present {finish : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed finish block target)
    (st : (simulator code hcode hseed).State)
    (hsub : Configuration.IsSubconfiguration st.1 finish.1)
    (hpres : ∀ cell ∈ w.cells, st.1 (cellPos block cell) ≠ none) :
    (w.of_present st hsub hpres).cells = w.cells :=
  w.cells_transport st _

/-- **ReprDecode.** A witness in a state is the exact represented value of its block. -/
theorem _root_.Tile.Section4.Round3.R5StarDecoderWitness.ExactDecoderWitness.represented_eq {st : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed st block target) :
    (representation code hcode hseed).represented Paper.GridLayout.slice st.1 block = some target := by
  have hR : representation code hcode hseed =
      (R5StarConstruction.layout code hcode hseed 0 []).toRepresentation (targetDim := 2) :=
    R5StarConstruction.representation_eq code hcode hseed 0 []
  rw [hR]
  exact w.decode

end

#print axioms layout_entry
#print axioms R5StarDecoderWitness.ExactDecoderWitness.transport
#print axioms R5StarDecoderWitness.ExactDecoderWitness.cells_transport
#print axioms R5StarDecoderWitness.ExactDecoderWitness.of_present
#print axioms R5StarDecoderWitness.ExactDecoderWitness.represented_eq

end Tile.Section4.Round3.R5StarWitnessTransport
