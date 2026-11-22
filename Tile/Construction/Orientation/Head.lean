/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Head.ContactOdd
import Tile.Construction.Prefix.HeadReaderStation
import Tile.Construction.Orientation.ResidueGate

/-!
# Orientation cone, ordinary Q6D HEAD sources

A block of the cone `Src` of `Tile.Construction.Orientation.Cone` (field `orientation`): the
ordinary HEAD `ordinaryHead parity turn` of each parity and frame, input `zm`
(`Tile.Construction.Orientation.Heads`).

* `hin`, `hinOK`, `tile_mem`: the input `zm` is nonblank
  (`Tile.Construction.Orientation.Heads.input_face`) and is not `zp`; the tile is a nonblank U* tile
  (`member_star`, `nonblank`).
* `hhead`: every ordinary HEAD is a source of the block with input `zm` (the `head` clause of
  `Tile.Construction.Orientation.Cone.valid`); `zmClosed`: `ZmClosed` for every cone containing the
  odd HEADs (`Tile.Construction.Orientation.ResidueGate.zmClosed_of_head`).
* `odd_case`: the `ConeLaw` clause of the odd HEAD, from the earlier draft's
  `Tile.Construction.Head.ContactOdd.positive_contact`, whose only child (the odd HEAD reader LN0 on
  `turnJ turn xm`) is the odd-core station source `Tile.Construction.Prefix.HeadReaderStation.lnSrc
  turn`.

The even HEAD case needs the even-HEAD law (the earlier draft's
`Tile.Construction.Head.ContactEven`, not on master).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Construction.Orientation.Head

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- The HEAD sources: a parity and a frame. -/
abbrev Src := Bool × Fin 4

/-- The physical tile of a source. -/
def tileRaw (s : Src) : PhysicalTile 3 String := ordinaryHead s.1 s.2

/-- The designated input face of a source. -/
def input (_s : Src) : Direction 3 := zm

theorem hin (s : Src) : (tileRaw s (input s)).isSome = true := by
  change (ordinaryHead s.1 s.2 zm).isSome = true
  rw [Tile.Construction.Orientation.Heads.input_face]; rfl

theorem hinOK (s : Src) : ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s) := by
  rintro ⟨h, -⟩
  change zm = zp at h
  exact absurd h (by decide)

theorem star_mem (s : Src) : tileRaw s ∈ starInventory.stock :=
  Tile.Construction.Orientation.Heads.member_star s.1 s.2

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock :=
  (Tile.Construction.Orientation.Projection.mem_nonblankStock_iff _).mpr
    ⟨star_mem s, Tile.Construction.Orientation.Heads.nonblank s.1 s.2⟩

/-- The certificate tile of a source. -/
def tile (s : Src) : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile :=
    ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-- **`ZmClosed`** for any cone containing the odd HEADs. -/
theorem zmClosed {S : Type}
    (tile' : S → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
    (hS : ∀ turn : Fin 4, ∃ s, (tile' s).val = ordinaryHead true turn) :
    Tile.Construction.Orientation.Cone.ZmClosed tile' :=
  Tile.Construction.Orientation.ResidueGate.zmClosed_of_head tile' hS

/-- **The odd HEAD case**: a positive U* bond is on `zm`, or with the odd-core LN0 station
source on its input. -/
theorem odd_case (turn : Fin 4) (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (tileRaw (true, turn)) u e) :
    e = input (true, turn) ∨ ∃ s' : Tile.Construction.Orientation.OddCore.Src,
      Tile.Construction.Orientation.OddCore.tileRaw s' = u ∧ e.opposite =
          Tile.Construction.Orientation.OddCore.input s' := by
  rcases Tile.Construction.Head.ContactOdd.positive_contact turn u e hu hpos with h | ⟨hx, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨Tile.Construction.Prefix.HeadReaderStation.lnSrc turn, ?_, ?_⟩
    · rw [Tile.Construction.Prefix.HeadReaderStation.ln_tile, hx]; rfl
    · rw [Tile.Construction.Prefix.HeadReaderStation.ln_input, ← hd]; rfl

end Tile.Construction.Orientation.Head

#print axioms Tile.Construction.Orientation.Head.hin
#print axioms Tile.Construction.Orientation.Head.hinOK
#print axioms Tile.Construction.Orientation.Head.tile_mem
#print axioms Tile.Construction.Orientation.Head.zmClosed
#print axioms Tile.Construction.Orientation.Head.odd_case
