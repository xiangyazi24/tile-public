/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarHeadContactOdd
import Tile.Section4.Round3.R5StarQ6HeadReaderStation
import Tile.Section4.Round3.R5StarOrientationResidueGate

/-!
# Orientation cone, ordinary Q6D HEAD sources

A block of the cone `Src` of `R5StarOrientationCone` (field `orientation`): the ordinary HEAD
`ordinaryHead parity turn` of each parity and frame, input `zm` (`R5StarOrientationHeads`).

* `hin`, `hinOK`, `tile_mem`: the input `zm` is nonblank (`R5StarOrientationHeads.input_face`) and
  is not `zp`; the tile is a nonblank U* tile (`member_star`, `nonblank`).
* `hhead`: every ordinary HEAD is a source of the block with input `zm` (the `head` clause of
  `R5StarOrientationCone.valid`); `zmClosed`: `ZmClosed` for every cone containing the odd HEADs
  (`R5StarOrientationResidueGate.zmClosed_of_head`).
* `odd_case`: the `ConeLaw` clause of the odd HEAD, from the earlier draft's
  `R5StarHeadContactOdd.positive_contact`, whose only child (the odd HEAD reader LN0 on
  `turnJ turn xm`) is the odd-core station source `R5StarQ6HeadReaderStation.lnSrc turn`.

The even HEAD case needs the even-HEAD law (the earlier draft's `R5StarHeadContactEven`, not on master).

No `sorry`, `axiom` or `native_decide`; no stock is enumerated.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationHead

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open DelayDepositRepairStock (starInventory)
open R5StarOutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory DelayDepositRepairStock.E DelayDepositRepairStock.N
  R5StarConstruction.simulator P5SeamRepair.r5InventorySeam

/-- The HEAD sources: a parity and a frame. -/
abbrev Src := Bool × Fin 4

/-- The physical tile of a source. -/
def tileRaw (s : Src) : PhysicalTile 3 String := ordinaryHead s.1 s.2

/-- The designated input face of a source. -/
def input (_s : Src) : Direction 3 := zm

theorem hin (s : Src) : (tileRaw s (input s)).isSome = true := by
  change (ordinaryHead s.1 s.2 zm).isSome = true
  rw [R5StarOrientationHeads.input_face]; rfl

theorem hinOK (s : Src) : ¬ R5StarOrientationCone.PortFace (tileRaw s) (input s) := by
  rintro ⟨h, -⟩
  change zm = zp at h
  exact absurd h (by decide)

theorem star_mem (s : Src) : tileRaw s ∈ starInventory.stock :=
  R5StarOrientationHeads.member_star s.1 s.2

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock :=
  (R5StarOrientationProjection.mem_nonblankStock_iff _).mpr
    ⟨star_mem s, R5StarOrientationHeads.nonblank s.1 s.2⟩

/-- The certificate tile of a source. -/
def tile (s : Src) : R5StarOutgoingSource.PaperStatic.Tile := ⟨tileRaw s, tile_mem s⟩

theorem tile_val (s : Src) : (tile s).val = tileRaw s := rfl

/-- **Every ordinary HEAD is a source with input `zm`.** -/
theorem hhead (parity : Bool) (turn : Fin 4) :
    ∃ s : Src, (tile s).val = ordinaryHead parity turn ∧ input s = zm :=
  ⟨(parity, turn), rfl, rfl⟩

/-- **`ZmClosed`** for any cone containing the odd HEADs. -/
theorem zmClosed {S : Type} (tile' : S → R5StarOutgoingSource.PaperStatic.Tile)
    (hS : ∀ turn : Fin 4, ∃ s, (tile' s).val = ordinaryHead true turn) :
    R5StarOrientationCone.ZmClosed tile' :=
  R5StarOrientationResidueGate.zmClosed_of_head tile' hS

/-- **The odd HEAD case**: a positive U* bond is on `zm`, or with the odd-core LN0 station
source on its input. -/
theorem odd_case (turn : Fin 4) (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ starInventory.stock)
    (hpos : 0 < bondStrength R5Platform.glue.interactionLaw (tileRaw (true, turn)) u e) :
    e = input (true, turn) ∨ ∃ s' : R5StarOrientationOddCore.Src,
      R5StarOrientationOddCore.tileRaw s' = u ∧ e.opposite = R5StarOrientationOddCore.input s' := by
  rcases R5StarHeadContactOdd.positive_contact turn u e hu hpos with h | ⟨hx, hd⟩
  · exact Or.inl h
  · refine Or.inr ⟨R5StarQ6HeadReaderStation.lnSrc turn, ?_, ?_⟩
    · rw [R5StarQ6HeadReaderStation.ln_tile, hx]; rfl
    · rw [R5StarQ6HeadReaderStation.ln_input, ← hd]; rfl

end Tile.Section4.Round3.R5StarOrientationHead

#print axioms Tile.Section4.Round3.R5StarOrientationHead.hin
#print axioms Tile.Section4.Round3.R5StarOrientationHead.hinOK
#print axioms Tile.Section4.Round3.R5StarOrientationHead.tile_mem
#print axioms Tile.Section4.Round3.R5StarOrientationHead.hhead
#print axioms Tile.Section4.Round3.R5StarOrientationHead.zmClosed
#print axioms Tile.Section4.Round3.R5StarOrientationHead.odd_case
