/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Select.SeamLifts
import Tile.Construction.Select.TakeRealized
import Tile.Construction.Invariant.FirstDecodeChronology

/-!
# Symbolic source reification at the seams (the source analysis §9: `Q6FirstMove`,
`S1EntryReification`)

Two producers of `SourceRegistration`'s seam lifts (`Tile.Construction.Select.SeamLifts`) that are
pure source-list computations, no stock census:

* `q6FirstMove` (the source analysis §7.3, consumed by `s4_lift` and `seed_lift`): every receiver
  context has the Q6 role at column `0`, index `0`, and its move is `(r.headPosition,
  receiverHeadTile r)`: the state before column `0` is `.head`, the suffix-indexed station origin
  rebases to `0`, and the first element of the odd station piece is the reader LU at `(-1,1,1)`
  (whose tile does not depend on the read bit).
* `s1EntryReification` (the source analysis §4, consumed by `s1_lift`): every receiver context has
  an initial SELECT LU role (column `0`, slot `0`, no choice reached, empty written prefix, start
  state `3`) on `r.selectWord`, `r.selectSide`, even parity, in `r.selectFrame`, placed at
  `(r.selectFrame).place (-1,1,1)` with the full tile `cbpHeader r.selectSide false 3`
  (the LU of the certified even table: `Data.WF.head`, `Data.WF.tile_lu`).

The physical halves (that the attaching tile IS this header / HEAD) are the seam classifiers of
the source analysis §§4, 7.3, not here.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.SeamReification

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)
open Tile.Checker.TreeStock (pos)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2}

/-! ## 1. `Q6FirstMove` -/

/-- The suffix-indexed station origin rebases the first station to `0`. -/
theorem stationOrigin_zero {L : Type} (driver : Tile.Construction.Passes.Driver.Driver 3 L)
    (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.stationOrigin driver len 0 = 0 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [Nat.sub_zero]
  funext i
  simp [Position.translate]

/-- The first element of the odd HEAD station piece is the reader LU at `(-1,1,1)`. -/
theorem stationPiece_head (b : Bool) :
    (Tile.Construction.Prefix.Station.stationPiece true .head b)[0]? =
      some (pos (-1) 1 1, Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head
          b .lu) := by
  have hr : 0 < (Tile.Construction.Prefix.PrefixStructuralReader.readerPiece true .head
      b).length := by
    simp [Tile.Construction.Prefix.PrefixStructuralReader.readerPiece]
  have hn : 0 < (Tile.Construction.Prefix.Station.nativePiece true .head b).length := by
    unfold Tile.Construction.Prefix.Station.nativePiece
    simp only [List.length_append]
    omega
  unfold Tile.Construction.Prefix.Station.stationPiece
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left hn]
  unfold Tile.Construction.Prefix.Station.nativePiece
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left hr]
  rfl

/-- The reader LU of the odd HEAD does not read the bit. -/
theorem readerTile_lu_head (b : Bool) :
    Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head b .lu =
      Tile.Construction.Prefix.PrefixStructuralReader.readerTile true .head true .lu := by
  cases b <;> rfl

/-- A receiver's original word is nonempty (its delivered word has length `C + 2`). -/
theorem bits_pos (r : ReceiverContext code) : 0 < r.original.bits.length := by
  rw [r.word_eq]
  have h := r.fields.full_length
  change r.fields.word.length = _ at h
  rw [h]
  omega

/-- **`Q6FirstMove`** (the source analysis §7.3): the Q6 role at column `0`, index `0`, moves to the
HEAD site with the HEAD tile. -/
theorem q6FirstMove (hcode : code.Valid) (hseed : code.seed.length = 1) (r : ReceiverContext code) :
    ∃ (column : Fin r.original.bits.length) (index : Fin (r.q6Moves column).length),
      column.val = 0 ∧ index.val = 0 ∧
      (ReceiverRole.q6 column index : ReceiverRole hcode hseed r).move =
        (r.headPosition, AuthSource.receiverHeadTile r) := by
  have h0 : 0 < r.original.bits.length := bits_pos r
  let column : Fin r.original.bits.length := ⟨0, h0⟩
  have hmoves : r.q6Moves column =
      (Tile.Construction.Prefix.Station.stationPiece true .head (r.original.bits.get column)).map
        (fun qt => (r.place
                    (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
            Tile.Construction.Prefix.PrefixReader.q6serDriver r.original.bits.length 0) qt.1),
          Tile.Construction.Frames.Frozen.tile r.turn
              (Tile.Construction.Prefix.Spelling.physicalSpell qt.2))) := by
    unfold ReceiverContext.q6Moves
    simp only [q6SourcePiece, if_true, List.map_map]
    rfl
  have hhead := stationPiece_head (r.original.bits.get column)
  have hlen : 0 < (r.q6Moves column).length := by
    rw [hmoves, List.length_map]
    exact (List.getElem?_eq_some_iff.mp hhead).1
  refine ⟨column, ⟨0, hlen⟩, rfl, rfl, ?_⟩
  show (r.q6Moves column).get ⟨0, hlen⟩ = _
  rw [List.get_eq_getElem, List.getElem_eq_iff]
  show (r.q6Moves column)[0]? = some (r.headPosition, AuthSource.receiverHeadTile r)
  rw [hmoves, List.getElem?_map, hhead, Option.map_some, stationOrigin_zero, readerTile_lu_head]
  show some (r.place (0 + pos (-1) 1 1), _) = _
  rw [zero_add]
  rfl

/-! ## 2. `S1EntryReification` -/

/-- The exact expected first SELECT header (the source analysis §4): the LU of the certified table
at its start state, in the CBP frame of the side. -/
def cbpHeader (side : Fin 4) (odd : Bool) (start : Nat) : TileType 3 (GluePort String) :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).luTile start))

/-- The SELECT start state `3` is a state of every even table. -/
theorem evenData_three (side : Fin 4) : 3 < (Tile.Construction.Family.Select.evenData side).n := by
  fin_cases side <;> decide

/-- The normalized SELECT word is nonempty. -/
theorem selectWord_pos (r : ReceiverContext code) : 0 < r.selectWord.bits.length := by
  change 0 < (q6Run .head r.original.bits).1.length
  rw [Tile.Construction.Invariant.FirstDecodeChronology.q6Run_length]
  exact bits_pos r

/-- **`S1EntryReification`** (the source analysis §4): the initial SELECT LU role of a receiver
context, at `(r.selectFrame).place (-1,1,1)` with the full header tile. -/
theorem s1EntryReification (hcode : code.Valid) (hseed : code.seed.length = 1)
    (r : ReceiverContext code) :
    ∃ a : SelectStationRole,
      a.word = r.selectWord ∧ a.side = r.selectSide ∧ a.odd = false ∧
      a.frame = r.selectFrame hcode hseed ∧ a.column.val = 0 ∧ a.slot.val = 0 ∧
      a.choiceReached = false ∧
      (a.position, a.tile) =
        ((r.selectFrame hcode hseed).place (pos (-1) 1 1), cbpHeader r.selectSide false 3) := by
  have hDe : Tile.Construction.Passes.Out.OutgoingSource.cbpData r.selectSide false =
      Tile.Construction.Family.Select.evenData r.selectSide :=
    Tile.Construction.Return.Take.cbpData_even rfl
  have hW : (Tile.Construction.Passes.Out.OutgoingSource.cbpData r.selectSide false).WF := by
    rw [hDe]; exact Tile.Construction.Select.ExitTake.evenData_wf _
  have h3 : 3 < (Tile.Construction.Passes.Out.OutgoingSource.cbpData r.selectSide false).n := by
    rw [hDe]; exact evenData_three _
  have hlen : 0 < r.selectWord.bits.length := selectWord_pos r
  let column : Fin r.selectWord.bits.length := ⟨0, hlen⟩
  let row : Tile.Construction.Select.Select.Row :=
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData r.selectSide false).rowOf 3
        (r.selectWord.bits[0]'hlen) false
  have hrow : row ∈ (Tile.Construction.Passes.Out.OutgoingSource.cbpData r.selectSide false).rows :=
    hW.rowOf_mem 3 h3 _ false
  obtain ⟨xs, hxs⟩ : ∃ xs, (Tile.Construction.Passes.Out.OutgoingSource.cbpData r.selectSide
      false).slots row.b row.bp =
      (pos (-1) 1 1, (Tile.Construction.Passes.Out.OutgoingSource.cbpData r.selectSide
          false).luKind,
        Tile.Construction.Select.Select.Mode.plain) :: xs := by
    have h := hW.head row.b row.bp
    cases hsl : (Tile.Construction.Passes.Out.OutgoingSource.cbpData r.selectSide false).slots row.b
        row.bp with
    | nil => rw [hsl] at h; cases h
    | cons x xs =>
      rw [hsl] at h
      exact ⟨xs, congrArg (· :: xs) (Option.some.inj h)⟩
  have hslen : 0 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.selectSide false).slots
      row.b row.bp).length := by
    rw [hxs]; simp
  let trace : SelectColumn r.selectSide false r.selectWord.bits column :=
    { writtenPrefix := []
      state := 3
      path := Tile.Construction.Select.PrefixEffect.OutputPath.nil 3
      row := row
      row_mem := hrow
      source_eq := rfl
      read_eq := rfl }
  let a : SelectStationRole :=
    { word := r.selectWord
      side := r.selectSide
      odd := false
      column := column
      trace := trace
      slot := ⟨0, hslen⟩
      frame := r.selectFrame hcode hseed
      frame_eq := (Tile.Construction.Select.TakeRealized.cbpFrame_sideIdx (2 + r.side)).symm }
  have hslot : a.station.sourceSlot = (pos (-1) 1 1,
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData r.selectSide false).luKind,
          Tile.Construction.Select.Select.Mode.plain) := by
    show ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.selectSide false).slots row.b
        row.bp)[0]'hslen = _
    rw [List.getElem_eq_iff, hxs]
    rfl
  refine ⟨a, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · show (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.selectSide false).slots row.b
      row.bp).take (0 + 1)).any
      (fun slot => decide (slot.2.2 = Tile.Construction.Select.Select.Mode.choice)) = false
    rw [hxs]
    rfl
  · show
      (a.frame.place
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.selectSide
      false
        r.selectWord.bits.length 0) a.station.sourceSlot.1),
      Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          r.selectSide)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell r.selectSide
            (false, l))
          ((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.selectSide false).tile
              a.station.sourceSlot.2.1 row))) = _
    rw [Tile.Construction.Tower.PredCell.cbpStationOrigin_zero, hslot, hW.tile_lu]
    show (a.frame.place (0 + pos (-1) 1 1), _) = _
    rw [zero_add]
    rfl

end

#print axioms stationOrigin_zero
#print axioms stationPiece_head
#print axioms q6FirstMove
#print axioms evenData_three
#print axioms s1EntryReification

end Tile.Construction.Select.SeamReification
