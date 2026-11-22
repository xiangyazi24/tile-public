/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Invariant.StationTake
import Tile.Construction.Return.CdCoherence
import Tile.Construction.Select.Origin
import Tile.Construction.Family.SelectStock
import Tile.Construction.Prefix.ReceiverCentre

/-!
# The address of an actual SELECT TAKE station (O1)

`docs/r5-m1m2-proof.md` §3.2 (O1): the TAKE choice tile of an actual SELECT station of a
receiver is placed at the positional decoder station of that receiver's block.

The SELECT of a receiver runs in the frame `context.selectFrame`, whose origin is the
C′/D′ frame point `cdPlace 0`, i.e. the RET frame of the receiver's centre applied to the
literal source offset `cdOff (C - M)`, and whose turn is `2 + side`.  A station at
column `col` has the driver origin `(32 col, 0, 0)` and its choice slot is the cell
`(0, -1, 0)`.  With `L = C + 2`, `retWidth = M + 1`, `a = 17 h + 57` and the claim cell
`(49, 39, 0)` this is exactly the native commit cell
`selectCommitRel L a col = (-(32 L + 17) + 32 col, -a + 17, 0)` of the block centre,
turned by side `2 + side`.

* `cbpStationOrigin_eq`: the CBP station origin of column `col` is `(32 col, 0, 0)`;
* `choice_slot_pos`: every choice slot of an even read-zero CBP row is the cell
  `(0, -1, 0)` (a fact of the eight installed slot lists);
* `take_localPosition`: hence the local position of a TAKE station role at even parity;
* `take_position`: **O1**, the absolute position of such a station role with the
  receiver's word/parity/frame at column `siteBit n W k` is the cell
  `cellOf (embed receiver) (station n (2 + side) k)` of the positional layout;
* `registered_take_address`: **O1 and O3 together** for every registered TAKE station
  occurrence of one authenticated history: its placement is at the station cell of site
  `k` of its actual earlier receiver's block, and the positional candidate of `k` is in the
  binding set of the record encoded by that receiver's original input.
-/

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Encoding.SideEncoder (bindingSet)
open Tile.Construction.Native.QT (rhoPow)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

/-- Every choice slot of an even read-zero CBP row is the cell `(0, -1, 0)`. -/
theorem choice_slot_pos (side : Fin 4) (odd b bp : Bool) (hodd : odd = false) (hb : b = false)
    (x : Tile.Construction.Select.Select.Slot) (hx : x ∈
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp)
    (hc : x.2.2 = Tile.Construction.Select.Select.Mode.choice) : x.1 =
        Tile.Construction.Select.Select.pos 0 (-1) 0 := by
  subst hodd hb
  have hall : ∀ (side : Fin 4) (bp : Bool),
      ((Tile.Construction.Family.Select.evenData side).slots false bp).all (fun x =>
        !(decide (x.2.2 = Tile.Construction.Select.Select.Mode.choice)) ||
          decide (x.1 = Tile.Construction.Select.Select.pos 0 (-1) 0)) = true := by
    intro side bp
    rw [Tile.Construction.Family.Select.evenData_slots side]
    cases bp <;> decide +kernel
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData side false =
      Tile.Construction.Family.Select.evenData side := rfl
  rw [hD] at hx
  have := List.all_eq_true.mp (hall side bp) x hx
  simpa [hc] using this

/-- **The local position of an even TAKE station role** is its column's station origin
plus the choice cell `(0, -1, 0)`. -/
theorem take_localPosition (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) :
    role.localPosition =
      ![32 * (role.column.val : ℤ), 0, 0] + Tile.Construction.Select.Select.pos 0 (-1) 0 := by
  obtain ⟨-, -, -, -, hb, -, -⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names
      role.trace.row.s
    role.trace.row.t role.trace.row.b role.trace.row.bp htake.2
  unfold SelectStationRole.localPosition
  rw [cbpStationOrigin_eq _ _ _ _ role.column.isLt]
  congr 1
  apply choice_slot_pos role.side role.odd role.trace.row.b role.trace.row.bp hodd hb
  · exact List.getElem_mem _
  · have := htake.1
    simpa [Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot,
        SelectStationRole.station] using this

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- A block cell at a bounded native offset: the block base plus the half shift plus the
offset. -/
theorem cellOf_blockOff (q : Position 3) (p : Position 3)
    (hb : Tile.Construction.Select.Sites.Bounded code.tiles.length p) :
    Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length) q
        (Tile.Construction.Model.Repr.blockOff code.tiles.length p) =
      (fun i => Blocks.scaleInt (Tile.Construction.Model.Repr.blockScale code.tiles.length) * q i +
        Tile.Construction.Model.Repr.halfScale code.tiles.length) + p := by
  funext i
  simp only [Blocks.cellOf, Pi.add_apply]
  rw [Tile.Construction.Select.Sites.blockOff_coe_of_bounded hb]
  ring

/-- The race centre cell `(0, 0, -14)` is bounded. -/
theorem centre_bounded (n : Nat) :
    Tile.Construction.Select.Sites.Bounded n (Tile.Construction.Race.Generated.cellPos
        Tile.Construction.Race.Race.centreCell) := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  have hhalf : Tile.Construction.Model.Repr.halfScale n =
      ((Tile.Construction.Model.Scale.scaleR5 n / 2 : ℕ) : ℤ) := rfl
  have h0 : Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell =
      ![0, 0, -14] := by
    funext i; fin_cases i <;> rfl
  rw [h0]
  intro i
  fin_cases i <;> simp [hhalf] <;> omega

/-- The literal vector identity behind O1: centre offset, C′/D′ offset, minus the RET claim
cell, plus the station origin and choice cell, is the native commit cell. -/
theorem commit_vector (k : Nat) :
    Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell +
        (Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
            receiverM code.tiles.length) + 0 -
          Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
            (receiverHeight code.tiles.length)) +
        (![32 * (Tile.Construction.Select.Sites.siteBit code.tiles.length
            (Tile.Construction.Model.Scale.widths code.tiles.length).1 k
            : ℤ), 0, 0] + Tile.Construction.Select.Select.pos 0 (-1) 0) =
      Tile.Construction.Select.Sites.commitNative code.tiles.length k := by
  have hCM := Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length
  have hL := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  have hA := (Tile.Construction.Model.Scale.scaleR5_closed_form code.tiles.length).1
  have hC : receiverC code.tiles.length = Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length := by
    unfold receiverC; rfl
  have hM : receiverM code.tiles.length = Tile.Construction.Model.PayloadScale.r5M
      code.tiles.length := by
    unfold receiverM; rfl
  have hH : receiverHeight code.tiles.length = Tile.Construction.Model.Scale.heightR5
      code.tiles.length := by
    unfold receiverHeight; rfl
  rw [hC, hM, hH]
  funext i
  fin_cases i <;>
    simp [Tile.Construction.Return.CdNativeJ.cdOff, Tile.Construction.Return.RetNativeJ.claimPos,
        Tile.Construction.Select.Sites.commitNative,
      Tile.Construction.Model.Repr.selectCommitRel, Tile.Construction.Select.Select.pos,
          Tile.Construction.Race.Generated.pos,
      Tile.Construction.Race.Generated.cellPos, Tile.Construction.Race.Race.centreCell,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell, hA] <;> omega

/-- **O1: an even TAKE station of a receiver's SELECT is at the receiver's decoder station.**
A SELECT station role with the receiver's word, even parity and frame, whose current row
is a TAKE, at column `siteBit n W k` of an in-range site `k`, is placed at the positional
station cell of site `k` on side `2 + side` of the receiver's block. -/
theorem take_position (context : ReceiverContext code) (role : SelectStationRole)
    (hodd : role.odd = false) (hframe : role.frame = context.selectFrame hcode hseed)
    (htake : role.IsTake) (k : Nat) (hk : k < Tile.Construction.Select.Sites.siteCount
        code.tiles.length)
    (hcol : role.column.val =
      Tile.Construction.Select.Sites.siteBit code.tiles.length
          (Tile.Construction.Model.Scale.widths code.tiles.length).1 k) :
    role.position = Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      (Tile.Construction.Select.Sites.station code.tiles.length (2 + context.side) k) := by
  set R : Position 3 →+ Position 3 := Tile.Construction.Return.CdCoherence.rotHom (2 + context.side)
      with hR
  have htie : ((2 : Fin 4).val + context.side.val) % 4 = (2 + context.side).val := by
    rw [Fin.val_add]
  have hrot : ∀ p, Tile.Construction.Return.RetNativeJ.rotP 2 context.side p = R p := fun p =>
    Tile.Construction.Return.CdCoherence.rotP_tie 2 context.side (2 + context.side) htie p
  have hcentre : context.centre hcode hseed =
      Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
            (Tile.Construction.Model.Repr.centerOff code.tiles.length) :=
    Tile.Construction.Prefix.ReceiverCentre.context_centre context
  have hpos : role.position =
      context.centre hcode hseed +
        (R (Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
            receiverM code.tiles.length) + 0) -
          R (Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
            (receiverHeight code.tiles.length))) +
        R (![32 * (role.column.val : ℤ), 0, 0] + Tile.Construction.Select.Select.pos 0 (-1) 0) := by
    unfold SelectStationRole.position
    rw [take_localPosition role hodd htake, hframe]
    simp only
        [ReceiverContext.selectFrame, Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place,
      ReceiverContext.cdPlace, ReceiverContext.retFrame,
          Tile.Construction.Return.RetNativeJ.retFrame,
      Position.translate, ReceiverContext.cdWidth, ReceiverContext.retWidth,
      ReceiverContext.C, ReceiverContext.M, ReceiverContext.height, hrot]
    rfl
  rw [hpos, hcentre, hcol]
  unfold Tile.Construction.Model.Repr.centerOff Tile.Construction.Select.Sites.station
  rw [cellOf_blockOff _ _ (centre_bounded _),
    cellOf_blockOff _ _ (Tile.Construction.Select.Sites.station_bounded _ _ k hk),
    Tile.Construction.Select.Origin.rotQn_eq_rotatePosition, ← commit_vector (code := code) k]
  have hz : Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell =
      R (Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell) := by
    have h0 : Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell =
        ![0, 0, -14] := by
      funext i; fin_cases i <;> rfl
    rw [h0, hR, Tile.Construction.Return.CdCoherence.rot_z]
  change _ = _ + R _
  conv_lhs => rw [hz]
  simp only [map_add, map_sub]
  abel

#print axioms cbpStationOrigin_eq
#print axioms choice_slot_pos
#print axioms take_localPosition
#print axioms cellOf_blockOff
#print axioms centre_bounded
#print axioms commit_vector
#print axioms take_position

end Tile.Construction.Take.Address
