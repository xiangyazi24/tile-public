/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Take.Address

/-!
# The commit cell of an arbitrary SELECT column, without an input encoding

`docs/r5-m1m2-proof.md` §3.1, items 4–5: the actual TAKE station ordinal `m` is `< L`, the
station point therefore lies strictly inside the cube of the receiver's block, and an
advertised equality with `q(B, d, k)` gives `B = embed b₀` and `m = siteBit n W k`.

* `commitCell n m`: the native commit cell `selectCommitRel L a m` of column `m`;
* `commitCell_bounded`: for every `m < L` it lies strictly inside the centred block;
* `commit_slot_eight`: slot 8 of an even read-zero row is the commit cell `(0, -1, 0)`;
* `commit_position`: a SELECT station role with the receiver's frame, even parity and the
  commit slot is at `cellOf (embed receiver) (blockOff (rotQn (2 + side) (commitCell m)))`;
* `commitCell_station_eq`: if such a cell equals the positional station cell of `(B, d, k)`
  on the same side, then `B = embed receiver` and `m = siteBit n W k`.
-/

set_option autoImplicit false

namespace Tile.Construction.Invariant.StationCell

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Native.QT (rhoPow)
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Take.Address

/-- The native commit cell of SELECT column `m`. -/
def commitCell (n m : Nat) : Position 3 :=
  Tile.Construction.Model.Repr.selectCommitRel (Tile.Construction.Model.Scale.wordLengthR5 n)
      (Tile.Construction.Model.Scale.radiusR5 n) m

theorem commitNative_eq (n k : Nat) :
    Tile.Construction.Select.Sites.commitNative n k = commitCell n
        (Tile.Construction.Select.Sites.siteBit n (Tile.Construction.Model.Scale.widths n).1 k) :=
  rfl

/-- **Every column `m < L` has its commit cell strictly inside the block.** -/
theorem commitCell_bounded (n m : Nat) (hm : m < Tile.Construction.Model.Scale.wordLengthR5 n) :
    Tile.Construction.Select.Sites.Bounded n (commitCell n m) := by
  have hrad := (Tile.Construction.Model.Scale.radius_bounds n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2).1
  have hcl := Tile.Construction.Model.Scale.scaleR5_closed_form n
  have hL : Tile.Construction.Model.Scale.wordLengthR5 n =
      Tile.Construction.Model.Scale.wordLength n (Tile.Construction.Model.Scale.widths n).1
          (Tile.Construction.Model.Scale.widths n).2 := rfl
  have ha : Tile.Construction.Model.Scale.radiusR5 n =
      Tile.Construction.Model.Scale.radius n (Tile.Construction.Model.Scale.widths n).1
      (Tile.Construction.Model.Scale.widths n).2 :=
    rfl
  have hhalf : Tile.Construction.Model.Repr.halfScale n =
      ((Tile.Construction.Model.Scale.scaleR5 n / 2 : ℕ) : ℤ) := rfl
  rw [← hL, ← ha] at hrad
  intro i
  fin_cases i <;>
    simp [commitCell, Tile.Construction.Model.Repr.selectCommitRel,
        Tile.Construction.Race.Generated.pos, hhalf] <;> omega

/-- Distinct columns have distinct commit cells. -/
theorem commitCell_injective (n : Nat) : Function.Injective (commitCell n) := by
  intro m m' h
  have h0 := congrFun h 0
  simp [commitCell, Tile.Construction.Model.Repr.selectCommitRel,
      Tile.Construction.Race.Generated.pos] at h0
  omega

/-- Slot 8 of an even read-zero row is the commit cell `(0, -1, 0)`. -/
theorem commit_slot_eight (role : SelectStationRole) (hodd : role.odd = false)
    (hb : role.trace.row.b = false) (hslot : role.slot.val = 8) :
    role.station.localPosition = Tile.Construction.Select.Select.pos 0 (-1) 0 := by
  have hget := Tile.Construction.Native.SelectClassifier.even_commit_getElem role.side
      role.trace.row.bp
  have hD : Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd =
      Tile.Construction.Family.Select.evenData role.side := by
    rw [hodd]; rfl
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot
  simp only [SelectStationRole.station]
  have h8 : ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).slots
      role.trace.row.b
      role.trace.row.bp)[8]? =
      some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind role.side false role.trace.row.bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
    rw [hD, hb]; exact hget
  have h' : ((Tile.Construction.Passes.Out.OutgoingSource.cbpData role.side role.odd).slots
      role.trace.row.b
      role.trace.row.bp)[role.slot.val]? =
      some ((Tile.Construction.Select.Select.pos 0 (-1) 0,
        Tile.Construction.Native.SelectClassifier.commitKind role.side false role.trace.row.bp,
        Tile.Construction.Select.Select.Mode.choice) : Tile.Construction.Select.Select.Slot) := by
    rw [hslot]; exact h8
  rw [(List.getElem_eq_iff role.slot.isLt).mpr h']

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- The literal vector identity at an arbitrary column `m`. -/
theorem commit_vector_col (m : Nat) :
    Tile.Construction.Race.Generated.cellPos Tile.Construction.Race.Race.centreCell +
        (Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
            receiverM code.tiles.length) + 0 -
          Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
            (receiverHeight code.tiles.length)) +
        (![32 * (m : ℤ), 0, 0] + Tile.Construction.Select.Select.pos 0 (-1) 0) =
      commitCell code.tiles.length m := by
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
        commitCell,
      Tile.Construction.Model.Repr.selectCommitRel, Tile.Construction.Select.Select.pos,
          Tile.Construction.Race.Generated.pos,
      Tile.Construction.Race.Generated.cellPos, Tile.Construction.Race.Race.centreCell,
      Tile.Construction.Return.Generated.cellPos, Tile.Construction.Return.Generated.pos,
      Tile.Construction.Return.WinnerReturnForced.addCell,
          Tile.Construction.Return.WinnerReturnForced.aAnchor,
      Tile.Construction.Return.WinnerReturnForced.claimCell,
          Tile.Construction.Return.Generated.claimEntry,
      Tile.Construction.Return.Generated.Entry.cell, hA] <;> omega

/-- **The commit cell of an arbitrary SELECT column of a receiver.**  A station role with the
receiver's frame, even parity and the commit slot `(0, -1, 0)`, at column `m < L`, is placed
at the commit cell of `m` turned by side `2 + side`, inside the receiver's block. -/
theorem commit_position (context : ReceiverContext code) (role : SelectStationRole)
    (hframe : role.frame = context.selectFrame hcode hseed)
    (hloc : role.station.localPosition = Tile.Construction.Select.Select.pos 0 (-1) 0)
    (hm : role.column.val < Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length) :
    role.position = Blocks.cellOf (Tile.Construction.Model.Repr.blockScale code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      (Tile.Construction.Model.Repr.blockOff code.tiles.length
        (Tile.Construction.Select.Sites.rotQn (2 + context.side : Fin 4)
          (commitCell code.tiles.length role.column.val))) := by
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
  have hlp : role.localPosition =
      ![32 * (role.column.val : ℤ), 0, 0] + Tile.Construction.Select.Select.pos 0 (-1) 0 := by
    unfold SelectStationRole.localPosition
    rw [cbpStationOrigin_eq _ _ _ _ role.column.isLt, hloc]
    rfl
  have hpos : role.position =
      context.centre hcode hseed +
        (R (Tile.Construction.Return.CdNativeJ.cdOff (receiverC code.tiles.length -
            receiverM code.tiles.length) + 0) -
          R (Tile.Construction.Return.RetNativeJ.claimPos (receiverM code.tiles.length + 1)
            (receiverHeight code.tiles.length))) +
        R (![32 * (role.column.val : ℤ), 0, 0] + Tile.Construction.Select.Select.pos 0 (-1) 0) := by
    unfold SelectStationRole.position
    rw [hlp, hframe]
    simp only
        [ReceiverContext.selectFrame, Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place,
      ReceiverContext.cdPlace, ReceiverContext.retFrame,
          Tile.Construction.Return.RetNativeJ.retFrame,
      Position.translate, ReceiverContext.cdWidth, ReceiverContext.retWidth,
      ReceiverContext.C, ReceiverContext.M, ReceiverContext.height, hrot]
    rfl
  rw [hpos, hcentre]
  unfold Tile.Construction.Model.Repr.centerOff
  rw [cellOf_blockOff _ _ (centre_bounded _),
    cellOf_blockOff _ _ (Tile.Construction.Select.Sites.bounded_rotQn _
        (commitCell_bounded _ _ hm)),
    Tile.Construction.Select.Origin.rotQn_eq_rotatePosition, ← commit_vector_col (code := code)]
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

/-- **Identification with an advertised station.**  If the commit cell of column `m < L` of
side `d` in block `q` is the positional station cell of `(B, d, k)`, `k` in range, then
`B = q` and `m = siteBit n W k`. -/
theorem commitCell_station_eq (n : Nat) (q B : Position 3) (d : Fin 4) (m k : Nat)
    (hm : m < Tile.Construction.Model.Scale.wordLengthR5 n)
        (hk : k < Tile.Construction.Select.Sites.siteCount n)
    (h : Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
        (Tile.Construction.Model.Repr.blockOff n (Tile.Construction.Select.Sites.rotQn d
            (commitCell n m))) =
      Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) B
          (Tile.Construction.Select.Sites.station n d k)) :
    B = q ∧ m = Tile.Construction.Select.Sites.siteBit n (Tile.Construction.Model.Scale.widths n).1
        k := by
  have hq : q = B := by
    have := congrArg (Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n)) h
    simpa using this
  subst hq
  refine ⟨rfl, ?_⟩
  have h2 := Blocks.cellOf_injective _ q h
  unfold Tile.Construction.Select.Sites.station at h2
  have h3 := Tile.Construction.Select.Sites.blockOff_injOn
    (Tile.Construction.Select.Sites.bounded_rotQn _ (commitCell_bounded n m hm))
    (Tile.Construction.Select.Sites.station_bounded n d k hk) h2
  have h4 := Tile.Construction.Select.Sites.rotQn_injective _ h3
  rw [commitNative_eq] at h4
  exact commitCell_injective n h4

#print axioms commitNative_eq
#print axioms commitCell_bounded
#print axioms commitCell_injective
#print axioms commit_slot_eight
#print axioms commit_vector_col
#print axioms commit_position
#print axioms commitCell_station_eq

end Tile.Construction.Invariant.StationCell
