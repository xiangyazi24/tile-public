/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTakeAddress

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

namespace Tile.Section4.Round3.R5StarStationCell

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open Tile.Section4.Round3.QT (rhoPow)
open R5StarHistory R5StarSource R5StarTakeAddress

/-- The native commit cell of SELECT column `m`. -/
def commitCell (n m : Nat) : Position 3 :=
  ReprR5.selectCommitRel (ScaleR5.wordLengthR5 n) (ScaleR5.radiusR5 n) m

theorem commitNative_eq (n k : Nat) :
    R5SelectSites.commitNative n k = commitCell n (R5SelectSites.siteBit n (ScaleR5.widths n).1 k) :=
  rfl

/-- **Every column `m < L` has its commit cell strictly inside the block.** -/
theorem commitCell_bounded (n m : Nat) (hm : m < ScaleR5.wordLengthR5 n) :
    R5SelectSites.Bounded n (commitCell n m) := by
  have hrad := (ScaleR5.radius_bounds n (ScaleR5.widths n).1 (ScaleR5.widths n).2).1
  have hcl := ScaleR5.scaleR5_closed_form n
  have hL : ScaleR5.wordLengthR5 n =
      ScaleR5.wordLength n (ScaleR5.widths n).1 (ScaleR5.widths n).2 := rfl
  have ha : ScaleR5.radiusR5 n = ScaleR5.radius n (ScaleR5.widths n).1 (ScaleR5.widths n).2 :=
    rfl
  have hhalf : ReprR5.halfScale n = ((ScaleR5.scaleR5 n / 2 : ℕ) : ℤ) := rfl
  rw [← hL, ← ha] at hrad
  intro i
  fin_cases i <;>
    simp [commitCell, ReprR5.selectCommitRel, PassDriverRaceGenerated.pos, hhalf] <;> omega

/-- Distinct columns have distinct commit cells. -/
theorem commitCell_injective (n : Nat) : Function.Injective (commitCell n) := by
  intro m m' h
  have h0 := congrFun h 0
  simp [commitCell, ReprR5.selectCommitRel, PassDriverRaceGenerated.pos] at h0
  omega

/-- Slot 8 of an even read-zero row is the commit cell `(0, -1, 0)`. -/
theorem commit_slot_eight (role : SelectStationRole) (hodd : role.odd = false)
    (hb : role.trace.row.b = false) (hslot : role.slot.val = 8) :
    role.station.localPosition = PassDriverSelect.pos 0 (-1) 0 := by
  have hget := R5NativeSelectClassifier.even_commit_getElem role.side role.trace.row.bp
  have hD : R5StarOutgoingSource.cbpData role.side role.odd = FamilySelect.evenData role.side := by
    rw [hodd]; rfl
  unfold R5StarOutgoingSource.CbpStationRole.localPosition
    R5StarOutgoingSource.CbpStationRole.sourceSlot
  simp only [SelectStationRole.station]
  have h8 : ((R5StarOutgoingSource.cbpData role.side role.odd).slots role.trace.row.b
      role.trace.row.bp)[8]? =
      some ((PassDriverSelect.pos 0 (-1) 0,
        R5NativeSelectClassifier.commitKind role.side false role.trace.row.bp,
        PassDriverSelect.Mode.choice) : PassDriverSelect.Slot) := by
    rw [hD, hb]; exact hget
  have h' : ((R5StarOutgoingSource.cbpData role.side role.odd).slots role.trace.row.b
      role.trace.row.bp)[role.slot.val]? =
      some ((PassDriverSelect.pos 0 (-1) 0,
        R5NativeSelectClassifier.commitKind role.side false role.trace.row.bp,
        PassDriverSelect.Mode.choice) : PassDriverSelect.Slot) := by
    rw [hslot]; exact h8
  rw [(List.getElem_eq_iff role.slot.isLt).mpr h']

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- The literal vector identity at an arbitrary column `m`. -/
theorem commit_vector_col (m : Nat) :
    PassDriverRaceGenerated.cellPos PassDriverRace.centreCell +
        (R5CdNativeJ.cdOff (receiverC code.tiles.length - receiverM code.tiles.length) + 0 -
          R5RetNativeJ.claimPos (receiverM code.tiles.length + 1)
            (receiverHeight code.tiles.length)) +
        (![32 * (m : ℤ), 0, 0] + PassDriverSelect.pos 0 (-1) 0) =
      commitCell code.tiles.length m := by
  have hCM := R5PayloadScale.r5M_le_r5C code.tiles.length
  have hL := R5PayloadScale.r5C_add_two code.tiles.length
  have hA := (ScaleR5.scaleR5_closed_form code.tiles.length).1
  have hC : receiverC code.tiles.length = R5PayloadScale.r5C code.tiles.length := by
    unfold receiverC; rfl
  have hM : receiverM code.tiles.length = R5PayloadScale.r5M code.tiles.length := by
    unfold receiverM; rfl
  have hH : receiverHeight code.tiles.length = ScaleR5.heightR5 code.tiles.length := by
    unfold receiverHeight; rfl
  rw [hC, hM, hH]
  funext i
  fin_cases i <;>
    simp [R5CdNativeJ.cdOff, R5RetNativeJ.claimPos, commitCell,
      ReprR5.selectCommitRel, PassDriverSelect.pos, PassDriverRaceGenerated.pos,
      PassDriverRaceGenerated.cellPos, PassDriverRace.centreCell,
      PassDriverReturnGenerated.cellPos, PassDriverReturnGenerated.pos,
      PassDriverReturn.addCell, PassDriverReturn.aAnchor,
      PassDriverReturn.claimCell, PassDriverReturnGenerated.claimEntry,
      PassDriverReturnGenerated.Entry.cell, hA] <;> omega

/-- **The commit cell of an arbitrary SELECT column of a receiver.**  A station role with the
receiver's frame, even parity and the commit slot `(0, -1, 0)`, at column `m < L`, is placed
at the commit cell of `m` turned by side `2 + side`, inside the receiver's block. -/
theorem commit_position (context : ReceiverContext code) (role : SelectStationRole)
    (hframe : role.frame = context.selectFrame hcode hseed)
    (hloc : role.station.localPosition = PassDriverSelect.pos 0 (-1) 0)
    (hm : role.column.val < ScaleR5.wordLengthR5 code.tiles.length) :
    role.position = Blocks.cellOf (ReprR5.blockScale code.tiles.length)
      (Paper.GridLayout.slice.embed context.receiver)
      (ReprR5.blockOff code.tiles.length
        (R5SelectSites.rotQn (2 + context.side : Fin 4)
          (commitCell code.tiles.length role.column.val))) := by
  set R : Position 3 →+ Position 3 := R5CdCoherence.rotHom (2 + context.side) with hR
  have htie : ((2 : Fin 4).val + context.side.val) % 4 = (2 + context.side).val := by
    rw [Fin.val_add]
  have hrot : ∀ p, R5RetNativeJ.rotP 2 context.side p = R p := fun p =>
    R5CdCoherence.rotP_tie 2 context.side (2 + context.side) htie p
  have hcentre : context.centre hcode hseed =
      Blocks.cellOf (ReprR5.blockScale code.tiles.length)
        (Paper.GridLayout.slice.embed context.receiver) (ReprR5.centerOff code.tiles.length) :=
    rfl
  have hlp : role.localPosition =
      ![32 * (role.column.val : ℤ), 0, 0] + PassDriverSelect.pos 0 (-1) 0 := by
    unfold SelectStationRole.localPosition
    rw [cbpStationOrigin_eq _ _ _ _ role.column.isLt, hloc]
    rfl
  have hpos : role.position =
      context.centre hcode hseed +
        (R (R5CdNativeJ.cdOff (receiverC code.tiles.length - receiverM code.tiles.length) + 0) -
          R (R5RetNativeJ.claimPos (receiverM code.tiles.length + 1)
            (receiverHeight code.tiles.length))) +
        R (![32 * (role.column.val : ℤ), 0, 0] + PassDriverSelect.pos 0 (-1) 0) := by
    unfold SelectStationRole.position
    rw [hlp, hframe]
    simp only [ReceiverContext.selectFrame, R5StarOutgoingSource.NativeFrame.place,
      ReceiverContext.cdPlace, ReceiverContext.retFrame, R5RetNativeJ.retFrame,
      Position.translate, ReceiverContext.cdWidth, ReceiverContext.retWidth,
      ReceiverContext.C, ReceiverContext.M, ReceiverContext.height, hrot]
    rfl
  rw [hpos, hcentre]
  unfold ReprR5.centerOff
  rw [cellOf_blockOff _ _ (centre_bounded _),
    cellOf_blockOff _ _ (R5SelectSites.bounded_rotQn _ (commitCell_bounded _ _ hm)),
    R5SelectOrigin.rotQn_eq_rotatePosition, ← commit_vector_col (code := code)]
  have hz : PassDriverRaceGenerated.cellPos PassDriverRace.centreCell =
      R (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell) := by
    have h0 : PassDriverRaceGenerated.cellPos PassDriverRace.centreCell = ![0, 0, -14] := by
      funext i; fin_cases i <;> rfl
    rw [h0, hR, R5CdCoherence.rot_z]
  change _ = _ + R _
  conv_lhs => rw [hz]
  simp only [map_add, map_sub]
  abel

/-- **Identification with an advertised station.**  If the commit cell of column `m < L` of
side `d` in block `q` is the positional station cell of `(B, d, k)`, `k` in range, then
`B = q` and `m = siteBit n W k`. -/
theorem commitCell_station_eq (n : Nat) (q B : Position 3) (d : Fin 4) (m k : Nat)
    (hm : m < ScaleR5.wordLengthR5 n) (hk : k < R5SelectSites.siteCount n)
    (h : Blocks.cellOf (ReprR5.blockScale n) q
        (ReprR5.blockOff n (R5SelectSites.rotQn d (commitCell n m))) =
      Blocks.cellOf (ReprR5.blockScale n) B (R5SelectSites.station n d k)) :
    B = q ∧ m = R5SelectSites.siteBit n (ScaleR5.widths n).1 k := by
  have hq : q = B := by
    have := congrArg (Blocks.blockIndex (ReprR5.blockScale n)) h
    simpa using this
  subst hq
  refine ⟨rfl, ?_⟩
  have h2 := Blocks.cellOf_injective _ q h
  unfold R5SelectSites.station at h2
  have h3 := R5SelectSites.blockOff_injOn
    (R5SelectSites.bounded_rotQn _ (commitCell_bounded n m hm))
    (R5SelectSites.station_bounded n d k hk) h2
  have h4 := R5SelectSites.rotQn_injective _ h3
  rw [commitNative_eq] at h4
  exact commitCell_injective n h4

#print axioms commitNative_eq
#print axioms commitCell_bounded
#print axioms commitCell_injective
#print axioms commit_slot_eight
#print axioms commit_vector_col
#print axioms commit_position
#print axioms commitCell_station_eq

end Tile.Section4.Round3.R5StarStationCell
