/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarStationTake
import Tile.Section4.Round3.R5CdCoherence
import Tile.Section4.Round3.R5SelectOrigin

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

namespace Tile.Section4.Round3.R5StarTakeAddress

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open Tile.Section4.Paper.SideEncoder (bindingSet)
open Tile.Section4.Round3.QT (rhoPow)
open R5StarHistory R5StarSource

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    R5StarOutgoingSource.cbpStationOrigin side odd len col = ![32 * (col : ℤ), 0, 0] := by
  unfold R5StarOutgoingSource.cbpStationOrigin
  dsimp only
  rw [R5CdCoherence.origin_eq, R5CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

/-- Every choice slot of an even read-zero CBP row is the cell `(0, -1, 0)`. -/
theorem choice_slot_pos (side : Fin 4) (odd b bp : Bool) (hodd : odd = false) (hb : b = false)
    (x : PassDriverSelect.Slot) (hx : x ∈ (R5StarOutgoingSource.cbpData side odd).slots b bp)
    (hc : x.2.2 = PassDriverSelect.Mode.choice) : x.1 = PassDriverSelect.pos 0 (-1) 0 := by
  subst hodd hb
  have hall : ∀ (side : Fin 4) (bp : Bool),
      ((FamilySelect.evenData side).slots false bp).all (fun x =>
        !(decide (x.2.2 = PassDriverSelect.Mode.choice)) ||
          decide (x.1 = PassDriverSelect.pos 0 (-1) 0)) = true := by
    intro side bp
    fin_cases side <;> cases bp <;> decide +kernel
  have hD : R5StarOutgoingSource.cbpData side false = FamilySelect.evenData side := rfl
  rw [hD] at hx
  have := List.all_eq_true.mp (hall side bp) x hx
  simpa [hc] using this

/-- **The local position of an even TAKE station role** is its column's station origin
plus the choice cell `(0, -1, 0)`. -/
theorem take_localPosition (role : SelectStationRole) (hodd : role.odd = false)
    (htake : role.IsTake) :
    role.localPosition =
      ![32 * (role.column.val : ℤ), 0, 0] + PassDriverSelect.pos 0 (-1) 0 := by
  obtain ⟨-, -, -, -, hb, -, -⟩ := R5TakePrimeRecognition.namedTake_names role.trace.row.s
    role.trace.row.t role.trace.row.b role.trace.row.bp htake.2
  unfold SelectStationRole.localPosition
  rw [cbpStationOrigin_eq _ _ _ _ role.column.isLt]
  congr 1
  apply choice_slot_pos role.side role.odd role.trace.row.b role.trace.row.bp hodd hb
  · exact List.getElem_mem _
  · have := htake.1
    simpa [R5StarOutgoingSource.CbpStationRole.sourceSlot, SelectStationRole.station] using this

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

/-- A block cell at a bounded native offset: the block base plus the half shift plus the
offset. -/
theorem cellOf_blockOff (q : Position 3) (p : Position 3)
    (hb : R5SelectSites.Bounded code.tiles.length p) :
    Blocks.cellOf (ReprR5.blockScale code.tiles.length) q (ReprR5.blockOff code.tiles.length p) =
      (fun i => Blocks.scaleInt (ReprR5.blockScale code.tiles.length) * q i +
        ReprR5.halfScale code.tiles.length) + p := by
  funext i
  simp only [Blocks.cellOf, Pi.add_apply]
  rw [R5SelectSites.blockOff_coe_of_bounded hb]
  ring

/-- The race centre cell `(0, 0, -14)` is bounded. -/
theorem centre_bounded (n : Nat) :
    R5SelectSites.Bounded n (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell) := by
  have hc := (ScaleR5.scaleR5_closed_form n).2.1
  have hhalf : ReprR5.halfScale n = ((ScaleR5.scaleR5 n / 2 : ℕ) : ℤ) := rfl
  have h0 : PassDriverRaceGenerated.cellPos PassDriverRace.centreCell = ![0, 0, -14] := by
    funext i; fin_cases i <;> rfl
  rw [h0]
  intro i
  fin_cases i <;> simp [hhalf] <;> omega

/-- The literal vector identity behind O1: centre offset, C′/D′ offset, minus the RET claim
cell, plus the station origin and choice cell, is the native commit cell. -/
theorem commit_vector (k : Nat) :
    PassDriverRaceGenerated.cellPos PassDriverRace.centreCell +
        (R5CdNativeJ.cdOff (receiverC code.tiles.length - receiverM code.tiles.length) + 0 -
          R5RetNativeJ.claimPos (receiverM code.tiles.length + 1)
            (receiverHeight code.tiles.length)) +
        (![32 * (R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 k
            : ℤ), 0, 0] + PassDriverSelect.pos 0 (-1) 0) =
      R5SelectSites.commitNative code.tiles.length k := by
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
    simp [R5CdNativeJ.cdOff, R5RetNativeJ.claimPos, R5SelectSites.commitNative,
      ReprR5.selectCommitRel, PassDriverSelect.pos, PassDriverRaceGenerated.pos,
      PassDriverRaceGenerated.cellPos, PassDriverRace.centreCell,
      PassDriverReturnGenerated.cellPos, PassDriverReturnGenerated.pos,
      PassDriverReturn.addCell, PassDriverReturn.aAnchor,
      PassDriverReturn.claimCell, PassDriverReturnGenerated.claimEntry,
      PassDriverReturnGenerated.Entry.cell, hA] <;> omega

/-- **O1: an even TAKE station of a receiver's SELECT is at the receiver's decoder station.**
A SELECT station role with the receiver's word, even parity and frame, whose current row
is a TAKE, at column `siteBit n W k` of an in-range site `k`, is placed at the positional
station cell of site `k` on side `2 + side` of the receiver's block. -/
theorem take_position (context : ReceiverContext code) (role : SelectStationRole)
    (hodd : role.odd = false) (hframe : role.frame = context.selectFrame hcode hseed)
    (htake : role.IsTake) (k : Nat) (hk : k < R5SelectSites.siteCount code.tiles.length)
    (hcol : role.column.val =
      R5SelectSites.siteBit code.tiles.length (ScaleR5.widths code.tiles.length).1 k) :
    role.position = Blocks.cellOf (ReprR5.blockScale code.tiles.length)
      (Paper.GridLayout.slice.embed context.receiver)
      (R5SelectSites.station code.tiles.length (2 + context.side) k) := by
  set R : Position 3 →+ Position 3 := R5CdCoherence.rotHom (2 + context.side) with hR
  have htie : ((2 : Fin 4).val + context.side.val) % 4 = (2 + context.side).val := by
    rw [Fin.val_add]
  have hrot : ∀ p, R5RetNativeJ.rotP 2 context.side p = R p := fun p =>
    R5CdCoherence.rotP_tie 2 context.side (2 + context.side) htie p
  have hcentre : context.centre hcode hseed =
      Blocks.cellOf (ReprR5.blockScale code.tiles.length)
        (Paper.GridLayout.slice.embed context.receiver) (ReprR5.centerOff code.tiles.length) :=
    rfl
  have hpos : role.position =
      context.centre hcode hseed +
        (R (R5CdNativeJ.cdOff (receiverC code.tiles.length - receiverM code.tiles.length) + 0) -
          R (R5RetNativeJ.claimPos (receiverM code.tiles.length + 1)
            (receiverHeight code.tiles.length))) +
        R (![32 * (role.column.val : ℤ), 0, 0] + PassDriverSelect.pos 0 (-1) 0) := by
    unfold SelectStationRole.position
    rw [take_localPosition role hodd htake, hframe]
    simp only [ReceiverContext.selectFrame, R5StarOutgoingSource.NativeFrame.place,
      ReceiverContext.cdPlace, ReceiverContext.retFrame, R5RetNativeJ.retFrame,
      Position.translate, ReceiverContext.cdWidth, ReceiverContext.retWidth,
      ReceiverContext.C, ReceiverContext.M, ReceiverContext.height, hrot]
    rfl
  rw [hpos, hcentre, hcol]
  unfold ReprR5.centerOff R5SelectSites.station
  rw [cellOf_blockOff _ _ (centre_bounded _),
    cellOf_blockOff _ _ (R5SelectSites.station_bounded _ _ k hk),
    R5SelectOrigin.rotQn_eq_rotatePosition, ← commit_vector (code := code) k]
  have hz : PassDriverRaceGenerated.cellPos PassDriverRace.centreCell =
      R (PassDriverRaceGenerated.cellPos PassDriverRace.centreCell) := by
    have h0 : PassDriverRaceGenerated.cellPos PassDriverRace.centreCell = ![0, 0, -14] := by
      funext i; fin_cases i <;> rfl
    rw [h0, hR, R5CdCoherence.rot_z]
  change _ = _ + R _
  conv_lhs => rw [hz]
  simp only [map_add, map_sub]
  abel

/-- **O1 and O3 at every registered TAKE station of an authenticated history.**  The
station's placement is at the positional station cell of an in-range site `k` of its actual
earlier receiver's block, on side `2 + side`, as soon as that receiver's original input
encodes a SELECT row `(p, s)` at the native counter width; and the positional candidate of
`k` is in the binding set of `recTile p` across `segDir s`. -/
theorem registered_take_address {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {child : history.NonseedOccurrence}
    {role : SelectStationRole} {choice : Option R5StarOutgoingSource.EntryRef}
    (hsrc : (ancestry.registration child).source = .selectStation role choice)
    (htake : role.IsTake) (d' : Fin 4) :
    ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
      (index : Fin (context.cdMoves hcode hseed).length),
      history.rank src < history.rank child ∧
      (ancestry.registration src).source = .receiver context (.cd index) ∧
      ∀ (p : Nat) (s : Fin 4)
        (hEnc : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
          context.original.bits p s),
        ∃ k, k < R5SelectSites.siteCount code.tiles.length ∧
          (history.placement child).position =
            Blocks.cellOf (ReprR5.blockScale code.tiles.length)
              (Paper.GridLayout.slice.embed context.receiver)
              (R5SelectSites.station code.tiles.length (2 + context.side) k) ∧
          ∃ t, R5SelectSites.cand code code.tiles.length d' k = some t ∧
            t ∈ bindingSet code hcode (CarriedWordSelection.recTile code p hEnc.1)
              (CarriedWordSelection.segDir s) := by
  obtain ⟨src, context, index, hr, hs, hw, hside, hodd, hframe⟩ :=
    R5StarSelectInput.select_station_input ancestry child role choice hsrc
  refine ⟨src, context, index, hr, hs, fun p s hEnc => ?_⟩
  have hEnc' : R5SelectPayload.Encodes code hcode (ScaleR5.widths code.tiles.length).1
      role.word.bits p s := by
    rw [hw]
    exact q6Run_head_encodes code hcode _ context.original.bits p s hEnc
  obtain ⟨k, hk, hcol, t, hcand, hmem⟩ :=
    R5StarStationTake.station_take_candidate code hcode role hodd htake (2 + context.side)
      (by rw [hside]; rfl) _ p s hEnc' d'
  refine ⟨k, hk, ?_, t, hcand, hmem⟩
  have hnode := (ancestry.registration child).node_eq
  rw [hsrc] at hnode
  have hposeq : role.position = (history.placement child).position :=
    congrArg Prod.fst hnode
  rw [← hposeq]
  exact take_position hcode hseed context role hodd hframe htake k hk hcol

#print axioms cbpStationOrigin_eq
#print axioms choice_slot_pos
#print axioms take_localPosition
#print axioms cellOf_blockOff
#print axioms centre_bounded
#print axioms commit_vector
#print axioms take_position
#print axioms registered_take_address

end Tile.Section4.Round3.R5StarTakeAddress
