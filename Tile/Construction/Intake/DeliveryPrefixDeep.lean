/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.DeliveryPrefixCube
import Tile.Construction.Select.Clearance

/-! # The SELECT continuation and the dispatch trunk are deep in the source block

`docs/r5-m3-proof.md` §7.2 (rows "A foreign outgoing prefix versus source
SELECT/dispatch" and "Seed material versus the nonseed source program": SELECT is
deeper than 122 and dispatch has clearance 132), `docs/r5-colored-one-step-proof.md`
§5 cases 3 and 5.

Every move of `selectContinuation sel ++ trunkMoves sel.root bay` is `Deep`: strictly
deeper than 122 from every horizontal face of its block (the source block, by
`Tile.Construction.Intake.DeliveryPrefixCube.delivery_source_cube`). The SELECT frame is the
receiver's incoming lane translated by `(0,17,0)`
(`Tile.Construction.Select.Clearance.selectFrame_lane`); a lane point of chain row at least `9` with
the usual horizontal bounds is deep (`lane_depth`). The piece bounds are those of
`Tile.Construction.Dispatch.Cube` with the lower row bound `-8` (every dispatch frame is shifted by
at least 17 rows), and of the SELECT station slots and keyed returns. No registration is used. -/
set_option autoImplicit false
noncomputable section
namespace Tile.Construction.Intake.DeliveryPrefixDeep
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Intake.DeliveryMoves
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)
open Tile.Construction.Dispatch.Anchor (AnchoredRoot)
open Tile.Construction.Dispatch.Cube
open Tile.Construction.Seed.Interior (Deep)
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-! ## 1. Deep lane points -/

/-- A lane point of chain row `9`--`17h+94` and the lane's horizontal range is at depth
at least `123` from every face (`Tile.Construction.Chain.RegionOwned.deep_depth` without the height
bound). -/
theorem lane_depth (n : ℕ) {C : ℕ} (hC : (C : ℤ) ≤ Tile.Construction.Chain.RetentionHome.Lz n)
    {q : Position 3}
    (h0 : -100 ≤ q 0 ∧ q 0 ≤ 32 * (C : ℤ) + 119)
    (h1 : 9 ≤ q 1 ∧ q 1 ≤ 17 * Tile.Construction.Chain.RetentionHome.hz n + 94) (s f : Fin 4) :
    123 ≤ Tile.Construction.Native.RetentionNotch.depthOf (Tile.Construction.Model.Repr.halfScale n)
        f (Tile.Construction.Intake.Lane.lanePt n s q) := by
  obtain ⟨hH, hhL, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  obtain ⟨x0, x1⟩ := h0
  obtain ⟨y0, y1⟩ := h1
  rw [hH]
  unfold Tile.Construction.Intake.Lane.lanePt
  fin_cases s <;> fin_cases f <;>
    simp only [Tile.Construction.Native.RetentionNotch.depthOf,
        Tile.Construction.Model.ServiceInstallLayout.rotSide,
      Tile.Construction.Model.ServiceInstallLayout.gX,
          Tile.Construction.Model.ServiceInstallLayout.gY] <;> omega

/-- **A SELECT-frame point of the SELECT/dispatch box at row `≥ -8` is deep.** -/
theorem select_point_deep (context : ReceiverContext code) (u : Position 3)
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        92)
    (h1 : -8 ≤ u 1 ∧ u 1 ≤ 17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ))
    (h2 : -110 ≤ u 2 ∧ u 2 ≤ 80) :
    Deep code.tiles.length ((context.selectFrame hcode hseed).place u) := by
  have hc := Tile.Construction.Select.Cube.select_point_cube (hcode := hcode) (hseed := hseed)
      context u h0
    ⟨by omega, by omega⟩ h2
  rw [Tile.Construction.Select.Clearance.selectFrame_lane] at hc ⊢
  intro f
  rw [hc]
  unfold ReceiverContext.place Tile.Construction.Intake.Lane.laneCell
  rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1,
      Tile.Construction.Model.ServiceModel.centred_at]
  have hCL := Tile.Construction.Model.PayloadScale.r5C_le_Lz code.tiles.length
  have hd := lane_depth code.tiles.length (C := Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length) hCL
    (q := Position.translate ![0, 17, 0] u)
    ⟨by simp only [Position.translate_apply, Matrix.cons_val_zero]; omega,
      by simp only [Position.translate_apply, Matrix.cons_val_zero]; omega⟩
    ⟨by simp only [Position.translate_apply, Matrix.cons_val_one, Matrix.cons_val_zero]; omega,
      by simp only [Position.translate_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
         unfold Tile.Construction.Chain.RetentionHome.hz; omega⟩
    (Tile.Construction.Model.ServiceInstallLayout.incoming context.receiver context.side).2 f
  omega

/-- The same box in an anchored root's frame (the receiver's SELECT frame). -/
theorem root_point_deep {root : Root} (h : AnchoredRoot code hcode hseed root) (u : Position 3)
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        92)
    (h1 : -8 ≤ u 1 ∧ u 1 ≤ 17 * (Tile.Construction.Model.Scale.heightR5 code.tiles.length : ℤ))
    (h2 : -110 ≤ u 2 ∧ u 2 ≤ 80) :
    Deep code.tiles.length (root.frame.place u) := by
  obtain ⟨context, before, hw, -, -, hf, -, hsender, -, -, hframe⟩ := h
  rw [hframe, hf]
  exact select_point_deep context u h0 h1 h2

/-! ## 2. Dispatch pieces -/

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)
open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point
  tailPoints tailPiece serialPiece headPoints)

section CBP
variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))
include h

theorem cbpStation_deep (c : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits c)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.cbpStation root phase c trace).moves) :
    Deep code.tiles.length
        ((root.phaseFrame phase.val).place m.1) := by
  have hc : c.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq c.isLt (phaseWord_length h phase.val)
  simp only [SourcePiece.moves] at hm
  obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hm
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := cbp_slot_box _ _ _ _ hslot
  have hn := content_n_le h
  have hph := phase.isLt
  have hsc := scale_bound code.tiles.length
  unfold Root.phaseFrame
  rw [shift_place, Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ c.isLt]
  apply root_point_deep h <;> simp [Tile.Checker.TreeStock.pos] <;> omega

theorem cbpExtra_deep
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit (root.phaseWord phase.val)
        root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
        {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.cbpExtra root phase exit key).moves) :
    Deep code.tiles.length
        ((root.phaseFrame phase.val).place m.1) := by
  have hc : exit.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq exit.column.isLt (phaseWord_length h phase.val)
  simp only
      [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
    List.mem_singleton] at hm
  subst hm
  have hn := content_n_le h
  have hph := phase.isLt
  have hsc := scale_bound code.tiles.length
  unfold Root.phaseFrame
  rw [shift_place, Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ exit.column.isLt]
  apply root_point_deep h <;> simp [Tile.Checker.TreeStock.pos] <;> omega

theorem cbpReturn_deep
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit (root.phaseWord phase.val)
        root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val)
        {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.cbpReturn root phase exit key).moves) :
    Deep code.tiles.length
        ((root.phaseFrame phase.val).place m.1) := by
  have hlen := phaseWord_length h phase.val
  simp only
      [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves]
      at hm
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
  have hroute : mv.1 ∈ (Tile.Construction.Passes.Out.BtermLiftJ.routeM
      ((root.phaseWord phase.val).bits.length - 1)).map Prod.fst := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq]
    exact List.mem_map_of_mem (List.mem_append_left _ hmv)
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst] at hroute
  obtain ⟨c, hc, hpc⟩ := List.mem_map.mp hroute
  have hc' : c ∈ Tile.Construction.Passes.Out.BtermLiftJ.cellsM
      ((root.phaseWord phase.val).bits.length - 1) ++
      [Tile.Construction.Passes.Out.BtermLiftJ.headCell ((root.phaseWord phase.val).bits.length -
          1)] :=
    List.mem_append_left _ hc
  obtain ⟨cx0, cx1, cz0, cz1⟩ := Tile.Construction.Align.ApBox.ret_xz _ c hc'
  obtain ⟨cy0, cy1⟩ := Tile.Construction.Return.RetSep.ret_y _ c hc'
  have hm1 : (((root.phaseWord phase.val).bits.length - 1 : ℕ) : ℤ) =
      Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1 := by
    rw [hlen]; push_cast; ring
  rw [hm1] at cx1
  have hn := content_n_le h
  have hph := phase.isLt
  have hsc := scale_bound code.tiles.length
  unfold Root.phaseFrame
  rw [shift_place]
  dsimp only
  rw [← hpc]
  obtain ⟨a, b, z⟩ := c
  apply root_point_deep h <;>
    simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Checker.TreeStock.pos]
        at cx0 cx1 cy0 cy1 cz0 cz1 ⊢ <;> omega

end CBP

section FUP
variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)
include h

/-- The common FUP finish: an entry `e` at an offset `o` of the FUP pass frame. -/
theorem fup_point_deep (o : Position 3) {e : Tile.Construction.Passes.Fup.PieceGenerated.Entry}
    (ho0 : 0 ≤ o 0 ∧ o 0 ≤ 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℕ) :
        ℤ) + 32)
    (ho1 : o 1 = 0) (ho2 : o 2 = 0)
    (he : -3 ≤ e.1 ∧ e.1 ≤ 32 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 25 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 18) :
    Deep code.tiles.length
        ((root.fupFrame pass).place
          (Position.translate o (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry
              e).1)) := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := he
  obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 pass.val
  have hn := content_n_le h
  have hp := pass.isLt
  have hsc := scale_bound code.tiles.length
  rw [fupFrame_place]
  apply root_point_deep h <;>
    simp only [Pi.add_apply, Position.translate_apply, f0, f1, f2, ho1, ho2,
      Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry,
          Tile.Construction.Passes.Fup.PieceGenerated.cellPos_zero,
      Tile.Construction.Passes.Fup.PieceGenerated.cellPos_one,
          Tile.Construction.Passes.Fup.PieceGenerated.cellPos_two,
      Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell] <;>
    simp [Tile.Checker.TreeStock.pos] <;> omega

theorem fupStation_deep (c : Fin (root.fupWord pass).bits.length)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupStation root pass c).moves) :
    Deep code.tiles.length
        ((root.fupFrame pass).place m.1) := by
  have hc : c.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq c.isLt (fupWord_length h pass)
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass)
      (if (root.fupWord pass).bits[c.val]'c.isLt then .st1 else .st0) := by
    cases hb : (root.fupWord pass).bits[c.val]'c.isLt <;> rw [hb] at he <;> exact he
  obtain ⟨o0, o1, o2⟩ := stationOrigin_coords (Tile.Construction.Passes.Fup.All.fupDriver
      (root.fupParity pass))
    rfl rfl rfl _ _ c.isLt
  exact fup_point_deep h pass _ ⟨by omega, by omega⟩ o1 o2 (fup_entry_box _ _ _ he')

theorem fupPrefix_deep {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupPrefix root pass).moves) :
    Deep code.tiles.length
        ((root.fupFrame pass).place m.1) := by
  have hlen := fupWord_length h pass
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass) .pre :=
      he
  rw [columnOrigin_coords _ _ (by omega)]
  refine fup_point_deep h pass _ ⟨?_, ?_⟩ rfl rfl (fup_entry_box _ _ _ he') <;>
    simp [hlen] <;> omega

theorem fupSegment_deep (segment : Fin (root.fupWord pass).bits.length)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupSegment root pass segment).moves) :
    Deep code.tiles.length
        ((root.fupFrame pass).place m.1) := by
  have hlen := fupWord_length h pass
  have hs := segment.isLt
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass)
      (if decide (segment.val = 0) then .segE else .segW) := by
    cases hb : decide (segment.val = 0) <;> rw [hb] at he <;> exact he
  set k := (root.fupWord pass).bits.length - 1 - segment.val with hkv
  have hk : (k : ℤ) + segment.val + 1 = (Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length : ℤ) + 2 := by
    have : k + segment.val + 1 = (root.fupWord pass).bits.length := by omega
    exact_mod_cast this.trans hlen
  have hor : ∀ i, (Tile.Construction.Passes.Fup.Route.routeDriver pass (root.fupParity pass)).origin
      k i =
      (k : ℤ) * (Tile.Construction.Passes.Fup.Route.routeDriver pass (root.fupParity pass)).shift
          i :=
    fun i => Tile.Construction.Passes.Driver.Driver.origin_apply _ _ i
  refine fup_point_deep h pass _ ⟨?_, ?_⟩ ?_ ?_ (fup_entry_box _ _ _ he') <;>
    rw [hor] <;> simp [Tile.Construction.Passes.Fup.Route.routeDriver,
                    Tile.Construction.Passes.Fup.PieceGenerated.pos] <;> omega

theorem fupHead_deep {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fupHead root pass).moves) :
    Deep code.tiles.length
        ((root.fupFrame pass).place m.1) := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass) .head :=
      he
  refine fup_point_deep h pass _ ⟨?_, ?_⟩ rfl rfl (fup_entry_box _ _ _ he') <;> simp <;> omega

end FUP

section FAN
variable {root : Root} (h : AnchoredRoot code hcode hseed root)
include h

/-- The common FAN finish: a local point `q` of the FAN frame. -/
theorem fan_point_deep (q : Position 3)
    (h0 : -3 ≤ q 0 ∧ q 0 ≤ 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℕ) :
        ℤ) + 64)
    (h1 : -1 ≤ q 1 ∧ q 1 ≤ 25) (h2 : -44 ≤ q 2 ∧ q 2 ≤ 11) :
    Deep code.tiles.length
        (root.fanFrame.place q) := by
  obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 9
  have hn := content_n_le h
  have hsc := scale_bound code.tiles.length
  rw [fanFrame_place]
  apply root_point_deep h <;>
    simp only [Pi.add_apply, f0, f1, f2] <;> simp [Tile.Checker.TreeStock.pos] <;> omega

theorem fanStation_deep (c : Fin root.fanWord.bits.length)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanStation root c).moves) :
    Deep code.tiles.length
        (root.fanFrame.place m.1) := by
  have hc : c.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq c.isLt (fanWord_length h)
  simp only [SourcePiece.moves] at hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  have hq' : q ∈ (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity).template
      (root.fanStateAt c.val)
      (root.fanWord.bits[c.val]'c.isLt) := hq
  obtain ⟨g0, g1, -, -⟩ := Tile.Construction.Passes.Fan.Driver.template_geometry _ _ _ q hq'
  obtain ⟨⟨y1, y2, z1, z2⟩, -⟩ := Tile.Construction.Intake.DispEnvTail.station_box _ _ _ q hq'
  obtain ⟨o0, o1, o2⟩ := stationOrigin_coords (Tile.Construction.Passes.Fan.Driver.fanDriver
      root.fanParity)
    rfl rfl rfl _ _ c.isLt
  apply fan_point_deep h <;> simp only [Position.translate_apply, o0, o1, o2] <;> omega

theorem fanReset_deep (live : root.fanFinalState = .done)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanReset root live).moves) :
    Deep code.tiles.length
        (root.fanFrame.place m.1) := by
  have hlen := fanWord_length h
  have hx : ((root.fanWord.bits.length - 1 : ℕ) : ℤ) =
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) + 1 := by
    rw [hlen]; push_cast; ring
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset] at hm
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
  rcases List.mem_append.mp hr with hr | hseg
  · rcases List.mem_append.mp hr with htail | hfork
    · obtain ⟨a0, a1, a2, a3, a4, a5⟩ := tail_box _ _ r htail
      rw [hx] at a0 a1
      apply fan_point_deep h <;> dsimp only <;> omega
    · simp only [List.mem_singleton] at hfork
      subst hfork
      apply fan_point_deep h <;> simp [Tile.Checker.TreeStock.pos, hx] <;> omega
  · obtain ⟨i, hi, hrs⟩ := List.mem_flatMap.mp hseg
    have hi' : i < root.fanWord.bits.length := List.mem_range.mp (List.mem_reverse.mp hi)
    obtain ⟨x0, x1⟩ := Tile.Construction.Passes.Fan.SegmentSeparation.segment_x_bounds _ _ _ r hrs
    obtain ⟨y0, y1, z0, z1⟩ := segment_yz_any _ _ _ r hrs
    have hi2 : (i : ℤ) + 1 ≤ (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        2 := by
      have : i + 1 ≤ Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by omega
      exact_mod_cast this
    simp only [routeColumn] at x0 x1
    apply fan_point_deep h <;> dsimp only <;> split_ifs at x1 <;> push_cast at x0 x1 <;> omega

theorem fanHead_deep (live : root.fanFinalState = .done)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanHead root live).moves) :
    Deep code.tiles.length
        (root.fanFrame.place m.1) := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead] at hm
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  have hpos : (Tile.Checker.TreeStock.pos (point (headPoints (-1)) i).1
      (point (headPoints (-1)) i).2.1 (point (headPoints (-1)) i).2.2) =
        Tile.Construction.Passes.Fan.HeadSegments.headPositionNat i.val := by
    unfold Tile.Construction.Passes.Fan.HeadSegments.headPositionNat
    rw [dif_pos i.isLt]
    rfl
  obtain ⟨⟨b0, b1, b2, b3, b4, b5⟩, -⟩ := Tile.Construction.Intake.DispEnvTail.head_box i.val i.isLt
  dsimp only
  rw [hpos]
  apply fan_point_deep h <;> omega

theorem fanGate_deep (live : root.fanFinalState = .done) (bay : Fin 3)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (hm : m ∈ (SourcePiece.fanGate root live bay).moves) :
    Deep code.tiles.length
        (root.fanFrame.place m.1) := by
  simp only [SourcePiece.moves, List.mem_singleton] at hm
  subst hm
  have hz : -42 ≤ Tile.Construction.Passes.Fan.Core.bayZ bay ∧
      Tile.Construction.Passes.Fan.Core.bayZ bay ≤ 0 := by
    unfold Tile.Construction.Passes.Fan.Core.bayZ; split_ifs <;> omega
  apply fan_point_deep h <;> simp [Tile.Checker.TreeStock.pos] <;> omega

end FAN

/-! ## 3. The trunk -/

theorem placed_deep (f : NativeFrame) (ms : List StringMove)
    (hc : ∀ m ∈ ms, Deep code.tiles.length (f.place m.1)) :
    ∀ m ∈ placed f ms, Deep code.tiles.length m.1 := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  exact hc a ha

theorem pieceMoves_deep (P : SourcePiece) (ha : AnchoredRoot code hcode hseed P.root) :
    ∀ m ∈ pieceMoves P, Deep code.tiles.length m.1 := by
  apply placed_deep
  intro m hm
  cases P with
  | cbpStation root phase c trace => exact cbpStation_deep ha phase c trace hm
  | cbpExtra root phase exit key => exact cbpExtra_deep ha phase exit key hm
  | cbpReturn root phase exit key => exact cbpReturn_deep ha phase exit key hm
  | fupStation root pass c => exact fupStation_deep ha pass c hm
  | fupPrefix root pass => exact fupPrefix_deep ha pass hm
  | fupSegment root pass segment => exact fupSegment_deep ha pass segment hm
  | fupHead root pass => exact fupHead_deep ha pass hm
  | fanStation root c => exact fanStation_deep ha c hm
  | fanReset root live => exact fanReset_deep ha live hm
  | fanHead root live => exact fanHead_deep ha live hm
  | fanGate root live bay => exact fanGate_deep ha live bay hm

theorem phaseMoves_deep (root : Root) (ha : AnchoredRoot code hcode hseed root)
    (phase : Fin (root.content.n+1)) :
    ∀ m ∈ phaseMoves root phase, Deep code.tiles.length m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
      exact pieceMoves_deep _ ha m hm
    · exact pieceMoves_deep _ ha m hm
  · exact pieceMoves_deep _ ha m hm

theorem fupMoves_deep (root : Root) (ha : AnchoredRoot code hcode hseed root)
    (pass : Fin 9) : ∀ m ∈ fupMoves root pass, Deep code.tiles.length m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
        exact pieceMoves_deep _ ha m hm
      · exact pieceMoves_deep _ ha m hm
    · obtain ⟨segment,hs,hm⟩ := List.mem_flatMap.mp hm
      exact pieceMoves_deep _ ha m hm
  · exact pieceMoves_deep _ ha m hm

theorem fanMoves_deep (root : Root) (ha : AnchoredRoot code hcode hseed root)
    (bay : Fin 3) : ∀ m ∈ fanMoves root bay, Deep code.tiles.length m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
        exact pieceMoves_deep _ ha m hm
      · exact pieceMoves_deep _ ha m hm
    · exact pieceMoves_deep _ ha m (List.mem_of_mem_take hm)
  · exact pieceMoves_deep _ ha m hm

/-- **Every dispatch trunk move of an anchored root is deep.** -/
theorem trunkMoves_deep (root : Root) (ha : AnchoredRoot code hcode hseed root) (bay : Fin 3) :
    ∀ m ∈ trunkMoves root bay, Deep code.tiles.length m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨phase,hp,hm⟩ := List.mem_flatMap.mp hm
      exact phaseMoves_deep root ha phase m hm
    · obtain ⟨pass,hp,hm⟩ := List.mem_flatMap.mp hm
      exact fupMoves_deep root ha pass m hm
  · exact fanMoves_deep root ha bay m hm

/-! ## 4. The SELECT continuation -/

section Select
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
variable {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

/-- A whole even SELECT station row of the selected word is deep. -/
theorem stationRaw_deep (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (column : Fin sel.role.word.bits.length) (row : Tile.Construction.Select.Select.Row) :
    ∀ m ∈ stationRaw sel.role.side sel.role.odd sel.role.word.bits.length column.val row,
      Deep code.tiles.length (sel.role.frame.place m.1) := by
  intro m hm
  have hlen : sel.role.word.bits.length=Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length+2 := by
    rw [sel.word_eq]; exact Tile.Construction.Select.Cube.selectWord_length sel.context
  have hcol : column.val<Tile.Construction.Model.PayloadScale.r5C code.tiles.length+2 :=
      lt_of_lt_of_eq column.isLt hlen
  obtain ⟨slot,hslot,rfl⟩ := List.mem_map.mp hm
  obtain ⟨x0,x1,y0,y1,z0,z1⟩ := Tile.Construction.Select.Cube.even_slot_box _ _ sel.even _ _ hslot
  have hsc := scale_bound code.tiles.length
  rw [sel.frame_eq,Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ column.isLt]
  apply select_point_deep
  · simp only [Position.translate_apply,Matrix.cons_val_zero]; omega
  · simp only [Position.translate_apply,Matrix.cons_val_one,Matrix.cons_val_zero]; omega
  · simp only [Position.translate_apply,Matrix.cons_val_two,Matrix.tail_cons,
      Matrix.head_cons]; omega

/-- The selected exit's extra and keyed return are deep. -/
theorem return_deep (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (extra : Bool) :
    ∀ m ∈ (if extra then sel.exit.extraMoves else sel.exit.returnMoves),
      Deep code.tiles.length (sel.role.frame.place m.1) := by
  intro m hm
  have hbits : sel.role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length + 2 := by
    rw [sel.word_eq]; exact Tile.Construction.Select.Cube.selectWord_length sel.context
  have hsc := scale_bound code.tiles.length
  rw [sel.frame_eq]
  cases extra
  · rw [if_neg Bool.false_ne_true] at hm
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves at hm
    obtain ⟨mv, hmv, hmeq⟩ := List.mem_map.mp hm
    have hfst : m.1 = mv.1 := by rw [← hmeq]
    have hroute : mv.1 ∈ (Tile.Construction.Passes.Out.BtermLiftJ.routeM
        (sel.role.word.bits.length - 1)).map Prod.fst := by
      rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq]
      exact List.mem_map_of_mem (List.mem_append_left _ hmv)
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst] at hroute
    obtain ⟨c, hc, hpc⟩ := List.mem_map.mp hroute
    have hc' : c ∈ Tile.Construction.Passes.Out.BtermLiftJ.cellsM (sel.role.word.bits.length - 1) ++
        [Tile.Construction.Passes.Out.BtermLiftJ.headCell (sel.role.word.bits.length - 1)] :=
            List.mem_append_left _ hc
    obtain ⟨cx0, cx1, cz0, cz1⟩ := Tile.Construction.Align.ApBox.ret_xz _ c hc'
    obtain ⟨cy0, cy1⟩ := Tile.Construction.Return.RetSep.ret_y _ c hc'
    have hm1 : ((sel.role.word.bits.length - 1 : ℕ) : ℤ) =
        Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1 := by
      rw [hbits]; push_cast; ring
    rw [hm1] at cx1
    rw [hfst, ← hpc]
    obtain ⟨a, b, z⟩ := c
    apply select_point_deep
    · simp only [Tile.Construction.Passes.Out.BtermLiftJ.P, Matrix.cons_val_zero]
        at cx0 cx1 ⊢; omega
    · simp only [Tile.Construction.Passes.Out.BtermLiftJ.P, Matrix.cons_val_one,
        Matrix.cons_val_zero] at cy0 cy1 ⊢
      omega
    · simp only [Tile.Construction.Passes.Out.BtermLiftJ.P, Matrix.cons_val_two,
        Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons] at cz0 cz1 ⊢
      omega
  · rw [if_pos rfl] at hm
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves at hm
    rw [List.mem_singleton] at hm
    have hcol : sel.exit.column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length +
        2 :=
      lt_of_lt_of_eq sel.exit.column.isLt hbits
    have hpos : m.1 = ![32 * (sel.exit.column.val : ℤ), 0, 0] +
        Tile.Checker.TreeStock.pos 31 2 0 := by
      rw [hm]
      show Position.translate _ _ = _
      rw [Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ sel.exit.column.isLt]
      rfl
    rw [hpos]
    apply select_point_deep
    · simp [Tile.Checker.TreeStock.pos]; omega
    · simp [Tile.Checker.TreeStock.pos] <;> omega
    · simp [Tile.Checker.TreeStock.pos] <;> omega

/-- **Every move of the SELECT continuation is deep.** -/
theorem selectContinuation_deep (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
    x u) :
    ∀ m ∈ selectContinuation sel, Deep code.tiles.length m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · apply placed_deep _ _ (fun a ha => stationRaw_deep sel sel.role.column sel.role.trace.row a
          (List.mem_of_mem_drop ha)) m hm
      · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
        exact placed_deep _ _ (stationRaw_deep sel c
          (Tile.Construction.Select.Tail.colTrace sel.exit c.val c.isLt).row) m hm
    · exact placed_deep _ _ (return_deep sel true) m hm
  · exact placed_deep _ _ (return_deep sel false) m hm

/-- **The SELECT continuation and the dispatch trunk are deep.** -/
theorem delivery_deep (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3) :
    ∀ m ∈ delivery sel bay, Deep code.tiles.length m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hs | ht
  · exact selectContinuation_deep sel m hs
  · exact trunkMoves_deep sel.root sel.anchored bay m ht

end Select

end Tile.Construction.Intake.DeliveryPrefixDeep

open Tile.Construction.Intake.DeliveryPrefixDeep in
#print axioms select_point_deep
open Tile.Construction.Intake.DeliveryPrefixDeep in
#print axioms trunkMoves_deep
open Tile.Construction.Intake.DeliveryPrefixDeep in
#print axioms selectContinuation_deep
open Tile.Construction.Intake.DeliveryPrefixDeep in
#print axioms delivery_deep
