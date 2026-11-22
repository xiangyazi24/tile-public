/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.DeliveryOwnReceiverApart

/-! # The delivery prefix before the arm in root-frame coordinates

Every move of the SELECT continuation and of the dispatch trunk before the FAN is
`root.frame.place u` with `u ∈ [-60, 32C+64] × [-1, 17n+195] × [-1, 80]`; FAN moves have rows
`≤ 17n+212` (`delivery_rpt`, `fanMoves_rpt`). Same source bounds as
`Tile.Construction.Intake.DeliveryOwnReceiverApart.trunk_lane`, read in the root frame
(`Tile.Construction.Passes.Out.OutgoingFrames.root_frame_place` turns the root frame into the
sender's centred chain frame), so they compare directly with outgoing leg placements.
-/
set_option autoImplicit false
namespace Tile.Construction.Intake.DeliveryRootBox
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Chain.RetentionHome (Lz hz)
open Tile.Construction.Intake.DeliveryMoves
open Tile.Construction.Passes.Out.OutgoingSource (StringMove NativeFrame)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)
open Tile.Construction.Intake.DeliveryOwnReceiverApart (cell_facts return_cell extra_cell)
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Trunk
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)
open Tile.Construction.Dispatch.Anchor (AnchoredRoot)
open Tile.Construction.Dispatch.Cube
open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)

/-- A point of the root frame in the trunk box with rows `≤ U`. -/
def RPt (code : CanonicalTargetCode 2) (root : Root) (U : ℤ) (p : Position 3) : Prop :=
  ∃ u : Position 3, (-60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length : ℤ) + 64) ∧
    (-1 ≤ u 1 ∧ u 1 ≤ U) ∧ (-1 ≤ u 2 ∧ u 2 ≤ 80) ∧ p = root.frame.place u

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
include h

omit h in
theorem root_point_rpt (u : Position 3) {U : ℤ}
    (h0 : -60 ≤ u 0 ∧ u 0 ≤ 32 * (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        64)
    (h1 : -1 ≤ u 1 ∧ u 1 ≤ U) (h2 : -1 ≤ u 2 ∧ u 2 ≤ 80) : RPt code root U (root.frame.place u) :=
  ⟨u, h0, h1, h2, rfl⟩

theorem cbpStation_rpt (phase : Fin (root.content.n+1))
    (col : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits col)
    {m : StringMove} (hm : m ∈ (SourcePiece.cbpStation root phase col trace).moves) :
    RPt code root (17 * (root.content.n : ℤ) + 195) ((root.phaseFrame phase.val).place m.1) := by
  have hc : col.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq col.isLt (phaseWord_length h phase.val)
  simp only [SourcePiece.moves] at hm
  obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hm
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := cbp_slot_box _ _ _ _ hslot
  have hph := phase.isLt
  unfold Root.phaseFrame
  rw [shift_place, Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ col.isLt]
  apply root_point_rpt <;> simp [Tile.Checker.TreeStock.pos] <;> omega

theorem cell_rpt (phase : Fin (root.content.n+1)) (cl : Pt)
    (hcl : cl ∈ cellsM (Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1) ++
      [headCell (Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1)]) :
    RPt code root (17 * (root.content.n : ℤ) + 195) ((root.phaseFrame phase.val).place (P cl)) := by
  obtain ⟨z0, z1, x0, x1, y0, y1, -⟩ := cell_facts _ cl hcl
  have hph := phase.isLt
  unfold Root.phaseFrame
  rw [shift_place]
  obtain ⟨a, b, z⟩ := cl
  simp only at z0 z1 x0 x1 y0 y1
  push_cast at x1
  apply root_point_rpt <;> simp [P, Tile.Checker.TreeStock.pos] <;> omega

theorem cbpExtra_rpt (phase : Fin (root.content.n+1))
    (exit : CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val) {m : StringMove}
    (hm : m ∈ (SourcePiece.cbpExtra root phase exit key).moves) :
    RPt code root (17 * (root.content.n : ℤ) + 195) ((root.phaseFrame phase.val).place m.1) := by
  obtain ⟨cl, hcl, he⟩ := extra_cell exit (phaseWord_length h phase.val) hm
  rw [he]; exact cell_rpt h phase cl hcl

theorem cbpReturn_rpt (phase : Fin (root.content.n+1))
    (exit : CbpExit (root.phaseWord phase.val) root.side
      (root.phaseParity phase.val) (root.phaseStart phase.val))
    (key : exit.key = root.phaseKey phase.val) {m : StringMove}
    (hm : m ∈ (SourcePiece.cbpReturn root phase exit key).moves) :
    RPt code root (17 * (root.content.n : ℤ) + 195) ((root.phaseFrame phase.val).place m.1) := by
  obtain ⟨cl, hcl, he⟩ := return_cell exit (phaseWord_length h phase.val) hm
  rw [he]; exact cell_rpt h phase cl hcl

theorem fup_point_rpt (pass : Fin 9) (o : Position 3)
    {e : Tile.Construction.Passes.Fup.PieceGenerated.Entry}
    (ho0 : 0 ≤ o 0 ∧ o 0 ≤ 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℕ) :
        ℤ) + 32)
    (ho1 : o 1 = 0) (ho2 : o 2 = 0)
    (he : -3 ≤ e.1 ∧ e.1 ≤ 32 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 25 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 18) :
    RPt code root (17 * (root.content.n : ℤ) + 195) ((root.fupFrame pass).place
      (Position.translate o (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry e).1)) := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := he
  obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 pass.val
  have hp := pass.isLt
  rw [fupFrame_place]
  apply root_point_rpt <;>
    simp only [Pi.add_apply, Position.translate_apply, f0, f1, f2, ho1, ho2,
      Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry,
          Tile.Construction.Passes.Fup.PieceGenerated.cellPos_zero,
      Tile.Construction.Passes.Fup.PieceGenerated.cellPos_one,
          Tile.Construction.Passes.Fup.PieceGenerated.cellPos_two,
      Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell] <;>
    simp [Tile.Checker.TreeStock.pos] <;> omega

theorem fupStation_rpt (pass : Fin 9) (col : Fin (root.fupWord pass).bits.length)
    {m : StringMove} (hm : m ∈ (SourcePiece.fupStation root pass col).moves) :
    RPt code root (17 * (root.content.n : ℤ) + 195) ((root.fupFrame pass).place m.1) := by
  have hc : col.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq col.isLt (fupWord_length h pass)
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass)
      (if (root.fupWord pass).bits[col.val]'col.isLt then .st1 else .st0) := by
    cases hb : (root.fupWord pass).bits[col.val]'col.isLt <;> rw [hb] at he <;> exact he
  obtain ⟨o0, o1, o2⟩ := stationOrigin_coords (Tile.Construction.Passes.Fup.All.fupDriver
      (root.fupParity pass))
    rfl rfl rfl _ _ col.isLt
  exact fup_point_rpt h pass _ ⟨by omega, by omega⟩ o1 o2 (fup_entry_box _ _ _ he')

theorem fupPrefix_rpt (pass : Fin 9) {m : StringMove}
    (hm : m ∈ (SourcePiece.fupPrefix root pass).moves) :
    RPt code root (17 * (root.content.n : ℤ) + 195) ((root.fupFrame pass).place m.1) := by
  have hlen := fupWord_length h pass
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass) .pre :=
      he
  rw [columnOrigin_coords _ _ (by omega)]
  refine fup_point_rpt h pass _ ⟨?_, ?_⟩ rfl rfl (fup_entry_box _ _ _ he') <;>
    simp [hlen] <;> omega

theorem fupSegment_rpt (pass : Fin 9) (segment : Fin (root.fupWord pass).bits.length)
    {m : StringMove} (hm : m ∈ (SourcePiece.fupSegment root pass segment).moves) :
    RPt code root (17 * (root.content.n : ℤ) + 195) ((root.fupFrame pass).place m.1) := by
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
  refine fup_point_rpt h pass _ ⟨?_, ?_⟩ ?_ ?_ (fup_entry_box _ _ _ he') <;>
    rw [hor] <;> simp [Tile.Construction.Passes.Fup.Route.routeDriver,
                    Tile.Construction.Passes.Fup.PieceGenerated.pos] <;> omega

theorem fupHead_rpt (pass : Fin 9) {m : StringMove}
    (hm : m ∈ (SourcePiece.fupHead root pass).moves) :
    RPt code root (17 * (root.content.n : ℤ) + 195) ((root.fupFrame pass).place m.1) := by
  simp only [SourcePiece.moves, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves] at hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have he' : e ∈ Tile.Construction.Passes.Fup.SeamTables.pieceOf pass (root.fupParity pass) .head :=
      he
  refine fup_point_rpt h pass _ ⟨?_, ?_⟩ rfl rfl (fup_entry_box _ _ _ he') <;> simp <;> omega

theorem fan_point_rpt (q : Position 3)
    (h0 : -3 ≤ q 0 ∧ q 0 ≤ 32 * ((Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℕ) :
        ℤ) + 64)
    (h1 : -1 ≤ q 1 ∧ q 1 ≤ 25) (h2 : -44 ≤ q 2 ∧ q 2 ≤ 11) :
    RPt code root (17 * (root.content.n : ℤ) + 212) (root.fanFrame.place q) := by
  obtain ⟨f0, f1, f2⟩ := Tile.Construction.Intake.DispEnvTail.ofsAt_c 0 9
  rw [fanFrame_place]
  apply root_point_rpt <;>
    simp only [Pi.add_apply, f0, f1, f2] <;> simp [Tile.Checker.TreeStock.pos] <;> omega

open Tile.Construction.Passes.Fan.Route (routeColumn point headPoints)

theorem fanStation_rpt (col : Fin root.fanWord.bits.length) {m : StringMove}
    (hm : m ∈ (SourcePiece.fanStation root col).moves) :
    RPt code root (17 * (root.content.n : ℤ) + 212) (root.fanFrame.place m.1) := by
  have hc : col.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq col.isLt (fanWord_length h)
  simp only [SourcePiece.moves] at hm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
  have hq' : q ∈ (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity).template
      (root.fanStateAt col.val)
      (root.fanWord.bits[col.val]'col.isLt) := hq
  obtain ⟨g0, g1, -, -⟩ := Tile.Construction.Passes.Fan.Driver.template_geometry _ _ _ q hq'
  obtain ⟨⟨y1, y2, z1, z2⟩, -⟩ := Tile.Construction.Intake.DispEnvTail.station_box _ _ _ q hq'
  obtain ⟨o0, o1, o2⟩ := stationOrigin_coords (Tile.Construction.Passes.Fan.Driver.fanDriver
      root.fanParity)
    rfl rfl rfl _ _ col.isLt
  apply fan_point_rpt h <;> simp only [Position.translate_apply, o0, o1, o2] <;> omega

theorem fanReset_rpt (live : root.fanFinalState = .done) {m : StringMove}
    (hm : m ∈ (SourcePiece.fanReset root live).moves) :
    RPt code root (17 * (root.content.n : ℤ) + 212) (root.fanFrame.place m.1) := by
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
      apply fan_point_rpt h <;> dsimp only <;> omega
    · simp only [List.mem_singleton] at hfork
      subst hfork
      apply fan_point_rpt h <;> simp [Tile.Checker.TreeStock.pos, hx] <;> omega
  · obtain ⟨i, hi, hrs⟩ := List.mem_flatMap.mp hseg
    have hi' : i < root.fanWord.bits.length := List.mem_range.mp (List.mem_reverse.mp hi)
    obtain ⟨x0, x1⟩ := Tile.Construction.Passes.Fan.SegmentSeparation.segment_x_bounds _ _ _ r hrs
    obtain ⟨y0, y1, z0, z1⟩ := segment_yz_any _ _ _ r hrs
    have hi2 : (i : ℤ) + 1 ≤ (Tile.Construction.Model.PayloadScale.r5C code.tiles.length : ℤ) +
        2 := by
      have : i + 1 ≤ Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by omega
      exact_mod_cast this
    simp only [routeColumn] at x0 x1
    apply fan_point_rpt h <;> dsimp only <;> split_ifs at x1 <;> push_cast at x0 x1 <;> omega

theorem fanHead_rpt (live : root.fanFinalState = .done) {m : StringMove}
    (hm : m ∈ (SourcePiece.fanHead root live).moves) :
    RPt code root (17 * (root.content.n : ℤ) + 212) (root.fanFrame.place m.1) := by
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
  apply fan_point_rpt h <;> omega

theorem fanGate_rpt (live : root.fanFinalState = .done) (bay : Fin 3)
    {m : StringMove} (hm : m ∈ (SourcePiece.fanGate root live bay).moves) :
    RPt code root (17 * (root.content.n : ℤ) + 212) (root.fanFrame.place m.1) := by
  simp only [SourcePiece.moves, List.mem_singleton] at hm
  subst hm
  have hz : -42 ≤ Tile.Construction.Passes.Fan.Core.bayZ bay ∧
      Tile.Construction.Passes.Fan.Core.bayZ bay ≤ 0 := by
    unfold Tile.Construction.Passes.Fan.Core.bayZ; split_ifs <;> omega
  apply fan_point_rpt h <;> simp [Tile.Checker.TreeStock.pos] <;> omega

omit h in
theorem piece_rpt {P : SourcePiece} {m : Tile.Construction.Intake.DeliveryLinks.Move}
    (hm : m ∈ pieceMoves P) {U : ℤ}
    (hP : ∀ a ∈ P.moves, RPt code P.root U (P.frame.place a.1)) : RPt code P.root U m.1 := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
  exact hP a ha

/-- Every CBP phase move is a root-frame point of row `≤ 17n+195`. -/
theorem phaseMoves_rpt (phase : Fin (root.content.n + 1)) :
    ∀ m ∈ phaseMoves root phase, RPt code root (17 * (root.content.n : ℤ) + 195) m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨col, -, hm⟩ := List.mem_flatMap.mp hm
      exact piece_rpt hm (fun a ha => cbpStation_rpt h phase col _ ha)
    · exact piece_rpt hm (fun a ha => cbpExtra_rpt h phase _ rfl ha)
  · exact piece_rpt hm (fun a ha => cbpReturn_rpt h phase _ rfl ha)

/-- Every FUP move is a root-frame point of row `≤ 17n+195`. -/
theorem fupMoves_rpt (pass : Fin 9) :
    ∀ m ∈ fupMoves root pass, RPt code root (17 * (root.content.n : ℤ) + 195) m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨col, -, hm⟩ := List.mem_flatMap.mp hm
        exact piece_rpt hm (fun a ha => fupStation_rpt h pass col ha)
      · exact piece_rpt hm (fun a ha => fupPrefix_rpt h pass ha)
    · obtain ⟨s, -, hm⟩ := List.mem_flatMap.mp hm
      exact piece_rpt hm (fun a ha => fupSegment_rpt h pass s ha)
  · exact piece_rpt hm (fun a ha => fupHead_rpt h pass ha)

/-- Every FAN move is a root-frame point of row `≤ 17n+212`. -/
theorem fanMoves_rpt (bay : Fin 3) :
    ∀ m ∈ fanMoves root bay, RPt code root (17 * (root.content.n : ℤ) + 212) m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨col, -, hm⟩ := List.mem_flatMap.mp hm
        exact piece_rpt hm (fun a ha => fanStation_rpt h col ha)
      · exact piece_rpt hm (fun a ha => fanReset_rpt h _ ha)
    · exact piece_rpt (List.mem_of_mem_take hm) (fun a ha => fanHead_rpt h _ ha)
  · exact piece_rpt hm (fun a ha => fanGate_rpt h _ bay ha)

/-- **The trunk before the FAN has rows `≤ 17n+195`**; the FAN is kept separate. -/
theorem trunkMoves_rpt (bay : Fin 3) :
    ∀ m ∈ trunkMoves root bay,
      RPt code root (17 * (root.content.n : ℤ) + 195) m.1 ∨ m ∈ fanMoves root bay := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · left
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨phase, -, hm⟩ := List.mem_flatMap.mp hm
      exact phaseMoves_rpt h phase m hm
    · obtain ⟨pass, -, hm⟩ := List.mem_flatMap.mp hm
      exact fupMoves_rpt h pass m hm
  · exact Or.inr hm

end Trunk

/-! ## 2. The SELECT continuation -/

section Select
open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)
open Tile.Construction.Intake.DeliveryOwnReceiverApart (cell_facts return_cell extra_cell)
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}
      {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

theorem selLen (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    sel.role.word.bits.length = Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 := by
  rw [sel.word_eq]; exact Tile.Construction.Select.Cube.selectWord_length sel.context

theorem stationRaw_rpt (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (column : Fin sel.role.word.bits.length) (row : Tile.Construction.Select.Select.Row) :
    ∀ m ∈ stationRaw sel.role.side sel.role.odd sel.role.word.bits.length column.val row,
      RPt code sel.root (17 * (sel.root.content.n : ℤ) + 195) (sel.role.frame.place m.1) := by
  intro m hm
  have hcol : column.val < Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 2 :=
    lt_of_lt_of_eq column.isLt (selLen sel)
  obtain ⟨slot, hslot, rfl⟩ := List.mem_map.mp hm
  obtain ⟨x0, x1, y0, y1, z0, z1⟩ := Tile.Construction.Select.Cube.even_slot_box _ _ sel.even _ _
      hslot
  rw [← sel.root_frame, Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ column.isLt]
  apply root_point_rpt <;> simp [Position.translate_apply] <;> omega

theorem cellP_rpt (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (cl : Pt)
    (hcl : cl ∈ cellsM (Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1) ++
      [headCell (Tile.Construction.Model.PayloadScale.r5C code.tiles.length + 1)]) :
    RPt code sel.root (17 * (sel.root.content.n : ℤ) + 195) (sel.role.frame.place (P cl)) := by
  obtain ⟨z0, z1, x0, x1, y0, y1, -⟩ := cell_facts _ cl hcl
  rw [← sel.root_frame]
  obtain ⟨a, b, z⟩ := cl
  simp only at z0 z1 x0 x1 y0 y1
  push_cast at x1
  apply root_point_rpt <;> simp [P, Tile.Checker.TreeStock.pos] <;> omega

/-- **The SELECT continuation is in the root frame at rows `≤ 25`.** -/
theorem selectContinuation_rpt (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert
    x u) :
    ∀ m ∈ selectContinuation sel, RPt code sel.root (17 * (sel.root.content.n : ℤ) + 195) m.1 := by
  intro m hm
  unfold selectContinuation at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · unfold takeRest placed at hm
        obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
        exact stationRaw_rpt sel sel.role.column _ mv (List.mem_of_mem_drop hmv)
      · unfold laterStations at hm
        obtain ⟨col, -, hm⟩ := List.mem_flatMap.mp hm
        unfold placed at hm
        obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
        exact stationRaw_rpt sel col _ mv hmv
    · unfold placed at hm
      obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
      obtain ⟨cl, hcl, he⟩ := extra_cell sel.exit (selLen sel) hmv
      show RPt code _ _ (sel.role.frame.place mv.1)
      rw [he]; exact cellP_rpt sel cl hcl
  · unfold placed at hm
    obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
    obtain ⟨cl, hcl, he⟩ := return_cell sel.exit (selLen sel) hmv
    show RPt code _ _ (sel.role.frame.place mv.1)
    rw [he]; exact cellP_rpt sel cl hcl

/-- **The delivery prefix before the arm**: the SELECT continuation and the trunk before the FAN
are root-frame points at rows `≤ 17n+195`; the rest is the FAN. -/
theorem delivery_rpt (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3) :
    ∀ m ∈ delivery sel bay,
      RPt code sel.root (17 * (sel.root.content.n : ℤ) + 195) m.1 ∨ m ∈ fanMoves sel.root bay := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · exact Or.inl (selectContinuation_rpt sel m hm)
  · exact trunkMoves_rpt sel.anchored bay m hm

end Select

end
end Tile.Construction.Intake.DeliveryRootBox

#print axioms Tile.Construction.Intake.DeliveryRootBox.fanMoves_rpt
#print axioms Tile.Construction.Intake.DeliveryRootBox.delivery_rpt
