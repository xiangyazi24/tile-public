/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.DeliveryMoves
import Tile.Construction.Dispatch.Cube
import Tile.Construction.Select.Cube
import Tile.Construction.Arm.Geometry
import Tile.Construction.Intake.ProspectiveReceiver

/-! The SELECT continuation and every dispatch trunk piece stay in the
source block. The selected arm stays in the source or destination block.
These are static placement statements and require no future registration. -/
set_option autoImplicit false
namespace Tile.Construction.Intake.DeliveryPrefixCube
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Intake.DeliveryMoves
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)
open Tile.Construction.Progress.FiniteEnvelope (InCube)
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
variable {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

/-- List placement preserves a pointwise cube bound. -/
theorem placed_cube (f : NativeFrame) (ms : List StringMove) (owner : Position 2)
    (hc : ∀ m ∈ ms, InCube code owner (f.place m.1)) :
    ∀ m ∈ placed f ms, InCube code owner m.1 := by
  intro m hm
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
  exact hc a ha

/-- All native pieces of an anchored dispatch root have the source cube. -/
theorem pieceMoves_cube (P : SourcePiece)
    (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed P.root) :
    ∀ m ∈ pieceMoves P, InCube code P.root.word.sender m.1 := by
  apply placed_cube
  intro m hm
  cases P with
  | cbpStation root phase c trace => exact Tile.Construction.Dispatch.Cube.cbpStation_cube ha phase
                                      c trace hm
  | cbpExtra root phase exit key => exact Tile.Construction.Dispatch.Cube.cbpExtra_cube ha phase
                                      exit key hm
  | cbpReturn root phase exit key => exact Tile.Construction.Dispatch.Cube.cbpReturn_cube ha phase
                                      exit key hm
  | fupStation root pass c => exact Tile.Construction.Dispatch.Cube.fupStation_cube ha pass c hm
  | fupPrefix root pass => exact Tile.Construction.Dispatch.Cube.fupPrefix_cube ha pass hm
  | fupSegment root pass segment => exact Tile.Construction.Dispatch.Cube.fupSegment_cube ha pass
                                      segment hm
  | fupHead root pass => exact Tile.Construction.Dispatch.Cube.fupHead_cube ha pass hm
  | fanStation root c => exact Tile.Construction.Dispatch.Cube.fanStation_cube ha c hm
  | fanReset root live => exact Tile.Construction.Dispatch.Cube.fanReset_cube ha live hm
  | fanHead root live => exact Tile.Construction.Dispatch.Cube.fanHead_cube ha live hm
  | fanGate root live bay => exact Tile.Construction.Dispatch.Cube.fanGate_cube ha live bay hm

/-- Every CBP phase in the prescribed trunk lies in the source block. -/
theorem phaseMoves_cube (root : Root) (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code
    hcode hseed root)
    (phase : Fin (root.content.n+1)) :
    ∀ m ∈ phaseMoves root phase, InCube code root.word.sender m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
      exact pieceMoves_cube _ ha m hm
    · exact pieceMoves_cube _ ha m hm
  · exact pieceMoves_cube _ ha m hm

/-- All FUP parts in the trunk stay in the source block. -/
theorem fupMoves_cube (root : Root) (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode
    hseed root)
    (pass : Fin 9) : ∀ m ∈ fupMoves root pass, InCube code root.word.sender m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
        exact pieceMoves_cube _ ha m hm
      · exact pieceMoves_cube _ ha m hm
    · obtain ⟨segment,hs,hm⟩ := List.mem_flatMap.mp hm
      exact pieceMoves_cube _ ha m hm
  · exact pieceMoves_cube _ ha m hm

/-- FAN stations, reset, the truncated head and the gate stay in the source block. -/
theorem fanMoves_cube (root : Root) (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode
    hseed root)
    (bay : Fin 3) : ∀ m ∈ fanMoves root bay, InCube code root.word.sender m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
        exact pieceMoves_cube _ ha m hm
      · exact pieceMoves_cube _ ha m hm
    · exact pieceMoves_cube _ ha m (List.mem_of_mem_take hm)
  · exact pieceMoves_cube _ ha m hm

theorem trunkMoves_source_cube (root : Root)
    (ha : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode hseed root) (bay : Fin 3) :
    ∀ m ∈ trunkMoves root bay, InCube code root.word.sender m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨phase,hp,hm⟩ := List.mem_flatMap.mp hm
      exact phaseMoves_cube root ha phase m hm
    · obtain ⟨pass,hp,hm⟩ := List.mem_flatMap.mp hm
      exact fupMoves_cube root ha pass m hm
  · exact fanMoves_cube root ha bay m hm

/-- A whole even SELECT station has the same bound as its individual roles. -/
theorem stationRaw_cube (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (column : Fin sel.role.word.bits.length) (row : Tile.Construction.Select.Select.Row) :
    ∀ m ∈ stationRaw sel.role.side sel.role.odd sel.role.word.bits.length column.val row,
      InCube code sel.root.word.sender (sel.role.frame.place m.1) := by
  intro m hm
  have hlen : sel.role.word.bits.length=Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length+2 := by
    rw [sel.word_eq]; exact Tile.Construction.Select.Cube.selectWord_length sel.context
  have hcol : column.val<Tile.Construction.Model.PayloadScale.r5C code.tiles.length+2 :=
      lt_of_lt_of_eq column.isLt hlen
  obtain ⟨slot,hslot,rfl⟩ := List.mem_map.mp hm
  obtain ⟨x0,x1,y0,y1,z0,z1⟩ := Tile.Construction.Select.Cube.even_slot_box _ _ sel.even _ _ hslot
  have hs : sel.root.word.sender=sel.context.receiver := sel.root_sender.trans sel.receiver_eq.symm
  rw [sel.frame_eq,Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ column.isLt,hs]
  apply Tile.Construction.Select.Cube.select_point_cube
  · simp only [Position.translate_apply,Matrix.cons_val_zero]; omega
  · simp only [Position.translate_apply,Matrix.cons_val_one,Matrix.cons_val_zero]; omega
  · simp only [Position.translate_apply,Matrix.cons_val_two,Matrix.tail_cons,
      Matrix.head_cons]; omega

/-- The extra and return use the installed universal SELECT-return cube
producer on a synthetic indexed role, without an actual occurrence. -/
theorem return_cube (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (extra : Bool) :
    ∀ m ∈ (if extra then sel.exit.extraMoves else sel.exit.returnMoves),
      InCube code sel.root.word.sender (sel.role.frame.place m.1) := by
  intro m hm
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  let r : SelectReturnRole := ⟨sel.role.word,sel.role.side,sel.role.odd,sel.role.frame,
    sel.role.frame_eq,sel.exit,extra,i⟩
  have hc := Tile.Construction.Select.Cube.selectReturnCube r
    ⟨sel.context,sel.word_eq,sel.side_eq,sel.even,sel.frame_eq⟩
  change InCube code sel.role.word.sender (sel.role.frame.place
      ((if extra then sel.exit.extraMoves else sel.exit.returnMoves).get i).1) at hc
  rw [hi] at hc
  have hs : sel.role.word.sender=sel.root.word.sender := by
    rw [sel.word_eq,sel.root_sender]; exact sel.receiver_eq
  rw [hs] at hc
  exact hc

theorem selectContinuation_source_cube
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    ∀ m ∈ selectContinuation sel, InCube code sel.root.word.sender m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · apply placed_cube _ _ _ (fun a ha => stationRaw_cube sel sel.role.column sel.role.trace.row
          a
          (List.mem_of_mem_drop ha)) m hm
      · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
        exact placed_cube _ _ _ (stationRaw_cube sel c (Tile.Construction.Select.Tail.colTrace
            sel.exit c.val c.isLt).row) m hm
    · exact placed_cube _ _ _ (return_cube sel true) m hm
  · exact placed_cube _ _ _ (return_cube sel false) m hm

theorem delivery_source_cube (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x
    u) (bay : Fin 3) :
    ∀ m ∈ delivery sel bay, InCube code sel.root.word.sender m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hs | ht
  · exact selectContinuation_source_cube sel m hs
  · exact trunkMoves_source_cube sel.root sel.anchored bay m ht

/-- The exact delivery prefix stays in the source and destination blocks. -/
theorem pre_cube (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3)
    (fork : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) :
    ∀ m ∈ delivery sel bay ++ Tile.Construction.Arm.Passes.armMoves sel.root bay fork,
      InCube code sel.root.word.sender m.1 ∨
        InCube code (Tile.Construction.Model.ServiceInstallLayout.destination
            (Tile.Construction.Intake.ProspectiveReceiver.edge sel bay)) m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hd | ha
  · exact Or.inl (delivery_source_cube sel bay m hd)
  · exact Tile.Construction.Arm.Geometry.armMoves_cube sel.anchored sel.canonical bay fork m ha

#print axioms delivery_source_cube
#print axioms pre_cube
end
end Tile.Construction.Intake.DeliveryPrefixCube
