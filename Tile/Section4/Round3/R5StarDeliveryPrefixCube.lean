/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarDeliveryMoves
import Tile.Section4.Round3.R5StarDispatchCube
import Tile.Section4.Round3.R5StarSelectCube
import Tile.Section4.Round3.R5StarArmGeometry
import Tile.Section4.Round3.R5StarProspectiveReceiver

/-! The SELECT continuation and every dispatch trunk piece stay in the
source block. The selected arm stays in the source or destination block.
These are static placement statements and require no future registration. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarDeliveryPrefixCube
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarDeliveryMoves
open R5StarOutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)
open R5StarOutgoingSource.Dispatch (Root SourcePiece)
open R5StarFiniteEnvelope (InCube)
noncomputable section
attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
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
    (ha : R5StarDispatchAnchor.AnchoredRoot code hcode hseed P.root) :
    ∀ m ∈ pieceMoves P, InCube code P.root.word.sender m.1 := by
  apply placed_cube
  intro m hm
  cases P with
  | cbpStation root phase c trace => exact R5StarDispatchCube.cbpStation_cube ha phase c trace hm
  | cbpExtra root phase exit key => exact R5StarDispatchCube.cbpExtra_cube ha phase exit key hm
  | cbpReturn root phase exit key => exact R5StarDispatchCube.cbpReturn_cube ha phase exit key hm
  | fupStation root pass c => exact R5StarDispatchCube.fupStation_cube ha pass c hm
  | fupPrefix root pass => exact R5StarDispatchCube.fupPrefix_cube ha pass hm
  | fupSegment root pass segment => exact R5StarDispatchCube.fupSegment_cube ha pass segment hm
  | fupHead root pass => exact R5StarDispatchCube.fupHead_cube ha pass hm
  | fanStation root c => exact R5StarDispatchCube.fanStation_cube ha c hm
  | fanReset root live => exact R5StarDispatchCube.fanReset_cube ha live hm
  | fanHead root live => exact R5StarDispatchCube.fanHead_cube ha live hm
  | fanGate root live bay => exact R5StarDispatchCube.fanGate_cube ha live bay hm

/-- Every CBP phase in the prescribed trunk lies in the source block. -/
theorem phaseMoves_cube (root : Root) (ha : R5StarDispatchAnchor.AnchoredRoot code hcode hseed root)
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
theorem fupMoves_cube (root : Root) (ha : R5StarDispatchAnchor.AnchoredRoot code hcode hseed root)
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
theorem fanMoves_cube (root : Root) (ha : R5StarDispatchAnchor.AnchoredRoot code hcode hseed root)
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
    (ha : R5StarDispatchAnchor.AnchoredRoot code hcode hseed root) (bay : Fin 3) :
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
theorem stationRaw_cube (sel : R5StarSourceSelection.SourceSelection cert x u)
    (column : Fin sel.role.word.bits.length) (row : PassDriverSelect.Row) :
    ∀ m ∈ stationRaw sel.role.side sel.role.odd sel.role.word.bits.length column.val row,
      InCube code sel.root.word.sender (sel.role.frame.place m.1) := by
  intro m hm
  have hlen : sel.role.word.bits.length=R5PayloadScale.r5C code.tiles.length+2 := by
    rw [sel.word_eq]; exact R5StarSelectCube.selectWord_length sel.context
  have hcol : column.val<R5PayloadScale.r5C code.tiles.length+2 := lt_of_lt_of_eq column.isLt hlen
  obtain ⟨slot,hslot,rfl⟩ := List.mem_map.mp hm
  obtain ⟨x0,x1,y0,y1,z0,z1⟩ := R5StarSelectCube.even_slot_box _ _ sel.even _ _ hslot
  have hs : sel.root.word.sender=sel.context.receiver := sel.root_sender.trans sel.receiver_eq.symm
  rw [sel.frame_eq,R5StarTakeAddress.cbpStationOrigin_eq _ _ _ _ column.isLt,hs]
  apply R5StarSelectCube.select_point_cube
  · simp only [Position.translate_apply,Matrix.cons_val_zero]; omega
  · simp only [Position.translate_apply,Matrix.cons_val_one,Matrix.cons_val_zero]; omega
  · simp only [Position.translate_apply,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]; omega

/-- The extra and return use the installed universal SELECT-return cube
producer on a synthetic indexed role, without an actual occurrence. -/
theorem return_cube (sel : R5StarSourceSelection.SourceSelection cert x u) (extra : Bool) :
    ∀ m ∈ (if extra then sel.exit.extraMoves else sel.exit.returnMoves),
      InCube code sel.root.word.sender (sel.role.frame.place m.1) := by
  intro m hm
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  let r : SelectReturnRole := ⟨sel.role.word,sel.role.side,sel.role.odd,sel.role.frame,
    sel.role.frame_eq,sel.exit,extra,i⟩
  have hc := R5StarSelectCube.selectReturnCube r
    ⟨sel.context,sel.word_eq,sel.side_eq,sel.even,sel.frame_eq⟩
  change InCube code sel.role.word.sender (sel.role.frame.place ((if extra then sel.exit.extraMoves else sel.exit.returnMoves).get i).1) at hc
  rw [hi] at hc
  have hs : sel.role.word.sender=sel.root.word.sender := by
    rw [sel.word_eq,sel.root_sender]; exact sel.receiver_eq
  rw [hs] at hc
  exact hc

theorem selectContinuation_source_cube (sel : R5StarSourceSelection.SourceSelection cert x u) :
    ∀ m ∈ selectContinuation sel, InCube code sel.root.word.sender m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · apply placed_cube _ _ _ (fun a ha => stationRaw_cube sel sel.role.column sel.role.trace.row a
          (List.mem_of_mem_drop ha)) m hm
      · obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hm
        exact placed_cube _ _ _ (stationRaw_cube sel c (R5StarSelectTail.colTrace sel.exit c.val c.isLt).row) m hm
    · exact placed_cube _ _ _ (return_cube sel true) m hm
  · exact placed_cube _ _ _ (return_cube sel false) m hm

theorem delivery_source_cube (sel : R5StarSourceSelection.SourceSelection cert x u) (bay : Fin 3) :
    ∀ m ∈ delivery sel bay, InCube code sel.root.word.sender m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hs | ht
  · exact selectContinuation_source_cube sel m hs
  · exact trunkMoves_source_cube sel.root sel.anchored bay m ht

/-- The exact delivery prefix stays in the source and destination blocks. -/
theorem pre_cube (sel : R5StarSourceSelection.SourceSelection cert x u) (bay : Fin 3)
    (fork : R5StarOutgoingSource.EntryRef) :
    ∀ m ∈ delivery sel bay ++ R5StarArmPasses.armMoves sel.root bay fork,
      InCube code sel.root.word.sender m.1 ∨
        InCube code (R5ServiceInstallLayout.destination (R5StarProspectiveReceiver.edge sel bay)) m.1 := by
  intro m hm
  rcases List.mem_append.mp hm with hd | ha
  · exact Or.inl (delivery_source_cube sel bay m hd)
  · exact R5StarArmGeometry.armMoves_cube sel.anchored sel.canonical bay fork m ha

#print axioms delivery_source_cube
#print axioms pre_cube
end
end Tile.Section4.Round3.R5StarDeliveryPrefixCube
