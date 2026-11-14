/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarSelectContinuationConsistent
import Tile.Section4.Round3.R5StarFupLinks
import Tile.Section4.Round3.R5StarFupLevel

/-! Intrinsic geometry of each original FUP pass.  The actual source tiles and
source order are retained; only their positions are projected to the existing
checked FUP grid level. No FAN or whole-trunk assembly is introduced. -/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarFupConsistent
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Section4.U4
open R5StarOutgoingSource
open R5StarOutgoingSource.Dispatch (Root SourcePiece)
open R5StarDeliveryMoves R5StarSelectContinuationConsistent
open R5StarGridNodup R5StarFupLevel
noncomputable section

/-- The original full source row, retaining each physical String tile. -/
def sourceRow (root : Root) (pass : Fin 9) : List StringMove :=
  ((List.finRange (root.fupWord pass).bits.length).flatMap fun c =>
    (Dispatch.SourcePiece.fupStation root pass c).moves) ++
  (Dispatch.SourcePiece.fupPrefix root pass).moves ++
  ((List.finRange (root.fupWord pass).bits.length).flatMap fun s =>
    (Dispatch.SourcePiece.fupSegment root pass s).moves) ++
  (Dispatch.SourcePiece.fupHead root pass).moves

/-- Every original pass uses the same installed word bits. -/
theorem fupWord_bits (root : Root) (pass : Fin 9) :
    (root.fupWord pass).bits = root.rawPhaseWord (root.content.n+1) := rfl

/-- The original FUP word is nonempty. -/
theorem fupWord_pos (root : Root) (pass : Fin 9) : 0 < (root.fupWord pass).bits.length := by
  change 0 < (true :: _).length
  simp

/-- The exact original placed full-tile list, not a reference schedule. -/
theorem fupMoves_eq (root : Root) (pass : Fin 9) :
    R5StarDeliveryMoves.fupMoves root pass = placed (root.fupFrame pass) (sourceRow root pass) := by
  simp only [R5StarDeliveryMoves.fupMoves,pieceMoves,Dispatch.SourcePiece.frame,sourceRow,
    placed,List.map_append,List.map_flatMap]

/-- Actual input bits with the fixed grid's padding outside the word domain. -/
def fupBeta (root : Root) (pass : Fin 9) (a : Nat) : Bits :=
  ((root.fupWord pass).bits.getD a false,false,0)

theorem fupBeta_dom (root : Root) (pass : Fin 9) :
    ∀ a, fupBeta root pass a ∈ (fupLevel pass (root.fupParity pass)).dom := by
  intro a
  simp only [fupBeta,fupLevel,fupDom]
  cases (root.fupWord pass).bits.getD a false <;> simp

private theorem entries_cells (side : Fin 4) (a : Nat)
    (es : List PassDriverFUPPieceGenerated.Entry) :
    cells (Dispatch.fupMoves side (Tile.Checker.TreeStock.pos (32*(a:Int)) 0 0) es) =
      (entryPts es).map (· + X a) := by
  simp only [cells,Dispatch.fupMoves,entryPts,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro e _
  apply Prod.ext
  · simp [R5Lift1J.P3,R5StarCbpLevel.toPt,Position.translate,Tile.Checker.TreeStock.pos,X,add_comm]
  · apply Prod.ext <;>
      simp [R5Lift1J.P3,R5StarCbpLevel.toPt,Position.translate,Tile.Checker.TreeStock.pos,X]

private theorem finRange_flatMap {K : Type} : ∀ (L : Nat) (F : Nat → List K),
    (List.finRange L).flatMap (fun i => F i.val) = (List.range L).flatMap F
  | 0, F => by simp
  | L+1, F => by
    rw [List.finRange_succ,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_cons,
      List.flatMap_map,List.flatMap_map]
    exact congrArg (F 0 ++ ·) (finRange_flatMap L (fun k => F (k+1)))

private theorem reverse_family (A : List Pt) : ∀ m : Nat,
    (List.range m).flatMap (fun s => A.map (· + X (m-1-s))) =
      fam (List.range m).reverse (fun _ => A)
  | 0 => by simp [fam]
  | m+1 => by
    conv_lhs => rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    have he : (fun s => A.map (· + X (m+1-1-(s+1)))) =
        (fun s => A.map (· + X (m-1-s))) := by
      funext s
      have he : m+1-1-(s+1) = m-1-s := by omega
      rw [he]
    rw [he,reverse_family A m]
    simp only [fam,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Nat.add_sub_cancel_right,Nat.sub_zero]

private theorem segments_cells (pass : Fin 9) (odd : Bool) (L : Nat) (hL : 0 < L) :
    (List.range L).flatMap (fun s =>
      (entryPts (PassDriverFupRouteTables.segTable pass odd (decide (s=0)))).map
        (· + X (L-1-s))) =
    (entryPts (PassDriverFupRouteTables.segTable pass odd true)).map (· + X (L-1)) ++
      fam (List.range (L-1)).reverse
        (fun _ => entryPts (PassDriverFupRouteTables.segTable pass odd false)) := by
  cases L with
  | zero => omega
  | succ m =>
    conv_lhs => rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    simp only [Nat.add_sub_cancel_right,Nat.sub_zero,decide_true]
    congr 1
    have he : (fun s =>
        (entryPts (PassDriverFupRouteTables.segTable pass odd (decide (s+1=0)))).map
          (· + X (m-(s+1)))) =
        (fun s => (entryPts (PassDriverFupRouteTables.segTable pass odd false)).map
          (· + X (m-1-s))) := by
      funext s
      simp only [Nat.add_one_ne_zero,decide_false]
      have he : m-(s+1) = m-1-s := by omega
      rw [he]
    rw [he]
    exact reverse_family _ m

/-- Exact source-position projection onto the existing checked FUP level. -/
theorem sourceRow_cells (root : Root) (pass : Fin 9) :
    cells (sourceRow root pass) = (fupLevel pass (root.fupParity pass)).cells
      (fupBeta root pass) (root.fupWord pass).bits.length := by
  let L := (root.fupWord pass).bits.length
  have hL : 0 < L := fupWord_pos root pass
  have hs (c : Fin L) :
      cells (Dispatch.SourcePiece.fupStation root pass c).moves =
      ((fupLevel pass (root.fupParity pass)).S (fupBeta root pass c.val)).map (· + X c.val) := by
    simp only [Dispatch.SourcePiece.moves]
    have ho : stationOrigin (PassDriverFupAll.fupDriver (root.fupParity pass))
        (root.fupWord pass).bits.length c.val =
        Tile.Checker.TreeStock.pos (32*(c.val:Int)) 0 0 :=
      R5StarFupLinks.fupStationOrigin (root.fupParity pass) c.isLt
    rw [ho,entries_cells]
    simp only [fupLevel,fupBeta,List.getD_eq_getElem _ _ c.isLt]
  have hp : cells (Dispatch.SourcePiece.fupPrefix root pass).moves =
      (entryPts (PassDriverFupRouteTables.prefixTable pass (root.fupParity pass))).map (· + X (L-1)) := by
    simp only [Dispatch.SourcePiece.moves]
    rw [R5StarFupLinks.columnOrigin_eq (by omega),entries_cells]
  have hr (s : Fin L) : cells (Dispatch.SourcePiece.fupSegment root pass s).moves =
      (entryPts (PassDriverFupRouteTables.segTable pass (root.fupParity pass)
        (decide (s.val=0)))).map (· + X (L-1-s.val)) := by
    simp only [Dispatch.SourcePiece.moves,R5StarFupLinks.routeOrigin,entries_cells]
    rfl
  have hh : cells (Dispatch.SourcePiece.fupHead root pass).moves =
      entryPts (PassDriverFupRouteTables.headTable pass (root.fupParity pass)) := by
    have he : (0 : Position 3) = Tile.Checker.TreeStock.pos (32*((0:Nat):Int)) 0 0 := by
      funext axis
      fin_cases axis <;> rfl
    simp only [Dispatch.SourcePiece.moves,he,entries_cells,X_zero,List.map_id',add_zero]
  simp only [sourceRow,cells,List.map_append,List.map_flatMap]
  change (List.finRange L).flatMap (fun c => cells (Dispatch.SourcePiece.fupStation root pass c).moves) ++
    cells (Dispatch.SourcePiece.fupPrefix root pass).moves ++
    (List.finRange L).flatMap (fun s => cells (Dispatch.SourcePiece.fupSegment root pass s).moves) ++
    cells (Dispatch.SourcePiece.fupHead root pass).moves = _
  simp_rw [hs,hr]
  rw [hp,hh,
    finRange_flatMap L (fun a => ((fupLevel pass (root.fupParity pass)).S (fupBeta root pass a)).map (· + X a)),
    finRange_flatMap L (fun s => (entryPts (PassDriverFupRouteTables.segTable pass
      (root.fupParity pass) (decide (s=0)))).map (· + X (L-1-s))),
    segments_cells pass (root.fupParity pass) L hL]
  simp only [LevelData.cells,fupLevel,fam,List.map_append,List.append_assoc]
  rfl

/-- Distinct positions in every original unplaced pass. -/
theorem sourceRow_positions_nodup (root : Root) (pass : Fin 9) :
    ((sourceRow root pass).map Prod.fst).Nodup := by
  have hc : (cells (sourceRow root pass)).Nodup := by
    rw [sourceRow_cells]
    exact LevelData.cells_nodup (fupLevel_ok pass (root.fupParity pass))
      (fupBeta_dom root pass) _
  have hp : (((sourceRow root pass).map Prod.fst).map R5Lift1J.P3).Nodup := by
    simpa only [cells,List.map_map,Function.comp_def] using hc
  exact hp.of_map

/-- Native-frame placement retains intrinsic uniqueness of the actual FUP pass. -/
theorem fupMoves_positions_nodup (root : Root) (pass : Fin 9) :
    ((R5StarDeliveryMoves.fupMoves root pass).map Prod.fst).Nodup := by
  rw [fupMoves_eq]
  exact R5StarLiftCopyConsistent.placed_positions_nodup _ _ (sourceRow_positions_nodup root pass)

/-- Intrinsic full-tile consistency of each actual pass, with no caller premise. -/
theorem fupMoves_siteConsistent (root : Root) (pass : Fin 9) :
    R5StarColoredOneStep.SiteConsistent (R5StarDeliveryMoves.fupMoves root pass) := by
  intro a ha b hb heq
  exact congrArg Prod.snd (List.inj_on_of_nodup_map (fupMoves_positions_nodup root pass) ha hb heq)
end
#check @sourceRow
#print axioms sourceRow
#check @fupWord_bits
#print axioms fupWord_bits
#check @fupWord_pos
#print axioms fupWord_pos
#check @fupMoves_eq
#print axioms fupMoves_eq
#check @fupBeta
#print axioms fupBeta
#check @fupBeta_dom
#print axioms fupBeta_dom
#check @sourceRow_cells
#print axioms sourceRow_cells
#check @sourceRow_positions_nodup
#print axioms sourceRow_positions_nodup
#check @fupMoves_positions_nodup
#print axioms fupMoves_positions_nodup
#check @fupMoves_siteConsistent
#print axioms fupMoves_siteConsistent
end Tile.Section4.Round3.R5StarFupConsistent
