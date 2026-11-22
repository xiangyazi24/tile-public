/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Fup.Consistent
import Tile.Construction.Passes.Fan.Level
import Tile.Construction.Passes.Fan.SegmentTranslation
import Tile.Construction.Intake.DeliveryPrefixParents

/-! Exact original FAN source projection onto the existing checked FAN grid.
All physical tiles, the actual reset and the bay-specific head/gate are retained. -/
set_option autoImplicit false
namespace Tile.Construction.Passes.Fan.Consistent
open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)
open Tile.Construction.Intake.DeliveryMoves Tile.Construction.Select.ContinuationConsistent
open Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Passes.Fan.Level
noncomputable section

/-- The original FAN full-tile source list toward its actual bay. -/
def sourceRow (root : Root) (bay : Fin 3) : List StringMove :=
  ((List.finRange root.fanWord.bits.length).flatMap fun c =>
    (Dispatch.SourcePiece.fanStation root c).moves) ++
  Dispatch.fanReset root.side root.fanParity root.fanWord.bits.length ++
  (Dispatch.fanHead root.side root.fanParity).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat
      bay+1) ++
  (Dispatch.SourcePiece.fanGate root (Tile.Construction.Transport.BayWord.fanFinalState_done root)
      bay).moves

/-- Actual FAN placement, without a caller-supplied final-state premise. -/
theorem fanMoves_eq (root : Root) (bay : Fin 3) :
    Tile.Construction.Intake.DeliveryMoves.fanMoves root bay =
        placed root.fanFrame (sourceRow root bay) := by
  simp only [Tile.Construction.Intake.DeliveryMoves.fanMoves,sourceRow,pieceMoves,
      Dispatch.SourcePiece.frame,
    Dispatch.SourcePiece.moves,placed,List.map_append,List.map_flatMap,List.map_take]

/-- The actual FAN reads the unchanged final FUP word. -/
theorem fanWord_bits (root : Root) (j : Fin 9) : root.fanWord.bits = (root.fupWord j).bits := rfl

theorem fanWord_pos (root : Root) : 0 < root.fanWord.bits.length := by
  change 0 < (true :: _).length
  simp

/-- Read bit and original control-state class, padded only outside the word. -/
def fanBeta (root : Root) (a : Nat) : Bits :=
  if h : a < root.fanWord.bits.length then
    (root.fanWord.bits[a]'h,false,stateClass (root.fanStateAt a)) else (false,false,0)

theorem fanBeta_dom (root : Root) (bay : Fin 3) :
    ∀ a, fanBeta root a ∈ (fanLevel root.fanParity bay).dom := by
  intro a
  by_cases h : a < root.fanWord.bits.length
  · simp only [fanBeta,dif_pos h,fanLevel,fanDom]
    generalize root.fanWord.bits[a]'h = b
    generalize stateClass (root.fanStateAt a) = c
    cases b <;> fin_cases c <;> simp
  · simp [fanBeta,h,fanLevel,fanDom]

private theorem serial_pts (xs : List Pt) (pr : Pt)
    (incoming : Tile.Construction.Passes.Fan.Core.Label)
        (edge : Nat → Tile.Construction.Passes.Fan.Core.Label)
    (fp : Option (Direction 3 × Tile.Construction.Passes.Fan.Core.Label)) :
    pts (Tile.Construction.Passes.Fan.Route.serialPiece xs pr incoming edge fp) = xs := by
  apply List.ext_getElem
  · simp [pts,Tile.Construction.Passes.Fan.Route.serialPiece]
  · intro i hi hj
    simp [pts,Tile.Construction.Passes.Fan.Route.serialPiece,
        Tile.Construction.Passes.Fan.Route.point,Tile.Construction.Passes.Cbp.Level.toPt,
      Tile.Checker.TreeStock.pos]

private theorem translate_cells {K : Type} (xs : List
    (Tile.Checker.FiniteSingletonTrace.PhysicalMove 3 K)) (a : Nat) :
    cells (xs.map fun m =>
      (Position.translate (Tile.Checker.TreeStock.pos (32*(a:Int)) 0 0) m.1,m.2)) =
      (pts xs).map (· + X a) := by
  simp only [cells,pts,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro m _
  apply Prod.ext
  · simp [Tile.Construction.Passes.Lift.Lift1J.P3,Tile.Construction.Passes.Cbp.Level.toPt,
      Position.translate,Tile.Checker.TreeStock.pos,X,add_comm]
  · apply Prod.ext <;> simp [Tile.Construction.Passes.Lift.Lift1J.P3,
      Tile.Construction.Passes.Cbp.Level.toPt,Position.translate,Tile.Checker.TreeStock.pos,X]

private theorem tail_cells (p : Bool) (a : Nat) :
    pts (Tile.Construction.Passes.Fan.Route.tailPiece p (32*(a:Int)+31)) =
      (pts (Tile.Construction.Passes.Fan.Route.tailPiece p 31)).map (· + X a) := by
  simp only [Tile.Construction.Passes.Fan.Route.tailPiece,serial_pts]
  rw [show 32*(a:Int)+31 = 31+32*(a:Int) by omega,
      Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_shiftX]
  apply List.map_congr_left
  intro q _
  rcases q with ⟨x,y,z⟩
  simp [Tile.Construction.Passes.Fan.StructuralTranslate.shiftX,X]

private theorem segment_cells (p : Bool) (first : Bool) (a : Nat) :
    pts (Tile.Construction.Passes.Fan.Route.segmentPiece p first (a+1)) =
      (pts (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1)).map (· + X a) := by
  rw [Tile.Construction.Passes.Fan.SegmentTranslation.segment_piece_shift]
  have hv : Tile.Checker.TreeStock.pos (Tile.Construction.Passes.Fan.Route.routeColumn (a+1)-31) 0
      0 =
      Tile.Checker.TreeStock.pos (32*(a:Int)) 0 0 := by
    congr 1
    simp [Tile.Construction.Passes.Fan.Route.routeColumn]
    omega
  simp only [Tile.Checker.FiniteSingletonTrace.translateMove,hv]
  exact translate_cells _ a

private theorem reset_cells (side : Fin 4) (p : Bool) (L : Nat) (hL : 0 < L) :
    cells (Dispatch.fanReset side p L) =
      (pts (Dispatch.fanReset 0 p 1)).map (· + X (L-1)) ++
      fam (List.range (L-1)).reverse (fun _ => pts (Tile.Construction.Passes.Fan.Route.segmentPiece
          p false 1)) := by
  cases L with
  | zero => omega
  | succ m =>
    have hm : (List.range m).reverse.flatMap (fun i =>
        pts (Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (i+1=m+1)) (i+1))) =
        fam (List.range m).reverse (fun _ => pts (Tile.Construction.Passes.Fan.Route.segmentPiece p
            false 1)) := by
      unfold fam
      apply Tile.Construction.Intake.DeliveryPrefixParents.flatMap_congr_mem
      intro i hi
      have hi' : i < m := List.mem_range.mp (List.mem_reverse.mp hi)
      have hn : i+1 ≠ m+1 := by omega
      simp only [hn,decide_false]
      exact segment_cells p false i
    have hbase : pts (Dispatch.fanReset 0 p 1) =
        (pts (Tile.Construction.Passes.Fan.Route.tailPiece p 31) ++ [(31,8,5)]) ++
        pts (Tile.Construction.Passes.Fan.Route.segmentPiece p true 1) := by
      simp only [Dispatch.fanReset,pts,List.map_map,Function.comp_def,List.map_append,
        List.map_flatMap,List.map_singleton,List.range_one,List.reverse_singleton,
        List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rfl
    conv_lhs => simp only [Dispatch.fanReset,cells,List.map_map,Function.comp_def,List.map_append,
      List.map_flatMap,List.map_singleton,Nat.add_sub_cancel_right,Nat.sub_zero,
      List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.flatMap_cons,decide_true]
    change (pts (Tile.Construction.Passes.Fan.Route.tailPiece p (32*(m:Int)+31)) ++
      [(32*(m:Int)+31,8,5)]) ++
      (pts (Tile.Construction.Passes.Fan.Route.segmentPiece p true (m+1)) ++
        (List.range m).reverse.flatMap (fun i =>
          pts (Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (i+1=m+1)) (i+1)))) = _
    rw [tail_cells,segment_cells,hm,hbase]
    simp only [List.map_append,List.map_singleton,List.append_assoc]
    have hf : ((32*(m:Int)+31,8,5):Pt) = ((31,8,5):Pt)+X m := by
      simp [X,add_comm]
    rw [hf]
    simp only [Nat.add_sub_cancel_right]

private theorem finRange_flatMap {K : Type} : ∀ (L : Nat) (F : Nat → List K),
    (List.finRange L).flatMap (fun i => F i.val) = (List.range L).flatMap F
  | 0, F => by simp
  | L+1, F => by
    rw [List.finRange_succ,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_cons,
      List.flatMap_map,List.flatMap_map]
    exact congrArg (F 0 ++ ·) (finRange_flatMap L (fun k => F (k+1)))

/-- Exact FAN source-position projection including the actual bay head and gate. -/
theorem sourceRow_cells (root : Root) (bay : Fin 3) :
    cells (sourceRow root bay) = (fanLevel root.fanParity bay).cells
      (fanBeta root) root.fanWord.bits.length := by
  have hs (c : Fin root.fanWord.bits.length) :
      cells (Dispatch.SourcePiece.fanStation root c).moves =
      ((fanLevel root.fanParity bay).S (fanBeta root c.val)).map (· + X c.val) := by
    have ho : stationOrigin (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity)
        root.fanWord.bits.length c.val = Tile.Checker.TreeStock.pos (32*(c.val:Int)) 0 0 :=
      Tile.Construction.Passes.Fup.Links.stationOrigin_pos rfl c.isLt
    have hc := translate_cells (Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity
      (root.fanStateAt c.val) (root.fanWord.bits[c.val]'c.isLt)) c.val
    have hx : cells (Dispatch.SourcePiece.fanStation root c).moves =
        (pts (Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity
            (root.fanStateAt c.val)
          (root.fanWord.bits[c.val]'c.isLt))).map (· + X c.val) := by
      simpa only [Dispatch.SourcePiece.moves,ho,cells,List.map_map,Function.comp_def] using hc
    rw [hx,stationPts_class]
    simp only [fanLevel,fanBeta,dif_pos c.isLt]
  have hh : cells ((Dispatch.fanHead root.side root.fanParity).take
      (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay+1)) =
      pts ((Dispatch.fanHead 0 root.fanParity).take
          (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay+1)) := by
    simp only [cells,pts,Dispatch.fanHead,List.map_take,List.map_map,Function.comp_def]
    rfl
  simp only [sourceRow,cells,List.map_append,List.map_flatMap]
  change (List.finRange root.fanWord.bits.length).flatMap (fun c =>
      cells (Dispatch.SourcePiece.fanStation root c).moves) ++
    cells (Dispatch.fanReset root.side root.fanParity root.fanWord.bits.length) ++
    cells ((Dispatch.fanHead root.side root.fanParity).take
        (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay+1)) ++
    cells (Dispatch.SourcePiece.fanGate root (Tile.Construction.Transport.BayWord.fanFinalState_done
        root) bay).moves = _
  simp_rw [hs]
  rw [reset_cells root.side root.fanParity _ (fanWord_pos root),hh,
    finRange_flatMap root.fanWord.bits.length
      (fun a => ((fanLevel root.fanParity bay).S (fanBeta root a)).map (· + X a))]
  simp only [LevelData.cells,fanLevel,fam,Dispatch.SourcePiece.moves,cells,List.map_singleton,
      List.append_assoc]
  rfl

end
#check @sourceRow
#print axioms sourceRow
#check @fanMoves_eq
#print axioms fanMoves_eq
#check @fanWord_bits
#print axioms fanWord_bits
#check @fanWord_pos
#print axioms fanWord_pos
#check @fanBeta
#print axioms fanBeta
#check @fanBeta_dom
#print axioms fanBeta_dom
#check @sourceRow_cells
#print axioms sourceRow_cells
end Tile.Construction.Passes.Fan.Consistent
