/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Arm.Parents
import Tile.Construction.Passes.Lift.CopyConsistent
import Tile.Construction.Passes.Delay.DepositRepairInternal
import Tile.Construction.Passes.Delay.PrefixIndexed
import Tile.Construction.Passes.Delay.Positions
import Tile.Construction.Passes.Delay.Driver

/-! Position uniqueness for the actual repaired DELAY new piece and the
complete original station row. Full source tiles/renderers are retained.
This module supplies no station/end or new/tail separation premise or claim.
the source analysis supplied the repaired-new construction; station geometry reuses the
checked structural source templates for arbitrary actual Engine controls.
-/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.PiecesConsistent

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos)
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Passes.Delay.DepositRepairStock
noncomputable section

/-- The repaired new path has distinct source points for its actual
produced deposit Params; its full fresh tiles, including F1, are untouched. -/
theorem repairedNew_positions_nodup (run : DelayRun)
    (h : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (j : Fin 4) :
    (((SourcePiece.delayNew run h).moves j).map Prod.fst).Nodup := by
  let a : Params := depositParams run h
  have hpoints : (newPoints a).Nodup :=
    (Tile.Construction.Passes.Delay.DepositRepairInternal.producer_newPoints_nodup a).of_cons
  have hpositions :
      ((List.finRange (newPoints a).length).map
        (fun i => Position.translate
          (columnOrigin run.word.bits.length (run.word.bits.length-1))
          (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
            (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a)
                i)))).Nodup := by
    apply List.Nodup.map _ (List.nodup_finRange _)
    intro i k he
    apply Fin.ext
    have he' :
        Tile.Construction.Passes.Delay.StageGeometry.pointPosition
          (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) i) =
        Tile.Construction.Passes.Delay.StageGeometry.pointPosition
          (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) k) :=
      Position.translate_injective _ he
    have hp := Tile.Construction.Passes.Delay.PrefixIndexed.pointPosition_injective he'
    exact (hpoints.getElem_inj_iff).mp hp
  simp only [SourcePiece.moves,List.map_map,Function.comp_def]
  change ((List.finRange (newPoints a).length).map
    (fun i => Position.translate
      (columnOrigin run.word.bits.length (run.word.bits.length-1))
      (Tile.Construction.Passes.Delay.StageGeometry.pointPosition
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point (newPoints a) i)))).Nodup
  exact hpositions

/-- Native placement changes no source multiplicity and no tile value. -/
theorem repairedNew_placed_positions_nodup (run : DelayRun)
    (h : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (f : NativeFrame) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.delayNew run h).moves f.turn)).map Prod.fst).Nodup :=
  Tile.Construction.Passes.Lift.CopyConsistent.placed_positions_nodup f _
    (repairedNew_positions_nodup run h f.turn)

/-- Only the two slab boundaries can meet. The right fork is the missing
left parent cell; every other right boundary has z>=6 and left has z<=2. -/
private theorem native_station_columns_disjoint
    (mu : Tile.Construction.Passes.Delay.Control.Mode)
        (p : Tile.Construction.Passes.Delay.Control.Parity)
    (s t : Tile.Construction.Passes.Delay.Control.DState) (b c : Bool)
    (a z : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (ha : a ∈ Tile.Construction.Passes.Delay.Station.stationPiece mu p s b)
    (hz : z ∈ Tile.Construction.Passes.Delay.Station.stationPiece mu p t c)
    (i j : Nat) (hij : i < j) :
    Position.translate (pos (32*(i:Int)) 0 0) a.1 ≠
      Position.translate (pos (32*(j:Int)) 0 0) z.1 := by
  have hga := Tile.Construction.Passes.Delay.Driver.localMoves_geometry mu p s b a ha
  have hgz := Tile.Construction.Passes.Delay.Driver.localMoves_geometry mu p t c z hz
  obtain ⟨hax0,hax1,hal,har⟩ := hga
  obtain ⟨hzx0,hzx1,hzl,hzr⟩ := hgz
  intro he
  have hx := congrFun he (0 : Fin 3)
  have hy := congrFun he (1 : Fin 3)
  have hzz := congrFun he (2 : Fin 3)
  simp [Position.translate_apply,pos] at hx hy hzz
  have hij' : (i:Int) < j := by exact_mod_cast hij
  have hright : a.1 0 = 31 := by omega
  have hleft : z.1 0 = -1 := by omega
  obtain ⟨hzlow,hznot⟩ := hzl hleft
  rcases har hright with hend | hhigh
  · apply hznot
    have hay := congrFun hend (1 : Fin 3)
    have haz := congrFun hend (2 : Fin 3)
    funext d
    fin_cases d <;> simp [pos] at hay haz ⊢ <;> omega
  · omega

/-- Every actual station has distinct source positions, with its real
stateAt, input symbol, original column origin and installed renderer. -/
theorem station_positions_nodup (run : DelayRun)
    (c : Fin run.word.bits.length) (turn : Fin 4) :
    (((SourcePiece.delayStation run c).moves turn).map Prod.fst).Nodup := by
  have h := Tile.Construction.Passes.Delay.Positions.localMoves_positions_nodup run.mode run.parity
    (Engine.stateAt (.delay run.initial) run.word.bits c.val) (run.word.bits[c.val]'c.isLt)
  have hs := h.map (Position.translate_injective (columnOrigin run.word.bits.length c.val))
  simpa only [SourcePiece.moves,Tile.Construction.Passes.Delay.Driver.localMoves,
    List.map_map,Function.comp_def] using hs

/-- Distinct original columns never share a station site. -/
theorem station_positions_disjoint (run : DelayRun)
    (c d : Fin run.word.bits.length) (hcd : c ≠ d) (turn : Fin 4) :
    List.Disjoint (((SourcePiece.delayStation run c).moves turn).map Prod.fst)
      (((SourcePiece.delayStation run d).moves turn).map Prod.fst) := by
  intro q hqc hqd
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hqc hqd
  obtain ⟨a,ha,haq⟩ := List.mem_map.mp hqc
  obtain ⟨z,hz,hzq⟩ := List.mem_map.mp hqd
  have he := haq.trans hzq.symm
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt,
    Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ d.isLt] at he
  rcases lt_or_gt_of_ne (show c.val ≠ d.val from fun h => hcd (Fin.ext h)) with hlt | hgt
  · exact native_station_columns_disjoint run.mode run.parity _ _ _ _ a z ha hz
      c.val d.val hlt he
  · exact native_station_columns_disjoint run.mode run.parity _ _ _ _ z a hz ha
      d.val c.val hgt he.symm

/-- Every original station in the generation, in source order, has a
unique site. No word header, continuation key or disjointness premise. -/
theorem stations_positions_nodup (run : DelayRun) (turn : Fin 4) :
    (((List.finRange run.word.bits.length).flatMap fun c =>
      (SourcePiece.delayStation run c).moves turn).map Prod.fst).Nodup := by
  rw [List.map_flatMap,List.nodup_flatMap]
  refine ⟨fun c hc => station_positions_nodup run c turn,?_⟩
  exact (List.nodup_finRange _).pairwise_of_forall_ne
    (fun c hc d hd hcd => station_positions_disjoint run c d hcd turn)

/-- The same complete generation station row in its actual native frame. -/
theorem stations_placed_positions_nodup (run : DelayRun) (f : NativeFrame) :
    (((List.finRange run.word.bits.length).flatMap fun c =>
      Tile.Construction.Intake.DeliveryMoves.placed f ((SourcePiece.delayStation run c).moves
          f.turn)).map
        Prod.fst).Nodup := by
  have h := Tile.Construction.Passes.Lift.CopyConsistent.placed_positions_nodup f _
    (stations_positions_nodup run f.turn)
  simpa only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_flatMap,List.map_map,
      Function.comp_def] using h

end
end Tile.Construction.Passes.Delay.PiecesConsistent

#check @Tile.Construction.Passes.Delay.PiecesConsistent.repairedNew_placed_positions_nodup
#print axioms Tile.Construction.Passes.Delay.PiecesConsistent.repairedNew_placed_positions_nodup
#check @Tile.Construction.Passes.Delay.PiecesConsistent.stations_placed_positions_nodup
#print axioms Tile.Construction.Passes.Delay.PiecesConsistent.stations_placed_positions_nodup
