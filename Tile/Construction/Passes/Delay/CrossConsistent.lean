/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Progress.ColoredOneStep
import Tile.Construction.Passes.Lift.PaintChain
import Tile.Construction.Passes.Driver
import Tile.Construction.Reset.Nodup
import Tile.Construction.Passes.Delay.StageJ
import Tile.Construction.Arm.Parents
import Tile.Construction.Passes.Delay.Cube
import Tile.Construction.Passes.Delay.StationParents
import Tile.Construction.Passes.Lift.CopyConsistent
import Tile.Construction.Passes.Out.OutgoingSource
import Tile.Construction.Passes.Delay.DepositRepairInternal
import Tile.Construction.Passes.Delay.ExitReceivers
import Tile.Construction.Passes.Delay.GateTerminal
import Tile.Construction.Passes.Delay.HeadGeometry
import Tile.Construction.Passes.Delay.IndexedRoute
import Tile.Construction.Passes.Delay.Driver
import Tile.Construction.Passes.Delay.Positions
import Tile.Construction.Passes.Delay.PrefixAdjacency
import Tile.Construction.Passes.Delay.PrefixReceivers
import Tile.Construction.Passes.Delay.RouteFacts
import Tile.Construction.Passes.Delay.SegmentReceivers
import Tile.Construction.Passes.Delay.StageGeometry
import Tile.Construction.Passes.Delay.TailForkReceivers
import Tile.Construction.Passes.Delay.SegmentGeometry
import Tile.Construction.Passes.Delay.StagePrefixContacts
import Tile.Construction.Passes.Delay.PiecesConsistent
import Tile.Construction.Passes.Delay.ReturnConsistent
import Tile.Construction.Passes.Delay.ReturnParents
import Tile.Construction.Passes.Delay.StageBoxes

/-! Source boundary facts for same-generation DELAY separation.
The actual right station boundary includes high guide cells; it is not
restricted to the decision fork. No repaired-prefix separation is assumed.
-/
set_option autoImplicit false
namespace Tile.Construction.Passes.Delay.CrossConsistent

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Station
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.SegmentGeometry

private theorem guide_right_slices :
    ∀ i : Fin 63,
      let a := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i
      a.1 = 31 → 6 ≤ a.2.1 ∧ 6 ≤ a.2.2 := by
  decide

/-- All high right-boundary cells belong to the actual interior guide.
The reader, native store, and native return lie at x≤7. -/
theorem station_right_slices (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ stationPiece mu p s b) (hx : q.1 0 = 31) :
    q.1 = pos 31 1 0 ∨ (6 ≤ q.1 1 ∧ 6 ≤ q.1 2) := by
  unfold stationPiece at hq
  rcases List.mem_append.mp hq with hpre | hfork
  · rcases List.mem_append.mp hpre with hn | hg
    · have hb := Tile.Construction.Passes.Delay.Driver.nativeStation_x_bounds mu p s b q hn
      omega
    · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hg
      subst q
      right
      exact guide_right_slices i hx
  · have he : q = (pos 31 1 0, forkTile mu p s b) := by simpa using hfork
    exact Or.inl (congrArg Prod.fst he)

private theorem first_segment_shape_slices :
    ∀ q ∈ segmentPositions true,
      q 0 < 31 ∨ (q 0 = 31 ∧ 8 ≤ q 1) ∨ (q 0 = 32 ∧ q 1 = 18) := by
  decide

/-- The actual highest return segment has only these rightmost slices.
Mode, parity, key and tiles are retained by segmentPiece_positions. -/
theorem first_segment_right_slices (mu : Mode) (p : Parity) (k : DKey)
    (q : Position 3)
    (hq : q ∈ (segmentPiece mu p k true 31 0).map Prod.fst) :
    q 0 < 31 ∨ (q 0 = 31 ∧ 8 ≤ q 1) ∨ (q 0 = 32 ∧ q 1 = 18) := by
  rw [segmentPiece_positions] at hq
  exact first_segment_shape_slices q hq

/-- The actual tail fork lies beyond every station slab except the last;
there its z=5 lies strictly below the guide and its y differs from the fork. -/
theorem station_tail_fork_ne (mu : Mode) (p : Parity) (s : DState) (b : Bool)
    (L c : Nat) (hc : c < L)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ stationPiece mu p s b) :
    Position.translate (pos (32*(c:Int)) 0 0) q.1 ≠
      pos (32*(L:Int)-1) 8 5 := by
  intro he
  have hg := Tile.Construction.Passes.Delay.Driver.localMoves_geometry mu p s b q hq
  have hx := congrFun he (0 : Fin 3)
  have hy := congrFun he (1 : Fin 3)
  have hz := congrFun he (2 : Fin 3)
  simp [Position.translate_apply,pos] at hx hy hz
  have hcl : (c:Int) < L := by exact_mod_cast hc
  have hright : q.1 0 = 31 := by omega
  rcases station_right_slices mu p s b q hq hright with hf | hh
  · have hfy := congrFun hf (1 : Fin 3)
    simp [pos] at hfy
    omega
  · omega

/-- Existing same-generation source separation extends to arbitrary
column indices by rectangle bounds; only neighboring slabs can meet. -/
theorem station_segment_positions_ne (p : Parity) (b w first : Bool)
    (c j : Nat) (q r : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b w)
    (hr : r ∈ segmentPositions first) :
    Position.translate (pos (32*(c:Int)) 0 0) q ≠
      Position.translate (pos (32*(j:Int)) 0 0) r := by
  intro he
  have hqbox := Tile.Construction.Passes.Delay.StageBoxes.station_rect p b w q hq
  have hrbox := Tile.Construction.Passes.Delay.StageBoxes.segment_rect first r hr
  have hx := congrFun he (0 : Fin 3)
  simp [Position.translate_apply,pos] at hx
  simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
    Tile.Construction.Passes.Delay.StageBoxes.stationRect,
    Tile.Construction.Passes.Delay.StageBoxes.segmentRect] at hqbox hrbox
  have hm : (c:Int)-(j:Int) = -1 ∨ (c:Int)-(j:Int) = 0 ∨
      (c:Int)-(j:Int) = 1 := by omega
  apply Tile.Construction.Passes.Delay.StageBoxes.station_same_segment_apart p b w first
    ((c:Int)-(j:Int)) hm q hq r hr
  funext d
  have hd := congrFun he d
  fin_cases d <;> simp [Position.translate_apply,pos] at hd ⊢ <;> omega

/-- Every original station column is separate from the actual reset head
at the left end; only the first slab can reach its rectangle. -/
theorem station_head_positions_ne (p : Parity) (b w : Bool)
    (c : Nat) (q r : Position 3)
    (hq : q ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b w)
    (hr : r ∈ Tile.Construction.Passes.Delay.StageGeometry.headGeom) :
    Position.translate (pos (32*(c:Int)) 0 0) q ≠ r := by
  intro he
  have hqbox := Tile.Construction.Passes.Delay.StageBoxes.station_rect p b w q hq
  have hrbox := Tile.Construction.Passes.Delay.StageBoxes.head_rect r hr
  have hx := congrFun he (0 : Fin 3)
  simp [Position.translate_apply,pos] at hx
  simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
    Tile.Construction.Passes.Delay.StageBoxes.stationRect,
    Tile.Construction.Passes.Delay.StageBoxes.headRect] at hqbox hrbox
  have hm : (c:Int) = 0 ∨ (c:Int) = 1 := by omega
  apply Tile.Construction.Passes.Delay.StageBoxes.station_same_head_apart p b w (c:Int) hm q hq r hr
  simpa only [mul_zero] using he

private theorem station_segment_moves_ne (mu : Mode) (p : Parity)
    (s : DState) (b : Bool) (k : DKey) (first : Bool) (c j : Nat)
    (q r : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ stationPiece mu p s b)
    (hr : r ∈ segmentPiece mu p k first (-1+32*((j+1:Nat):Int)) 0) :
    Position.translate (pos (32*(c:Int)) 0 0) q.1 ≠ r.1 := by
  rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift] at hr
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hr
  subst r
  have hqp : q.1 ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b (delta s b).1 := by
    rw [← Tile.Construction.Passes.Delay.Positions.localMoves_positions mu p s b]
    exact List.mem_map_of_mem hq
  have hvp : v.1 ∈ segmentPositions first := by
    rw [← segmentPiece_positions mu p k first]
    exact List.mem_map_of_mem hv
  have hoff : (-1+32*((j+1:Nat):Int))-31 = 32*(j:Int) := by omega
  simpa only [translateMove,hoff] using
    station_segment_positions_ne p b (delta s b).1 first c j q.1 v.1 hqp hvp

/-- Original return suffix separation, using precisely drop_continuing:
the emitted fork, reversed range of segments, and the actual final head. -/
theorem station_tail_source_ne (mu : Mode) (p : Parity) (s : DState)
    (b : Bool) (k : DKey) (L c : Nat) (hc : c < L)
    (q r : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ stationPiece mu p s b)
    (hr : r ∈ (continuingPiece mu p k 0 0 L).drop
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints (32*(L:Int)-1) 0
          k).length) :
    Position.translate (pos (32*(c:Int)) 0 0) q.1 ≠ r.1 := by
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing] at hr
  simp only [zero_sub,zero_add,List.mem_append,List.mem_singleton] at hr
  rcases hr with (hf | hs) | hh
  · subst r
    simpa only [sub_eq_add_neg,add_comm] using
      station_tail_fork_ne mu p s b L c hc q hq
  · obtain ⟨j,hj,hrj⟩ := List.mem_flatMap.mp hs
    exact station_segment_moves_ne mu p s b k (decide (j+1=L)) c j q r hq hrj
  · have hqp : q.1 ∈ Tile.Construction.Passes.Delay.Positions.stationPositions p b
      (delta s b).1 := by
      rw [← Tile.Construction.Passes.Delay.Positions.localMoves_positions mu p s b]
      exact List.mem_map_of_mem hq
    have hrp : r.1 ∈ Tile.Construction.Passes.Delay.StageGeometry.headGeom := by
      rw [← Tile.Construction.Passes.Delay.StageGeometry.headPiece_positions mu p k
          (nextLaunch mu p k)]
      exact List.mem_map_of_mem hh
    exact station_head_positions_ne p b (delta s b).1 c q.1 r.1 hqp hrp

open Tile.Construction.Passes.Out.OutgoingSource

/-- An actual original station and its actual emitted delayTail have no
common site. Only the constructor's own branch witnesses are required. -/
theorem station_tail_positions_disjoint (run : DelayRun)
    (c : Fin run.word.bits.length)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true) (turn : Fin 4) :
    List.Disjoint (((SourcePiece.delayStation run c).moves turn).map Prod.fst)
      (((SourcePiece.delayTail run deposit continuing).moves turn).map Prod.fst) := by
  intro x hx hy
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hx hy
  obtain ⟨q,hq,hqx⟩ := List.mem_map.mp hx
  obtain ⟨r,hr,hrx⟩ := List.mem_map.mp hy
  apply station_tail_source_ne run.mode run.parity _ _ run.key
    run.word.bits.length c.val c.isLt q r hq hr
  have he := hqx.trans hrx.symm
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt] at he
  exact he

private theorem station_prefix_source_ne (mu : Mode) (p : Parity) (s : DState)
    (b : Bool) (k : DKey) (L c : Nat) (hc : c < L)
    (q r : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ stationPiece mu p s b)
    (hr : r ∈ Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece mu p k
        (-1+32*(L:Int)) 0) :
    Position.translate (pos (32*(c:Int)) 0 0) q.1 ≠ r.1 := by
  rw [Tile.Construction.Passes.Delay.ReturnParents.prefixPiece_shift] at hr
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hr
  subst r
  have hvp : v.1 ∈ Tile.Construction.Passes.Delay.StageGeometry.serialPrefixPositions k := by
    rw [← Tile.Construction.Passes.Delay.StageGeometry.prefixPiece_positions mu p k]
    exact List.mem_map_of_mem hv
  have hb := Tile.Construction.Passes.Delay.StagePrefixBoundary.serial_boundary k v.1 hvp
  simp only [Tile.Construction.Passes.Delay.StagePrefixBoundary.BoundaryRegion] at hb
  intro he
  have hg := Tile.Construction.Passes.Delay.Driver.localMoves_geometry mu p s b q hq
  have hx := congrFun he (0 : Fin 3)
  have hy := congrFun he (1 : Fin 3)
  have hz := congrFun he (2 : Fin 3)
  simp [translateMove,Position.translate_apply,pos] at hx hy hz
  have hcl : (c:Int) < L := by exact_mod_cast hc
  have hqx : q.1 0 = 31 := by omega
  have hvx : v.1 0 = 31 := by omega
  have hh := hb.2 (by omega)
  rcases station_right_slices mu p s b q hq hqx with hf | hhigh
  · have hfy := congrFun hf (1 : Fin 3)
    simp [pos] at hfy
    omega
  · omega

/-- Same-generation station separation from the complete original return,
including its original serial prefix. No new/deposit repair is substituted. -/
theorem station_continuing_source_ne (mu : Mode) (p : Parity) (s : DState)
    (b : Bool) (k : DKey) (L c : Nat) (hc : c < L)
    (q r : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ stationPiece mu p s b)
    (hr : r ∈ continuingPiece mu p k 0 0 L) :
    Position.translate (pos (32*(c:Int)) 0 0) q.1 ≠ r.1 := by
  have hsplit : continuingPiece mu p k 0 0 L =
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece mu p k (-1+32*(L:Int)) 0 ++
      (continuingPiece mu p k 0 0 L).drop
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints (32*(L:Int)-1) 0
            k).length := by
    rw [Tile.Construction.Passes.Delay.Cube.drop_continuing]
    simp only [continuingPiece,zero_sub,zero_add,List.append_assoc]
  rw [hsplit] at hr
  rcases List.mem_append.mp hr with hp | ht
  · exact station_prefix_source_ne mu p s b k L c hc q r hq hp
  · exact station_tail_source_ne mu p s b k L c hc q r hq ht

/-- Every actual station is disjoint from the complete original idle
return, with the original constructor and full installed renderer. -/
theorem station_idle_positions_disjoint (run : DelayRun)
    (c : Fin run.word.bits.length) (phase : Nat) (hk : run.key = .idle phase)
    (turn : Fin 4) :
    List.Disjoint (((SourcePiece.delayStation run c).moves turn).map Prod.fst)
      (((SourcePiece.delayIdle run phase hk).moves turn).map Prod.fst) := by
  intro x hx hy
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hx hy
  obtain ⟨q,hq,hqx⟩ := List.mem_map.mp hx
  obtain ⟨r,hr,hrx⟩ := List.mem_map.mp hy
  apply station_continuing_source_ne run.mode run.parity _ _ (.idle phase)
    run.word.bits.length c.val c.isLt q r hq hr
  have he := hqx.trans hrx.symm
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt] at he
  exact he

/-- Separation for the complete actual station row, in source order. -/
theorem stations_tail_positions_disjoint (run : DelayRun)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true) (turn : Fin 4) :
    List.Disjoint
      (((List.finRange run.word.bits.length).flatMap fun c =>
        (SourcePiece.delayStation run c).moves turn).map Prod.fst)
      (((SourcePiece.delayTail run deposit continuing).moves turn).map Prod.fst) := by
  intro x hx hy
  rw [List.map_flatMap] at hx
  obtain ⟨c,hc,hxc⟩ := List.mem_flatMap.mp hx
  exact station_tail_positions_disjoint run c deposit continuing turn hxc hy

/-- The idle return is separated from all original station columns. -/
theorem stations_idle_positions_disjoint (run : DelayRun)
    (phase : Nat) (hk : run.key = .idle phase) (turn : Fin 4) :
    List.Disjoint
      (((List.finRange run.word.bits.length).flatMap fun c =>
        (SourcePiece.delayStation run c).moves turn).map Prod.fst)
      (((SourcePiece.delayIdle run phase hk).moves turn).map Prod.fst) := by
  intro x hx hy
  rw [List.map_flatMap] at hx
  obtain ⟨c,hc,hxc⟩ := List.mem_flatMap.mp hx
  exact station_idle_positions_disjoint run c phase hk turn hxc hy

private theorem placed_positions_disjoint (f : NativeFrame)
    (xs ys : List StringMove) (h : List.Disjoint (xs.map Prod.fst) (ys.map Prod.fst)) :
    List.Disjoint ((Tile.Construction.Intake.DeliveryMoves.placed f xs).map Prod.fst)
      ((Tile.Construction.Intake.DeliveryMoves.placed f ys).map Prod.fst) := by
  have hf : Function.Injective f.place := by
    intro u v he
    apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
    exact add_left_cancel he
  intro x hx hy
  simp only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,Function.comp_def] at hx hy
  obtain ⟨a,ha,hax⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,hbx⟩ := List.mem_map.mp hy
  have he := hf (hax.trans hbx.symm)
  apply h (List.mem_map_of_mem ha)
  rw [he]
  exact List.mem_map_of_mem hb

/-- The complete original idle generation, at an arbitrary native frame.
No nonempty or scheduledness premise is needed for these source lists. -/
theorem idle_placed_positions_nodup (run : DelayRun) (phase : Nat)
    (hk : run.key = .idle phase) (f : NativeFrame) :
    (((Tile.Construction.Arm.Passes.delayPieces run).flatMap fun P =>
      Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup := by
  have he : Tile.Construction.Arm.Passes.delayEnd run = [SourcePiece.delayIdle run phase hk] := by
    unfold Tile.Construction.Arm.Passes.delayEnd
    split
    · rename_i ph hcase
      have hp : ph = phase := DKey.idle.inj (hcase.symm.trans hk)
      subst ph
      rfl
    · rename_i ph bit first final hcase
      cases hcase.symm.trans hk
    · rename_i hcase
      cases hcase.symm.trans hk
  simp only [Tile.Construction.Arm.Passes.delayPieces,he,List.flatMap_append,List.flatMap_map,
    List.flatMap_singleton,List.map_append]
  refine List.nodup_append.mpr ⟨
    Tile.Construction.Passes.Delay.PiecesConsistent.stations_placed_positions_nodup run f,
    Tile.Construction.Passes.Delay.ReturnConsistent.delayIdle_placed_positions_nodup run phase hk f,
        ?_⟩
  have hs := placed_positions_disjoint f _ _
    (stations_idle_positions_disjoint run phase hk f.turn)
  have hd : List.Disjoint
      (((List.finRange run.word.bits.length).flatMap fun c =>
        Tile.Construction.Intake.DeliveryMoves.placed f ((SourcePiece.delayStation run c).moves
            f.turn)).map Prod.fst)
      ((Tile.Construction.Intake.DeliveryMoves.placed f
        ((SourcePiece.delayIdle run phase hk).moves f.turn)).map Prod.fst) := by
    simpa only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_flatMap,List.map_map,
        Function.comp_def] using hs
  intro a ha b hb hab
  subst b
  exact hd ha hb

/-- Dormant generations retain exactly their original station row. -/
theorem dormant_placed_positions_nodup (run : DelayRun)
    (hk : run.key = .dormant) (f : NativeFrame) :
    (((Tile.Construction.Arm.Passes.delayPieces run).flatMap fun P =>
      Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup := by
  have he : Tile.Construction.Arm.Passes.delayEnd run = [] := by
    unfold Tile.Construction.Arm.Passes.delayEnd
    split <;> simp_all
  simpa only [Tile.Construction.Arm.Passes.delayPieces,he,List.flatMap_append,List.flatMap_map,
    List.flatMap_nil,List.append_nil] using
      Tile.Construction.Passes.Delay.PiecesConsistent.stations_placed_positions_nodup run f

namespace RepairedLeft

open Tile.Construction.Passes.Fan.StructuralGuide (polyline axisSegment)
open Tile.Construction.Passes.Delay.Control (DState keyOf)
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
  (depositOffset excursionCorners)
open Tile.Construction.Passes.Delay.PrefixAdjacency (Aligned)

/-- The required non-convex-in-the-diagonal, but orthogonally convex,
    left boundary region; no restriction on y at x >= 33. -/
private def LeftGood (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt) : Prop :=
  31 ≤ q.1 ∧
  (q.1 = 31 → 2 ≤ q.2.1 ∧ q.2.1 ≤ 5) ∧
  (q.1 = 32 → 2 ≤ q.2.1 ∧ q.2.1 ≤ 8)

/-- Existing axisSegment_mem describes the varying coordinate exactly.
    Alignment is essential for the x-varying case: a diagonal
    interpolation from two good endpoints need not stay good. -/
private theorem axis_left_good (a b q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hab : Aligned a b)
    (ha : LeftGood a) (hb : LeftGood b)
    (hq : q ∈ axisSegment a b) : LeftGood q := by
  have hx := Tile.Construction.Passes.Fan.StructuralGuide.axisSegment_x_between a b q hq
  have hy := Tile.Construction.Passes.Delay.StageGeometry.axisSegment_y_between a b q hq
  rcases ha with ⟨haX, ha31, ha32⟩
  rcases hb with ⟨hbX, hb31, hb32⟩
  by_cases hsame : a.1 = b.1
  · have hqx : q.1 = a.1 := by
      have hlo := hx.1
      have hhi := hx.2
      rw [← hsame] at hlo hhi
      simp only [min_self] at hlo
      simp only [max_self] at hhi
      omega
    have ybetween (lo hi : Int)
        (haY : lo ≤ a.2.1 ∧ a.2.1 ≤ hi)
        (hbY : lo ≤ b.2.1 ∧ b.2.1 ≤ hi) :
        lo ≤ q.2.1 ∧ q.2.1 ≤ hi := by
      exact ⟨(le_min haY.1 hbY.1).trans hy.1,
        hy.2.trans (max_le haY.2 hbY.2)⟩
    refine ⟨by omega, ?_, ?_⟩
    · intro h31
      have hA : a.1 = 31 := by omega
      have hB : b.1 = 31 := by omega
      exact ybetween 2 5 (ha31 hA) (hb31 hB)
    · intro h32
      have hA : a.1 = 32 := by omega
      have hB : b.1 = 32 := by omega
      exact ybetween 2 8 (ha32 hA) (hb32 hB)
  · have hne : a.1 ≠ b.1 := hsame
    have hmem :=
      Tile.Construction.Passes.Delay.PrefixGeometry.axisSegment_mem a b q hq
    rw [if_pos hne] at hmem
    have hqy : q.2.1 = a.2.1 := congrArg Prod.fst hmem.1
    have hay : a.2.1 = b.2.1 := by
      rcases hab with h | h | h
      · exact h.2
      · exact False.elim (hne h.1)
      · exact h.1
    rcases le_total a.1 b.1 with horder | horder
    · have hmin : a.1 ≤ q.1 := by
        simpa only [min_eq_left horder] using hx.1
      refine ⟨by omega, ?_, ?_⟩
      · intro h31
        have hA : a.1 = 31 := by omega
        have hyA := ha31 hA
        omega
      · intro h32
        by_cases hA31 : a.1 = 31
        · have hyA := ha31 hA31
          omega
        · have hA32 : a.1 = 32 := by omega
          have hyA := ha32 hA32
          omega
    · have hmin : b.1 ≤ q.1 := by
        simpa only [min_eq_right horder] using hx.1
      refine ⟨by omega, ?_, ?_⟩
      · intro h31
        have hB : b.1 = 31 := by omega
        have hyB := hb31 hB
        omega
      · intro h32
        by_cases hB31 : b.1 = 31
        · have hyB := hb31 hB31
          omega
        · have hB32 : b.1 = 32 := by omega
          have hyB := hb32 hB32
          omega

/-- A source polyline preserves LeftGood when the
Tile.Construction.Passes.Delay.DepositRepairGeometry.corners are aligned.
    No evaluation of the interpolated path. -/
private theorem polyline_left_good :
    ∀ xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt, List.IsChain Aligned xs →
      (∀ q ∈ xs, LeftGood q) →
      ∀ q ∈ polyline xs, LeftGood q
  | [], _, _, q, hq => by
      simp [polyline] at hq
  | [a], _, hc, q, hq => by
      simp only [polyline, List.mem_singleton] at hq
      subst q
      exact hc a (by simp)
  | a :: b :: rest, hal, hc, q, hq => by
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hal
      simp only [polyline, List.mem_cons, List.mem_append, or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact hc q (by simp)
      · exact axis_left_good a b q hab
          (hc a (by simp)) (hc b (by simp)) hs
      · exact polyline_left_good (b :: rest) htail
          (fun r hr => hc r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

/-- Symbolic source excursion: the only original x=31
Tile.Construction.Passes.Delay.DepositRepairGeometry.corners
    are at y=2. This uses the literal corner constructors and only
    the three Boolean flags, never any phase, state, or generated path. -/
private theorem old_corner_left (v : Int) (bit first final : Bool) :
    ∀ r ∈ excursionCorners 31 0 v bit first final,
      31 ≤ r.1 ∧ (r.1 = 31 → r.2.1 = 2) := by
  cases bit <;> cases first <;> cases final <;>
    simp [excursionCorners] <;> omega

/-- The original excursion is translated by (+1,+3,0).
    Thus it has no x=31 Tile.Construction.Passes.Delay.DepositRepairGeometry.corners and its x=32
    Tile.Construction.Passes.Delay.DepositRepairGeometry.corners have y=5. -/
private theorem translated_old_good (v : Int) (bit first final : Bool) :
    ∀ r ∈ (excursionCorners 31 0 v bit first final).map
        Tile.Construction.Passes.Delay.DepositRepairGeometry.translate,
      LeftGood r := by
  intro r hr
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  have h := old_corner_left v bit first final s hs
  dsimp only [LeftGood, Tile.Construction.Passes.Delay.DepositRepairGeometry.translate]
  refine ⟨by omega, ?_, ?_⟩
  · intro hx
    omega
  · intro hx
    have hs31 : s.1 = 31 := by omega
    have hy := h.2 hs31
    omega

/-- All original repaired Tile.Construction.Passes.Delay.DepositRepairGeometry.corners satisfy the
slice constraints.
    The cut is handled by subset membership of take/drop: no
    evaluation or reordering of the detour insertion. -/
private theorem repaired_corners_good (v : Int) (bit first final : Bool) :
    ∀ q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.corners v bit first final,
        LeftGood q := by
  have hold :
      ∀ r ∈ (excursionCorners 31 0 v bit first final).map
          Tile.Construction.Passes.Delay.DepositRepairGeometry.translate,
        LeftGood r :=
    translated_old_good v bit first final
  have hhead :
      ∀ r ∈ ([(31,2,0),(32,2,0)] : List Tile.Construction.Passes.Fan.StructuralGuide.Pt),
          LeftGood r := by
    simp [LeftGood]
  have hdet :
      ∀ r ∈
        (if final then
          [(51,v+4,3),(51,v+4+1,3),(51,v+4+1,1),(51,v+4,1)]
        else [(46,v+4+1,3),(46,v+4+1,1),(46,v+4,1)] :
          List Tile.Construction.Passes.Fan.StructuralGuide.Pt), LeftGood r := by
    cases final <;> simp [LeftGood]
  have htl :
      ∀ r ∈
        (if final then [] else
          [(31,5,1),(31,2,1),(31,2,5),(32,2,5),(32,8,5)] :
          List Tile.Construction.Passes.Fan.StructuralGuide.Pt), LeftGood r := by
    cases final <;> simp [LeftGood]
  intro q hq
  simp only [Tile.Construction.Passes.Delay.DepositRepairGeometry.corners,
      Tile.Construction.Passes.Delay.DepositRepairGeometry.repairedExcursionCorners,
      List.mem_append] at hq
  rcases hq with (h0 | hmiddle) | hlast
  · exact hhead q h0
  · rcases hmiddle with (ht | hd) | hdr
    · exact hold q (List.mem_of_mem_take ht)
    · exact hdet q hd
    · exact hold q (List.mem_of_mem_drop hdr)
  · exact htl q hlast

/-- Main requested theorem: every actual repaired
Tile.Construction.Passes.Delay.DepositRepairStock.newPoints member,
    for every parameter from a valid deposit source, has the
    stated left-edge and adjacent-column bounds. -/
theorem repaired_left_slices (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hq : q ∈ Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a) :
    31 ≤ q.1 ∧
    (q.1 = 31 → 2 ≤ q.2.1 ∧ q.2.1 ≤ 5) ∧
    (q.1 = 32 → 2 ≤ q.2.1 ∧ q.2.1 ≤ 8) := by
  obtain ⟨ph, bit, first, final, hk⟩ :=
      Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  have hs : keyOf a.2.2.val = .deposit ph bit first final := hk
  have hf : final = true → bit = true ∧ first = false :=
    (Tile.Construction.Passes.Delay.StageGeometry.keyOf_deposit_conditions
      a.2.2.val ph bit first final hs).2.2.2
  have hq' : q ∈ Tile.Construction.Passes.Delay.DepositRepairGeometry.points ph bit first final := by
    simpa only [Tile.Construction.Passes.Delay.DepositRepairStock.newPoints, hk] using hq
  rw [Tile.Construction.Passes.Delay.DepositRepairGeometry.points,
      Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners] at hq'
  exact polyline_left_good
    (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners (depositOffset ph) bit first
        final)
    (Tile.Construction.Passes.Delay.DepositRepairGeometry.corners_aligned (depositOffset ph) bit
        first final hf)
    (repaired_corners_good (depositOffset ph) bit first final)
    q hq'


end RepairedLeft

/-- The symbolic repaired boundary transported to the actual emitted new
piece, including its real last-column offset and unchanged full tiles. -/
theorem repaired_new_slices (run : DelayRun)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (turn : Fin 4) (hL : 0 < run.word.bits.length) (r : StringMove)
    (hr : r ∈ (SourcePiece.delayNew run deposit).moves turn) :
    32*(run.word.bits.length:Int)-1 ≤ r.1 0 ∧
    (r.1 0 = 32*(run.word.bits.length:Int)-1 → 2 ≤ r.1 1 ∧ r.1 1 ≤ 5) ∧
    (r.1 0 = 32*(run.word.bits.length:Int) → 2 ≤ r.1 1 ∧ r.1 1 ≤ 8) := by
  simp only [SourcePiece.moves] at hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have hs := RepairedLeft.repaired_left_slices (depositParams run deposit)
    (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
      (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints (depositParams run deposit)) i)
    (List.getElem_mem i.isLt)
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ (by omega)]
  simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,Position.translate_apply,pos]
      at hs ⊢
  refine ⟨by omega,?_,?_⟩ <;> intro h <;> constructor <;> omega

/-- The actual repaired path is east of the station row. At the last
station boundary its y≤5 avoids all high guide cells and its y≥2 the fork. -/
theorem station_new_positions_disjoint (run : DelayRun)
    (c : Fin run.word.bits.length)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (turn : Fin 4) :
    List.Disjoint (((SourcePiece.delayStation run c).moves turn).map Prod.fst)
      (((SourcePiece.delayNew run deposit).moves turn).map Prod.fst) := by
  intro x hx hy
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hx
  obtain ⟨q,hq,hqx⟩ := List.mem_map.mp hx
  obtain ⟨r,hr,hrx⟩ := List.mem_map.mp hy
  have hs := repaired_new_slices run deposit turn (Nat.lt_of_le_of_lt (Nat.zero_le c.val) c.isLt) r
      hr
  have hg := Tile.Construction.Passes.Delay.Driver.localMoves_geometry run.mode run.parity _ _ q hq
  have he := hqx.trans hrx.symm
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt] at he
  have hx := congrFun he (0 : Fin 3)
  have hy := congrFun he (1 : Fin 3)
  have hz := congrFun he (2 : Fin 3)
  simp [Position.translate_apply,pos] at hx hy hz
  have hcl : (c.val:Int) < run.word.bits.length := by exact_mod_cast c.isLt
  have hqx : q.1 0 = 31 := by omega
  have hrx : r.1 0 = 32*(run.word.bits.length:Int)-1 := by omega
  have hright := hs.2.1 hrx
  rcases station_right_slices run.mode run.parity _ _ q hq hqx with hf | hh
  · have hfy := congrFun hf (1 : Fin 3)
    simp [pos] at hfy
    omega
  · omega

/-- The same separation for the entire actual source station row. -/
theorem stations_new_positions_disjoint (run : DelayRun)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (turn : Fin 4) :
    List.Disjoint
      (((List.finRange run.word.bits.length).flatMap fun c =>
        (SourcePiece.delayStation run c).moves turn).map Prod.fst)
      (((SourcePiece.delayNew run deposit).moves turn).map Prod.fst) := by
  intro x hx hy
  rw [List.map_flatMap] at hx
  obtain ⟨c,hc,hxc⟩ := List.mem_flatMap.mp hx
  exact station_new_positions_disjoint run c deposit turn hxc hy

private theorem new_segment_positions_ne (run : DelayRun)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (turn : Fin 4) (hL : 0 < run.word.bits.length)
    (r : StringMove) (hr : r ∈ (SourcePiece.delayNew run deposit).moves turn)
    (i : Nat) (hi : i < run.word.bits.length)
    (q : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label)
    (hq : q ∈ segmentPiece run.mode run.parity run.key
      (decide (i+1=run.word.bits.length)) (-1+32*((i+1:Nat):Int)) 0) :
    r.1 ≠ q.1 := by
  have hs := repaired_new_slices run deposit turn hL r hr
  rw [Tile.Construction.Passes.Delay.ReturnParents.segmentPiece_shift] at hq
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hq
  subst q
  have hvp : v.1 ∈ segmentPositions (decide (i+1=run.word.bits.length)) := by
    rw [← segmentPiece_positions run.mode run.parity run.key]
    exact List.mem_map_of_mem hv
  have hb := Tile.Construction.Passes.Delay.StageBoxes.segment_rect _ v.1 hvp
  simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
      Tile.Construction.Passes.Delay.StageBoxes.segmentRect] at hb
  intro he
  have hx := congrFun he (0 : Fin 3)
  have hy := congrFun he (1 : Fin 3)
  simp [translateMove,Position.translate_apply,pos] at hx hy
  by_cases hlast : i+1=run.word.bits.length
  · have hv' : v.1 ∈ (segmentPiece run.mode run.parity run.key true 31 0).map Prod.fst := by
      simpa only [hlast,decide_true] using (List.mem_map_of_mem hv :
        v.1 ∈ (segmentPiece run.mode run.parity run.key
          (decide (i+1=run.word.bits.length)) 31 0).map Prod.fst)
    rcases first_segment_right_slices run.mode run.parity run.key v.1 hv' with hwest | h31 | h32
    · omega
    · have hnew := hs.2.1 (by omega)
      omega
    · have hnew := hs.2.2 (by omega)
      omega
  · have hi' : (i:Int)+1 < run.word.bits.length := by omega
    omega

/-- The repaired new path and the actual emitted tail share no site.
Only actual length positivity is used; the old prefix is removed exactly. -/
theorem new_tail_positions_disjoint (run : DelayRun)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true)
    (turn : Fin 4) (hL : 0 < run.word.bits.length) :
    List.Disjoint (((SourcePiece.delayNew run deposit).moves turn).map Prod.fst)
      (((SourcePiece.delayTail run deposit continuing).moves turn).map Prod.fst) := by
  intro x hx hy
  obtain ⟨r,hr,hrx⟩ := List.mem_map.mp hx
  simp only [SourcePiece.moves,List.map_map,Function.comp_def] at hy
  obtain ⟨q,hq,hqx⟩ := List.mem_map.mp hy
  have hs := repaired_new_slices run deposit turn hL r hr
  have he : r.1 = q.1 := hrx.trans hqx.symm
  rw [Tile.Construction.Passes.Delay.Cube.drop_continuing] at hq
  simp only [zero_sub,zero_add,List.mem_append,List.mem_singleton] at hq
  rcases hq with (hf | hseg) | hhead
  · subst q
    have hnew := hs.2.1 (by rw [he]; simp [pos]; omega)
    have hy := congrFun he (1 : Fin 3)
    simp [pos] at hy
    omega
  · obtain ⟨i,hi,hqi⟩ := List.mem_flatMap.mp hseg
    have hiL : i < run.word.bits.length := List.mem_range.mp (List.mem_reverse.mp hi)
    exact new_segment_positions_ne run deposit turn hL r hr i hiL q hqi he
  · have hqp : q.1 ∈ Tile.Construction.Passes.Delay.StageGeometry.headGeom := by
      rw [← Tile.Construction.Passes.Delay.StageGeometry.headPiece_positions run.mode run.parity
          run.key
        (nextLaunch run.mode run.parity run.key)]
      exact List.mem_map_of_mem hhead
    have hb := Tile.Construction.Passes.Delay.StageBoxes.head_rect q.1 hqp
    simp only [Tile.Construction.Passes.Delay.StageBoxes.InRect,
        Tile.Construction.Passes.Delay.StageBoxes.headRect] at hb
    have hx := congrFun he (0 : Fin 3)
    omega

private theorem append_positions_nodup (xs ys : List StringMove)
    (hx : (xs.map Prod.fst).Nodup) (hy : (ys.map Prod.fst).Nodup)
    (hd : List.Disjoint (xs.map Prod.fst) (ys.map Prod.fst)) :
    ((xs++ys).map Prod.fst).Nodup := by
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨hx,hy,?_⟩
  intro a ha b hb hab
  subst b
  exact hd ha hb

/-- Every actual deposit generation retains the repaired new piece and
its selected original tail. Length positivity is supplied by scheduled At. -/
theorem deposit_placed_positions_nodup (run : DelayRun)
    (deposit : ∃ ph bit first final, run.key = .deposit ph bit first final)
    (f : NativeFrame) (hL : 0 < run.word.bits.length) :
    (((Tile.Construction.Arm.Passes.delayPieces run).flatMap fun P =>
      Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup := by
  have he : Tile.Construction.Arm.Passes.delayEnd run = SourcePiece.delayNew run deposit ::
      if hc : Tile.Construction.Passes.Delay.West.continuing run.key = true then
        [SourcePiece.delayTail run deposit hc] else [] := by
    obtain ⟨ph,bit,first,final,hk⟩ := deposit
    unfold Tile.Construction.Arm.Passes.delayEnd
    split
    · rename_i ph' hcase
      cases hcase.symm.trans hk
    · rename_i ph' bit' first' final' hcase
      have hj := DKey.deposit.inj (hcase.symm.trans hk)
      rcases hj with ⟨rfl,rfl,rfl,rfl⟩
      rfl
    · rename_i hcase
      cases hcase.symm.trans hk
  let row := (List.finRange run.word.bits.length).flatMap fun c =>
    Tile.Construction.Intake.DeliveryMoves.placed f ((SourcePiece.delayStation run c).moves f.turn)
  let fresh := Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.delayNew run deposit).moves f.turn)
  have hrow : (row.map Prod.fst).Nodup :=
    Tile.Construction.Passes.Delay.PiecesConsistent.stations_placed_positions_nodup run f
  have hfresh : (fresh.map Prod.fst).Nodup :=
    Tile.Construction.Passes.Delay.PiecesConsistent.repairedNew_placed_positions_nodup run deposit f
  have hrf : List.Disjoint (row.map Prod.fst) (fresh.map Prod.fst) := by
    have h := placed_positions_disjoint f _ _
      (stations_new_positions_disjoint run deposit f.turn)
    simpa only [row,fresh,Tile.Construction.Intake.DeliveryMoves.placed,List.map_flatMap,
        List.map_map,
      Function.comp_def] using h
  have hrfN := append_positions_nodup row fresh hrow hfresh hrf
  simp only [Tile.Construction.Arm.Passes.delayPieces,he,List.flatMap_append,List.flatMap_map,
    List.flatMap_cons]
  by_cases hc : Tile.Construction.Passes.Delay.West.continuing run.key = true
  · simp only [dif_pos hc,List.flatMap_singleton]
    let tail := Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.delayTail run deposit hc).moves f.turn)
    have htail : (tail.map Prod.fst).Nodup :=
      Tile.Construction.Passes.Delay.ReturnConsistent.delayTail_placed_positions_nodup run deposit
          hc f
    have hrt : List.Disjoint (row.map Prod.fst) (tail.map Prod.fst) := by
      have h := placed_positions_disjoint f _ _
        (stations_tail_positions_disjoint run deposit hc f.turn)
      simpa only [row,tail,Tile.Construction.Intake.DeliveryMoves.placed,List.map_flatMap,
          List.map_map,
        Function.comp_def] using h
    have hft : List.Disjoint (fresh.map Prod.fst) (tail.map Prod.fst) :=
      placed_positions_disjoint f _ _ (new_tail_positions_disjoint run deposit hc f.turn hL)
    have hboth : List.Disjoint ((row++fresh).map Prod.fst) (tail.map Prod.fst) := by
      intro x hx hy
      rw [List.map_append] at hx
      rcases List.mem_append.mp hx with hr | hf
      · exact hrt hr hy
      · exact hft hf hy
    have h := append_positions_nodup (row++fresh) tail hrfN htail hboth
    simpa only [row,fresh,tail,List.append_assoc] using h
  · simp only [dif_neg hc,List.flatMap_nil,List.append_nil]
    exact hrfN

/-- The complete original scheduled DELAY pass, for every actual branch.
At supplies length positivity; all physical lists and native frames remain
those of passPieces. No cross-piece separation hypothesis is exposed. -/
theorem delay_at_positions_nodup
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat}
    (run : DelayRun) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨run.word,.delay run⟩
        f) :
    (((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap fun P =>
      Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup := by
  have hL : 0 < run.word.bits.length := List.length_pos_of_ne_nil
    (Tile.Construction.Arm.Parents.at_bits_nonempty hA)
  change (((Tile.Construction.Arm.Passes.delayPieces run).flatMap fun P =>
    Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup
  cases hk : run.key with
  | idle ph => exact idle_placed_positions_nodup run ph hk f
  | dormant => exact dormant_placed_positions_nodup run hk f
  | deposit ph bit first final =>
    exact deposit_placed_positions_nodup run ⟨ph,bit,first,final,hk⟩ f hL

#check @deposit_placed_positions_nodup
#print axioms deposit_placed_positions_nodup
#check @delay_at_positions_nodup
#print axioms delay_at_positions_nodup
#check @RepairedLeft.repaired_left_slices
#print axioms RepairedLeft.repaired_left_slices
#check @repaired_new_slices
#print axioms repaired_new_slices
#check @stations_new_positions_disjoint
#print axioms stations_new_positions_disjoint
#check @new_tail_positions_disjoint
#print axioms new_tail_positions_disjoint
#print axioms station_right_slices
#print axioms first_segment_right_slices
#print axioms station_tail_fork_ne
#print axioms station_segment_positions_ne
#print axioms station_head_positions_ne
#print axioms station_tail_source_ne
#check @station_tail_positions_disjoint
#print axioms station_tail_positions_disjoint
#print axioms station_continuing_source_ne
#check @station_idle_positions_disjoint
#print axioms station_idle_positions_disjoint
#check @stations_tail_positions_disjoint
#print axioms stations_tail_positions_disjoint
#check @stations_idle_positions_disjoint
#print axioms stations_idle_positions_disjoint
#check @idle_placed_positions_nodup
#print axioms idle_placed_positions_nodup
#check @dormant_placed_positions_nodup
#print axioms dormant_placed_positions_nodup
end Tile.Construction.Passes.Delay.CrossConsistent
