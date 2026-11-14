/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTravelHandoffSeams
import Tile.Section4.Round3.R5StarPredSeams

/-!
Actual negative-shear interpass handoffs on both complete original pass lists.
The emitted full gate supplies only its positive launch face; the recipient
retains its own complete reader tile. Original At supplies word positivity.
the source analysis supplied the source-derived candidate; all statements use installed objects.
-/

set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarNegativeShearHandoffSeams

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos zm zp)
open Tile.Section4.U4
open R5StarOutgoingSource
  (WordVersion NativeFrame SourcePiece RunContext Engine plainTile delayTile)
open R5StarOutgoingSource.Dispatch (Root)
open R5StarDeliveryMoves (placed)
open R5StarDeliveryLinks (Move SLink)
noncomputable section

/-- This is a fixed 51-point HEAD geometry fact, not an enumeration of
states/stock/routes. The final head tile is outside shear indices 11 and 12.
It has one original outgoing port, `.launch`, on zp. -/
private theorem fixed_gate_port :
    R5TdnRouteJ.roleTileL
      (.base (.head R5NativeKeyData.gateIdx)) zp = some .launch := by
  change (R5TdnRouteJ.headTileL R5NativeKeyData.gateIdx) zp = some .launch
  have hlast :
      ¬ R5NativeKeyData.gateIdx.val + 1 <
        (DelayStructuralRouteGeometry.headPoints (-1) 0).length := by
    rw [R5NativeKeyData.gateIdx_val]
    decide
  have hdir :
      zp ≠ FanStructuralGuide.toward
        (LiftLft1R5Route.point
          (DelayStructuralRouteGeometry.headPoints (-1) 0)
          R5NativeKeyData.gateIdx)
        (LiftLft1R5Route.prior
          (DelayStructuralRouteGeometry.headPoints (-1) 0)
          (-1,8,5) R5NativeKeyData.gateIdx) := by
    decide
  simp [R5TdnRouteJ.headTileL, R5Lift1RouteJ.serialTileR,
    hlast, hdir]

/-- The source routeBody endpoint for an arbitrary ORIGINAL spelling M.
The whole emitting route remains unchanged; no stand-in is emitted. -/
private theorem routeBody_last
    (M : R5Lift1RouteJ.LR → String) (n : Nat) (j : Fin 4) :
    (((R5TdnRouteJ.routeBody (GlueLift.liftTile M) n).map
      fun m => (m.1, plainTile j m.2))).getLast? =
    some (pos (-1) 18 (-7),
      plainTile j (GlueLift.liftTile M
        (R5TdnRouteJ.roleTileL (.base (.head R5NativeKeyData.gateIdx))))) := by
  obtain ⟨en, hen, hc, ht⟩ := R5TdnRouteJ.gate_ent
  have hraw :
      (R5TdnRouteJ.routeBody (GlueLift.liftTile M) n).getLast? =
        some (pos (-1) 18 (-7), GlueLift.liftTile M en.t) := by
    simp only [R5TdnRouteJ.routeBody, List.getLast?_map]
    rw [R5StarPredSeams.getLast?_append_of _ _
      (R5StarPredSeams.getLast?_append_of _ _
        (by rw [List.getLast?_map, hen]; rfl))]
    simp only [Option.map_some, R5TdnRouteJ.mvS, hc,
      R5TdnRouteJ.sh32_zero, add_zero]
    rfl
  rw [List.getLast?_map, hraw]
  simp only [Option.map_some, ht]

/-- Original emitted TDN and TDM route last full moves, both at same
negative-shear endpoint and each with its own source spelling. -/
private theorem tdn_last (w : WordVersion) (j : Fin 12)
    (p : Bool) (f : NativeFrame) :
    (placed f ((SourcePiece.tdnRoute w j p).moves f.turn)).getLast? =
      some (f.place (pos (-1) 18 (-7)),
        plainTile f.turn (GlueLift.liftTile (R5TdnRouteJ.spellT j p)
          (R5TdnRouteJ.roleTileL
            (.base (.head R5NativeKeyData.gateIdx))))) := by
  simp only [placed, List.getLast?_map]
  change Option.map (fun m => (f.place m.1, m.2))
    (((R5TdnRouteJ.routeBody (GlueLift.liftTile _) w.bits.length).map
      fun m => (m.1, plainTile f.turn m.2)).getLast?) = _
  rw [routeBody_last]
  rfl

private theorem tdm_last (w : WordVersion) (j : Fin 3)
    (mu p : Bool) (f : NativeFrame) :
    (placed f ((SourcePiece.tdmRoute w j mu p).moves f.turn)).getLast? =
      some (f.place (pos (-1) 18 (-7)),
        plainTile f.turn (GlueLift.liftTile
          (R5StarOutgoingSource.tdmRouteSpell j mu p)
          (R5TdnRouteJ.roleTileL
            (.base (.head R5NativeKeyData.gateIdx))))) := by
  simp only [placed, List.getLast?_map]
  change Option.map (fun m => (f.place m.1, m.2))
    (((R5TdnRouteJ.routeBody (GlueLift.liftTile _) w.bits.length).map
      fun m => (m.1, plainTile f.turn m.2)).getLast?) = _
  rw [routeBody_last]
  rfl

/-- These exact route endpoints carry the original launch spelling. -/
private theorem tdn_gate_zp (j : Fin 12) (p : Bool) :
    (GlueLift.liftTile (R5TdnRouteJ.spellT j p)
      (R5TdnRouteJ.roleTileL
        (.base (.head R5NativeKeyData.gateIdx)))) zp =
      some (TdnStructuralCore.nextLaunch j p) := by
  change ((R5TdnRouteJ.roleTileL
    (.base (.head R5NativeKeyData.gateIdx))) zp).map
      (R5TdnRouteJ.spellT j p) = _
  rw [fixed_gate_port]
  rfl

private theorem tdm_gate_zp (j : Fin 3) (mu p : Bool) :
    (GlueLift.liftTile (R5StarOutgoingSource.tdmRouteSpell j mu p)
      (R5TdnRouteJ.roleTileL
        (.base (.head R5NativeKeyData.gateIdx)))) zp =
      some (TdmStructuralRouteFamily.nextLaunch j mu p) := by
  change ((R5TdnRouteJ.roleTileL
    (.base (.head R5NativeKeyData.gateIdx))) zp).map
      (R5StarOutgoingSource.tdmRouteSpell j mu p) = _
  rw [fixed_gate_port]
  rfl

/-- For a literal source pass consisting of all stations and the final
route, the route is the last piece, even when earlier pieces are empty. -/
private theorem last_piece_tdn (w : WordVersion) (j : Fin 12) (p : Bool) :
    (R5StarArmPasses.passPieces ⟨w, .tdn j p⟩).getLast? =
      some (.tdnRoute w j p) := by
  simp [R5StarArmPasses.passPieces, List.getLast?_append]

private theorem last_piece_tdm (w : WordVersion) (j : Fin 3) (mu p : Bool) :
    (R5StarArmPasses.passPieces ⟨w, .tdm j mu p⟩).getLast? =
      some (.tdmRoute w j mu p) := by
  simp [R5StarArmPasses.passPieces, List.getLast?_append]

/-- Exact last block of a flattened list; copying the small generic adapter
used in ArmHeadSeam because it was intentionally declared private there. -/
private theorem last_flatMap {α β : Type} (xs : List α) (F : α → List β)
    (a : α) (b : β) (ha : xs.getLast? = some a)
    (hb : (F a).getLast? = some b) :
    (xs.flatMap F).getLast? = some b := by
  have hn : xs ≠ [] := by
    intro hz
    simp [hz] at ha
  have hg : xs.getLast hn = a := by
    rw [List.getLast?_eq_some_getLast hn] at ha
    exact Option.some.inj ha
  have hs : xs.dropLast ++ [a] = xs := by
    simpa only [hg] using List.dropLast_concat_getLast hn
  rw [← hs, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.getLast?_append, hb, Option.some_or]

private theorem tdn_flat_last (w : WordVersion) (j : Fin 12)
    (p : Bool) (f : NativeFrame) :
    ((R5StarArmPasses.passPieces ⟨w,.tdn j p⟩).flatMap
      fun P => placed f (P.moves f.turn)).getLast? =
      some (f.place (pos (-1) 18 (-7)),
        plainTile f.turn (GlueLift.liftTile (R5TdnRouteJ.spellT j p)
          (R5TdnRouteJ.roleTileL
            (.base (.head R5NativeKeyData.gateIdx))))) :=
  last_flatMap _ _ _ _ (last_piece_tdn w j p) (tdn_last w j p f)

private theorem tdm_flat_last (w : WordVersion) (j : Fin 3)
    (mu p : Bool) (f : NativeFrame) :
    ((R5StarArmPasses.passPieces ⟨w,.tdm j mu p⟩).flatMap
      fun P => placed f (P.moves f.turn)).getLast? =
      some (f.place (pos (-1) 18 (-7)),
        plainTile f.turn (GlueLift.liftTile
          (R5StarOutgoingSource.tdmRouteSpell j mu p)
          (R5TdnRouteJ.roleTileL
            (.base (.head R5NativeKeyData.gateIdx))))) :=
  last_flatMap _ _ _ _ (last_piece_tdm w j mu p) (tdm_last w j mu p f)

/-- The first full original TDN station, not the reference LU or a
separate replacement model. Uses the existing station_head theorem and
the checked finite-range head adapter. -/
private theorem next_tdn_head (w : WordVersion) (j : Fin 12)
    (p : Bool) (f : NativeFrame) (hL : 0 < w.bits.length) :
    ((R5StarArmPasses.passPieces ⟨w,.tdn j p⟩).flatMap
      fun P => placed f (P.moves f.turn)).head? =
      some (f.place (pos (-1) 1 1),
        plainTile f.turn
          (R5Lift1J.relabel (R5TdnStructJ.spellN j p
            (w.bits[0]'hL)) (R5Lift1J.readerTileL false .lu))) := by
  have hh := R5StarArmParents.tdnStation_head w j p
    (⟨0,hL⟩ : Fin w.bits.length) f
  have hc := R5StarDispatchCube.columnOrigin_coords
    w.bits.length 0 hL
  have hh' :
      (placed f ((SourcePiece.tdnStation w j p
        (⟨0,hL⟩ : Fin w.bits.length)).moves f.turn)).head? =
        some (f.place (pos (-1) 1 1),
          plainTile f.turn (R5Lift1J.relabel
            (R5TdnStructJ.spellN j p (w.bits[0]'hL))
            (R5Lift1J.readerTileL false .lu))) := by
    simpa only [R5StarTravelHandoffSeams.column_origin_first,
      Position.translate, zero_add] using hh
  have hfirst := R5StarFupLinks.head?_flatMap hL
    (fun c : Fin w.bits.length =>
      placed f ((SourcePiece.tdnStation w j p c).moves f.turn)) hh'
  simpa only [R5StarArmPasses.passPieces, List.flatMap_append,
    List.flatMap_map, List.flatMap_singleton] using
      R5StarFupLinks.head?_append_of hfirst

/-- This is the ACTUAL mode-scoped TDM first reader after both north17
and negative shears, via the checked full-source identity in ArmParents. -/
private theorem next_tdm_head (w : WordVersion) (j : Fin 3)
    (mu p : Bool) (f : NativeFrame) (hL : 0 < w.bits.length) :
    ((R5StarArmPasses.passPieces ⟨w,.tdm j mu p⟩).flatMap
      fun P => placed f (P.moves f.turn)).head? =
      some (f.place (pos (-1) 1 1),
        plainTile f.turn (R5Lift1J.relabel
          (R5StarTdmStationParents.tdmSpell j mu p (w.bits[0]'hL))
          (R5Lift1J.readerTileL false .lu))) := by
  have hh := R5StarArmParents.tdmStation_head w j mu p
    (⟨0,hL⟩ : Fin w.bits.length) f
  have hc := R5StarDispatchCube.columnOrigin_coords w.bits.length 0 hL
  have hh' :
      (placed f ((SourcePiece.tdmStation w j mu p
        (⟨0,hL⟩ : Fin w.bits.length)).moves f.turn)).head? =
        some (f.place (pos (-1) 1 1),
          plainTile f.turn (R5Lift1J.relabel
            (R5StarTdmStationParents.tdmSpell j mu p (w.bits[0]'hL))
            (R5Lift1J.readerTileL false .lu))) := by
    simpa only [R5StarTravelHandoffSeams.column_origin_first,
      Position.translate, zero_add] using hh
  have hfirst := R5StarFupLinks.head?_flatMap hL
    (fun c : Fin w.bits.length =>
      placed f ((SourcePiece.tdmStation w j mu p c).moves f.turn)) hh'
  simpa only [R5StarArmPasses.passPieces, List.flatMap_append,
    List.flatMap_map, List.flatMap_singleton] using
      R5StarFupLinks.head?_append_of hfirst

/-- DELAY at generation zero does not change the output word. It changes
the renderer: the next *complete* first tile is delayTile, not plainTile. -/
private theorem next_delay_head (w : WordVersion) (f : NativeFrame)
    (mu : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (hL : 0 < w.bits.length) :
    let run : R5StarOutgoingSource.DelayRun := ⟨w,f,mu,p,0⟩
    ((R5StarArmPasses.passPieces ⟨run.word,.delay run⟩).flatMap
      fun P => placed f (P.moves f.turn)).head? =
      some (f.place (pos (-1) 1 1),
        delayTile f.turn (DelayStructuralReader.readerTile mu p
          DelayStructuralControl.initial (w.bits[0]'hL) .lu)) := by
  dsimp only
  let run : R5StarOutgoingSource.DelayRun := ⟨w,f,mu,p,0⟩
  have hr : run.word.bits = w.bits := rfl
  have hs : run.initial = DelayStructuralControl.initial := rfl
  have hn : 0 < run.word.bits.length := by simpa [hr] using hL
  have hh := R5StarArmParents.delayStation_head run
    (⟨0,hn⟩ : Fin run.word.bits.length) f
  have hc := R5StarDispatchCube.columnOrigin_coords
    run.word.bits.length 0 hn
  have hh' :
      (placed f ((SourcePiece.delayStation run
        (⟨0,hn⟩ : Fin run.word.bits.length)).moves f.turn)).head? =
        some (f.place (pos (-1) 1 1),
          delayTile f.turn (DelayStructuralReader.readerTile mu p
            DelayStructuralControl.initial (w.bits[0]'hL) .lu)) := by
    have hzero : Engine.stateAt (.delay run.initial) w.bits 0 =
        DelayStructuralControl.initial := rfl
    have hm : run.mode = mu := rfl
    have hp : run.parity = p := rfl
    simpa only [R5StarTravelHandoffSeams.column_origin_first,hr,hzero,hm,hp,
      Position.translate,zero_add] using hh
  have hfirst := R5StarFupLinks.head?_flatMap hn
    (fun c : Fin run.word.bits.length =>
      placed f ((SourcePiece.delayStation run c).moves f.turn)) hh'
  change ((R5StarArmPasses.delayPieces run).flatMap
    fun P => placed f (P.moves f.turn)).head? = _
  simpa only [R5StarArmPasses.delayPieces, List.flatMap_append,
    List.flatMap_map] using R5StarFupLinks.head?_append_of hfirst

/-- First and last endpoint coordinates are adjacent in the real shifted
frame. The turn fixes ±z, so the child receives its parent on zm. -/
private theorem shear_neighbor (f : NativeFrame) :
    Position.translate zm.step
      ((f.shift (pos 0 17 (-7))).place (pos (-1) 1 1)) =
      f.place (pos (-1) 18 (-7)) := by
  rw [R5StarPredSeams.frame_shift_place]
  have hz : OwnedFrame.turnJ f.turn zm = zm := by
    exact R5StarTravelHandoffSeams.turn_zm f.turn
  have hpos : nbr (pos (-1) 18 (-6)) zm = pos (-1) 18 (-7) := by
    funext a
    fin_cases a <;> simp [nbr,pos,zm,Direction.step,
      AxisSign.coefficient,Pi.single_apply] <;> omega
  have hsum : pos 0 17 (-7) + pos (-1) 1 1 = pos (-1) 18 (-6) := by
    funext a; fin_cases a <;> simp [pos]
  rw [hsum]
  have hs := R5StarDeliveryLinks.place_step f (pos (-1) 18 (-6)) zm
  rw [hz] at hs
  rw [← hs]
  exact congrArg f.place hpos

/-- The one positive launch face between full installed tiles.
The source gate is not substituted for the reader. -/
private theorem link_plain (f : NativeFrame) (g : String)
    (gate reader : PhysicalTile 3 String)
    (hg : gate zp = some g) (hr : reader zm = some g) :
    SLink
      (f.place (pos (-1) 18 (-7)), plainTile f.turn gate)
      ((f.shift (pos 0 17 (-7))).place (pos (-1) 1 1),
        plainTile f.turn reader) := by
  have hz : OwnedFrame.turnJ f.turn zm = zm := by
    exact R5StarTravelHandoffSeams.turn_zm f.turn
  have hp : OwnedFrame.turnJ f.turn zp = zp := by
    exact R5StarTravelHandoffSeams.turn_zp f.turn
  have hsrc : (plainTile f.turn gate) zp =
      some (FrozenFrames.label f.turn g) := by
    rw [R5StarOutgoingSource.plainTile_eq,← hp,
      OwnedFrame.tile_face,hg]
    rfl
  have hdst : (plainTile f.turn reader) zm =
      some (FrozenFrames.label f.turn g) := by
    rw [R5StarOutgoingSource.plainTile_eq,← hz,
      OwnedFrame.tile_face,hr]
    rfl
  exact R5StarDeliveryLinks.sLink_of_port zm (shear_neighbor f)
    (FrozenFrames.label f.turn g) hdst
    (by simpa only [show zm.opposite = zp by decide] using hsrc)

/-- The DELAY reader has the source F0 north spelling (NOT .gate/@F1).
Only its incoming zm face is used. -/
private theorem delay_north_face (f : NativeFrame)
    (mu : DelayStructuralControl.Mode) (p : DelayStructuralControl.Parity)
    (b : Bool) :
    (delayTile f.turn
       (DelayStructuralReader.readerTile mu p DelayStructuralControl.initial b .lu)) zm =
     some (FrozenFrames.label f.turn
       (DelayStructuralNorthSpelling.spell mu
         (.lo p DelayStructuralControl.initial 3))) := by
  change (DelayDepositFBoundary.dlyRenderedTile f.turn
    (DelayStructuralReader.readerTile mu p DelayStructuralControl.initial b .lu)) zm = _
  rw [DelayDepositFBoundary.dlyRenderedTile_face]
  have hz : ((FrameAction.standard String).rotDir f.turn).symm zm = zm := by
    generalize f.turn = j
    fin_cases j <;> rfl
  rw [hz]
  simp only [DelayStructuralReader.readerTile, Option.map_some]
  change some (DelayDepositRepairLabels.boundaryRendered
    (.north mu (.lo p DelayStructuralControl.initial 3)) f.turn) = _
  congr 1
  unfold DelayDepositRepairLabels.boundaryRendered
  change FamilyF0DelayTagged.render
      (DelayStructuralNorthSpelling.spell mu (.lo p DelayStructuralControl.initial 3),
        (0 : Fin 4)+f.turn) =
    FrozenFrames.label f.turn
      (DelayStructuralNorthSpelling.spell mu (.lo p DelayStructuralControl.initial 3))
  rw [zero_add,DelayDepositP5Boundary.render_eq_frame,DelayDepositP5Boundary.frozen_eq_frame]

private theorem link_delay (f : NativeFrame) (mu : DelayStructuralControl.Mode)
    (p : DelayStructuralControl.Parity) (gate : PhysicalTile 3 String) (b : Bool)
    (hg : gate zp = some
      (DelayStructuralNorthSpelling.spell mu (.lo p DelayStructuralControl.initial 3))) :
    SLink
      (f.place (pos (-1) 18 (-7)),plainTile f.turn gate)
      ((f.shift (pos 0 17 (-7))).place (pos (-1) 1 1),
        delayTile f.turn (DelayStructuralReader.readerTile mu p
          DelayStructuralControl.initial b .lu)) := by
  have hp : OwnedFrame.turnJ f.turn zp = zp := by
    exact R5StarTravelHandoffSeams.turn_zp f.turn
  have hsrc :
      (plainTile f.turn gate) zp =
        some (FrozenFrames.label f.turn
          (DelayStructuralNorthSpelling.spell mu
            (.lo p DelayStructuralControl.initial 3))) := by
    rw [R5StarOutgoingSource.plainTile_eq,←hp,
      OwnedFrame.tile_face,hg]
    rfl
  exact R5StarDeliveryLinks.sLink_of_port zm (shear_neighbor f) _
    (delay_north_face f mu p b)
    (by simpa only [show zm.opposite = zp by decide] using hsrc)

/-- **PUBLIC TDN interpass seam, all j<11.** Both sides are the exact
fully flattened original passPieces, source passNext is the literal outgoing
target, source word is the original written output, and positivity follows
from the scheduled At. No future registration premise. -/
theorem scheduled_tdn_interpass
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (j : Fin 11) (p : Bool) (f : NativeFrame)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i
      ⟨w,.tdn j.castSucc p⟩ f) :
    let piece := SourcePiece.tdnRoute w j.castSucc p
    let f' := f.shift (pos 0 17 (-7))
    let w' := w.write piece.output
    let ctx : RunContext := ⟨w',.tdn j.succ (!p)⟩
    R5StarArmPasses.passNext ⟨w,.tdn j.castSucc p⟩ f =
       some (.outgoing ctx f') ∧
    R5StarFupLinks.Seam
      ((R5StarArmPasses.passPieces ⟨w,.tdn j.castSucc p⟩).flatMap
        fun P => placed f (P.moves f.turn))
      ((R5StarArmPasses.passPieces ctx).flatMap
        fun Q => placed f' (Q.moves f'.turn)) := by
  dsimp only
  let piece := SourcePiece.tdnRoute w j.castSucc p
  let f' := f.shift (pos 0 17 (-7))
  let w' := w.write piece.output
  let ctx : RunContext := ⟨w',.tdn j.succ (!p)⟩
  have hL : 0 < w.bits.length := by
    have hl := hA.2.2.1
    have hp := R5PayloadScale.two_le_wordLengthR5 n
    change w.bits.length = _ at hl
    omega
  have houtput : w'.bits.length = w.bits.length := by
    change (Engine.output (.tdn j.castSucc) w.bits).length = w.bits.length
    exact R5StarDelayGeneration.output_length _ _
  have hL' : 0 < w'.bits.length := by omega
  have htarget :
      R5StarArmPasses.passNext ⟨w,.tdn j.castSucc p⟩ f =
        some (.outgoing ctx f') := by
    unfold R5StarArmPasses.passNext
    rw [last_piece_tdn]
    change (SourcePiece.tdnRoute w j.castSucc p).handoff f =
      some (.outgoing ctx f')
    have hj : j.castSucc.val < 11 := j.isLt
    simp only [SourcePiece.handoff, dif_pos hj]
    rfl
  have hbefore := tdn_flat_last w j.castSucc p f
  have hafter := next_tdn_head w' j.succ (!p) f' hL'
  have hlab :
      TdnStructuralCore.nextLaunch j.castSucc p =
        TdnStructuralCore.lo j.succ (!p) 3 :=
    TdnStructuralCore.nextLaunch_before_last j p
  have hsource :
      (GlueLift.liftTile (R5TdnRouteJ.spellT j.castSucc p)
        (R5TdnRouteJ.roleTileL
          (.base (.head R5NativeKeyData.gateIdx)))) zp =
      some (TdnStructuralCore.lo j.succ (!p) 3) := by
    rw [tdn_gate_zp, hlab]
  have hreader :
      (R5Lift1J.relabel (R5TdnStructJ.spellN j.succ (!p)
        (w'.bits[0]'hL')) (R5Lift1J.readerTileL false .lu)) zm =
        some (TdnStructuralCore.lo j.succ (!p) 3) :=
    R5StarTdmTdnParents.tdn_station_head_input j.succ (!p) _
  have hs := link_plain f (TdnStructuralCore.lo j.succ (!p) 3)
    _ _ hsource hreader
  refine ⟨htarget,?_⟩
  intro a b ha hb
  rw [hbefore] at ha
  rw [hafter] at hb
  cases ha
  cases hb
  change SLink _ _
  have ht : f'.turn = f.turn := rfl
  rw [ht]
  exact hs

/-- **PUBLIC TDM0→1 and TDM1→2**, with the pass index encoded as Fin 2
rather than an extra future-pass premise. -/
theorem scheduled_tdm_interpass
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (j : Fin 2) (mu p : Bool) (f : NativeFrame)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i
      ⟨w,.tdm j.castSucc mu p⟩ f) :
    let piece := SourcePiece.tdmRoute w j.castSucc mu p
    let f' := f.shift (pos 0 17 (-7))
    let w' := w.write piece.output
    let ctx : RunContext := ⟨w',.tdm j.succ mu (!p)⟩
    R5StarArmPasses.passNext ⟨w,.tdm j.castSucc mu p⟩ f =
      some (.outgoing ctx f') ∧
    R5StarFupLinks.Seam
      ((R5StarArmPasses.passPieces ⟨w,.tdm j.castSucc mu p⟩).flatMap
        fun P => placed f (P.moves f.turn))
      ((R5StarArmPasses.passPieces ctx).flatMap
        fun Q => placed f' (Q.moves f'.turn)) := by
  dsimp only
  let piece := SourcePiece.tdmRoute w j.castSucc mu p
  let f' := f.shift (pos 0 17 (-7))
  let w' := w.write piece.output
  let ctx : RunContext := ⟨w',.tdm j.succ mu (!p)⟩
  have hL : 0 < w.bits.length := by
    have hl := hA.2.2.1
    have hp := R5PayloadScale.two_le_wordLengthR5 n
    change w.bits.length = _ at hl
    omega
  have houtput : w'.bits.length = w.bits.length := by
    change (Engine.output (.tdm j.castSucc) w.bits).length = w.bits.length
    exact R5StarDelayGeneration.output_length _ _
  have hL' : 0 < w'.bits.length := by omega
  have htarget :
      R5StarArmPasses.passNext ⟨w,.tdm j.castSucc mu p⟩ f =
        some (.outgoing ctx f') := by
    unfold R5StarArmPasses.passNext
    rw [last_piece_tdm]
    change (SourcePiece.tdmRoute w j.castSucc mu p).handoff f =
      some (.outgoing ctx f')
    have hj : j.castSucc.val < 2 := j.isLt
    simp only [SourcePiece.handoff, dif_pos hj]
    rfl
  have hbefore := tdm_flat_last w j.castSucc mu p f
  have hafter := next_tdm_head w' j.succ mu (!p) f' hL'
  have hlaunch :
      TdmStructuralRouteFamily.nextLaunch j.castSucc mu p =
        TdmStructuralNorth.lo j.succ mu (!p) 3 := by
    have hj : j.castSucc.val < 2 := j.isLt
    simp only [TdmStructuralRouteFamily.nextLaunch, dif_pos hj]
    rfl
  have hsource :
      (GlueLift.liftTile
        (R5StarOutgoingSource.tdmRouteSpell j.castSucc mu p)
        (R5TdnRouteJ.roleTileL
          (.base (.head R5NativeKeyData.gateIdx)))) zp =
      some (TdmStructuralNorth.lo j.succ mu (!p) 3) := by
    rw [tdm_gate_zp, hlaunch]
  have hreader :
      (R5Lift1J.relabel (R5StarTdmStationParents.tdmSpell
        j.succ mu (!p) (w'.bits[0]'hL'))
        (R5Lift1J.readerTileL false .lu)) zm =
      some (TdmStructuralNorth.lo j.succ mu (!p) 3) :=
    R5StarArmParents.tdm_station_head_input j.succ mu (!p) _
  have hs := link_plain f (TdmStructuralNorth.lo j.succ mu (!p) 3)
    _ _ hsource hreader
  refine ⟨htarget,?_⟩
  intro a b ha hb
  rw [hbefore] at ha
  rw [hafter] at hb
  cases ha
  cases hb
  have ht : f'.turn = f.turn := rfl
  rw [ht]
  exact hs

/-- **PUBLIC TDM2→DELAY generation 0**. The target is a NEW original
DelayRun, whose word is the actual stageRow at generation zero. Its first
tile is really delayTile; no alternative or future-generation word. -/
theorem scheduled_tdm2_delay_seam
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (mu p : Bool) (f : NativeFrame)
    (hA : R5StarOutgoingEnvelope.At n root bay s idx i
      ⟨w,.tdm ⟨2,by omega⟩ mu p⟩ f) :
    let piece := SourcePiece.tdmRoute w ⟨2,by omega⟩ mu p
    let f' := f.shift (pos 0 17 (-7))
    let w' := w.write piece.output
    let run : R5StarOutgoingSource.DelayRun :=
      ⟨w',f',TdmStructuralRouteFamily.delayMode mu,
        TdmStructuralRouteFamily.delayParity (!p),0⟩
    let ctx : RunContext := ⟨run.word,.delay run⟩
    R5StarArmPasses.passNext ⟨w,.tdm ⟨2,by omega⟩ mu p⟩ f =
      some (.outgoing ctx f') ∧
    R5StarFupLinks.Seam
      ((R5StarArmPasses.passPieces ⟨w,.tdm ⟨2,by omega⟩ mu p⟩).flatMap
        fun P => placed f (P.moves f.turn))
      ((R5StarArmPasses.passPieces ctx).flatMap
        fun Q => placed f' (Q.moves f'.turn)) := by
  dsimp only
  let j : Fin 3 := ⟨2,by omega⟩
  let piece := SourcePiece.tdmRoute w j mu p
  let f' := f.shift (pos 0 17 (-7))
  let w' := w.write piece.output
  let run : R5StarOutgoingSource.DelayRun :=
    ⟨w',f',TdmStructuralRouteFamily.delayMode mu,
      TdmStructuralRouteFamily.delayParity (!p),0⟩
  let ctx : RunContext := ⟨run.word,.delay run⟩
  have hL : 0 < w.bits.length := by
    have hl := hA.2.2.1
    have hp := R5PayloadScale.two_le_wordLengthR5 n
    change w.bits.length = _ at hl
    omega
  have houtput : w'.bits.length = w.bits.length := by
    change (Engine.output (.tdm j) w.bits).length = w.bits.length
    exact R5StarDelayGeneration.output_length _ _
  have hL' : 0 < w'.bits.length := by omega
  have hstage : run.word.bits =
      DelayStructuralWord.stageRow w'.bits 0 := rfl
  have hstage0 : run.word.bits = w'.bits := rfl
  have htarget :
      R5StarArmPasses.passNext ⟨w,.tdm j mu p⟩ f =
        some (.outgoing ctx f') := by
    unfold R5StarArmPasses.passNext
    rw [last_piece_tdm]
    change (SourcePiece.tdmRoute w j mu p).handoff f =
      some (.outgoing ctx f')
    simp only [SourcePiece.handoff, dif_neg (by decide : ¬ j.val < 2)]
    rfl
  have hbefore := tdm_flat_last w j mu p f
  have hafter := next_delay_head w' f'
    (TdmStructuralRouteFamily.delayMode mu)
    (TdmStructuralRouteFamily.delayParity (!p)) hL'
  have hlaunch :
      TdmStructuralRouteFamily.nextLaunch j mu p =
        DelayStructuralNorthSpelling.spell
          (TdmStructuralRouteFamily.delayMode mu)
          (.lo (TdmStructuralRouteFamily.delayParity (!p))
            DelayStructuralControl.initial 3) := by
    simp [TdmStructuralRouteFamily.nextLaunch, j]
  have hsource :
      (GlueLift.liftTile (R5StarOutgoingSource.tdmRouteSpell j mu p)
        (R5TdnRouteJ.roleTileL
          (.base (.head R5NativeKeyData.gateIdx)))) zp =
        some (DelayStructuralNorthSpelling.spell
          (TdmStructuralRouteFamily.delayMode mu)
          (.lo (TdmStructuralRouteFamily.delayParity (!p))
            DelayStructuralControl.initial 3)) := by
    rw [tdm_gate_zp,hlaunch]
  have hs := link_delay f
    (TdmStructuralRouteFamily.delayMode mu)
    (TdmStructuralRouteFamily.delayParity (!p))
    (GlueLift.liftTile (R5StarOutgoingSource.tdmRouteSpell j mu p)
      (R5TdnRouteJ.roleTileL (.base (.head R5NativeKeyData.gateIdx))))
    (w'.bits[0]'hL') hsource
  refine ⟨htarget,?_⟩
  intro a b ha hb
  rw [hbefore] at ha
  rw [hafter] at hb
  cases ha
  cases hb
  have ht : f'.turn = f.turn := rfl
  rw [ht]
  exact hs

end
end Tile.Section4.Round3.R5StarNegativeShearHandoffSeams

#print axioms Tile.Section4.Round3.R5StarNegativeShearHandoffSeams.scheduled_tdn_interpass
#print axioms Tile.Section4.Round3.R5StarNegativeShearHandoffSeams.scheduled_tdm_interpass
#print axioms Tile.Section4.Round3.R5StarNegativeShearHandoffSeams.scheduled_tdm2_delay_seam

#check @Tile.Section4.Round3.R5StarNegativeShearHandoffSeams.scheduled_tdn_interpass

#check @Tile.Section4.Round3.R5StarNegativeShearHandoffSeams.scheduled_tdm_interpass

#check @Tile.Section4.Round3.R5StarNegativeShearHandoffSeams.scheduled_tdm2_delay_seam
