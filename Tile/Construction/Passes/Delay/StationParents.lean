/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.DeliveryMoves
import Tile.Construction.Passes.Lift.PaintChain
import Tile.Construction.Passes.Delay.StageJ
import Tile.Construction.Passes.Delay.StationRoute
import Tile.Construction.Passes.Delay.DepositFBoundary

/-!
# Positive parent links inside the original DELAY station

The existing reference RouteOK proof supplies each positive source bond.
Its full tiles are transported through the installed DELAY renderer,
including the exceptional gate's frame tag, and the original native frame.
No joint-system receiver exclusivity is needed for these positive links.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StationParents

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.Stage.J
open Tile.Construction.Passes.Out.OutgoingSource (DelayRun NativeFrame SourcePiece Engine
    columnOrigin delayTile)
open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)
open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

/-! 1. Generic reference RouteOK gives consecutive positive bonds. -/

/-- One checked station step supplies the *positive source bond*. It is
obtained from indexedIncoming and canonical index soundness, not merely
from adjacency, or from a fabricated GoodStep certificate. -/
private theorem localStep_positive
    {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    {B : Finset (Position 3)} {a b : PhysicalMove 3 L}
    {out : Direction 3}
    (h : LocalStepOK S index B ⟨a, out, b⟩) :
    ∃ e : Direction 3,
      nbr a.1 e = b.1 ∧
      0 < bondStrength S.glue.interactionLaw a.2 b.2 e := by
  obtain ⟨hpos, _, hrecv, _⟩ := h
  refine ⟨out, hpos, ?_⟩
  have hm : b.2 ∈ incomingTiles S a.2 out := by
    rw [← indexedIncoming_eq_incomingTiles S index hindex a.2 out]
    rw [hrecv]
    exact Finset.mem_singleton_self _
  have hb := (mem_incomingTiles.mp hm).2
  rw [← bondStrength_reverse]
  simpa only [bondStrength, Direction.opposite_opposite] using hb

/-- Generic RouteOK recursion, preserving its source occupancy update.
Each adjacent source step is mapped by a genuine positive-bond MoveMap. -/
theorem routeOK_bondChain
    {L : Type} [DecidableEq L]
    (S : System 3 L) (index : PortIndex 3 L)
    (hindex : index.checkB S.tileSet = true)
    (F : Tile.Construction.Passes.Lift.PaintChain.MoveMap S.glue) :
    ∀ (B : Finset (Position 3)) (route : List (PhysicalMove 3 L)),
      RouteOK S index B route →
      Tile.Construction.Passes.Lift.PaintChain.BondChain (route.map F.apply)
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | B, a :: b :: rest, h => by
      obtain ⟨out, hstep⟩ := h.1
      obtain ⟨e, hp, hb⟩ :=
        localStep_positive S index hindex hstep
      exact ⟨F.bonds a b e hp hb,
        routeOK_bondChain S index hindex F
          (insert a.1 B) (b :: rest) h.2⟩

/-! 2. The real DELAY renderer, native frame and exact column offset. -/

/-- Facewise equality with the installed DELAY renderer. The fixed source
gate's taggedSpell tag (possibly F1) is retained by boundaryRendered.
This is not plainTile, nor Tile.Construction.Frames.Frozen.tile of an untagged String tile. -/
private theorem rotated_delay_tile (j : Fin 4)
    (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow j.val)
      (GlueLift.liftTile
        (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) t) =
    delayTile j t := by
  funext e
  change (t ((Tile.Construction.Native.QT.rhoPow j.val).inverse.rotateDirection e)).map
    (fun g => Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g j) =
      Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j t e
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
  rfl

/-- The source reference system is used ONLY for its verified positive
bonds; the post-map system is the existing concrete native String platform.
Composition order: source label spelling, original source +32*c offset,
exact outer quarter turn, exact native frame origin. -/
def delayFrameMap (f : NativeFrame) (v : Position 3) :
    Tile.Construction.Passes.Lift.PaintChain.MoveMap refDly.glue :=
  ((Tile.Construction.Passes.Lift.PaintChain.MoveMap.translate f.origin).comp
    (Tile.Construction.Passes.Lift.PaintChain.MoveMap.rotate
        (Tile.Construction.Native.QT.rhoPow f.turn.val))).comp
    ((Tile.Construction.Passes.Lift.PaintChain.MoveMap.translate v).comp
      (Tile.Construction.Passes.Lift.PaintChain.MoveMap.relabel (G := refDly.glue)
        (fun g : Tile.Construction.Passes.Delay.Core.Label =>
          Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered g f.turn)))

/-- Exactly the expression emitted by the real SourcePiece and placed:
the *tile* is delayTile f.turn; the *position* includes columnOrigin before
outer rotation/translation. No modification of its six-face function. -/
theorem delayFrameMap_apply
    (f : NativeFrame) (v : Position 3)
    (m : PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label) :
    (delayFrameMap f v).apply m =
      (f.place (Position.translate v m.1), delayTile f.turn m.2) := by
  simp only [delayFrameMap, Tile.Construction.Passes.Lift.PaintChain.MoveMap.comp_apply,
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.translate_apply,
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.rotate_apply,
    Tile.Construction.Passes.Lift.PaintChain.MoveMap.relabel_apply]
  rw [rotated_delay_tile]
  rfl

/-! 3. Native BondChain has exactly the SLink orientation required by
Tile.Construction.Intake.DeliveryLinks.Serial. -/

theorem bondChain_serial (l : List Tile.Construction.Passes.Lift.PaintChain.SMove)
    (hc : Tile.Construction.Passes.Lift.PaintChain.BondChain l) :
    Serial l := by
  intro i hi
  obtain ⟨e, hp, hb⟩ :=
    Tile.Construction.Passes.Lift.PaintChain.bondChain_index l hc i hi
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond
      ((l[i]'(by omega)).2 e) ((l[i + 1]'hi).2 e.opposite) at hb
  obtain ⟨g, hleft, hright, _⟩ :=
    (GluePhysics.bond_pos_iff _ _ _).mp hb
  refine Tile.Construction.Intake.DeliveryLinks.sLink_of_port e.opposite ?_ g hright ?_
  · change nbr (l[i + 1]'hi).1 e.opposite = (l[i]'(by omega)).1
    rw [← hp]
    exact nbr_nbr_opposite _ _
  · simpa only [Direction.opposite_opposite] using hleft

/-! 4. Exact emitted DELAY station, and nothing beyond that station. -/

theorem delayStation_serial (run : DelayRun)
    (c : Fin run.word.bits.length) (f : NativeFrame) :
    Serial (placed f ((SourcePiece.delayStation run c).moves f.turn)) := by
  let s := Engine.stateAt (.delay run.initial) run.word.bits c.val
  let b := run.word.bits[c.val]'c.isLt
  let station := Tile.Construction.Passes.Delay.Station.stationPiece run.mode run.parity s b
  let off := columnOrigin run.word.bits.length c.val

  -- The reference U4 theorem is independent of the final blocker flag.
  -- Choose false; this is not an assumption on the original DELAY run.
  have hr :
      RouteOK refDly (canonicalIndex refDly.tileSet)
        (Tile.Construction.Passes.Delay.StationRoute.stationInitial
          run.mode run.parity s b false) station := by
    have h := Tile.Construction.Passes.Delay.StationRoute.wholeStation_route
      refDly refDly_tileSet refDly_pos
      run.mode run.parity s b false
    rw [Tile.Construction.Passes.Delay.StationRoute.wholeStation_template run.mode run.parity s b]
        at h
    change RouteOK refDly (canonicalIndex refDly.tileSet)
      (Tile.Construction.Passes.Delay.StationRoute.stationInitial
        run.mode run.parity s b false) station at h
    exact h

  -- Construct source positive bonds from the actual indexed RouteOK,
  -- then map the FULL tiles through the original installed renderer.
  have hc : Tile.Construction.Passes.Lift.PaintChain.BondChain
      (station.map (delayFrameMap f off).apply) :=
    routeOK_bondChain refDly (canonicalIndex refDly.tileSet)
      (canonicalIndex_checkB refDly.tileSet)
      (delayFrameMap f off) _ _ hr

  have hlist :
      station.map (delayFrameMap f off).apply =
        placed f ((SourcePiece.delayStation run c).moves f.turn) := by
    simp only [placed,SourcePiece.moves,List.map_map]
    change station.map (delayFrameMap f off).apply =
      station.map (fun m => (f.place (Position.translate off m.1),delayTile f.turn m.2))
    apply List.map_congr_left
    intro m hm
    exact delayFrameMap_apply f off m

  have hs : Serial (station.map (delayFrameMap f off).apply) :=
    bondChain_serial _ hc
  rw [hlist] at hs
  exact hs

/-- A source DELAY face match keeps both full rendered tiles and the
original native frame. This includes the gate's exceptional frame tag. -/
theorem delay_frame_sLink (f : NativeFrame) (pa pb : Position 3)
    (ta tb : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) (e : Direction 3)
    (hp : nbr pa e=pb) (l : Tile.Construction.Passes.Delay.Core.Label)
    (ha : ta e=some l) (hb : tb e.opposite=some l) :
    SLink (f.place pa,delayTile f.turn ta) (f.place pb,delayTile f.turn tb) := by
  have hbond : 0 < bondStrength refDly.glue.interactionLaw ta tb e := by
    change 0 < refDly.glue.bond (ta e) (tb e.opposite)
    rw [ha,hb,GluePhysics.bond_same]
    exact refDly_pos l
  have hm := (delayFrameMap f 0).bonds (pa,ta) (pb,tb) e hp hbond
  have hs := bondChain_serial
    [(delayFrameMap f 0).apply (pa,ta),(delayFrameMap f 0).apply (pb,tb)] ⟨hm,trivial⟩
    0 (by simp)
  change SLink ((delayFrameMap f 0).apply (pa,ta))
    ((delayFrameMap f 0).apply (pb,tb)) at hs
  simpa only [delayFrameMap_apply,Position.translate,zero_add] using hs

#check @delayStation_serial
#print axioms delayStation_serial
#print axioms delay_frame_sLink
end
end Tile.Construction.Passes.Delay.StationParents
