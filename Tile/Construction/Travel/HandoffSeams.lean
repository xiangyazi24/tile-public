/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Arm.Parents
import Tile.Construction.Tower.PredSeams
import Tile.Construction.Passes.Tdm.TdnParents
import Tile.Construction.Travel.J
import Tile.Construction.Passes.Delay.DepositFBoundary
import Tile.Construction.Passes.Delay.DepositTravelBoundary

/-! Actual original TRAVEL handoffs to all four recipient families.
The emitted source omits the reference LU. Its sole receiving face forces
the exit direction; the seam then uses each real complete first reader. -/
set_option autoImplicit false
namespace Tile.Construction.Travel.HandoffSeams

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock (pos xm xp zm zp)
open Tile.Construction.Passes.Lift.PaintChain
open Tile.Construction.Passes.Out.OutgoingSource
  (NativeFrame WordVersion Engine SourcePiece RunContext StringMove
   plainTile delayTile columnOrigin)
open Tile.Construction.Intake.DeliveryLinks (Move SLink)
open Tile.Construction.Intake.DeliveryMoves (placed)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)
open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)
noncomputable section

attribute [local irreducible] Tile.Construction.Passes.Lift.PaintChain.BondChain

private abbrev Key := Tile.Construction.Travel.TrvKey.Key
private abbrev TParity := Tile.Construction.Passes.Delay.Control.Parity

/-- Original source: a complete route's body, omitting the reference LU. -/
theorem reference_last_bond
    (p : TParity) (k : Key) (m : Nat) (a : Tile.Construction.Passes.Lift.PaintChain.SMove)
    (ha : (Tile.Construction.Travel.J.trvRoute p k m).getLast? = some a) :
    Tile.Construction.Passes.Lift.PaintChain.Bonds a
      (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,1),
       relabel (Tile.Construction.Travel.J.portSpell p k)
           Tile.Construction.Passes.Out.BtermLiftJ.luTile) := by
  let g : Tile.Construction.Family.SelectKeyedRoute.Port → String :=
    Tile.Construction.Travel.J.portSpell p k
  let F := Tile.Construction.Passes.Lift.PaintChain.MoveMap.relabel
    (G := Tile.Construction.Passes.Out.BtermLiftJ.refSys.glue) g
  let body := (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).map F.apply
  let ex : Tile.Construction.Passes.Lift.PaintChain.SMove :=
    (Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,1),
     relabel g Tile.Construction.Passes.Out.BtermLiftJ.luTile)
  have hF : F.apply = Tile.Construction.Passes.Lift.Lift1J.relabelMove g := rfl
  have hex : F.apply (Tile.Construction.Passes.Out.BtermLiftJ.toMove
      (Tile.Construction.Passes.Out.BtermLiftJ.sh 0)
      Tile.Construction.Passes.Out.BtermLiftJ.luEntry) = ex := by
    apply Prod.ext
    · change Tile.Construction.Passes.Out.BtermLiftJ.P ((0,18,1) + (32*(0 : Int)-1,0,0)) =
        Tile.Construction.Passes.Out.BtermLiftJ.P (-1,18,1)
      decide
    · rfl
  have hc : Tile.Construction.Passes.Lift.PaintChain.BondChain (body ++ [ex]) := by
    have h := Tile.Construction.Passes.Lift.PaintChain.goodRoute_bondChain
      Tile.Construction.Passes.Out.BtermLiftJ.refSys F
      (Tile.Construction.Passes.Out.BtermLiftJ.P (Tile.Construction.Passes.Out.BtermLiftJ.headCell
          m))
      (Tile.Construction.Passes.Out.BtermLiftJ.routeM m)
      (Tile.Construction.Passes.Out.BtermLiftJ.good_route m)
    simpa only [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,List.map_append,
        List.map_singleton,
      hex,body] using h
  have hn : Tile.Construction.Passes.Out.BtermLiftJ.bodyM m ≠ [] := by
    have ht : 0 < Tile.Construction.Passes.Out.BtermLiftJ.tailPiece.length := by
      rw [Tile.Construction.Passes.Out.BtermLiftJ.tailPiece_cons]; simp
    intro hz
    have he := congrArg List.length hz
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.bodyM, List.length_append,
      List.length_map, List.length_nil] at he
    omega
  have hbne : body ≠ [] := by
    intro hz
    cases hs : Tile.Construction.Passes.Out.BtermLiftJ.bodyM m with
    | nil => exact hn hs
    | cons x xs => simp [body,hs] at hz
  have hlast : body.getLast? = some a := by
    have he :
        Tile.Construction.Travel.J.trvRoute p k m =
          (Tile.Construction.Passes.Out.BtermLiftJ.P
              (Tile.Construction.Passes.Out.BtermLiftJ.headCell m),
           relabel (Tile.Construction.Travel.J.spellRL p k) Tile.Construction.Travel.J.tail0RL) ::
               body := by
      simp only [Tile.Construction.Travel.J.trvRoute,Tile.Construction.Travel.J.outRouteRL,
          List.map_cons,List.map_map,
        body,hF,relabelMove,Tile.Construction.Passes.Lift.Lift1J.relabel_relabel,g,
            Tile.Construction.Travel.J.portSpell,
        Function.comp_def] <;> rfl
    rw [he] at ha
    cases hb : body with
    | nil => exact False.elim (hbne hb)
    | cons x xs =>
        simp only [hb, List.getLast?_cons_cons] at ha
        simpa only [hb] using ha
  exact Tile.Construction.Passes.Lift.PaintChain.BondChain.last_bonds ex body a hc hlast

/-- Unlike a free direction witness, the reference has a single nonblank
receiving face. Consequently the last emitted tile is at (-1,18,0),
with the source launch on its actual zp port. -/
theorem reference_forces_zp
    (p : TParity) (k : Key) (m : Nat) (a : Tile.Construction.Passes.Lift.PaintChain.SMove)
    (ha : (Tile.Construction.Travel.J.trvRoute p k m).getLast? = some a) :
    a.1 = pos (-1) 18 0 ∧
    a.2 zp = some (Tile.Construction.Travel.TrvRoute.nextLaunch p k) := by
  obtain ⟨e, hp, hb⟩ := reference_last_bond p k m a ha
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (a.2 e)
    ((relabel (Tile.Construction.Travel.J.portSpell p k)
        Tile.Construction.Passes.Out.BtermLiftJ.luTile) e.opposite) at hb
  obtain ⟨l, hsrc, hrecv, -⟩ :=
    (GluePhysics.bond_pos_iff Tile.Construction.Platform.TileNumbering.glue _ _).mp hb
  have he : e.opposite = zm := by
    by_contra h
    have hn :
      (relabel (Tile.Construction.Travel.J.portSpell p k)
          Tile.Construction.Passes.Out.BtermLiftJ.luTile) e.opposite = none := by
      simp [relabel,Tile.Construction.Passes.Out.BtermLiftJ.luTile,
        show Tile.Construction.Family.SelectKeyedRoute.zm = zm by decide,h]
    rw [hn] at hrecv
    cases hrecv
  have he' : e = zp := by
    have ht := congrArg Direction.opposite he
    simpa only [Direction.opposite_opposite, show zm.opposite = zp by decide] using ht
  subst e
  have hlabel : l = Tile.Construction.Travel.TrvRoute.nextLaunch p k := by
    have hx := Tile.Construction.Travel.J.exit_launch p k
    exact Option.some.inj (hrecv.symm.trans (by
      simpa only [show Tile.Construction.Family.SelectKeyedRoute.zm = zm by decide,
        show zp.opposite = zm by decide] using hx))
  subst l
  change nbr a.1 zp = pos (-1) 18 1 at hp
  have hcell : nbr (pos (-1) 18 1) zm = a.1 := by
    rw [← hp]
    simpa only [show zp.opposite = zm by decide] using nbr_nbr_opposite a.1 zp
  constructor
  · have hn : nbr (pos (-1) 18 1) zm = pos (-1) 18 0 := by decide
    rw [hn] at hcell
    exact hcell.symm
  · exact hsrc

/-- In these quarter turns the launch axis is not rotated. -/
theorem turn_zm (j : Fin 4) : Tile.Construction.Family.OwnedFrame.turnJ j zm = zm := by
  fin_cases j <;> rfl

theorem turn_zp (j : Fin 4) : Tile.Construction.Family.OwnedFrame.turnJ j zp = zp := by
  fin_cases j <;> rfl

/-- The original unmodified source LO tile in each of four receiver classes;
these are complete six-face values, not reconstructed one-face tiles. -/
def originalFirst (p : TParity) (key : Key) (b : Bool) (j : Fin 4) :
    Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String :=
  match Tile.Construction.Travel.TrvKey.receiver key with
  | .trv mu =>
      plainTile j (Tile.Construction.Travel.TrvReader.readerTile p.flip
        (Tile.Construction.Travel.TrvControl.initial mu) b .lu)
  | .delay mu =>
      delayTile j (Tile.Construction.Passes.Delay.Reader.readerTile
        (Tile.Construction.Travel.TrvRoute.delayMode mu) p.flip
        Tile.Construction.Passes.Delay.Control.initial b .lu)
  | .tdm mu =>
      plainTile j (relabel
        (Tile.Construction.Passes.Tdm.StationParents.tdmSpell (0 : Fin 3)
          (Tile.Construction.Travel.TrvRoute.tdmMode mu) p.flip.toBool b)
        (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))
  | .tdn pass =>
      plainTile j (relabel (Tile.Construction.Passes.Tdn.StructJ.spellN pass p.flip.toBool b)
        (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))

/-- A source-relative first-word context identical to travelReceiver's
*outgoing* payload, including DELAY's generation-0 word. -/
def actualNextCtx (w : WordVersion) (p : TParity) (k : Key) (f : NativeFrame) :
    RunContext :=
  match Tile.Construction.Travel.TrvKey.receiver k with
  | .trv mu => ⟨w, .travel p.flip mu⟩
  | .delay mu =>
      let r : Tile.Construction.Passes.Out.OutgoingSource.DelayRun :=
        ⟨w, f, Tile.Construction.Travel.TrvRoute.delayMode mu, p.flip, 0⟩
      ⟨r.word, .delay r⟩
  | .tdm mu =>
      ⟨w, .tdm 0 (Tile.Construction.Travel.TrvRoute.tdmMode mu) p.flip.toBool⟩
  | .tdn j => ⟨w, .tdn j p.flip.toBool⟩

theorem actual_receiver (w : WordVersion) (p : TParity) (k : Key)
    (f : NativeFrame) :
    Tile.Construction.Passes.Out.OutgoingSource.travelReceiver w p k f =
      .outgoing (actualNextCtx w p k f) f := by
  cases k <;> rfl

/-- The suffix-indexed station origin is zero at actual column zero.
This does not replace the original station-origin recurrence. -/
theorem column_origin_first (L : Nat) :
    columnOrigin L 0 = (0 : Position 3) := by
  unfold columnOrigin Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  funext a
  simp [Position.translate_apply]

/-- Actual first TRAVEL block, including its full reader tile. -/
theorem first_trv (w : WordVersion) (p : TParity) (mu : Tile.Construction.Travel.TrvKey.Mode)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    ((Tile.Construction.Arm.Passes.passPieces ⟨w,.travel p.flip mu⟩).flatMap
      fun Q => placed f (Q.moves f.turn)).head? =
    some (f.place (pos (-1) 1 1),
      plainTile f.turn (Tile.Construction.Travel.TrvReader.readerTile p.flip
        (Tile.Construction.Travel.TrvControl.initial mu)
        (w.bits[0]'hL) .lu)) := by
  have h0 := Tile.Construction.Arm.Parents.travelStation_head w p.flip mu
    (⟨0,hL⟩ : Fin w.bits.length) f
  have hfirst :
      (placed f ((SourcePiece.travelStation w p.flip mu ⟨0,hL⟩).moves f.turn)).head? =
        some (f.place (pos (-1) 1 1),
          plainTile f.turn (Tile.Construction.Travel.TrvReader.readerTile p.flip
            (Tile.Construction.Travel.TrvControl.initial mu) (w.bits[0]'hL) .lu)) := by
    have hc : Engine.stateAt (.travel mu) w.bits 0 = Tile.Construction.Travel.TrvControl.initial
        mu := rfl
    simpa only [column_origin_first,hc,Position.translate,zero_add] using h0
  simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.travelPieces,
    List.flatMap_append,List.flatMap_map,Function.comp_def]
  exact Tile.Construction.Passes.Fup.Links.head?_append_of
    (Tile.Construction.Passes.Fup.Links.head?_flatMap hL _ hfirst)

/-- Actual first DELAY block. Generation 0 has the same original word and
initial control; the renderer is DELAY's delayTile, not plainTile. -/
theorem first_delay (w : WordVersion) (p : TParity) (mu : Tile.Construction.Travel.TrvKey.Mode)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    let run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun :=
      ⟨w,f,Tile.Construction.Travel.TrvRoute.delayMode mu,p.flip,0⟩
    ((Tile.Construction.Arm.Passes.passPieces ⟨run.word,.delay run⟩).flatMap
      fun Q => placed f (Q.moves f.turn)).head? =
    some (f.place (pos (-1) 1 1),
      delayTile f.turn (Tile.Construction.Passes.Delay.Reader.readerTile
        (Tile.Construction.Travel.TrvRoute.delayMode mu) p.flip
        Tile.Construction.Passes.Delay.Control.initial (w.bits[0]'hL) .lu)) := by
  dsimp only
  let run : Tile.Construction.Passes.Out.OutgoingSource.DelayRun :=
    ⟨w,f,Tile.Construction.Travel.TrvRoute.delayMode mu,p.flip,0⟩
  have hbits : run.word.bits = w.bits := rfl
  have hini : run.initial = Tile.Construction.Passes.Delay.Control.initial := by
    cases mu <;> rfl
  have hrun : 0 < run.word.bits.length := by simpa only [hbits] using hL
  have h0 := Tile.Construction.Arm.Parents.delayStation_head run
    (⟨0,hrun⟩ : Fin run.word.bits.length) f
  have hfirst :
      (placed f ((SourcePiece.delayStation run ⟨0,hrun⟩).moves f.turn)).head? =
        some (f.place (pos (-1) 1 1),
          delayTile f.turn (Tile.Construction.Passes.Delay.Reader.readerTile run.mode run.parity
            Tile.Construction.Passes.Delay.Control.initial (w.bits[0]'hL) .lu)) := by
    have hc : Engine.stateAt (.delay run.initial) w.bits 0 =
        Tile.Construction.Passes.Delay.Control.initial := hini
    simpa only [column_origin_first,hc,hbits,Position.translate,zero_add] using h0
  change ((Tile.Construction.Arm.Passes.delayPieces run).flatMap fun Q =>
    placed f (Q.moves f.turn)).head? = _
  simp only [Tile.Construction.Arm.Passes.delayPieces,List.flatMap_append,List.flatMap_map,
    Function.comp_def]
  exact Tile.Construction.Passes.Fup.Links.head?_append_of
    (Tile.Construction.Passes.Fup.Links.head?_flatMap hrun _ hfirst)

/-- The accepted native TDM head keeps its full source spelling. -/
theorem first_tdm (w : WordVersion) (p : TParity) (mu : Tile.Construction.Travel.TrvKey.Mode)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    ((Tile.Construction.Arm.Passes.passPieces
      ⟨w,.tdm 0 (Tile.Construction.Travel.TrvRoute.tdmMode mu) p.flip.toBool⟩).flatMap
      fun Q => placed f (Q.moves f.turn)).head? =
    some (f.place (pos (-1) 1 1),
      plainTile f.turn (relabel
        (Tile.Construction.Passes.Tdm.StationParents.tdmSpell (0 : Fin 3)
          (Tile.Construction.Travel.TrvRoute.tdmMode mu) p.flip.toBool (w.bits[0]'hL))
        (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
  have h0 := Tile.Construction.Arm.Parents.tdmStation_head w 0
    (Tile.Construction.Travel.TrvRoute.tdmMode mu) p.flip.toBool ⟨0,hL⟩ f
  have hfirst := h0
  simp only [column_origin_first,Position.translate,zero_add] at hfirst
  simp only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_append,List.flatMap_map,
    List.flatMap_singleton,Function.comp_def]
  exact Tile.Construction.Passes.Fup.Links.head?_append_of
    (Tile.Construction.Passes.Fup.Links.head?_flatMap hL _ hfirst)

/-- The accepted native TDN head is the genuine structural reader. -/
theorem first_tdn (w : WordVersion) (p : TParity) (pass : Fin 12)
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdn pass p.flip.toBool⟩).flatMap
      fun Q => placed f (Q.moves f.turn)).head? =
    some (f.place (pos (-1) 1 1),
      plainTile f.turn (relabel
        (Tile.Construction.Passes.Tdn.StructJ.spellN pass p.flip.toBool (w.bits[0]'hL))
        (Tile.Construction.Passes.Lift.Lift1J.readerTileL false .lu))) := by
  have h0 := Tile.Construction.Arm.Parents.tdnStation_head w pass p.flip.toBool ⟨0,hL⟩ f
  have hfirst := h0
  simp only [column_origin_first,Position.translate,zero_add] at hfirst
  simp only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_append,List.flatMap_map,
    List.flatMap_singleton,Function.comp_def]
  exact Tile.Construction.Passes.Fup.Links.head?_append_of
    (Tile.Construction.Passes.Fup.Links.head?_flatMap hL _ hfirst)

/-- The literal next-pass flattened source's first full move, for each of
the ELEVEN keys. Case splitting is over the fixed source key grammar, not
over any table, state, stock, or future path. -/
theorem actual_next_head (w : WordVersion) (p : TParity)
    (key : Key) (f : NativeFrame) (hL : 0 < w.bits.length) :
    ((Tile.Construction.Arm.Passes.passPieces (actualNextCtx w p key f)).flatMap
      fun Q => placed f (Q.moves f.turn)).head? =
    some (f.place (pos (-1) 1 1),
      originalFirst p key (w.bits[0]'hL) f.turn) := by
  cases key with
  | contD => exact first_trv w p .D f hL
  | contT => exact first_trv w p .T f hL
  | nextD => exact first_trv w p .D f hL
  | nextT => exact first_trv w p .T f hL
  | delayD => exact first_delay w p .D f hL
  | delayT => exact first_delay w p .T f hL
  | tdmD => exact first_tdm w p .D f hL
  | tdmT => exact first_tdm w p .T f hL
  | tdn0 => exact first_tdn w p 0 f hL
  | tdn1 => exact first_tdn w p 3 f hL
  | tdn3 => exact first_tdn w p 9 f hL

/-- DELAY's non-gate north LO is tagged at source frame zero and receives
one ordinary Tile.Construction.Frames.Frozen suffix. The gate is a DIFFERENT constructor
(.gate) with a source @F1 tag and is not rewritten here. -/
theorem delay_first_frozen_face
    (j : Fin 4) (mu : Tile.Construction.Travel.TrvKey.Mode) (p : TParity) (b : Bool) :
    (delayTile j (Tile.Construction.Passes.Delay.Reader.readerTile
      (Tile.Construction.Travel.TrvRoute.delayMode mu) p.flip
      Tile.Construction.Passes.Delay.Control.initial b .lu)) zm =
      some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Travel.TrvRoute.delayLaunch p.flip mu)) := by
  change (Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile j
    (Tile.Construction.Passes.Delay.Reader.readerTile (Tile.Construction.Travel.TrvRoute.delayMode
        mu)
      p.flip Tile.Construction.Passes.Delay.Control.initial b .lu)) zm = _
  rw [Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile_face]
  have hz : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm zm = zm := by
    fin_cases j <;> rfl
  rw [hz]
  simp only [Tile.Construction.Passes.Delay.Reader.readerTile, Option.map_some]
  change some (Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
    (.north (Tile.Construction.Travel.TrvRoute.delayMode mu)
      (.lo p.flip Tile.Construction.Passes.Delay.Control.initial 3)) j) = _
  congr 1
  unfold Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
  change Tile.Construction.Family.F0DelayTagged.render
      (Tile.Construction.Travel.TrvRoute.delayLaunch p.flip mu,(0 : Fin 4)+j) =
    Tile.Construction.Frames.Frozen.label j (Tile.Construction.Travel.TrvRoute.delayLaunch p.flip
        mu)
  rw [zero_add,Tile.Construction.Passes.Delay.DepositProbeTailBoundary.render_eq_frame,
      Tile.Construction.Passes.Delay.DepositProbeTailBoundary.frozen_eq_frame]

/-- The complete genuine head's receiving zm face, for all four families.
TDN is reduced to the original 0/3/9 keys and the existing structural
tdn_station_head_input / trv_tdn_launch_struct facts. -/
theorem actual_first_launch (p : TParity) (k : Key)
    (j : Fin 4) (b : Bool) :
    originalFirst p k b j zm =
      some (Tile.Construction.Frames.Frozen.label j (Tile.Construction.Travel.TrvRoute.nextLaunch p
          k)) := by
  have frozen {t : Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 String} {l : String}
      (h : t zm = some l) :
      plainTile j t zm = some (Tile.Construction.Frames.Frozen.label j l) := by
    rw [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq, ← turn_zm j,
      Tile.Construction.Family.OwnedFrame.tile_face, h]
    rfl
  cases k with
  | contD => exact frozen (Tile.Construction.Travel.J.route_launch_trv p .contD .D rfl b)
  | nextD => exact frozen (Tile.Construction.Travel.J.route_launch_trv p .nextD .D rfl b)
  | contT => exact frozen (Tile.Construction.Travel.J.route_launch_trv p .contT .T rfl b)
  | nextT => exact frozen (Tile.Construction.Travel.J.route_launch_trv p .nextT .T rfl b)
  | delayD =>
      exact delay_first_frozen_face j .D p b
  | delayT =>
      exact delay_first_frozen_face j .T p b
  | tdmD =>
      exact frozen (by
        rw [Tile.Construction.Arm.Parents.tdm_station_head_input]
        rfl)
  | tdmT =>
      exact frozen (by
        rw [Tile.Construction.Arm.Parents.tdm_station_head_input]
        rfl)
  | tdn0 =>
      apply frozen
      rw [Tile.Construction.Passes.Tdm.TdnParents.tdn_station_head_input]
      congr 1
      have hp : Tile.Construction.Passes.Tdn.StructJ.parB p.flip = p.flip.toBool := by
          cases p <;> rfl
      have hz := Tile.Construction.Passes.Tdn.StructJ.tdnLaunch_eq_lo p.flip (0 : Fin 12)
      simpa [Tile.Construction.Travel.TrvRoute.nextLaunch,hp] using hz.symm
  | tdn1 =>
      apply frozen
      rw [Tile.Construction.Passes.Tdm.TdnParents.tdn_station_head_input]
      congr 1
      have hp : Tile.Construction.Passes.Tdn.StructJ.parB p.flip = p.flip.toBool := by
          cases p <;> rfl
      have hz := Tile.Construction.Passes.Tdn.StructJ.tdnLaunch_eq_lo p.flip (3 : Fin 12)
      simpa [Tile.Construction.Travel.TrvRoute.nextLaunch,hp] using hz.symm
  | tdn3 =>
      apply frozen
      rw [Tile.Construction.Passes.Tdm.TdnParents.tdn_station_head_input]
      congr 1
      have hp : Tile.Construction.Passes.Tdn.StructJ.parB p.flip = p.flip.toBool := by
          cases p <;> rfl
      have hz := Tile.Construction.Passes.Tdn.StructJ.tdnLaunch_eq_lo p.flip (9 : Fin 12)
      simpa [Tile.Construction.Travel.TrvRoute.nextLaunch,hp] using hz.symm

/-- The returned frame is exactly shifted by seventeen units in y;
the source reference exit is the genuine first-reader position. -/
theorem next_position (f : NativeFrame) :
    (f.shift (pos 0 17 0)).place (pos (-1) 1 1) =
      f.place (pos (-1) 18 1) := by
  rw [Tile.Construction.Tower.PredSeams.frame_shift_place]
  congr 1
  funext i
  fin_cases i <;>
    simp [pos, Position.translate_apply] <;> omega

/-- The last genuine TRAVEL route tile bonds to the precise full
key-selected first reader, including DELAY's distinct renderer. Here
sLink_of_port, not a whole-tile replacement lemma, is used. -/
theorem reference_to_actual_first
    (p : TParity) (key : Key) (m : Nat) (f : NativeFrame)
    (a : Tile.Construction.Passes.Lift.PaintChain.SMove) (b : Bool)
    (ha : (Tile.Construction.Travel.J.trvRoute p key m).getLast? = some a) :
    SLink
      (f.place a.1, plainTile f.turn a.2)
      ((f.shift (pos 0 17 0)).place (pos (-1) 1 1),
       originalFirst p key b f.turn) := by
  obtain ⟨hcell, hport⟩ := reference_forces_zp p key m a ha
  have hp : Position.translate zm.step
        ((f.shift (pos 0 17 0)).place (pos (-1) 1 1)) =
        f.place a.1 := by
    rw [next_position]
    have hs := Tile.Construction.Intake.DeliveryLinks.place_step f (pos (-1) 18 1) zm
    rw [turn_zm] at hs
    rw [← hs]
    rw [hcell]
    have hn : Position.translate zm.step (pos (-1) 18 1) = pos (-1) 18 0 := by decide
    rw [hn]
  have hsource :
      (plainTile f.turn a.2) zp =
        some (Tile.Construction.Frames.Frozen.label f.turn
          (Tile.Construction.Travel.TrvRoute.nextLaunch p key)) := by
    rw [Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq, ← turn_zp f.turn,
      Tile.Construction.Family.OwnedFrame.tile_face, hport]
    rfl
  have hrecv := actual_first_launch p key f.turn b
  exact Tile.Construction.Intake.DeliveryLinks.sLink_of_port zm hp
    (Tile.Construction.Frames.Frozen.label f.turn (Tile.Construction.Travel.TrvRoute.nextLaunch p
        key))
    hrecv (by simpa only [show zm.opposite = zp by decide] using hsource)

/-- Endpoint relation on the EXACT next flattened pass.
Neither pass list is replaced by a reference or an alternative model. -/
theorem travel_next_seam_fixed
    (w : WordVersion) (p : TParity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Key)
    (hk : Tile.Construction.Travel.TrvControl.finalKey
      (Engine.finalState (.travel mode) w.bits) = some (.live key))
    (f : NativeFrame) (hL : 0 < w.bits.length) :
    let route := SourcePiece.travelRoute w p mode key hk
    let w' := w.write route.output
    let f' := f.shift (pos 0 17 0)
    let ctx := actualNextCtx w' p key f'
    route.handoff f = some (.outgoing ctx f') ∧
      (∃ a, (placed f (route.moves f.turn)).getLast? = some a) ∧
      (∃ b, ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
          fun Q => placed f' (Q.moves f'.turn)).head? = some b) ∧
      ∀ a b,
        (placed f (route.moves f.turn)).getLast? = some a →
        ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
          fun Q => placed f' (Q.moves f'.turn)).head? = some b →
        SLink a b := by
  dsimp only
  let route := SourcePiece.travelRoute w p mode key hk
  let w' := w.write route.output
  let f' := f.shift (pos 0 17 0)
  let ctx := actualNextCtx w' p key f'
  have houtput : w'.bits.length = w.bits.length := by
    change (Engine.output (.travel mode) w.bits).length = w.bits.length
    exact Tile.Construction.Passes.Delay.Generation.output_length _ _
  have hL' : 0 < w'.bits.length := by omega
  have hh := actual_next_head w' p key f' hL'
  have hroute_ne : Tile.Construction.Travel.J.trvRoute p key (w.bits.length-1) ≠ [] := by
    simp [Tile.Construction.Travel.J.trvRoute, Tile.Construction.Travel.J.outRouteRL]
  obtain ⟨rawLast, hrawLast⟩ :
      ∃ a, (Tile.Construction.Travel.J.trvRoute p key (w.bits.length-1)).getLast? = some a := by
    cases hlast : (Tile.Construction.Travel.J.trvRoute p key (w.bits.length-1)).getLast? with
    | some a => exact ⟨a,rfl⟩
    | none =>
        exact False.elim (hroute_ne (List.getLast?_eq_none_iff.mp hlast))
  let a : Move :=
    (f.place rawLast.1, plainTile f.turn rawLast.2)
  let b : Move :=
    (f'.place (pos (-1) 1 1),
      originalFirst p key (w'.bits[0]'hL') f'.turn)
  have hlast :
      (placed f (route.moves f.turn)).getLast? = some a := by
    simp only [route, SourcePiece.moves, placed, List.map_map,
      List.getLast?_map]
    rw [hrawLast]
    rfl
  have hhead :
      ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
        fun Q => placed f' (Q.moves f'.turn)).head? = some b := by
    exact hh
  have hturn : f'.turn = f.turn := rfl
  have hlink : SLink a b := by
    dsimp only [a,b]
    rw [hturn]
    exact reference_to_actual_first p key (w.bits.length-1) f rawLast
      (w'.bits[0]'hL') hrawLast
  refine ⟨?_, ⟨a,hlast⟩, ⟨b,hhead⟩, ?_⟩
  · change some (Tile.Construction.Passes.Out.OutgoingSource.travelReceiver w' p key f') =
      some (.outgoing ctx f')
    rw [actual_receiver]
  · intro a' b' ha hb
    rw [hlast] at ha
    rw [hhead] at hb
    cases ha
    cases hb
    exact hlink

/-- The original live-key selection chooses this same actual route; its
nonempty last move is therefore the last move of the whole pass. -/
private theorem travel_pass_last (w : WordVersion) (p : TParity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Key)
    (hk : Tile.Construction.Travel.TrvControl.finalKey (Engine.finalState (.travel mode) w.bits) =
      some (.live key)) (f : NativeFrame) (a : Move)
    (ha : (placed f ((SourcePiece.travelRoute w p mode key hk).moves f.turn)).getLast? = some a) :
    ((Tile.Construction.Arm.Passes.passPieces ⟨w,.travel p mode⟩).flatMap
      fun Q => placed f (Q.moves f.turn)).getLast? = some a := by
  simp only [Tile.Construction.Arm.Passes.passPieces,Tile.Construction.Arm.Passes.travelPieces]
  split
  · rename_i h
    have hkey : h.choose = key := by
      simpa only [Option.some.injEq,Tile.Construction.Travel.TrvControl.FinalKey.live.injEq] using
        h.choose_spec.symm.trans hk
    have hroute : SourcePiece.travelRoute w p mode h.choose h.choose_spec =
        SourcePiece.travelRoute w p mode key hk := by
      cases hkey
      rfl
    rw [hroute]
    simp only [List.flatMap_append,List.flatMap_singleton,List.getLast?_append]
    rw [ha]
    rfl
  · rename_i h
    exact False.elim (h ⟨key,hk⟩)

/-- ORIGINAL scheduled At consumer. The live key and positive successor
word length are *derived*, not premises. The output is the actual handoff
target and the full original flattened next pass with endpoint implications
and nonempty endpoints. -/
theorem travel_at_actual_next_seam
    {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat}
    (w : WordVersion) (p : TParity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (f : NativeFrame)
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i
      ⟨w,.travel p mode⟩ f) :
    ∃ (key : Key)
      (hk : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits) = some (.live key)),
      let route := SourcePiece.travelRoute w p mode key hk
      let w' := w.write route.output
      let f' := f.shift (pos 0 17 0)
      let ctx := actualNextCtx w' p key f'
      route.handoff f = some (.outgoing ctx f') ∧
        (∃ a, ((Tile.Construction.Arm.Passes.passPieces ⟨w,.travel p mode⟩).flatMap
            fun Q => placed f (Q.moves f.turn)).getLast? = some a) ∧
        (∃ b, ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
          fun Q => placed f' (Q.moves f'.turn)).head? = some b) ∧
        Tile.Construction.Passes.Fup.Links.Seam
          ((Tile.Construction.Arm.Passes.passPieces ⟨w,.travel p mode⟩).flatMap
            fun Q => placed f (Q.moves f.turn))
          ((Tile.Construction.Arm.Passes.passPieces ctx).flatMap
            fun Q => placed f' (Q.moves f'.turn)) := by
  obtain ⟨key, hk⟩ :=
    Tile.Construction.Arm.Parents.travel_at_live w p mode hcb hA
  have hL : 0 < w.bits.length := by
    have hn := hA.2.2.1
    have hp := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
    change w.bits.length = _ at hn
    omega
  obtain ⟨hhand,⟨a,ha⟩,hhead,hseam⟩ :=
    travel_next_seam_fixed w p mode key hk f hL
  have hwhole := travel_pass_last w p mode key hk f a ha
  refine ⟨key,hk,hhand,⟨a,hwhole⟩,hhead,?_⟩
  intro a' b' hlast hfirst
  rw [hwhole] at hlast
  cases hlast
  exact hseam a b' ha hfirst

end
end Tile.Construction.Travel.HandoffSeams
#print axioms Tile.Construction.Travel.HandoffSeams.travel_at_actual_next_seam
#check @Tile.Construction.Travel.HandoffSeams.travel_at_actual_next_seam
