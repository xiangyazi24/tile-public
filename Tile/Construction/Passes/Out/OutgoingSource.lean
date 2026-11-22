/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Cbp.RawBase
public import Tile.ATAM.PredecessorHeld
public import Tile.Construction.Labels.CDprimeSourceSpell
public import Tile.Construction.Labels.CDprimeString
public import Tile.Construction.Return.Side
public import Tile.Construction.Family.OriginE
public import Tile.Construction.Race.Race55SourcePorts
public import Tile.Construction.Return.Stock
public import Tile.Construction.Prefix.ProbeResetLN
public import Tile.Construction.Platform.Construction
public import Tile.Construction.Select.PrefixEffect
public import Tile.Construction.Passes.Delay.DepositRepairContacts
public import Tile.Construction.Passes.Delay.DepositTravelBoundary
public import Tile.Construction.Passes.Delay.DepositLiftBoundary
public import Tile.Construction.Passes.Delay.DepositTdmBoundary
public import Tile.Construction.Passes.Delay.DepositTdnBoundary
public import Tile.Construction.Travel.J
public import Tile.Construction.Passes.Tdn.StructJ
public import Tile.Construction.Passes.Tdn.RouteJ
public import Tile.Construction.Passes.Delay.Driver
public import Tile.Construction.Passes.Delay.Word
public import Tile.Construction.Align.Chain
public import Tile.Construction.Passes.Fup.Stage
public import Tile.Construction.Passes.Fan.Driver
public import Tile.Construction.Passes.Fan.String
public import Tile.Construction.Passes.Fup.String
public import Tile.Construction.Passes.Out.Data
public import Tile.Construction.Passes.Out.OutgoingDispatch

@[expose] public section


/-!
# Outgoing native source occurrences

The source parameters in CP31, sections 4--6, precede their interpretation
in an actual history.  In particular a source word is retained data; it is
never recovered by selecting a stock witness for a six-face function.
This module contains no claim that a source occurrence has been born.
-/
set_option autoImplicit false
namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace

/-- Reindex actual births when a finite dependency schedule is extracted
over an infinite base.  Initial site identities remain literal sites. -/
def EntryRef.reindex (f : Nat → Nat) : EntryRef → EntryRef
  | .seed p => .seed p
  | .birth n => .birth (f n)

theorem EntryRef.reindex_id (ref : EntryRef) : ref.reindex id = ref := by
  cases ref <;> rfl

theorem EntryRef.reindex_comp (f g : Nat → Nat) (ref : EntryRef) :
    ref.reindex (g ∘ f) = (ref.reindex f).reindex g := by
  cases ref <;> rfl

/-- Scheduling changes only the interpretation of the anchor birth rank;
the actual word, sender, job and version data are unchanged. -/
def WordVersion.reindex (f : Nat → Nat) (word : WordVersion) : WordVersion :=
  { word with anchor := word.anchor.reindex f }

theorem WordVersion.reindex_id (word : WordVersion) : word.reindex id = word := by
  cases word with
  | mk sender anchor job version bits => cases anchor <;> rfl

theorem WordVersion.reindex_comp (f g : Nat → Nat) (word : WordVersion) :
    word.reindex (g ∘ f) = (word.reindex f).reindex g := by
  cases word with
  | mk sender anchor job version bits => cases anchor <;> rfl

/-- A source control at a column is computed from the retained prefix. -/
def controlAt {State : Type} (delta : State → Bool → Bool × State)
    (initial : State) (word : List Bool) (column : Nat) : State :=
  (bitRun delta initial (word.take column)).2

def Engine.stateAt (m : Engine) (word : List Bool) (column : Nat) : m.State :=
  controlAt m.delta m.initial word column

def Engine.finalState (m : Engine) (word : List Bool) : m.State :=
  (bitRun m.delta m.initial word).2

def CbpStationRole.rawTile (r : CbpStationRole) : Tile.Construction.Select.Select.PTile :=
  (cbpData r.side r.odd).tile r.sourceSlot.2.1 r.row

def CbpStationRole.sourceTile (r : CbpStationRole) : PhysicalTile 3 String :=
  GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell r.side (r.odd,l))
      r.rawTile

def CbpStationRole.fullTile (r : CbpStationRole) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex r.side)
      r.sourceTile

/-- OUT begins at the actual source's `H.out` header index, rather than at
an arbitrary numeric control chosen to fit a physical child. -/
abbrev OutColumn (side : Fin 4) (odd : Bool) (word : List Bool)
    (column : Fin word.length) := CbpColumn side odd 1 word column

/-- The installed renderer for an ordinary frame-zero F source tile.
`plain_frame_tile` below exposes its accepted frozen-frame bridge. -/
def plainTile (j : Fin 4) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  GlueLift.liftTile Tile.Construction.Family.F0TaggedCore.render
    ((Tile.Construction.Family.FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (Tile.Construction.Family.FrameAction.tag0 String) t))

theorem plainTile_eq (j : Fin 4) (t : PhysicalTile 3 String) :
    plainTile j t = Tile.Construction.Frames.Frozen.tile j t :=
  Tile.Construction.Passes.Delay.DepositTravelBoundary.plain_frame_tile j t

def delayTile (j : Fin 4) (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :
    PhysicalTile 3 String :=
  Tile.Construction.Passes.Delay.DepositRepairStock.renderTile j
    (GlueLift.liftTile Tile.Construction.Family.F0DelayTagged.taggedSpell t)

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

def shiftMoves (v : Position 3) (xs : List StringMove) : List StringMove :=
  xs.map fun m => (Position.translate v m.1,m.2)

/-- The two positioned TDM bridge chains, using the exact native bridge
constructors and the source's -7 shear coordinates. -/
def tdmNorthBridge (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    List StringMove :=
  List.ofFn fun k : Fin 7 =>
    (pos (Tile.Construction.Passes.Tdm.North.storeX p) 13 (2-(k.val : Int)),
      Tile.Construction.Passes.Tdm.StationShear.bridgeTile j mode p b .north k)

def tdmReturnBridge (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) :
    List StringMove :=
  List.ofFn fun k : Fin 7 =>
    (pos (Tile.Construction.Passes.Tdm.StationShear.returnX p) 12 (-4+(k.val : Int)),
      Tile.Construction.Passes.Tdm.StationShear.bridgeTile j mode p b .returning k)

/-- Native station order inserts a bridge before its shifted endpoint;
it is not the order of the union of the stock subfamilies. -/
def tdmStation (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p b : Bool) : List StringMove :=
  let body := (Tile.Construction.Passes.Tdm.North.nativeStation j mode p b).flatMap fun m =>
    let moved := Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j mode p b m
    if m.1 = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
      tdmNorthBridge j mode p b ++ [moved]
    else if m.1 = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
      tdmReturnBridge j mode p b ++ [moved]
    else [moved]
  let guide := (List.finRange 63).map fun i =>
    (Tile.Construction.Passes.Tdm.North.point
        (Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i),
      GlueLift.liftTile (Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel (j,mode,p))
        (Tile.Construction.Passes.Tdm.GuideFamily.baseTile i))
  body ++ guide ++ [(pos 31 1 0,Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mode p)]

/-- The standard negative-shear route's source labels specialized to TDM.
Every branch calls the actual TDM source spelling constructor. -/
def tdmRouteSpell (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool) :
    Tile.Construction.Passes.Lift.Lift1RouteJ.LR → String
  | .resetStart => Tile.Construction.Passes.Tdm.RouteFamily.resetStart j mode p
  | .tailEdge i => Tile.Construction.Passes.Tdm.RouteFamily.tailEdge j mode p i
  | .tailFork => Tile.Construction.Passes.Tdm.RouteFamily.tailFork j mode p
  | .lowerStart first => Tile.Construction.Passes.Tdm.RouteFamily.lowerStart j mode p first
  | .lowerEdge first i => Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge j mode p first i
  | .westIn => Tile.Construction.Passes.Tdm.RouteFamily.westIn j mode p
  | .westEdge i => Tile.Construction.Passes.Tdm.RouteFamily.westEdge j mode p i
  | .westArrive => Tile.Construction.Passes.Tdm.RouteFamily.westArrive j mode p
  | .upperStart => Tile.Construction.Passes.Tdm.RouteFamily.upperStart j mode p
  | .headEdge i => Tile.Construction.Passes.Tdm.RouteFamily.headEdge j mode p i
  | .launch => Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j mode p
  | .shear l k => Tile.Construction.Family.F0Tdm.shearSpelling (tdmRouteSpell j mode p l) k
  | .missing => "<missing-crossing>"

/-- A DELAY generation retains the initial stage word and frame.  Its
current word/control/frame are mathematical source functions of that same
entry; final N therefore cannot manufacture a new word witness. -/
structure DelayRun where
  original : WordVersion
  entryFrame : NativeFrame
  mode : Tile.Construction.Passes.Delay.Control.Mode
  entryParity : Tile.Construction.Passes.Delay.Control.Parity
  generation : Nat

def DelayRun.word (r : DelayRun) : WordVersion :=
  { r.original with version := r.original.version+r.generation
                    bits := Tile.Construction.Passes.Delay.Word.stageRow r.original.bits
                        r.generation }

def DelayRun.initial (r : DelayRun) : Tile.Construction.Passes.Delay.Control.DState :=
  Tile.Construction.Passes.Delay.Word.passStart r.generation

def DelayRun.parity (r : DelayRun) : Tile.Construction.Passes.Delay.Control.Parity :=
  if r.generation % 2 = 0 then r.entryParity else r.entryParity.flip

def DelayRun.frame (r : DelayRun) : NativeFrame :=
  ⟨r.entryFrame.place (pos 0 (17*(r.generation : Int)) 0),r.entryFrame.turn⟩

def DelayRun.finalState (r : DelayRun) : Tile.Construction.Passes.Delay.Control.DState :=
  Engine.finalState (.delay r.initial) r.word.bits

def DelayRun.key (r : DelayRun) : Tile.Construction.Passes.Delay.Control.DKey :=
  Tile.Construction.Passes.Delay.Control.keyOf r.finalState

def DelayRun.next (r : DelayRun) : DelayRun := { r with generation := r.generation+1 }

/-- CP37 section 6.3's native turned receiver frame, using the ORIGINAL
word length and the original DELAY entry frame. -/
def DelayRun.turnedFrame (r : DelayRun) : NativeFrame :=
  let L : Int := r.original.bits.length
  ⟨r.entryFrame.place (pos (32*L+12) (32*L-12) 0),(1 : Fin 4)+r.entryFrame.turn⟩

/-- Concrete outgoing pass parameters.  DELAY's start control is entry
metadata; a legal incoming handoff below fixes that control exactly. -/
inductive RunKind where
  | out (side : Fin 4) (odd : Bool)
  | lift1 (parity : Tile.Construction.Passes.Delay.Control.Parity)
  | copy (parity : Tile.Construction.Passes.Delay.Control.Parity) (pass : Fin 2) (mode : Bool)
  | travel (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (mode : Tile.Construction.Travel.TrvKey.Mode)
  | delay (run : DelayRun)
  | tdm (pass : Fin 3) (mode parity : Bool)
  | tdn (pass : Fin 12) (parity : Bool)

structure RunContext where
  word : WordVersion
  kind : RunKind

/-- A BTERM return inherits the actual final source row and its output
prefix; a live key alone is not its registration. -/
structure OutExit (word : WordVersion) (side : Fin 4) (odd : Bool) where
  column : Fin word.bits.length
  final : column.val+1 = word.bits.length
  trace : OutColumn side odd word.bits column
  live : (cbpData side odd).keyOf trace.row.t = 3

/-- Station/return alternatives are separate constructors.  Their controls
are literal retained-word prefix runs, not independently chosen states. -/
inductive SourcePiece where
  | outStation (word : WordVersion) (side : Fin 4) (odd : Bool)
      (column : Fin word.bits.length) (trace : OutColumn side odd word.bits column)
  | outExtra (word : WordVersion) (side : Fin 4) (odd : Bool)
      (exit : OutExit word side odd)
  | bterm (word : WordVersion) (side : Fin 4) (odd : Bool)
      (exit : OutExit word side odd)
  | lift1 (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
      (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits) = some key)
  | copy (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (pass : Fin 2) (mode : Bool)
  | travelStation (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (mode : Tile.Construction.Travel.TrvKey.Mode) (column : Fin word.bits.length)
  | travelRoute (word : WordVersion) (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
      (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key))
  | delayStation (run : DelayRun) (column : Fin run.word.bits.length)
  | delayIdle (run : DelayRun) (phase : Nat) (key : run.key = .idle phase)
  | delayNew (run : DelayRun)
      (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final)
  | delayTail (run : DelayRun)
      (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final)
      (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true)
  | tdmStation (word : WordVersion) (pass : Fin 3) (mode parity : Bool)
      (column : Fin word.bits.length)
  | tdmRoute (word : WordVersion) (pass : Fin 3) (mode parity : Bool)
  | tdnStation (word : WordVersion) (pass : Fin 12) (parity : Bool)
      (column : Fin word.bits.length)
  | tdnRoute (word : WordVersion) (pass : Fin 12) (parity : Bool)

def SourcePiece.context : SourcePiece → RunContext
  | .outStation word side odd _ _ => ⟨word,.out side odd⟩
  | .outExtra word side odd _ => ⟨word,.out side odd⟩
  | .bterm word side odd _ => ⟨word,.out side odd⟩
  | .lift1 word p _ _ => ⟨word,.lift1 p⟩
  | .copy word p j mode => ⟨word,.copy p j mode⟩
  | .travelStation word p mode _ => ⟨word,.travel p mode⟩
  | .travelRoute word p mode _ _ => ⟨word,.travel p mode⟩
  | .delayStation run _ => ⟨run.word,.delay run⟩
  | .delayIdle run _ _ => ⟨run.word,.delay run⟩
  | .delayNew run _ => ⟨run.word,.delay run⟩
  | .delayTail run _ _ => ⟨run.word,.delay run⟩
  | .tdmStation word j mode p _ => ⟨word,.tdm j mode p⟩
  | .tdmRoute word j mode p => ⟨word,.tdm j mode p⟩
  | .tdnStation word j p _ => ⟨word,.tdn j p⟩
  | .tdnRoute word j p => ⟨word,.tdn j p⟩

def SourcePiece.output : SourcePiece → List Bool
  | .outStation _ _ _ _ trace => trace.writtenPrefix ++ [trace.row.bp]
  | .outExtra _ _ _ exit => exit.trace.writtenPrefix ++ [exit.trace.row.bp]
  | .bterm _ _ _ exit => exit.trace.writtenPrefix ++ [exit.trace.row.bp]
  | .lift1 word _ _ _ => Engine.output .lift1 word.bits
  | .copy word _ j _ => Engine.output (.copy j) word.bits
  | .travelStation word _ mode _ => Engine.output (.travel mode) word.bits
  | .travelRoute word _ mode _ _ => Engine.output (.travel mode) word.bits
  | .delayStation run _ | .delayIdle run _ _
  | .delayNew run _ | .delayTail run _ _ => Engine.output (.delay run.initial) run.word.bits
  | .tdmStation word j _ _ _ => Engine.output (.tdm j) word.bits
  | .tdmRoute word j _ _ => Engine.output (.tdm j) word.bits
  | .tdnStation word j _ _ => Engine.output (.tdn j) word.bits
  | .tdnRoute word j _ => Engine.output (.tdn j) word.bits

def depositParams (run : DelayRun)
    (h : ∃ phase bit first final, run.key = .deposit phase bit first final) :
    Tile.Construction.Passes.Delay.DepositRepairStock.Params :=
  (run.mode,run.parity,⟨run.finalState,h⟩)

def SourcePiece.moves (j : Fin 4) : SourcePiece → List StringMove
  | .outStation word side odd c trace =>
      let D := cbpData side odd
      let offset := cbpStationOrigin side odd word.bits.length c.val
      (D.slots trace.row.b trace.row.bp).map fun slot =>
        (Position.translate offset slot.1,
          Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
              side)
            (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
              (D.tile slot.2.1 trace.row)))
  | .outExtra word side odd exit =>
      [(Position.translate (columnOrigin word.bits.length (word.bits.length-1)) (pos 31 2 0),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
            ((cbpData side odd).head ((cbpData side odd).keyOf exit.trace.row.t))))]
  | .bterm word side odd _ =>
      (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length-1)).map fun m =>
        (m.1,Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            side)
          (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd .bterm) m.2))
  | .lift1 word p key _ =>
      (Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key word.bits).map fun m =>
          (m.1,plainTile j m.2)
  | .copy word p pass mode =>
      (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p pass mode word.bits).map fun m =>
          (m.1,plainTile j m.2)
  | .travelStation word p mode c =>
      let s := Engine.stateAt (.travel mode) word.bits c.val
      (shiftMoves (columnOrigin word.bits.length c.val)
        (Tile.Construction.Travel.TrvStation.stationPiece p s (word.bits[c.val]'c.isLt))).map
          fun m => (m.1,plainTile j m.2)
  | .travelRoute word p _ key _ =>
      (Tile.Construction.Travel.J.trvRoute p key (word.bits.length-1)).map fun m =>
          (m.1,plainTile j m.2)
  | .delayStation run c =>
      let s := Engine.stateAt (.delay run.initial) run.word.bits c.val
      (Tile.Construction.Passes.Delay.Station.stationPiece run.mode run.parity s
          (run.word.bits[c.val]'c.isLt)).map
        fun m => (Position.translate (columnOrigin run.word.bits.length c.val) m.1,delayTile j m.2)
  | .delayIdle run phase _ =>
      (Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece run.mode
          run.parity (.idle phase) 0 0
        run.word.bits.length).map fun m => (m.1,delayTile j m.2)
  | .delayNew run h =>
      let a := depositParams run h
      (List.finRange (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a).length).map
          fun i =>
        let q := Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints a) i
        (Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1))
          (pos q.1 q.2.1 q.2.2),Tile.Construction.Passes.Delay.DepositRepairStock.newTile a j i)
  | .delayTail run _ _ =>
      let xs := Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece run.mode
          run.parity run.key
        0 0 run.word.bits.length
      let oldPrefixLength :=
        (Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints
            (32*(run.word.bits.length : Int)-1) 0 run.key).length
      (xs.drop oldPrefixLength).map fun m => (m.1,delayTile j m.2)
  | .tdmStation word pass mode p c =>
      (shiftMoves (columnOrigin word.bits.length c.val)
        (Tile.Construction.Passes.Out.OutgoingSource.tdmStation pass mode p
          (word.bits[c.val]'c.isLt))).map fun m => (m.1,plainTile j m.2)
  | .tdmRoute word pass mode p =>
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (tdmRouteSpell pass mode p))
        word.bits.length).map fun m => (m.1,plainTile j m.2)
  | .tdnStation word pass p c =>
      (shiftMoves (columnOrigin word.bits.length c.val)
        (Tile.Construction.Passes.Tdn.StructJ.srcStation pass p (word.bits[c.val]'c.isLt))).map
          fun m => (m.1,plainTile j m.2)
  | .tdnRoute word pass p =>
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile
          (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
        word.bits.length).map fun m => (m.1,plainTile j m.2)

/-- The actual outer-frame constraint for CBP images; F images are rendered
using the very same `j` supplied to their position action. -/
def SourcePiece.FrameCompatible (piece : SourcePiece) (frame : NativeFrame) : Prop :=
  match piece.context.kind with
  | .out side _ => frame.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side
  | .delay run => frame = run.frame
  | _ => True

/-- Has the current source prefix reached a real choice slot?  A row used
to present a shared reader tile is only a prospective physical alias
before this cut. -/
def SourcePiece.choiceReached : SourcePiece → Nat → Bool
  | .outStation _ side odd _ trace, i =>
      (((cbpData side odd).slots trace.row.b trace.row.bp).take (i+1)).any
        (fun slot => decide (slot.2.2 = Tile.Construction.Select.Select.Mode.choice))
  | .outExtra _ _ _ _, _ | .bterm _ _ _ _, _ => true
  | _, _ => false

def SourcePiece.producer : SourcePiece → Position 3
  | .outStation word side odd c _ =>
      Position.translate (cbpStationOrigin side odd word.bits.length c.val) (pos (-1) 1 0)
  | .travelStation word _ _ c | .tdmStation word _ _ _ c | .tdnStation word _ _ c =>
      Position.translate (columnOrigin word.bits.length c.val) (pos (-1) 1 0)
  | .delayStation run c =>
      Position.translate (columnOrigin run.word.bits.length c.val) (pos (-1) 1 0)
  | .outExtra word _ _ _ | .travelRoute word _ _ _ _
  | .tdmRoute word _ _ _ | .tdnRoute word _ _ =>
      Position.translate (columnOrigin word.bits.length (word.bits.length-1)) (pos 31 1 0)
  | .delayIdle run _ _ | .delayNew run _ =>
      Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1)) (pos 31 1 0)
  | .bterm word _ _ _ =>
      Position.translate (columnOrigin word.bits.length (word.bits.length-1)) (pos 31 2 0)
  | .delayTail run _ _ =>
      Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1)) (pos 32 8 5)
  | .lift1 _ _ _ _ | .copy _ _ _ _ => pos (-1) 1 0

/-- An occurrence is an indexed *source* atom.  Its physical atom and
declared predecessor are calculated from its retained source data. -/
structure Occurrence where
  /-- Exact initial-site/birth identity, interpreted by `HistoryBinding`. -/
  ref : EntryRef
  /-- The already present source predecessor, not an inverse glue witness. -/
  parent : EntryRef
  source : SourcePiece
  frame : NativeFrame
  frame_eq : source.FrameCompatible frame
  nonemptyWord : source.context.word.bits ≠ []
  index : Fin (source.moves frame.turn).length
  /-- A post-choice record names its actual choice occurrence.  A shared
  pre-choice reader retains no prospective write/target commitment. -/
  choice : Option EntryRef
  choice_eq : choice.isSome = source.choiceReached index.val

def Occurrence.localMove (r : Occurrence) : StringMove :=
  (r.source.moves r.frame.turn)[r.index.val]'r.index.isLt

def Occurrence.position (r : Occurrence) : Position 3 := r.frame.place r.localMove.1

def Occurrence.tile (r : Occurrence) : PhysicalTile 3 String := r.localMove.2

def Occurrence.owner (r : Occurrence) : Position 2 := r.source.context.word.sender

def Occurrence.predecessorLocal (r : Occurrence) : Position 3 :=
  if h : r.index.val = 0 then r.source.producer
  else (r.source.moves r.frame.turn)[r.index.val-1]'(by omega) |>.1

def Occurrence.inputFace (r : Occurrence) : Direction 3 :=
  r.frame.direction (Tile.Construction.Select.Select.routeDirection r.localMove.1
      r.predecessorLocal)

def Occurrence.predecessorPosition (r : Occurrence) : Position 3 :=
  r.frame.place r.predecessorLocal

/-- Exact interpretation of the actual choice reference in one OUT row. -/
def cbpChoiceBinding (word : WordVersion) (side : Fin 4) (odd : Bool)
    (column : Fin word.bits.length) (trace : OutColumn side odd word.bits column)
    (frame : NativeFrame) (upto : Nat) (ref : EntryRef)
    (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∃ (i : Fin ((cbpData side odd).slots trace.row.b trace.row.bp).length),
    i.val ≤ upto ∧
    let slot := ((cbpData side odd).slots trace.row.b trace.row.bp)[i.val]'i.isLt
    slot.2.2 = Tile.Construction.Select.Select.Mode.choice ∧
    HistoryBinding seed event ref
      (frame.place (Position.translate
        (cbpStationOrigin side odd word.bits.length column.val) slot.1))
      (Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
          ((cbpData side odd).tile slot.2.1 trace.row)))

/-- Post-choice source records bind the same actual SA atom even in the
common suffix or keyed return. Actual earlierness belongs to history. -/
def Occurrence.ChoiceBinding (r : Occurrence)
    (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String)) : Prop :=
  match r.source, r.choice with
  | .outStation word side odd column trace, some ref =>
      cbpChoiceBinding word side odd column trace r.frame r.index.val ref seed event
  | .outExtra word side odd exit, some ref
  | .bterm word side odd exit, some ref =>
      cbpChoiceBinding word side odd exit.column exit.trace r.frame
        ((cbpData side odd).slots exit.trace.row.b exit.trace.row.bp).length ref seed event
  | _, none => True
  | _, some _ => False

inductive HandoffTarget where
  | outgoing (context : RunContext) (frame : NativeFrame)
  | q6 (word : WordVersion) (parity : Bool) (frame : NativeFrame)

def travelReceiver (word : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
    (key : Tile.Construction.Travel.TrvKey.Key) (frame : NativeFrame) : HandoffTarget :=
  match Tile.Construction.Travel.TrvKey.receiver key with
  | .trv mode => .outgoing ⟨word,.travel p.flip mode⟩ frame
  | .delay mode =>
      let run : DelayRun := ⟨word,frame,Tile.Construction.Travel.TrvRoute.delayMode mode,p.flip,0⟩
      .outgoing ⟨run.word,.delay run⟩ frame
  | .tdm mode => .outgoing ⟨word,.tdm 0 (Tile.Construction.Travel.TrvRoute.tdmMode mode)
                  p.flip.toBool⟩ frame
  | .tdn pass => .outgoing ⟨word,.tdn pass p.flip.toBool⟩ frame

/-- Every handoff is the existing source's literal key, word update and
native frame update.  The option is absent for a stopped source prefix. -/
def SourcePiece.handoff (frame : NativeFrame) : SourcePiece → Option HandoffTarget
  | piece@(.bterm word _ odd _) =>
      some
          (.outgoing
          ⟨word.write piece.output,.lift1 (Tile.Construction.Passes.Delay.Control.Parity.ofBool
          (!odd))⟩
        (frame.shift (pos 0 17 0)))
  | piece@(.lift1 word p key _) =>
      some (.outgoing ⟨word.write piece.output,.copy p.flip 0
        (match key with | .D => false | .T => true)⟩ (frame.shift (pos 0 17 7)))
  | piece@(.copy word p pass mode) =>
      if pass.val = 0 then
        some (.outgoing ⟨word.write piece.output,.copy p.flip 1 mode⟩ (frame.shift (pos 0 17 7)))
      else some (.outgoing ⟨word.write piece.output,.travel p.flip
        (if mode then .T else .D)⟩ (frame.shift (pos 0 17 7)))
  | piece@(.travelRoute word p _ key _) =>
      some (travelReceiver (word.write piece.output) p key (frame.shift (pos 0 17 0)))
  | .delayIdle run _ _ | .delayTail run _ _ =>
      some (.outgoing ⟨run.next.word,.delay run.next⟩ run.next.frame)
  | .delayNew run _ =>
      match run.key with
      | .deposit phase _ _ true =>
          some (.outgoing ⟨run.word.write run.original.bits,
            .travel (Tile.Construction.Passes.Delay.Control.uniformLaunch run.parity phase)
              (Tile.Construction.Passes.Delay.DepositTravelBoundary.travelMode run.mode)⟩
                  run.turnedFrame)
      | _ => none
  | piece@(.tdmRoute word pass mode p) =>
      let nextFrame := frame.shift (pos 0 17 (-7))
      let nextWord := word.write piece.output
      if h : pass.val < 2 then
        some (.outgoing ⟨nextWord,.tdm ⟨pass.val+1,by omega⟩ mode (!p)⟩ nextFrame)
      else
        let run : DelayRun := ⟨nextWord,nextFrame,Tile.Construction.Passes.Tdm.RouteFamily.delayMode
            mode,
          Tile.Construction.Passes.Tdm.RouteFamily.delayParity (!p),0⟩
        some (.outgoing ⟨run.word,.delay run⟩ nextFrame)
  | piece@(.tdnRoute word pass p) =>
      let nextFrame := frame.shift (pos 0 17 (-7))
      let nextWord := word.write piece.output
      if h : pass.val < 11 then
        some (.outgoing ⟨nextWord,.tdn ⟨pass.val+1,by omega⟩ (!p)⟩ nextFrame)
      else some (.q6 nextWord (!p) nextFrame)
  | _ => none

/-- All joins outside a serial source subpath are explicit: the station
fork's next-column or reset branch, the BF extra, and N's tail rejoin.
The read/control of each target station is computed in its constructor. -/
inductive PieceJoin : SourcePiece → SourcePiece → Prop
  | outNext (word : WordVersion) (side : Fin 4) (odd : Bool)
      (c d : Fin word.bits.length)
      (before : OutColumn side odd word.bits c) (after : OutColumn side odd word.bits d)
      (column : d.val = c.val+1)
      (control : after.state = before.row.t)
      (written : after.writtenPrefix = before.writtenPrefix ++ [before.row.bp]) :
      PieceJoin (.outStation word side odd c before) (.outStation word side odd d after)
  | outReset (word : WordVersion) (side : Fin 4) (odd : Bool)
      (exit : OutExit word side odd) :
      PieceJoin (.outStation word side odd exit.column exit.trace) (.outExtra word side odd exit)
  | outBody (word : WordVersion) (side : Fin 4) (odd : Bool) (exit : OutExit word side odd) :
      PieceJoin (.outExtra word side odd exit) (.bterm word side odd exit)
  | travelNext (word : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
      (mode : Tile.Construction.Travel.TrvKey.Mode) (c d : Fin word.bits.length)
          (column : d.val = c.val+1) :
      PieceJoin (.travelStation word p mode c) (.travelStation word p mode d)
  | travelReset (word : WordVersion) (p : Tile.Construction.Passes.Delay.Control.Parity)
      (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin word.bits.length)
          (column : c.val+1 = word.bits.length)
      (key : Tile.Construction.Travel.TrvKey.Key) (live :
          Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key)) :
      PieceJoin (.travelStation word p mode c) (.travelRoute word p mode key live)
  | delayNext (run : DelayRun) (c d : Fin run.word.bits.length) (column : d.val = c.val+1) :
      PieceJoin (.delayStation run c) (.delayStation run d)
  | delayIdle (run : DelayRun) (c : Fin run.word.bits.length)
      (column : c.val+1 = run.word.bits.length) (phase : Nat) (key : run.key = .idle phase) :
      PieceJoin (.delayStation run c) (.delayIdle run phase key)
  | delayNew (run : DelayRun) (c : Fin run.word.bits.length)
      (column : c.val+1 = run.word.bits.length)
      (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final) :
      PieceJoin (.delayStation run c) (.delayNew run deposit)
  | delayRejoin (run : DelayRun)
      (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final)
      (continuing : Tile.Construction.Passes.Delay.West.continuing run.key = true) :
      PieceJoin (.delayNew run deposit) (.delayTail run deposit continuing)
  | tdmNext (word : WordVersion) (pass : Fin 3) (mode p : Bool)
      (c d : Fin word.bits.length) (column : d.val = c.val+1) :
      PieceJoin (.tdmStation word pass mode p c) (.tdmStation word pass mode p d)
  | tdmReset (word : WordVersion) (pass : Fin 3) (mode p : Bool)
      (c : Fin word.bits.length) (column : c.val+1 = word.bits.length) :
      PieceJoin (.tdmStation word pass mode p c) (.tdmRoute word pass mode p)
  | tdnNext (word : WordVersion) (pass : Fin 12) (p : Bool)
      (c d : Fin word.bits.length) (column : d.val = c.val+1) :
      PieceJoin (.tdnStation word pass p c) (.tdnStation word pass p d)
  | tdnReset (word : WordVersion) (pass : Fin 12) (p : Bool)
      (c : Fin word.bits.length) (column : c.val+1 = word.bits.length) :
      PieceJoin (.tdnStation word pass p c) (.tdnRoute word pass p)

def ChoiceStep (parent child : Occurrence) : Prop :=
  match parent.choice with
  | some ref => child.choice = some ref
  | none => child.choice = none ∨ child.choice = some child.ref

/-- Before choice, a physical presentation may refine to another real row
only if its entire already committed source prefix is unchanged.  This
does not mutate any earlier occurrence or promise an unplaced output. -/
def PendingRefinement (parent child : Occurrence) : Prop :=
  match parent.source,child.source with
  | .outStation w d p c before,.outStation w' d' p' c' after =>
      w = w' ∧ d = d' ∧ p = p' ∧ c.val = c'.val ∧
      before.state = after.state ∧ before.writtenPrefix = after.writtenPrefix ∧
      parent.choice = none ∧
      (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
        (child.source.moves child.frame.turn).take (parent.index.val+1)
  | _,_ => False

/-- Entering a new OUT column starts pending again; reset/body joins keep
the selected choice reference of their actual final station. -/
def JoinChoice (parent child : Occurrence) : Prop :=
  match parent.source,child.source with
  | .outStation ..,.outStation .. => child.choice = none
  | _,_ => child.choice = parent.choice

/-- The exact source graph.  A local successor uses its declared incoming
face from the chosen source subpath. Nonserial joins are `PieceJoin`, and
handoffs use the literal source-generated target. -/
inductive SourceGraph : Occurrence → Occurrence → Prop
  | serial (parent child : Occurrence)
      (source : parent.source = child.source) (frame : parent.frame = child.frame)
      (index : child.index.val = parent.index.val+1) (choice : ChoiceStep parent child) :
      SourceGraph parent child
  | pending (parent child : Occurrence) (frame : parent.frame = child.frame)
      (index : child.index.val = parent.index.val+1)
      (refine : PendingRefinement parent child) (choice : ChoiceStep parent child) :
      SourceGraph parent child
  | join (parent child : Occurrence) (join : PieceJoin parent.source child.source)
      (frame : parent.frame = child.frame)
      (last : parent.index.val+1 = (parent.source.moves parent.frame.turn).length)
      (first : child.index.val = 0)
      (choice : JoinChoice parent child) :
      SourceGraph parent child
  | handoff (parent child : Occurrence)
      (target : parent.source.handoff parent.frame = some
          (.outgoing child.source.context child.frame))
      (last : parent.index.val+1 = (parent.source.moves parent.frame.turn).length)
      (first : child.index.val = 0) (choice : child.choice = none) :
      SourceGraph parent child

/-- CP31's static source edge checks the declared parent position, full
physical port equality, concrete source graph and exact occurrence ref.
Actual birth lifting and earlier material writers remain theorem goals. -/
structure SourceSuccessor (parent child : Occurrence) : Prop where
  graph : SourceGraph parent child
  parent_eq : child.parent = parent.ref
  position : parent.position = child.predecessorPosition
  adjacent : nbr child.position child.inputFace = parent.position
  port : ∃ g : String, child.tile child.inputFace = some g ∧
    parent.tile child.inputFace.opposite = some g

inductive RequirementKind where
  | read (column : Nat) (bit : Bool)
  | exit (column : Nat) (final : Bool)
  | cap
  | leftStop

/-- A material requirement names this same rooted word/version and literal
source site. History supplies its actual earlier immutable writer atom. -/
structure MaterialRequirement where
  word : WordVersion
  kind : RequirementKind
  position : Position 3

/-- All non-handoff joins preserve this exact rooted word and source run. -/
theorem PieceJoin.context_eq {a b : SourcePiece} (h : PieceJoin a b) :
    a.context = b.context := by
  cases h <;> rfl

end Tile.Construction.Passes.Out.OutgoingSource
namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace

/-- The observed bay gate starts the actual OUT source. Its anchor is the
actual earlier bay fork, not a free bay identifier. The receiver is the
real BF launcher tile; only its contact face agrees with the gate output. -/
def OutgoingJoin (parent : Occurrence)
    (child : Tile.Construction.Passes.Out.OutgoingSource.Occurrence) : Prop :=
  match parent.source,child.source with
  | .fanGate root _ bay,.outStation word side odd column _ =>
      word = root.bayWord bay parent.parent ∧ side = root.side ∧ odd = !root.fanParity ∧
      column.val = 0 ∧ child.index.val = 0 ∧ child.frame = root.bayFrame bay ∧
      child.choice = none ∧
      child.tile = fanTile root.side (Tile.Construction.Passes.Fan.Core.bfLauncherTile
          (!root.fanParity))
  | _,_ => False

structure OutgoingSuccessor (parent : Occurrence)
    (child : Tile.Construction.Passes.Out.OutgoingSource.Occurrence) : Prop where
  graph : OutgoingJoin parent child
  parent_eq : child.parent = parent.ref
  position : parent.position = child.predecessorPosition
  adjacent : nbr child.position child.inputFace = parent.position
  port : ∃ g : String, child.tile child.inputFace = some g ∧
    parent.tile child.inputFace.opposite = some g

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch
namespace Tile.Construction.Passes.Out.OutgoingSource
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace


end Tile.Construction.Passes.Out.OutgoingSource
namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Source roles before any actual-word authentication. The controls and
read bits range over the original installed source domains, including
nonproductive controls. The copy family uses its actual bounded source
word parameters. All route counts are positive. -/
inductive Piece where
  | travelStation (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (state : Tile.Construction.Travel.TrvControl.State)
      (read : Bool)
  | travelRoute (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (key : Tile.Construction.Travel.TrvKey.Key) (n0 : Fin 5)
  | delayStation (mode : Tile.Construction.Passes.Delay.Control.Mode)
      (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (state : Tile.Construction.Passes.Delay.Control.DState) (read : Bool)
  | delayRoute (mode : Tile.Construction.Passes.Delay.Control.Mode)
      (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (state : Tile.Construction.Passes.Delay.StructuralRouteRoles.LiveState) (n0 : Fin 5)
  | delayNew (params : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
  | liftStation (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (state : Tile.Construction.Passes.Lift.Lft1Control.State)
      (read : Bool)
  | liftRoute (parity : Tile.Construction.Passes.Delay.Control.Parity)
      (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
      (n0 : Fin 5)
  | copy (parity : Tile.Construction.Passes.Delay.Control.Parity) (pass : Fin 2) (mode : Bool)
      (n0 : Fin 5) (first second : Bool)
  | tdmStation (pass : Fin 3) (mode parity read : Bool)
  | tdmRoute (pass : Fin 3) (mode parity : Bool) (n0 : Fin 5)
  | tdnStation (pass : Fin 12) (parity read : Bool)
  | tdnRoute (pass : Fin 12) (parity : Bool) (n0 : Fin 5)

/-- The original source path, with its installed physical renderer. In
particular DELAY uses the normalized gate tag and N uses its accepted new
encoding. TDM/TDN source order includes the explicit negative-shear bridge
chains, rather than treating adjacent family indices as causal edges. -/
def Piece.moves (j : Fin 4) : Piece → List StringMove
  | .travelStation p state read =>
      (Tile.Construction.Travel.TrvStation.stationPiece p state read).map fun m =>
          (m.1,plainTile j m.2)
  | .travelRoute p key n0 =>
      (Tile.Construction.Travel.TrvRoute.routePiece p key n0).map fun m => (m.1,plainTile j m.2)
  | .delayStation mode p state read =>
      (Tile.Construction.Passes.Delay.Station.stationPiece mode p state read).map fun m =>
          (m.1,delayTile j m.2)
  | .delayRoute mode p state n0 =>
      let key := Tile.Construction.Passes.Delay.Control.keyOf state.val
      let n := n0.val+1
      let raw := if Tile.Construction.Passes.Delay.West.continuing key then
        Tile.Construction.Passes.Delay.StructuralRouteContinuation.continuingPiece mode p key 0 0 n
        else Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixPiece mode p key
                (32*(n : Int)-1) 0
      raw.map fun m => (m.1,delayTile j m.2)
  | .delayNew params =>
      (List.finRange (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints
          params).length).map fun i =>
        let q := Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.newPoints params) i
        (pos q.1 q.2.1 q.2.2,Tile.Construction.Passes.Delay.DepositRepairStock.newTile params j i)
  | .liftStation p state read =>
      (Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p state read).map fun m =>
          (m.1,plainTile j m.2)
  | .liftRoute p key n0 =>
      (Tile.Construction.Passes.Lift.Lft1Shear.shearedRoutePiece p key n0).map fun m =>
          (m.1,plainTile j m.2)
  | .copy p pass mode n0 first second =>
      (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p pass mode
        (Tile.Construction.Passes.Lift.CopyFamily.sourceBits n0 first second)).map fun m =>
            (m.1,plainTile j m.2)
  | .tdmStation pass mode p read =>
      (Tile.Construction.Passes.Out.OutgoingSource.tdmStation pass mode p read).map
        fun m => (m.1,plainTile j m.2)
  | .tdmRoute pass mode p n0 =>
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile (tdmRouteSpell pass mode p))
          (n0.val+1)).map
        fun m => (m.1,plainTile j m.2)
  | .tdnStation pass p read =>
      (Tile.Construction.Passes.Tdn.StructJ.srcStation pass p read).map fun m =>
          (m.1,plainTile j m.2)
  | .tdnRoute pass p n0 =>
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody (GlueLift.liftTile
          (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p)) (n0.val+1)).map
        fun m => (m.1,plainTile j m.2)

/-- The source-defined producer of the first local role. Routes start at
the final station fork, whose coordinate uses their actual positive count. -/
def Piece.producer : Piece → Position 3
  | .travelRoute _ _ n0 | .delayRoute _ _ _ n0 | .liftRoute _ _ n0
  | .tdmRoute _ _ _ n0 | .tdnRoute _ _ n0 => pos (32*((n0.val+1 : Nat) : Int)-1) 1 0
  | .delayNew _ =>
      let q := Tile.Construction.Passes.Delay.DepositRepairGeometry.producer
      pos q.1 q.2.1 q.2.2
  | _ => pos (-1) 1 0

/-- A fixed predicate barrier preserves the installed inventory expression
without exposing its concrete family union to theorem-signature analysis. -/
@[irreducible] def RetainedTile (tile : PhysicalTile 3 String) : Prop :=
  tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock

/-- A source-role presentation survives precisely when its complete
physical tile belongs to the fixed repaired stock. This is a concrete
filter, not a hypothesis about source words or productive histories. -/
structure Role where
  source : Piece
  turn : Fin 4
  index : Fin (source.moves turn).length
  retained : RetainedTile ((source.moves turn)[index.val]'index.isLt).2

def Role.localMove (r : Role) : StringMove :=
  (r.source.moves r.turn)[r.index.val]'r.index.isLt

def Role.tile (r : Role) : PhysicalTile 3 String := r.localMove.2

def Role.localPosition (r : Role) : Position 3 := r.localMove.1

/-- Consecutive positions are taken only in the exact positioned source
script, including its inserted bridges, chosen station subpath and guide.
All external station-fork/reset/handoff edges retain the first producer. -/
def Role.predecessorLocal (r : Role) : Position 3 :=
  if h : r.index.val = 0 then r.source.producer
  else ((r.source.moves r.turn)[r.index.val-1]'(by omega)).1

def Role.inputFace (r : Role) : Direction 3 :=
  (Tile.Construction.Native.QT.rhoPow r.turn.val).rotateDirection
    (Tile.Construction.Select.Select.routeDirection r.localPosition r.predecessorLocal)

/-- Local source indices are independent of any proposed chronological
history ranks. Translating a role does not rotate an already rendered tile
a second time. -/
def Role.frame (r : Role) (origin : Position 3) : NativeFrame := ⟨origin,r.turn⟩

def Role.position (r : Role) (origin : Position 3) : Position 3 :=
  (r.frame origin).place r.localPosition

def Role.predecessorPosition (r : Role) (origin : Position 3) : Position 3 :=
  (r.frame origin).place r.predecessorLocal

/-- A literal contact at the declared source input. The classification and
coverage of all actual contacts by these roles remain separate obligations. -/
structure Contact (parent child : Role) (parentOrigin childOrigin : Position 3) : Prop where
  position : parent.position parentOrigin = child.predecessorPosition childOrigin
  adjacent : nbr (child.position childOrigin) child.inputFace = parent.position parentOrigin
  port : ∃ g : String, child.tile child.inputFace = some g ∧
    parent.tile child.inputFace.opposite = some g

end Tile.Construction.Passes.Out.OutgoingSource.StaticF
namespace Tile.Construction.Passes.Out.OutgoingSource
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace


end Tile.Construction.Passes.Out.OutgoingSource
namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The source walker's seven affine serial segments. -/
inductive Segment where
  | start | ain | acont | astop | bin | bcont | bstop

def advance (q : Position 3) (d : Direction 3) (n : Nat) : Position 3 :=
  fun a => q a + (n : Int) * d.step a

def pathRuns (q : Position 3) : List (Direction 3 × Nat) → List (Position 3)
  | [] => [q]
  | (d,n) :: rest => q ::
      (List.range n).map (fun k => advance q d (k+1)) ++
      (pathRuns (advance q d n) rest).drop 1

/-- The fixed RET-B source paths, not generated stock row indices. -/
def Segment.path : Segment → List (Position 3)
  | .start => pathRuns (pos 49 39 1) [(zp,11),(ym,31),(xm,49)]
  | .ain => pathRuns (pos (-1) 8 12) [(xm,1),(zm,7)]
  | .acont => pathRuns (pos (-1) 8 4) [(xm,29),(zp,1),(xm,2),(zp,7)]
  | .astop => pathRuns (pos (-1) 8 6) [(ym,1),(xm,1),(ym,4),(zp,6)]
  | .bin => pathRuns (pos (-2) 2 12) [(zm,1),(xp,3),(yp,2),(zm,10),(xm,1),(zm,1)]
  | .bcont => pathRuns (pos 0 3 (-1)) [(ym,3),(xm,2),(ym,14),(zp,13)]
  | .bstop => pathRuns (pos (-1) 4 (-1))
      [(yp,1),(xp,2),(zp,4),(xm,2),(ym,3),(xm,1),(ym,6),(zp,9)]

def Segment.family : Segment → Tile.Construction.Labels.SourceSpell.ChainFamily
  | .start => .start | .ain => .ain | .acont => .acont | .astop => .astop
  | .bin => .bin | .bcont => .bcont | .bstop => .bstop

inductive Port where
  | centre | climb | aEntry | aFork | aCont | aStop
  | bEntry | bFork | bCont | bStop | konn
  | edge (segment : Segment) (index : Nat)

def Port.rawSpell : Port → String
  | .centre => Tile.Construction.Labels.SourceSpell.rlab "R5-centre-port" []
  | .climb => Tile.Construction.Labels.SourceSpell.rlab "win-climb" ["in"]
  | .aEntry => Tile.Construction.Labels.SourceSpell.rlab "ret" ["A","entry"]
  | .aFork => Tile.Construction.Labels.SourceSpell.rlab "ret" ["Ain","fork-in"]
  | .aCont => Tile.Construction.Labels.SourceSpell.rlab "ret" ["Ain","cont"]
  | .aStop => Tile.Construction.Labels.SourceSpell.rlab "ret" ["Ain","stop"]
  | .bEntry => Tile.Construction.Labels.SourceSpell.rlab "ret" ["B","entry"]
  | .bFork => Tile.Construction.Labels.SourceSpell.rlab "ret" ["Bin","fork-in"]
  | .bCont => Tile.Construction.Labels.SourceSpell.rlab "ret" ["Bin","cont"]
  | .bStop => Tile.Construction.Labels.SourceSpell.rlab "ret" ["Bin","stop"]
  | .konn => Tile.Construction.Labels.SourceSpell.rlab "ret" ["konn"]
  | .edge segment k => Tile.Construction.Labels.SourceSpell.chain segment.family k

/-- The source RET driver map has one explicit private PRB climb exception. -/
def Port.nativeSpell : Port → String
  | .climb => "c43-r1-PRB:win-climb[in]"
  | p => Tile.Construction.Labels.SourceSpell.pfx "RET" p.rawSpell

def Segment.first : Segment → Direction 3 × Port
  | .start => (zm,.climb) | .ain => (xp,.aEntry) | .acont => (zp,.aCont)
  | .astop => (zm,.aStop) | .bin => (yp,.bEntry) | .bcont => (yp,.bCont)
  | .bstop => (xp,.bStop)

def Segment.last : Segment → Direction 3 × Port
  | .start | .acont => (xm,.aEntry)
  | .ain => (xp,.aFork) | .astop | .bcont => (ym,.bEntry)
  | .bin => (zm,.bFork) | .bstop => (xm,.konn)

def Segment.point (segment : Segment) (i : Fin segment.path.length) : Position 3 :=
  segment.path[i.val]'i.isLt

def Segment.input (segment : Segment) (i : Fin segment.path.length) : Direction 3 × Port :=
  if h : i.val = 0 then segment.first
  else (Tile.Construction.Select.Select.routeDirection (segment.point i)
    (segment.path[i.val-1]'(by omega)),.edge segment (i.val-1))

def Segment.output (segment : Segment) (i : Fin segment.path.length) : Direction 3 × Port :=
  if h : i.val+1 < segment.path.length then
    (Tile.Construction.Select.Select.routeDirection (segment.point i)
        (segment.path[i.val+1]'h),.edge segment i.val)
  else segment.last

def Segment.faces (segment : Segment) (i : Fin segment.path.length) : PhysicalTile 3 Port :=
  fun e => if e = (segment.output i).1 then some (segment.output i).2
    else if e = (segment.input i).1 then some (segment.input i).2 else none

/-- The two source demo seeds are the complete post-LINK cell maps already
emitted from `demo_seed` and placed in actual `spanning_tree` order. -/
inductive DemoCase where
  | one | two

def DemoCase.seed : DemoCase → List Tile.Construction.Return.Generated.Entry
  | .one => Tile.Construction.Return.Generated.seedN1M1
  | .two => Tile.Construction.Return.Generated.seedN2M2

def DemoCase.parents : DemoCase → List (Tile.Checker.FiniteSeed.ParentStep 3)
  | .one => Tile.Construction.Return.Generated.treeN1M1Parents
  | .two => Tile.Construction.Return.Generated.treeN2M2Parents

/-- Every source tree incidence is retained, even when several cases or
vertices yield an equal complete six-face function. Parent and child sites
are tied to the exact emitted source objects, not selected nonblank faces. -/
structure Fixture where
  demo : DemoCase
  edge : Fin demo.parents.length
  cell : Fin demo.seed.length
  nonclaim : cell.val ≠ 0
  site : (Tile.Construction.Return.Generated.decodeEntry (demo.seed[cell.val]'cell.isLt)).1 =
    nbr (demo.parents[edge.val]'edge.isLt).parent (demo.parents[edge.val]'edge.isLt).direction

def Fixture.position (fixture : Fixture) : Position 3 :=
  (Tile.Construction.Return.Generated.decodeEntry
      (fixture.demo.seed[fixture.cell.val]'fixture.cell.isLt)).1

def Fixture.tile (fixture : Fixture) : PhysicalTile 3 String :=
  GlueLift.liftTile Tile.Construction.Return.SourceDecomposition.sourceName
    (Tile.Construction.Return.Generated.decodeEntry
        (fixture.demo.seed[fixture.cell.val]'fixture.cell.isLt)).2

inductive NativeRole where
  | walk (segment : Segment) (index : Fin segment.path.length)
  | aFork | bFork | claim
  | fixture (source : Fixture)

def NativeRole.position : NativeRole → Position 3
  | .walk segment i => segment.point i
  | .aFork => pos (-1) 8 5 | .bFork => pos 0 4 (-1) | .claim => pos 49 39 0
  | .fixture source => source.position

def NativeRole.tile : NativeRole → PhysicalTile 3 String
  | .walk segment i => GlueLift.liftTile Port.nativeSpell (segment.faces i)
  | .aFork => fun e =>
      if e = xm then some Port.aFork.nativeSpell else if e = zm then some Port.aCont.nativeSpell
      else if e = zp then some Port.aStop.nativeSpell else none
  | .bFork => fun e =>
      if e = zp then some Port.bFork.nativeSpell else if e = ym then some Port.bCont.nativeSpell
      else if e = xm then some Port.bStop.nativeSpell else none
  | .claim => fun e =>
      if e = ym then some Port.centre.nativeSpell else if e =
                                                          zp then
                                                          some Port.climb.nativeSpell else none
  | .fixture source => source.tile

/-- START, CLAIM and fixtures are native-only. Repaired A/B retains the
same source input geometry; complete AIN0 deletion is the fixed stock filter. -/
inductive RepairRole where
  | walk (segment : Segment) (nonstart : segment ≠ .start) (index : Fin segment.path.length)
  | aFork | bFork | cd (source : Tile.Construction.Labels.CDprime.Role)

def cdPosition : Tile.Construction.Labels.CDprime.Role → Position 3
  | .c i => Tile.Construction.Labels.CDprime.cPos i
  | .fork => pos (-1) 3 0
  | .cont i => Tile.Construction.Labels.CDprime.contPos i
  | .stop => pos (-1) 2 0

def RepairRole.position : RepairRole → Position 3
  | .walk segment _ i => segment.point i
  | .aFork => pos (-1) 8 5 | .bFork => pos 0 4 (-1) | .cd source => cdPosition source

def RepairRole.tile : RepairRole → PhysicalTile 3 String
  | .walk segment _ i => GlueLift.liftTile
      (fun p => Tile.Construction.Return.SourceDecomposition.stripDriver p.nativeSpell ++ "#side0")
          (segment.faces i)
  | .aFork => GlueLift.liftTile (fun g => Tile.Construction.Return.SourceDecomposition.stripDriver
      g ++ "#side0")
      NativeRole.aFork.tile
  | .bFork => GlueLift.liftTile (fun g => Tile.Construction.Return.SourceDecomposition.stripDriver
      g ++ "#side0")
      NativeRole.bFork.tile
  | .cd source => GlueLift.liftTile
                      (fun g => Tile.Construction.Return.SourceDecomposition.stripDriver g ++
      "#side0")
      (Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen source)

inductive Source where
  | native (role : NativeRole)
  | repair (role : RepairRole)
  | side (side : Fin 3) (role : RepairRole)
  | cd (role : Tile.Construction.Labels.CDprime.Role)

def Source.family : Source → Tile.Construction.Family.Family String
  | .native _ => Tile.Construction.Return.SourceDecomposition.native255
  | .repair _ => Tile.Construction.Return.SourceDecomposition.repair194
  | .side sid _ => Tile.Construction.Return.Side.sideBase
                      (Tile.Construction.Return.Side.sideOfId sid)
  | .cd _ => Tile.Construction.Labels.CDprimeSourceSpell.stringFamily

def Source.tile : Source → PhysicalTile 3 String
  | .native role => role.tile
  | .repair role => role.tile
  | .side sid role => Tile.Construction.Return.Side.sideTile
                          (Tile.Construction.Return.Side.sideOfId sid) role.tile
  | .cd role => Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen role

/-- The original-family filter and the repaired global filter are both
physical functions. No source-image or finite-direction bridge is assumed. -/
@[irreducible] def Installed (source : Source) (turn : Fin 4) : Prop :=
  source.tile ∈ source.family.stock ∧
    StaticF.RetainedTile (Tile.Construction.Frames.Frozen.tile turn source.tile)

structure Role where
  source : Source
  turn : Fin 4
  installed : Installed source turn

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn
namespace Tile.Construction.Passes.Out.OutgoingSource
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace


end Tile.Construction.Passes.Out.OutgoingSource
namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- The nonbridge, nonblank reset phases actually retained by the origin
export's `private_inventory` filter. The terminal R1_BRIDGE is absent. -/
inductive Phase where
  | tail | lowerFirst | lowerMiddle | west | head

def Phase.source : Phase → Tile.Construction.Prefix.ProbeResetLN.Phase
  | .tail => .tail | .lowerFirst => .lowerFirst | .lowerMiddle => .lowerMiddle
  | .west => .west | .head => .head

/-- Keep source length formulas from expanding during the dependent
constructor's positivity check, as in Tile.Construction.Family.SeedTdn12Runtime.stationCount. -/
@[irreducible] def stationCount (p : Bool) (state : Tile.Construction.Prefix.ProbeState.State)
    (read : Bool) : Nat :=
  (Tile.Construction.Prefix.ProbeStation.stationPiece p state read).length

@[irreducible] def resetCount (phase : Phase) : Nat :=
  (Tile.Construction.Prefix.ProbeResetLN.points phase.source).length

inductive ProbeRole where
  | station (parity : Bool) (state : Tile.Construction.Prefix.ProbeState.State) (read : Bool)
      (index : Fin (stationCount parity state read))
  | serial (parity : Bool) (phase : Phase)
      (index : Fin (resetCount phase))
  | fork (parity first : Bool)

def ProbeRole.tile : ProbeRole → PhysicalTile 3 String
  | .station p state read index => Tile.Construction.Prefix.ProbeReader.physicalSpell
      ((Tile.Construction.Prefix.ProbeStation.stationPiece p state read)[index.val]'(by
        simpa only [stationCount] using index.isLt)).2
  | .serial p phase index => Tile.Construction.Prefix.ProbeResetLN.faces
      (.serial p phase.source ⟨index.val,by simpa only [resetCount] using index.isLt⟩)
  | .fork p first => Tile.Construction.Prefix.ProbeResetLN.faces (.fork p first)

def raceTile (role : Tile.Construction.Race.Race55Source.Role) : PhysicalTile 3 String :=
  GlueLift.liftTile Tile.Construction.Race.Race55Source.baseSpell
      (Tile.Construction.Race.Race55Source.nativeTile role)

inductive Source where
  | probe (role : ProbeRole)
  | race (role : Tile.Construction.Race.Race55Source.Role)
  | ret (role : StaticReturn.NativeRole)
  | cd (role : Tile.Construction.Labels.CDprime.Role)
  | seal | gate

def Source.family (turn : Fin 4) : Source → Tile.Construction.Family.Family String
  | .probe _ | .race _ => Tile.Construction.Family.OriginE.probeRace turn
  | .ret _ | .cd _ => Tile.Construction.Family.OriginE.retCd turn
  | .seal => Tile.Construction.Family.OriginE.sealFamily turn
  | .gate => Tile.Construction.Family.OriginE.gate turn

/-- Origin tags are added BEFORE its actual frame map. The gate branch
uses the already-framed four source literals, including the BF side digit. -/
def Source.tile (turn : Fin 4) : Source → PhysicalTile 3 String
  | .probe role => Tile.Construction.Family.OriginE.rotate turn
                      (GlueLift.liftTile Tile.Construction.Family.OriginE.tag role.tile)
  | .race role => Tile.Construction.Family.OriginE.rotate turn
                      (GlueLift.liftTile Tile.Construction.Family.OriginE.tag (raceTile role))
  | .ret role => Tile.Construction.Family.OriginE.rotate turn
                  (GlueLift.liftTile Tile.Construction.Family.OriginE.tag role.tile)
  | .cd role => Tile.Construction.Family.OriginE.rotate turn
      (GlueLift.liftTile Tile.Construction.Family.OriginE.tag
          (Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen role))
  | .seal => Tile.Construction.Family.OriginE.rotate turn Tile.Construction.Family.OriginE.seal0
  | .gate => Tile.Construction.Family.OriginE.gateTile turn

/-- The exact probe/race or RET/CD source-product filter; the latter is
specifically the 195-type product, not the ordinary RET or RET_SIDE stock.
No equality with CP13's independently computed orientation is asserted. -/
@[irreducible] def Installed (source : Source) (turn : Fin 4) : Prop :=
  source.tile turn ∈ (source.family turn).stock ∧ StaticF.RetainedTile (source.tile turn)

structure Role where
  source : Source
  turn : Fin 4
  installed : Installed source turn

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin
namespace Tile.Construction.Passes.Out.OutgoingSource
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace


end Tile.Construction.Passes.Out.OutgoingSource
namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- A nonblank complete physical function, checked on the exact six-face ABI. -/
def nonblank (tile : PhysicalTile 3 String) : Bool :=
  (List.finRange 6).any fun face => (tile (Tile.Construction.Family.Seed.direction face)).isSome

/-- The fixed finite domain is precisely the active physical part of U*.
The certificate never selects a smaller source-control or reachable subset. -/
@[irreducible] noncomputable def nonblankStock : Finset (PhysicalTile 3 String) :=
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock.filter fun tile =>
      nonblank tile = true

abbrev Tile := {tile : PhysicalTile 3 String // tile ∈ nonblankStock}

noncomputable instance tileFintype : Fintype Tile := inferInstance

/-- Finite orientation projection of CP30's tagged paper role carrier R.
For each physical t, take P(t) = {pred(r) | tileOf(r)=t}. Every membership
p in P(t) retains a witness r in the original carrier. Its all-role contact
and initial-occupancy clauses therefore descend to (t,p), and its original
HEAD witness supplies the projected HEAD role. The child witness is projected
into the same carrier. Erasing only identical (t,p) pairs loses none of these
quantifiers; different predecessor directions remain distinct roles.

This is a proof sketch of how the retained paper witness would supply this
orientation component, not a Lean existence proof. The data below are not the
exact installed source-constructor corpus or the C0--C13 source/effect
certificate. Those separate contracts do not use a sourceIncoming = auditPi
identity. -/
structure Certificate where
  predecessors : Tile → Finset (Direction 3)

abbrev Role (certificate : Certificate) :=
  Sigma fun tile : Tile => {direction : Direction 3 // direction ∈ certificate.predecessors tile}

noncomputable instance roleFintype (certificate : Certificate) : Fintype (Role certificate) :=
  inferInstance

def tileOf {certificate : Certificate} (role : Role certificate) : PhysicalTile 3 String :=
  role.1.val

def pred {certificate : Certificate} (role : Role certificate) : Direction 3 := role.2.val

/-- The predecessor relation is exactly the WHOLE matching fibre of U* on
the role's designated face; it is not certificate-supplied extra data. -/
def Prev {certificate : Certificate} (role : Role certificate)
    (tile : PhysicalTile 3 String) : Prop :=
  tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
    ∃ label : String, tileOf role (pred role) = some label ∧
      tile (pred role).opposite = some label

/-- Ordinary Q6 HEAD LU for either parity, under the installed frame map.
`Tile.Construction.Prefix.Decrement.reader_eq_raw` pins both to their actual restored LU source. -/
def ordinaryHead (parity : Bool) (turn : Fin 4) : PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile turn (Tile.Construction.Prefix.Spelling.physicalSpell
      (Tile.Construction.Prefix.Decrement.reader parity false))

/-- The actual singleton initializer's centre, kept separate from any
runtime source-parent interpretation of its support-mask incidences. -/
def initialRoot (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1) : Position 3 :=
  let input := Tile.Construction.Seed.CodeBuilderSeedInput.ofSingleton code hseed
  Tile.Construction.Seed.MacroSeedDecode.placeR5 code.tiles.length input.origin
      Tile.Construction.Seed.MacroSeedProgram.centreRel

/-- Occupancy alone is the paper initial base. No exact matching and no
absence of native RET fixture aliases is asserted. -/
def InitiallyOccupied (certificate : Certificate) (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1)
    (position : Position 3) (role : Role certificate) : Prop :=
  ∃ tile, (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
    (nbr position (pred role)) = some tile

/-- The exact static certificate proposition. Coverage is on EVERY fixed
nonblank U* tile; contacts quantify EVERY retained predecessor role. All
actual construction/history and dynamic source-authentication claims remain
outside this finite certificate. -/
structure Valid (certificate : Certificate) : Prop where
  coverage : ∀ tile : Tile, (certificate.predecessors tile).Nonempty
  nonblank_pred : ∀ role : Role certificate,
    ∃ label : String, tileOf role (pred role) = some label
  contact : ∀ (role : Role certificate) (tile : PhysicalTile 3 String)
    (direction : Direction 3),
    tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock →
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (tileOf role) tile
        direction →
      (direction = pred role ∧ Prev role tile) ∨
        ∃ child : Role certificate, tile = tileOf child ∧ direction.opposite = pred child
  head : ∀ (parity : Bool) (turn : Fin 4),
    ∃ role : Role certificate, tileOf role = ordinaryHead parity turn ∧ pred role = zm
  root_base : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (_htemp : code.temperature = 1) (hseed : code.seed.length = 1)
    (position : Position 3) (role : Role certificate),
    position = initialRoot code hseed →
    (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed position =
        some (tileOf role) →
    InitiallyOccupied certificate code hcode hseed position role
  other_base : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (_htemp : code.temperature = 1) (hseed : code.seed.length = 1)
    (position : Position 3) (role : Role certificate),
    position ≠ initialRoot code hseed →
    (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed position =
        some (tileOf role) →
    InitiallyOccupied certificate code hcode hseed position role

/-- Existence of the finite paper certificate is an OPEN proposition,
not a caller-supplied model, physical stock, or source-validity predicate. -/
def ExistsCertificate : Prop := ∃ certificate : Certificate, Valid certificate


/-- Normalize the seed-state projection at an abstract system first, so
specialization never unfolds the concrete native manifest. -/
theorem seedState_raw (system : System 3 String) : system.seedState.val = system.seed := rfl

/-- The fixed certificate's all-stock clause is the existing PNI predicate
on S*, with the exact same carrier and whole-fibre predecessor relation. -/
theorem Valid.identified {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1) :
    System.PositiveNeighbourIdentified (Tile.Construction.Platform.Construction.simulator code hcode
        hseed 0 [])
      (@tileOf certificate) (@pred certificate) (@Prev certificate) := by
  intro role neighbour direction hstock hpositive
  have hstock' : neighbour ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
    rw [← Tile.Construction.Platform.Construction.simulator_stock code hcode hseed 0 []]
    exact hstock
  rw [Tile.Construction.Platform.Construction.simulator_glue code hcode hseed 0 []] at hpositive
  exact valid.contact role neighbour direction hstock' hpositive

/-- Forget matching while preserving the fixed all-role orientation. -/
theorem Valid.oriented {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1) :
    System.PositiveNeighbourOriented (Tile.Construction.Platform.Construction.simulator code hcode
        hseed 0 [])
      (@tileOf certificate) (@pred certificate) := by
  intro role neighbour direction hstock hpositive
  rcases valid.identified code hcode hseed role neighbour direction hstock hpositive with
    ⟨hpred,_⟩ | hchild
  · exact Or.inl hpred
  · exact Or.inr hchild

/-- The initial base is occupancy, for every alias, including the actual
seed root. This theorem does not assert initially matching glues. -/
theorem Valid.seed_closed {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (htemp : code.temperature = 1)
    (hseed : code.seed.length = 1) :
    System.PredecessorClosed (@tileOf certificate) (@pred certificate)
      (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seedState.val := by
  rw [seedState_raw]
  intro position role hvalue
  have occupied : InitiallyOccupied certificate code hcode hseed position role := by
    by_cases hroot : position = initialRoot code hseed
    · exact valid.root_base code hcode htemp hseed position role hroot hvalue
    · exact valid.other_base code hcode htemp hseed position role hroot hvalue
  obtain ⟨neighbour,hneighbour⟩ := occupied
  change (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
    (nbr position (pred role)) ≠ none
  rw [hneighbour]
  exact Option.some_ne_none neighbour

/-- Every finite prefix has the weak occupied-predecessor invariant. -/
theorem Valid.finite_occupied {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (htemp : code.temperature = 1)
    (hseed : code.seed.length = 1)
    {finish : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).State}
    (history : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0
        []).FiniteProduces
      (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seedState finish) :
    System.PredecessorClosed (@tileOf certificate) (@pred certificate) finish.val :=
  System.PredecessorClosed.finiteProduces _ _ _ (valid.oriented code hcode hseed)
    (valid.seed_closed code hcode htemp hseed) history

/-- The existing finite/omega production API supplies the same weak
invariant without a new scheduler or an omega concatenation. -/
theorem Valid.produces_occupied {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (htemp : code.temperature = 1)
    (hseed : code.seed.length = 1)
    {finish : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).State}
    (history : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).Produces
      (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seedState finish) :
    System.PredecessorClosed (@tileOf certificate) (@pred certificate) finish.val :=
  System.predecessorClosed_of_producible _ _ _ (valid.oriented code hcode hseed)
    (valid.seed_closed code hcode htemp hseed) history

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic


#check Tile.Construction.Passes.Out.OutgoingSource.EntryRef
#check Tile.Construction.Passes.Out.OutgoingSource.WordVersion
#check Tile.Construction.Passes.Out.OutgoingSource.EntryRef.reindex
#check Tile.Construction.Passes.Out.OutgoingSource.EntryRef.reindex_id
#check Tile.Construction.Passes.Out.OutgoingSource.EntryRef.reindex_comp
#check Tile.Construction.Passes.Out.OutgoingSource.WordVersion.reindex
#check Tile.Construction.Passes.Out.OutgoingSource.WordVersion.reindex_id
#check Tile.Construction.Passes.Out.OutgoingSource.WordVersion.reindex_comp
#check Tile.Construction.Passes.Out.OutgoingSource.NativeFrame
#check Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
#check Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.direction
#check Tile.Construction.Passes.Out.OutgoingSource.HistoryBinding
#check Tile.Construction.Passes.Out.OutgoingSource.bitRun
#check Tile.Construction.Passes.Out.OutgoingSource.controlAt
#check Tile.Construction.Passes.Out.OutgoingSource.Engine
#check Tile.Construction.Passes.Out.OutgoingSource.Engine.State
#check Tile.Construction.Passes.Out.OutgoingSource.Engine.initial
#check Tile.Construction.Passes.Out.OutgoingSource.Engine.delta
#check Tile.Construction.Passes.Out.OutgoingSource.Engine.stateAt
#check Tile.Construction.Passes.Out.OutgoingSource.Engine.output
#check Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState
#check Tile.Construction.Passes.Out.OutgoingSource.cbpData
#check Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole
#check Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot
#check Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition
#check Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile
#check Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile
#check Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile
#check Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
#check Tile.Construction.Passes.Out.OutgoingSource.CbpColumn
#check Tile.Construction.Passes.Out.OutgoingSource.OutColumn
#check Tile.Construction.Passes.Out.OutgoingSource.StringMove
#check Tile.Construction.Passes.Out.OutgoingSource.plainTile
#check Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq
#check Tile.Construction.Passes.Out.OutgoingSource.delayTile
#check Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
#check Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
#check Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
#check Tile.Construction.Passes.Out.OutgoingSource.cbp_driver_origin_eq
#check Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq
#check Tile.Construction.Passes.Out.OutgoingSource.shiftMoves
#check Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge
#check Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge
#check Tile.Construction.Passes.Out.OutgoingSource.tdmStation
#check Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell
#check Tile.Construction.Passes.Out.OutgoingSource.DelayRun
#check Tile.Construction.Passes.Out.OutgoingSource.DelayRun.word
#check Tile.Construction.Passes.Out.OutgoingSource.DelayRun.initial
#check Tile.Construction.Passes.Out.OutgoingSource.DelayRun.parity
#check Tile.Construction.Passes.Out.OutgoingSource.DelayRun.frame
#check Tile.Construction.Passes.Out.OutgoingSource.DelayRun.finalState
#check Tile.Construction.Passes.Out.OutgoingSource.DelayRun.key
#check Tile.Construction.Passes.Out.OutgoingSource.DelayRun.next
#check Tile.Construction.Passes.Out.OutgoingSource.DelayRun.turnedFrame
#check Tile.Construction.Passes.Out.OutgoingSource.RunKind
#check Tile.Construction.Passes.Out.OutgoingSource.RunContext
#check Tile.Construction.Passes.Out.OutgoingSource.OutExit
#check Tile.Construction.Passes.Out.OutgoingSource.SourcePiece
#check Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.context
#check Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.output
#check Tile.Construction.Passes.Out.OutgoingSource.depositParams
#check Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.moves
#check Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.FrameCompatible
#check Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.choiceReached
#check Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.producer
#check Tile.Construction.Passes.Out.OutgoingSource.Occurrence
#check Tile.Construction.Passes.Out.OutgoingSource.Occurrence.localMove
#check Tile.Construction.Passes.Out.OutgoingSource.Occurrence.position
#check Tile.Construction.Passes.Out.OutgoingSource.Occurrence.tile
#check Tile.Construction.Passes.Out.OutgoingSource.Occurrence.owner
#check Tile.Construction.Passes.Out.OutgoingSource.Occurrence.predecessorLocal
#check Tile.Construction.Passes.Out.OutgoingSource.Occurrence.inputFace
#check Tile.Construction.Passes.Out.OutgoingSource.Occurrence.predecessorPosition
#check Tile.Construction.Passes.Out.OutgoingSource.cbpChoiceBinding
#check Tile.Construction.Passes.Out.OutgoingSource.Occurrence.ChoiceBinding
#check Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
#check Tile.Construction.Passes.Out.OutgoingSource.WordVersion.write
#check Tile.Construction.Passes.Out.OutgoingSource.HandoffTarget
#check Tile.Construction.Passes.Out.OutgoingSource.travelReceiver
#check Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.handoff
#check Tile.Construction.Passes.Out.OutgoingSource.PieceJoin
#check Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep
#check Tile.Construction.Passes.Out.OutgoingSource.PendingRefinement
#check Tile.Construction.Passes.Out.OutgoingSource.JoinChoice
#check Tile.Construction.Passes.Out.OutgoingSource.SourceGraph
#check Tile.Construction.Passes.Out.OutgoingSource.SourceSuccessor
#check Tile.Construction.Passes.Out.OutgoingSource.RequirementKind
#check Tile.Construction.Passes.Out.OutgoingSource.MaterialRequirement
#check Tile.Construction.Passes.Out.OutgoingSource.PieceJoin.context_eq

#print axioms Tile.Construction.Passes.Out.OutgoingSource.EntryRef
#print axioms Tile.Construction.Passes.Out.OutgoingSource.WordVersion
#print axioms Tile.Construction.Passes.Out.OutgoingSource.EntryRef.reindex
#print axioms Tile.Construction.Passes.Out.OutgoingSource.EntryRef.reindex_id
#print axioms Tile.Construction.Passes.Out.OutgoingSource.EntryRef.reindex_comp
#print axioms Tile.Construction.Passes.Out.OutgoingSource.WordVersion.reindex
#print axioms Tile.Construction.Passes.Out.OutgoingSource.WordVersion.reindex_id
#print axioms Tile.Construction.Passes.Out.OutgoingSource.WordVersion.reindex_comp
#print axioms Tile.Construction.Passes.Out.OutgoingSource.NativeFrame
#print axioms Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
#print axioms Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.direction
#print axioms Tile.Construction.Passes.Out.OutgoingSource.HistoryBinding
#print axioms Tile.Construction.Passes.Out.OutgoingSource.bitRun
#print axioms Tile.Construction.Passes.Out.OutgoingSource.controlAt
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Engine
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Engine.State
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Engine.initial
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Engine.delta
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Engine.stateAt
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Engine.output
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState
#print axioms Tile.Construction.Passes.Out.OutgoingSource.cbpData
#print axioms Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole
#print axioms Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot
#print axioms Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition
#print axioms Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.rawTile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceTile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.fullTile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
#print axioms Tile.Construction.Passes.Out.OutgoingSource.CbpColumn
#print axioms Tile.Construction.Passes.Out.OutgoingSource.OutColumn
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StringMove
#print axioms Tile.Construction.Passes.Out.OutgoingSource.plainTile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.plainTile_eq
#print axioms Tile.Construction.Passes.Out.OutgoingSource.delayTile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
#print axioms Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
#print axioms Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
#print axioms Tile.Construction.Passes.Out.OutgoingSource.cbp_driver_origin_eq
#print axioms Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq
#print axioms Tile.Construction.Passes.Out.OutgoingSource.shiftMoves
#print axioms Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge
#print axioms Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge
#print axioms Tile.Construction.Passes.Out.OutgoingSource.tdmStation
#print axioms Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell
#print axioms Tile.Construction.Passes.Out.OutgoingSource.DelayRun
#print axioms Tile.Construction.Passes.Out.OutgoingSource.DelayRun.word
#print axioms Tile.Construction.Passes.Out.OutgoingSource.DelayRun.initial
#print axioms Tile.Construction.Passes.Out.OutgoingSource.DelayRun.parity
#print axioms Tile.Construction.Passes.Out.OutgoingSource.DelayRun.frame
#print axioms Tile.Construction.Passes.Out.OutgoingSource.DelayRun.finalState
#print axioms Tile.Construction.Passes.Out.OutgoingSource.DelayRun.key
#print axioms Tile.Construction.Passes.Out.OutgoingSource.DelayRun.next
#print axioms Tile.Construction.Passes.Out.OutgoingSource.DelayRun.turnedFrame
#print axioms Tile.Construction.Passes.Out.OutgoingSource.RunKind
#print axioms Tile.Construction.Passes.Out.OutgoingSource.RunContext
#print axioms Tile.Construction.Passes.Out.OutgoingSource.OutExit
#print axioms Tile.Construction.Passes.Out.OutgoingSource.SourcePiece
#print axioms Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.context
#print axioms Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.output
#print axioms Tile.Construction.Passes.Out.OutgoingSource.depositParams
#print axioms Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.moves
#print axioms Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.FrameCompatible
#print axioms Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.choiceReached
#print axioms Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.producer
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Occurrence
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Occurrence.localMove
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Occurrence.position
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Occurrence.tile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Occurrence.owner
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Occurrence.predecessorLocal
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Occurrence.inputFace
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Occurrence.predecessorPosition
#print axioms Tile.Construction.Passes.Out.OutgoingSource.cbpChoiceBinding
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Occurrence.ChoiceBinding
#print axioms Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
#print axioms Tile.Construction.Passes.Out.OutgoingSource.WordVersion.write
#print axioms Tile.Construction.Passes.Out.OutgoingSource.HandoffTarget
#print axioms Tile.Construction.Passes.Out.OutgoingSource.travelReceiver
#print axioms Tile.Construction.Passes.Out.OutgoingSource.SourcePiece.handoff
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PieceJoin
#print axioms Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PendingRefinement
#print axioms Tile.Construction.Passes.Out.OutgoingSource.JoinChoice
#print axioms Tile.Construction.Passes.Out.OutgoingSource.SourceGraph
#print axioms Tile.Construction.Passes.Out.OutgoingSource.SourceSuccessor
#print axioms Tile.Construction.Passes.Out.OutgoingSource.RequirementKind
#print axioms Tile.Construction.Passes.Out.OutgoingSource.MaterialRequirement
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PieceJoin.context_eq

#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.output
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.rawPhaseWord
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseWord
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseParity
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseStart
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseKey
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fupWord
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fupFirstParity
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fupParity
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fupFirstFrame
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fupFrame
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fanWord
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fanParity
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fanFrame
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fanStateAt
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fanFinalState
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.bayWord
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.bayFrame
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanTile
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.root
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.word
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.frame
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.moves
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.producer
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.choiceReached
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.frame
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.word
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.owner
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.localMove
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.position
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.tile
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorLocal
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorPosition
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.inputFace
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.choiceBinding
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.choiceBinding
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.ChoiceBinding
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PieceJoin
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PendingRefinement
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.JoinChoice
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.FanBranch
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceGraph
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin
#check Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingSuccessor

#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.output
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.rawPhaseWord
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseWord
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseParity
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseStart
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseKey
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fupWord
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fupFirstParity
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fupParity
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fupFirstFrame
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fupFrame
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fanWord
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fanParity
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fanFrame
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fanStateAt
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.fanFinalState
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.bayWord
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.bayFrame
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanTile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupMoves
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.root
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.word
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.frame
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.moves
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.producer
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.choiceReached
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.frame
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.word
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.owner
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.localMove
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.position
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.tile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorLocal
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorPosition
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.inputFace
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.choiceBinding
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.choiceBinding
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.ChoiceBinding
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PieceJoin
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.ChoiceStep
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.PendingRefinement
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.JoinChoice
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.FanBranch
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceGraph
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingJoin
#print axioms Tile.Construction.Passes.Out.OutgoingSource.Dispatch.OutgoingSuccessor

#check Tile.Construction.Passes.Out.OutgoingSource.StaticF.Piece
#check Tile.Construction.Passes.Out.OutgoingSource.StaticF.Piece.moves
#check Tile.Construction.Passes.Out.OutgoingSource.StaticF.Piece.producer
#check Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role
#check Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.localMove
#check Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.tile
#check Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.localPosition
#check Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.predecessorLocal
#check Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.inputFace
#check Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.frame
#check Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.position
#check Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.predecessorPosition
#check Tile.Construction.Passes.Out.OutgoingSource.StaticF.Contact

#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticF.Piece
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticF.Piece.moves
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticF.Piece.producer
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.localMove
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.tile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.localPosition
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.predecessorLocal
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.inputFace
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.frame
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.position
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticF.Role.predecessorPosition
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticF.Contact

#check Tile.Construction.Passes.Out.OutgoingSource.StaticF.RetainedTile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticF.RetainedTile

#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.advance
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.pathRuns
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.path
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.family
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Port
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Port.rawSpell
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Port.nativeSpell
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.first
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.last
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.point
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.input
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.output
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.faces
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.DemoCase
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.DemoCase.seed
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.DemoCase.parents
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Fixture
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Fixture.position
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Fixture.tile
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.NativeRole
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.NativeRole.position
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.NativeRole.tile
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.RepairRole
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.cdPosition
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.RepairRole.position
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.RepairRole.tile
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Source
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Source.family
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Source.tile
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Installed
#check Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Role

#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.advance
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.pathRuns
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.path
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.family
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Port
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Port.rawSpell
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Port.nativeSpell
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.first
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.last
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.point
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.input
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.output
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Segment.faces
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.DemoCase
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.DemoCase.seed
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.DemoCase.parents
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Fixture
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Fixture.position
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Fixture.tile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.NativeRole
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.NativeRole.position
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.NativeRole.tile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.RepairRole
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.cdPosition
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.RepairRole.position
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.RepairRole.tile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Source
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Source.family
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Source.tile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Installed
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticReturn.Role

#check Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.Phase
#check Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.Phase.source
#check Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.ProbeRole
#check Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.ProbeRole.tile
#check Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.raceTile
#check Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.Source
#check Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.Source.family
#check Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.Source.tile
#check Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.Installed
#check Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.Role

#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.Phase
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.Phase.source
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.ProbeRole
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.ProbeRole.tile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.raceTile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.Source
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.Source.family
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.Source.tile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.Installed
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.Role

#check Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.stationCount
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.stationCount
#check Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.resetCount
#print axioms Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin.resetCount

#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.nonblank
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.nonblankStock
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.tileFintype
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Role
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.roleFintype
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.tileOf
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.pred
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Prev
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.ordinaryHead
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.initialRoot
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.InitiallyOccupied
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.ExistsCertificate

#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.nonblank
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.nonblankStock
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.tileFintype
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Role
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.roleFintype
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.tileOf
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.pred
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Prev
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.ordinaryHead
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.initialRoot
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.InitiallyOccupied
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.ExistsCertificate

#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.seedState_raw
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid.identified
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid.oriented
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid.seed_closed
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid.finite_occupied
#check Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid.produces_occupied

#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.seedState_raw
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid.identified
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid.oriented
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid.seed_closed
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid.finite_occupied
#print axioms Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid.produces_occupied
