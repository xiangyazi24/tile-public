/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.ATAM.PredecessorHeld
public import Tile.Section4.U4.CDprimeSourceSpell
public import Tile.Section4.U4.CDprimeString
public import Tile.Section4.U4.ReturnSideStructural
public import Tile.Section4.U4.FamilyOriginE
public import Tile.Section4.U4.Race55SourcePorts
public import Tile.Section4.Round3.PassDriverReturnStock
public import Tile.Section4.Round3.Q6StructuralProbeResetLN
public import Tile.Section4.Round3.R5StarConstruction
public import Tile.Section4.Round3.SelectPrefixEffect
public import Tile.Section4.U4.DelayDepositRepairContacts
public import Tile.Section4.U4.DelayDepositTravelBoundary
public import Tile.Section4.U4.DelayDepositLiftBoundary
public import Tile.Section4.U4.DelayDepositTdmBoundary
public import Tile.Section4.U4.DelayDepositTdnBoundary
public import Tile.Section4.Round3.R5TravelJ
public import Tile.Section4.Round3.R5TdnStructJ
public import Tile.Section4.Round3.R5TdnRouteJ
public import Tile.Section4.U4.DelayStructuralPassDriver
public import Tile.Section4.U4.DelayStructuralWord
public import Tile.Section4.Round3.R5AlignChain
public import Tile.Section4.Round3.PassDriverFupStage
public import Tile.Section4.U4.FanStructuralDriver
public import Tile.Section4.U4.FanString
public import Tile.Section4.U4.FupString

@[expose] public section


/-!
# Outgoing native source occurrences

The source parameters in CP31, sections 4--6, precede their interpretation
in an actual history.  In particular a source word is retained data; it is
never recovered by selecting a stock witness for a six-face function.
This module contains no claim that a source occurrence has been born.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarOutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4

/-- A reference to an actual initial site or an actual placement rank.
The history interpretation must bind this reference to the exact atom. -/
inductive EntryRef where
  | seed (position : Position 3)
  | birth (rank : Nat)

/-- The immutable word-version metadata of the paper's source tuple.
`anchor` is interpreted at an actual initial atom or earlier occurrence;
the natural-number job/version names alone assert no registration. -/
structure WordVersion where
  sender : Position 2
  anchor : EntryRef
  job : Nat
  version : Nat
  bits : List Bool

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

/-- Native coordinates, with the same quarter turn as the installed
standard frame action.  The source component chooses its label renderer. -/
structure NativeFrame where
  origin : Position 3
  turn : Fin 4

def NativeFrame.place (f : NativeFrame) (p : Position 3) : Position 3 :=
  Position.translate f.origin (QuarterTurn.rotatePosition (QT.rhoPow f.turn.val) p)

def NativeFrame.direction (f : NativeFrame) (e : Direction 3) : Direction 3 :=
  QuarterTurn.rotateDirection (QT.rhoPow f.turn.val) e

/-- Binding uses actual seed lookup and actual placement lookup, rather
than a parameter saying which source interpretations should be valid. -/
def HistoryBinding (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String))
    (ref : EntryRef) (p : Position 3) (t : PhysicalTile 3 String) : Prop :=
  match ref with
  | .seed q => q = p ∧ seed q = some t
  | .birth n => event n = some (p,t)

/-- Literal bit-level source iteration.  The unexecuted suffix of this
mathematical function is not a completed native pass. -/
def bitRun {State : Type} (delta : State → Bool → Bool × State) :
    State → List Bool → List Bool × State
  | s, [] => ([],s)
  | s, b :: bs =>
      let q := delta s b
      let rest := bitRun delta q.2 bs
      (q.1 :: rest.1,rest.2)

/-- A source control at a column is computed from the retained prefix. -/
def controlAt {State : Type} (delta : State → Bool → Bool × State)
    (initial : State) (word : List Bool) (column : Nat) : State :=
  (bitRun delta initial (word.take column)).2

/-- The four-bit fields of every deterministic outgoing source transition
come from the actual installed source control functions. -/
inductive Engine where
  | lift1
  | copy (pass : LiftCopyR5Family.Pass)
  | travel (mode : TravelTrvR5Key.Mode)
  | delay (initial : DelayStructuralControl.DState)
  | tdm (pass : TdmStructuralCore.Pass)
  | tdn (pass : TdnStructuralCore.Pass)

def Engine.State : Engine → Type
  | .lift1 => LiftLft1R5Control.State
  | .copy _ => Unit
  | .travel _ => TravelTrvR5Control.State
  | .delay _ => DelayStructuralControl.DState
  | .tdm _ => Unit
  | .tdn _ => Unit

def Engine.initial : (m : Engine) → m.State
  | .lift1 => LiftLft1R5Control.initial
  | .copy _ => ()
  | .travel mode => TravelTrvR5Control.initial mode
  | .delay s => s
  | .tdm _ => ()
  | .tdn _ => ()

def Engine.delta : (m : Engine) → m.State → Bool → Bool × m.State
  | .lift1, s, b => (LiftLft1R5Control.written s b,LiftLft1R5Control.step s b)
  | .copy _, _, b => (b,())
  | .travel _, s, b => (TravelTrvR5Control.written s b,TravelTrvR5Control.step s b)
  | .delay _, s, b => DelayStructuralControl.delta s b
  | .tdm _, _, b => (b,())
  | .tdn _, _, b => (b,())

def Engine.stateAt (m : Engine) (word : List Bool) (column : Nat) : m.State :=
  controlAt m.delta m.initial word column

def Engine.output (m : Engine) (word : List Bool) : List Bool :=
  (bitRun m.delta m.initial word).1

def Engine.finalState (m : Engine) (word : List Bool) : m.State :=
  (bitRun m.delta m.initial word).2

/-- Installed odd stations use the elbowed data, including its actual
slots.  OUT and the receiver's SELECT/ALIGN/PACE vocabulary share this
evaluator; their distinct source traces are not identified. -/
def cbpData (side : Fin 4) (odd : Bool) : PassDriverSelect.Data :=
  if odd then (FamilySelect.oddData side).elbow else FamilySelect.evenData side

structure CbpStationRole where
  side : Fin 4
  odd : Bool
  row : PassDriverSelect.Row
  row_mem : row ∈ (cbpData side odd).rows
  slot : Fin ((cbpData side odd).slots row.b row.bp).length

def CbpStationRole.sourceSlot (r : CbpStationRole) : PassDriverSelect.Slot :=
  ((cbpData r.side r.odd).slots r.row.b r.row.bp)[r.slot.val]'r.slot.isLt

def CbpStationRole.localPosition (r : CbpStationRole) : Position 3 :=
  r.sourceSlot.1

def CbpStationRole.rawTile (r : CbpStationRole) : PassDriverSelect.PTile :=
  (cbpData r.side r.odd).tile r.sourceSlot.2.1 r.row

def CbpStationRole.sourceTile (r : CbpStationRole) : PhysicalTile 3 String :=
  GlueLift.liftTile (fun l => FamilySelectSpelling.spell r.side (r.odd,l)) r.rawTile

def CbpStationRole.fullTile (r : CbpStationRole) : PhysicalTile 3 String :=
  FrozenFrames.tile (CBPElbow.cbpFrameIndex r.side) r.sourceTile

/-- The preceding slot belongs to this very read/write source shape.
At LU the predecessor is the preceding station fork or entry gate. -/
def CbpStationRole.predecessorPosition (r : CbpStationRole) : Position 3 :=
  if h : r.slot.val = 0 then pos (-1) 1 0
  else (((cbpData r.side r.odd).slots r.row.b r.row.bp)[r.slot.val-1]'(by omega)).1

def CbpStationRole.inputFace (r : CbpStationRole) : Direction 3 :=
  PassDriverSelect.routeDirection r.localPosition r.predecessorPosition

/-- Only the serial, adjacent-slot case.  Fork launches, station-to-station
edges and return edges are separate source successor constructors. -/
def CbpStationSerial (r s : CbpStationRole) : Prop :=
  r.side = s.side ∧ r.odd = s.odd ∧ r.row = s.row ∧
  s.slot.val = r.slot.val + 1 ∧
  nbr s.localPosition s.inputFace = r.localPosition ∧
  ∃ g, s.sourceTile s.inputFace = some g ∧ r.sourceTile s.inputFace.opposite = some g

/-- The option path retains every written prefix bit as well as its final
control.  No selected row is authenticated by its output bit alone. -/
structure CbpColumn (side : Fin 4) (odd : Bool) (start : Nat)
    (word : List Bool) (column : Fin word.length) where
  writtenPrefix : List Bool
  state : Nat
  path : SelectPrefixEffect.OutputPath (cbpData side odd) start
    (word.take column.val) writtenPrefix state
  /-- Prospective physical alias before Mode.choice; committed only with
  an actual choice reference after that cut. -/
  row : PassDriverSelect.Row
  row_mem : row ∈ (cbpData side odd).rows
  source_eq : row.s = state
  read_eq : row.b = word[column.val]'column.isLt

/-- OUT begins at the actual source's `H.out` header index, rather than at
an arbitrary numeric control chosen to fit a physical child. -/
abbrev OutColumn (side : Fin 4) (odd : Bool) (word : List Bool)
    (column : Fin word.length) := CbpColumn side odd 1 word column

/-- Positioned source tiles before the component's outer frame action. -/
abbrev StringMove := Position 3 × PhysicalTile 3 String

/-- The installed renderer for an ordinary frame-zero F source tile.
`plain_frame_tile` below exposes its accepted frozen-frame bridge. -/
def plainTile (j : Fin 4) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  GlueLift.liftTile FamilyF0TaggedCore.render
    ((FrameAction.standard String).rotateTile j
      (GlueLift.liftTile (FrameAction.tag0 String) t))

theorem plainTile_eq (j : Fin 4) (t : PhysicalTile 3 String) :
    plainTile j t = FrozenFrames.tile j t :=
  DelayDepositTravelBoundary.plain_frame_tile j t

def delayTile (j : Fin 4) (t : PhysicalTile 3 DelayStructuralCore.Label) :
    PhysicalTile 3 String :=
  DelayDepositRepairStock.renderTile j
    (GlueLift.liftTile FamilyF0DelayTagged.taggedSpell t)

/-- Rebase the source driver's suffix-indexed origin at its first station.
This calls `Driver.origin`; no forward-column pitch is guessed. -/
def stationOrigin {L : Type} (driver : PassDriver.Driver 3 L)
    (length column : Nat) : Position 3 :=
  Position.translate (-(driver.origin (length-1)))
    (driver.origin (length-1-column))

/-- The choice driver has its own source-origin API. -/
def cbpStationOrigin (side : Fin 4) (odd : Bool) (length column : Nat) : Position 3 :=
  let D := (cbpData side odd).driver
  Position.translate (-(D.origin (length-1))) (D.origin (length-1-column))

/-- All deterministic native drivers have the source's common pitch.
This geometric helper retains the actual DELAY driver definition; it is
independent of the source control used to construct a station's tiles. -/
def columnOrigin (length column : Nat) : Position 3 :=
  stationOrigin (DelayStructuralPassDriver.driver .D .even) length column

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (DelayStructuralPassDriver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0) ((DelayStructuralPassDriver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

def shiftMoves (v : Position 3) (xs : List StringMove) : List StringMove :=
  xs.map fun m => (Position.translate v m.1,m.2)

/-- The two positioned TDM bridge chains, using the exact native bridge
constructors and the source's -7 shear coordinates. -/
def tdmNorthBridge (j : TdmStructuralCore.Pass) (mode p b : Bool) : List StringMove :=
  List.ofFn fun k : Fin 7 =>
    (pos (TdmStructuralNorth.storeX p) 13 (2-(k.val : Int)),
      TdmStructuralStationShear.bridgeTile j mode p b .north k)

def tdmReturnBridge (j : TdmStructuralCore.Pass) (mode p b : Bool) : List StringMove :=
  List.ofFn fun k : Fin 7 =>
    (pos (TdmStructuralStationShear.returnX p) 12 (-4+(k.val : Int)),
      TdmStructuralStationShear.bridgeTile j mode p b .returning k)

/-- Native station order inserts a bridge before its shifted endpoint;
it is not the order of the union of the stock subfamilies. -/
def tdmStation (j : TdmStructuralCore.Pass) (mode p b : Bool) : List StringMove :=
  let body := (TdmStructuralNorth.nativeStation j mode p b).flatMap fun m =>
    let moved := TdmStructuralStationShear.outerBaseMove j mode p b m
    if m.1 = TdmStructuralStationShear.northAfter p then
      tdmNorthBridge j mode p b ++ [moved]
    else if m.1 = TdmStructuralStationShear.returnAfter p then
      tdmReturnBridge j mode p b ++ [moved]
    else [moved]
  let guide := (List.finRange 63).map fun i =>
    (TdmStructuralNorth.point (FanStructuralGuide.thisPoint i),
      GlueLift.liftTile (TdmStructuralPassFamily.Guide.relabel (j,mode,p))
        (TdmStructuralGuideFamily.baseTile i))
  body ++ guide ++ [(pos 31 1 0,TdmStructuralForkFamily.forkTile j mode p)]

/-- The standard negative-shear route's source labels specialized to TDM.
Every branch calls the actual TDM source spelling constructor. -/
def tdmRouteSpell (j : TdmStructuralCore.Pass) (mode p : Bool) :
    R5Lift1RouteJ.LR → String
  | .resetStart => TdmStructuralRouteFamily.resetStart j mode p
  | .tailEdge i => TdmStructuralRouteFamily.tailEdge j mode p i
  | .tailFork => TdmStructuralRouteFamily.tailFork j mode p
  | .lowerStart first => TdmStructuralRouteFamily.lowerStart j mode p first
  | .lowerEdge first i => TdmStructuralRouteFamily.lowerEdge j mode p first i
  | .westIn => TdmStructuralRouteFamily.westIn j mode p
  | .westEdge i => TdmStructuralRouteFamily.westEdge j mode p i
  | .westArrive => TdmStructuralRouteFamily.westArrive j mode p
  | .upperStart => TdmStructuralRouteFamily.upperStart j mode p
  | .headEdge i => TdmStructuralRouteFamily.headEdge j mode p i
  | .launch => TdmStructuralRouteFamily.nextLaunch j mode p
  | .shear l k => FamilyF0TdmStructural.shearSpelling (tdmRouteSpell j mode p l) k
  | .missing => "<missing-crossing>"

/-- A DELAY generation retains the initial stage word and frame.  Its
current word/control/frame are mathematical source functions of that same
entry; final N therefore cannot manufacture a new word witness. -/
structure DelayRun where
  original : WordVersion
  entryFrame : NativeFrame
  mode : DelayStructuralControl.Mode
  entryParity : DelayStructuralControl.Parity
  generation : Nat

def DelayRun.word (r : DelayRun) : WordVersion :=
  { r.original with version := r.original.version+r.generation
                    bits := DelayStructuralWord.stageRow r.original.bits r.generation }

def DelayRun.initial (r : DelayRun) : DelayStructuralControl.DState :=
  DelayStructuralWord.passStart r.generation

def DelayRun.parity (r : DelayRun) : DelayStructuralControl.Parity :=
  if r.generation % 2 = 0 then r.entryParity else r.entryParity.flip

def DelayRun.frame (r : DelayRun) : NativeFrame :=
  ⟨r.entryFrame.place (pos 0 (17*(r.generation : Int)) 0),r.entryFrame.turn⟩

def DelayRun.finalState (r : DelayRun) : DelayStructuralControl.DState :=
  Engine.finalState (.delay r.initial) r.word.bits

def DelayRun.key (r : DelayRun) : DelayStructuralControl.DKey :=
  DelayStructuralControl.keyOf r.finalState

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
  | lift1 (parity : DelayStructuralControl.Parity)
  | copy (parity : DelayStructuralControl.Parity) (pass : Fin 2) (mode : Bool)
  | travel (parity : DelayStructuralControl.Parity) (mode : TravelTrvR5Key.Mode)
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
  | lift1 (word : WordVersion) (parity : DelayStructuralControl.Parity)
      (key : LiftLft1R5Route.RouteKey)
      (live : LiftLft1R5Shear.finalRouteKey
        (Engine.finalState .lift1 word.bits) = some key)
  | copy (word : WordVersion) (parity : DelayStructuralControl.Parity)
      (pass : Fin 2) (mode : Bool)
  | travelStation (word : WordVersion) (parity : DelayStructuralControl.Parity)
      (mode : TravelTrvR5Key.Mode) (column : Fin word.bits.length)
  | travelRoute (word : WordVersion) (parity : DelayStructuralControl.Parity)
      (mode : TravelTrvR5Key.Mode) (key : TravelTrvR5Key.Key)
      (live : TravelTrvR5Control.finalKey
        (Engine.finalState (.travel mode) word.bits) = some (.live key))
  | delayStation (run : DelayRun) (column : Fin run.word.bits.length)
  | delayIdle (run : DelayRun) (phase : Nat) (key : run.key = .idle phase)
  | delayNew (run : DelayRun)
      (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final)
  | delayTail (run : DelayRun)
      (deposit : ∃ phase bit first final, run.key = .deposit phase bit first final)
      (continuing : DelayStructuralWest.continuing run.key = true)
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
    DelayDepositRepairStock.Params :=
  (run.mode,run.parity,⟨run.finalState,h⟩)

def SourcePiece.moves (j : Fin 4) : SourcePiece → List StringMove
  | .outStation word side odd c trace =>
      let D := cbpData side odd
      let offset := cbpStationOrigin side odd word.bits.length c.val
      (D.slots trace.row.b trace.row.bp).map fun slot =>
        (Position.translate offset slot.1,
          FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
            (GlueLift.liftTile (fun l => FamilySelectSpelling.spell side (odd,l))
              (D.tile slot.2.1 trace.row)))
  | .outExtra word side odd exit =>
      [(Position.translate (columnOrigin word.bits.length (word.bits.length-1)) (pos 31 2 0),
        FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => FamilySelectSpelling.spell side (odd,l))
            ((cbpData side odd).head ((cbpData side odd).keyOf exit.trace.row.t))))]
  | .bterm word side odd _ =>
      (R5OutBtermLiftJ.bodyM (word.bits.length-1)).map fun m =>
        (m.1,FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
          (GlueLift.liftTile (FamilySelectKeyedRouteStructural.spell side odd .bterm) m.2))
  | .lift1 word p key _ =>
      (LiftLft1R5Shear.shearedPass p key word.bits).map fun m => (m.1,plainTile j m.2)
  | .copy word p pass mode =>
      (LiftCopyR5Family.shearedPass p pass mode word.bits).map fun m => (m.1,plainTile j m.2)
  | .travelStation word p mode c =>
      let s := Engine.stateAt (.travel mode) word.bits c.val
      (shiftMoves (columnOrigin word.bits.length c.val)
        (TravelTrvR5Station.stationPiece p s (word.bits[c.val]'c.isLt))).map
          fun m => (m.1,plainTile j m.2)
  | .travelRoute word p _ key _ =>
      (R5TravelJ.trvRoute p key (word.bits.length-1)).map fun m => (m.1,plainTile j m.2)
  | .delayStation run c =>
      let s := Engine.stateAt (.delay run.initial) run.word.bits c.val
      (DelayStructuralStation.stationPiece run.mode run.parity s (run.word.bits[c.val]'c.isLt)).map
        fun m => (Position.translate (columnOrigin run.word.bits.length c.val) m.1,delayTile j m.2)
  | .delayIdle run phase _ =>
      (DelayStructuralRouteContinuation.continuingPiece run.mode run.parity (.idle phase) 0 0
        run.word.bits.length).map fun m => (m.1,delayTile j m.2)
  | .delayNew run h =>
      let a := depositParams run h
      (List.finRange (DelayDepositRepairStock.newPoints a).length).map fun i =>
        let q := DelayStructuralRoutePrefix.point (DelayDepositRepairStock.newPoints a) i
        (Position.translate (columnOrigin run.word.bits.length (run.word.bits.length-1))
          (pos q.1 q.2.1 q.2.2),DelayDepositRepairStock.newTile a j i)
  | .delayTail run _ _ =>
      let xs := DelayStructuralRouteContinuation.continuingPiece run.mode run.parity run.key
        0 0 run.word.bits.length
      let oldPrefixLength :=
        (DelayStructuralRouteGeometry.prefixPoints (32*(run.word.bits.length : Int)-1) 0 run.key).length
      (xs.drop oldPrefixLength).map fun m => (m.1,delayTile j m.2)
  | .tdmStation word pass mode p c =>
      (shiftMoves (columnOrigin word.bits.length c.val)
        (Tile.Section4.Round3.R5StarOutgoingSource.tdmStation pass mode p
          (word.bits[c.val]'c.isLt))).map fun m => (m.1,plainTile j m.2)
  | .tdmRoute word pass mode p =>
      (R5TdnRouteJ.routeBody (GlueLift.liftTile (tdmRouteSpell pass mode p))
        word.bits.length).map fun m => (m.1,plainTile j m.2)
  | .tdnStation word pass p c =>
      (shiftMoves (columnOrigin word.bits.length c.val)
        (R5TdnStructJ.srcStation pass p (word.bits[c.val]'c.isLt))).map
          fun m => (m.1,plainTile j m.2)
  | .tdnRoute word pass p =>
      (R5TdnRouteJ.routeBody (GlueLift.liftTile (R5TdnRouteJ.spellT pass p))
        word.bits.length).map fun m => (m.1,plainTile j m.2)

/-- The actual outer-frame constraint for CBP images; F images are rendered
using the very same `j` supplied to their position action. -/
def SourcePiece.FrameCompatible (piece : SourcePiece) (frame : NativeFrame) : Prop :=
  match piece.context.kind with
  | .out side _ => frame.turn = CBPElbow.cbpFrameIndex side
  | .delay run => frame = run.frame
  | _ => True

/-- Has the current source prefix reached a real choice slot?  A row used
to present a shared reader tile is only a prospective physical alias
before this cut. -/
def SourcePiece.choiceReached : SourcePiece → Nat → Bool
  | .outStation _ side odd _ trace, i =>
      (((cbpData side odd).slots trace.row.b trace.row.bp).take (i+1)).any
        (fun slot => decide (slot.2.2 = PassDriverSelect.Mode.choice))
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

def Occurrence.word (r : Occurrence) : WordVersion := r.source.context.word

def Occurrence.predecessorLocal (r : Occurrence) : Position 3 :=
  if h : r.index.val = 0 then r.source.producer
  else (r.source.moves r.frame.turn)[r.index.val-1]'(by omega) |>.1

def Occurrence.inputFace (r : Occurrence) : Direction 3 :=
  r.frame.direction (PassDriverSelect.routeDirection r.localMove.1 r.predecessorLocal)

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
    slot.2.2 = PassDriverSelect.Mode.choice ∧
    HistoryBinding seed event ref
      (frame.place (Position.translate
        (cbpStationOrigin side odd word.bits.length column.val) slot.1))
      (FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
        (GlueLift.liftTile (fun l => FamilySelectSpelling.spell side (odd,l))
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

def NativeFrame.shift (f : NativeFrame) (v : Position 3) : NativeFrame :=
  ⟨f.place v,f.turn⟩

/-- A new produced version keeps its rooted sender/job reference. -/
def WordVersion.write (w : WordVersion) (bits : List Bool) : WordVersion :=
  { w with version := w.version+1, bits := bits }

inductive HandoffTarget where
  | outgoing (context : RunContext) (frame : NativeFrame)
  | q6 (word : WordVersion) (parity : Bool) (frame : NativeFrame)

def travelReceiver (word : WordVersion) (p : DelayStructuralControl.Parity)
    (key : TravelTrvR5Key.Key) (frame : NativeFrame) : HandoffTarget :=
  match TravelTrvR5Key.receiver key with
  | .trv mode => .outgoing ⟨word,.travel p.flip mode⟩ frame
  | .delay mode =>
      let run : DelayRun := ⟨word,frame,TravelTrvR5Route.delayMode mode,p.flip,0⟩
      .outgoing ⟨run.word,.delay run⟩ frame
  | .tdm mode => .outgoing ⟨word,.tdm 0 (TravelTrvR5Route.tdmMode mode) p.flip.toBool⟩ frame
  | .tdn pass => .outgoing ⟨word,.tdn pass p.flip.toBool⟩ frame

/-- Every handoff is the existing source's literal key, word update and
native frame update.  The option is absent for a stopped source prefix. -/
def SourcePiece.handoff (frame : NativeFrame) : SourcePiece → Option HandoffTarget
  | piece@(.bterm word _ odd _) =>
      some (.outgoing ⟨word.write piece.output,.lift1 (DelayStructuralControl.Parity.ofBool (!odd))⟩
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
            .travel (DelayStructuralControl.uniformLaunch run.parity phase)
              (DelayDepositTravelBoundary.travelMode run.mode)⟩ run.turnedFrame)
      | _ => none
  | piece@(.tdmRoute word pass mode p) =>
      let nextFrame := frame.shift (pos 0 17 (-7))
      let nextWord := word.write piece.output
      if h : pass.val < 2 then
        some (.outgoing ⟨nextWord,.tdm ⟨pass.val+1,by omega⟩ mode (!p)⟩ nextFrame)
      else
        let run : DelayRun := ⟨nextWord,nextFrame,TdmStructuralRouteFamily.delayMode mode,
          TdmStructuralRouteFamily.delayParity (!p),0⟩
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
  | travelNext (word : WordVersion) (p : DelayStructuralControl.Parity)
      (mode : TravelTrvR5Key.Mode) (c d : Fin word.bits.length) (column : d.val = c.val+1) :
      PieceJoin (.travelStation word p mode c) (.travelStation word p mode d)
  | travelReset (word : WordVersion) (p : DelayStructuralControl.Parity)
      (mode : TravelTrvR5Key.Mode) (c : Fin word.bits.length) (column : c.val+1 = word.bits.length)
      (key : TravelTrvR5Key.Key) (live : TravelTrvR5Control.finalKey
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
      (continuing : DelayStructuralWest.continuing run.key = true) :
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
      (target : parent.source.handoff parent.frame = some (.outgoing child.source.context child.frame))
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

def Occurrence.BoundTo (r : Occurrence) (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String)) : Prop :=
  HistoryBinding seed event r.ref r.position r.tile ∧ r.ChoiceBinding seed event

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

def readRequirement (r : Occurrence) (column : Fin r.word.bits.length) : MaterialRequirement :=
  let bit := r.word.bits[column.val]'column.isLt
  ⟨r.word,.read column.val bit,
    r.frame.place (Position.translate (columnOrigin r.word.bits.length column.val)
      (DelayStructuralPassDriver.readGuard bit))⟩

def exitRequirement (r : Occurrence) (column : Fin r.word.bits.length) : MaterialRequirement :=
  let final := decide (column.val+1 = r.word.bits.length)
  ⟨r.word,.exit column.val final,
    r.frame.place (Position.translate (columnOrigin r.word.bits.length column.val)
      (DelayStructuralPassDriver.exitGuard final))⟩

/-- CP37 section 2's already-written entry strip.  This is a list of
requirements, not an assumption that any writer or completed pass exists.
Its full-tile, earlier-occurrence interpretation is supplied by history. -/
def entryRequirements (r : Occurrence) : List MaterialRequirement :=
  (List.finRange r.word.bits.length).flatMap (fun c =>
    [readRequirement r c,exitRequirement r c]) ++
  [⟨r.word,.cap,r.frame.place
      (Position.translate (columnOrigin r.word.bits.length (r.word.bits.length-1)) (pos 31 1 1))⟩,
   ⟨r.word,.leftStop,r.frame.place (pos (-1) 8 4)⟩]

/-- All non-handoff joins preserve this exact rooted word and source run. -/
theorem PieceJoin.context_eq {a b : SourcePiece} (h : PieceJoin a b) :
    a.context = b.context := by
  cases h <;> rfl

theorem SourceSuccessor.declared_parent {parent child : Occurrence}
    (h : SourceSuccessor parent child) : child.parent = parent.ref := h.parent_eq

theorem SourceSuccessor.full_contact {parent child : Occurrence}
    (h : SourceSuccessor parent child) :
    nbr child.position child.inputFace = parent.position ∧
    ∃ g : String, child.tile child.inputFace = some g ∧
      parent.tile child.inputFace.opposite = some g := ⟨h.adjacent,h.port⟩

namespace Dispatch

/-- The actual BF key numbers, shared by all installed side/parity data. -/
def keyId : FamilySelectKeyedRouteStructural.Key → Nat
  | .align => 0 | .pace => 2 | .fup => 1 | .bterm => 3

/-- A generic final CBP row, for SELECT, AL/PA and OUT alike. The source
start is an explicit parameter, never reconstructed from a public key. -/
structure CbpExit (word : WordVersion) (side : Fin 4) (odd : Bool) (start : Nat) where
  column : Fin word.bits.length
  final : column.val+1 = word.bits.length
  trace : CbpColumn side odd start word.bits column
  key : FamilySelectKeyedRouteStructural.Key
  live : (cbpData side odd).keyOf trace.row.t = keyId key

def CbpExit.output {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : CbpExit word side odd start) : List Bool :=
  exit.trace.writtenPrefix ++ [exit.trace.row.bp]

def CbpExit.extraMoves {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : CbpExit word side odd start) : List StringMove :=
  [(Position.translate (cbpStationOrigin side odd word.bits.length exit.column.val) (pos 31 2 0),
    FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
      (GlueLift.liftTile (fun l => FamilySelectSpelling.spell side (odd,l))
        ((cbpData side odd).head ((cbpData side odd).keyOf exit.trace.row.t))))]

def CbpExit.returnMoves {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : CbpExit word side odd start) : List StringMove :=
  (R5OutBtermLiftJ.bodyM (word.bits.length-1)).map fun m =>
    (m.1,FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
      (GlueLift.liftTile (FamilySelectKeyedRouteStructural.spell side odd exit.key) m.2))

/-- Authentication of this root is an actual-history theorem. The static
root begins AFTER the selected choice, and so may retain the chosen record
and canonical output. It is not a pending SELECT-reader record. -/
structure Root where
  selected : EntryRef
  word : WordVersion
  side : Fin 4
  parity : Bool
  frame : NativeFrame
  frame_eq : frame.turn = CBPElbow.cbpFrameIndex side
  content : CarriedWord.Content
  live : Nat × Fin 4
  chosen : Fin content.n
  firstLive : 1 ≤ live.1
  lastLive : live.1 ≤ content.n
  framed : PassDriverSelect.Framed content
  wellFormed : content.WF
  word_eq : word.bits = true :: R5SelectSiteIndex.bits
    (CarriedWord.render content (CarriedWord.stage live chosen.val content.n 0))

def Root.rawPhaseWord (root : Root) (phase : Nat) : List Bool :=
  true :: R5SelectSiteIndex.bits (CarriedWord.render root.content
    (CarriedWord.stage root.live root.chosen.val root.content.n phase))

def Root.phaseWord (root : Root) (phase : Nat) : WordVersion :=
  { root.word with version := root.word.version+phase, bits := root.rawPhaseWord phase }

def Root.phaseParity (root : Root) (phase : Nat) : Bool :=
  R5AlignPaceJ.passParity root.parity phase

def Root.phaseFrame (root : Root) (phase : Nat) : NativeFrame :=
  root.frame.shift (pos 0 (17*((phase+1 : Nat) : Int)) 0)

def Root.phaseStart (root : Root) (phase : Nat) : Nat :=
  ((R5AlignChain.phaseT root.side root.parity phase).phaseStart root.chosen.val phase).val

def Root.phaseKey (root : Root) (phase : Nat) : FamilySelectKeyedRouteStructural.Key :=
  if phase+1 ≤ root.chosen.val then .align
  else if phase+1 ≤ root.content.n then .pace else .fup

def Root.fupWord (root : Root) (pass : Fin 9) : WordVersion :=
  { root.word with version := root.word.version+(root.content.n+1)+pass.val,
                   bits := root.rawPhaseWord (root.content.n+1) }

def Root.fupFirstParity (root : Root) : Bool :=
  PassDriverFupStage.parAt root.parity (root.content.n+2)

def Root.fupParity (root : Root) (pass : Fin 9) : Bool :=
  PassDriverFupStage.parAt root.fupFirstParity pass.val

def Root.fupFirstFrame (root : Root) : NativeFrame :=
  root.frame.shift (pos 0 (17*((root.content.n+2 : Nat) : Int)) 0)

def Root.fupFrame (root : Root) (pass : Fin 9) : NativeFrame :=
  root.fupFirstFrame.shift (PassDriverFupStage.ofsAt 0 pass.val)

def Root.fanWord (root : Root) : WordVersion :=
  { root.word with version := root.word.version+(root.content.n+1)+9,
                   bits := root.rawPhaseWord (root.content.n+1) }

def Root.fanParity (root : Root) : Bool := PassDriverFupStage.parAt root.fupFirstParity 9

def Root.fanFrame (root : Root) : NativeFrame :=
  root.fupFirstFrame.shift (PassDriverFupStage.ofsAt 0 9)

def Root.fanStateAt (root : Root) (column : Nat) : FanStructuralCore.State :=
  (FanStructuralWord.fanRun FanStructuralWord.fanInit (root.fanWord.bits.take column)).2

def Root.fanFinalState (root : Root) : FanStructuralCore.State :=
  (FanStructuralWord.fanRun FanStructuralWord.fanInit root.fanWord.bits).2

def Root.bayWord (root : Root) (bay : Fin 3) (fork : EntryRef) : WordVersion :=
  { root.fanWord.write ((FanStructuralWord.fanRun FanStructuralWord.fanInit root.fanWord.bits).1.map
      (FanStructuralWord.bayBit bay)) with anchor := fork }

def Root.bayFrame (root : Root) (bay : Fin 3) : NativeFrame :=
  root.fanFrame.shift (pos 0 17 (FanStructuralCore.bayZ bay))

/-- FUP's own decoded entries are rendered by its installed label map.
The two old bonus FAN receivers are not used by any piece below. -/
def fupTile (side : Fin 4)
    (t : Tile.Section4.Round3.PassDriverFUPPieceGenerated.PhysicalTile) : PhysicalTile 3 String :=
  FrozenFrames.tile (FupString.outerFrame side) (GlueLift.liftTile (FupString.labelName side) t)

def fanTile (side : Fin 4) (t : PhysicalTile 3 FanStructuralCore.Label) : PhysicalTile 3 String :=
  FrozenFrames.tile (FanString.outerFrame side) (GlueLift.liftTile (FanString.labelName side) t)

def fupMoves (side : Fin 4) (offset : Position 3)
    (entries : List PassDriverFUPPieceGenerated.Entry) : List StringMove :=
  entries.map fun e =>
    let m := PassDriverFUPPieceGenerated.decodeEntry e
    (Position.translate offset m.1,fupTile side m.2)

/-- The serial FAN trunk excludes its separate gate children. In the
installed `headPiece` those children are interleaved with these points,
so that flattened list's preceding element is not the trunk predecessor. -/
def fanHead (side : Fin 4) (parity : Bool) : List StringMove :=
  (List.finRange (FanStructuralRoute.headPoints (-1)).length).map fun i =>
    let q := FanStructuralRoute.point (FanStructuralRoute.headPoints (-1)) i
    (pos q.1 q.2.1 q.2.2,fanTile side (FanStructuralRoute.headTile parity (-1) i))

def fanReset (side : Fin 4) (parity : Bool) (length : Nat) : List StringMove :=
  let x : Int := 32*((length-1 : Nat) : Int)+31
  let raw := FanStructuralRoute.tailPiece parity x ++
    [(pos x 8 5,FanStructuralRoute.tailForkTile parity)] ++
    ((List.range length).reverse.flatMap fun i =>
      FanStructuralRoute.segmentPiece parity (decide (i+1 = length)) (i+1))
  raw.map fun m => (m.1,fanTile side m.2)

inductive SourcePiece where
  | cbpStation (root : Root) (phase : Fin (root.content.n+1))
      (column : Fin (root.phaseWord phase.val).bits.length)
      (trace : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits column)
  | cbpExtra (root : Root) (phase : Fin (root.content.n+1))
      (exit : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
        (root.phaseStart phase.val)) (key : exit.key = root.phaseKey phase.val)
  | cbpReturn (root : Root) (phase : Fin (root.content.n+1))
      (exit : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
        (root.phaseStart phase.val)) (key : exit.key = root.phaseKey phase.val)
  | fupStation (root : Root) (pass : Fin 9) (column : Fin (root.fupWord pass).bits.length)
  | fupPrefix (root : Root) (pass : Fin 9)
  | fupSegment (root : Root) (pass : Fin 9) (segment : Fin (root.fupWord pass).bits.length)
  | fupHead (root : Root) (pass : Fin 9)
  | fanStation (root : Root) (column : Fin root.fanWord.bits.length)
  | fanReset (root : Root) (live : root.fanFinalState = .done)
  | fanHead (root : Root) (live : root.fanFinalState = .done)
  | fanGate (root : Root) (live : root.fanFinalState = .done) (bay : Fin 3)

def SourcePiece.root : SourcePiece → Root
  | .cbpStation root _ _ _ | .cbpExtra root _ _ _ | .cbpReturn root _ _ _
  | .fupStation root _ _ | .fupPrefix root _ | .fupSegment root _ _ | .fupHead root _
  | .fanStation root _ | .fanReset root _ | .fanHead root _ | .fanGate root _ _ => root

def SourcePiece.word : SourcePiece → WordVersion
  | .cbpStation root phase _ _ | .cbpExtra root phase _ _ | .cbpReturn root phase _ _ =>
      root.phaseWord phase.val
  | .fupStation root pass _ | .fupPrefix root pass | .fupSegment root pass _
  | .fupHead root pass => root.fupWord pass
  | .fanStation root _ | .fanReset root _ | .fanHead root _ | .fanGate root _ _ => root.fanWord

def SourcePiece.frame : SourcePiece → NativeFrame
  | .cbpStation root phase _ _ | .cbpExtra root phase _ _ | .cbpReturn root phase _ _ =>
      root.phaseFrame phase.val
  | .fupStation root pass _ | .fupPrefix root pass | .fupSegment root pass _
  | .fupHead root pass => root.fupFrame pass
  | .fanStation root _ | .fanReset root _ | .fanHead root _ | .fanGate root _ _ => root.fanFrame

def SourcePiece.moves : SourcePiece → List StringMove
  | .cbpStation root phase c trace =>
      let D := cbpData root.side (root.phaseParity phase.val)
      let offset := cbpStationOrigin root.side (root.phaseParity phase.val)
        (root.phaseWord phase.val).bits.length c.val
      (D.slots trace.row.b trace.row.bp).map fun slot =>
        (Position.translate offset slot.1,
          FrozenFrames.tile (CBPElbow.cbpFrameIndex root.side)
            (GlueLift.liftTile (fun l => FamilySelectSpelling.spell root.side
              (root.phaseParity phase.val,l)) (D.tile slot.2.1 trace.row)))
  | .cbpExtra _ _ exit _ => exit.extraMoves
  | .cbpReturn _ _ exit _ => exit.returnMoves
  | .fupStation root pass c =>
      fupMoves root.side
        (stationOrigin (PassDriverFupAll.fupDriver (root.fupParity pass))
          (root.fupWord pass).bits.length c.val)
        (PassDriverFupTables.stationTable pass (root.fupParity pass)
          ((root.fupWord pass).bits[c.val]'c.isLt))
  | .fupPrefix root pass =>
      fupMoves root.side
        (columnOrigin (root.fupWord pass).bits.length ((root.fupWord pass).bits.length-1))
        (PassDriverFupRouteTables.prefixTable pass (root.fupParity pass))
  | .fupSegment root pass segment =>
      fupMoves root.side
        ((PassDriverFupRoute.routeDriver pass (root.fupParity pass)).origin
          ((root.fupWord pass).bits.length-1-segment.val))
        (PassDriverFupRouteTables.segTable pass (root.fupParity pass) (decide (segment.val = 0)))
  | .fupHead root pass =>
      fupMoves root.side 0 (PassDriverFupRouteTables.headTable pass (root.fupParity pass))
  | .fanStation root c =>
      let offset := stationOrigin (FanStructuralDriver.fanDriver root.fanParity)
        root.fanWord.bits.length c.val
      (FanStructuralStation.stationPiece root.fanParity (root.fanStateAt c.val)
        (root.fanWord.bits[c.val]'c.isLt)).map fun m =>
          (Position.translate offset m.1,fanTile root.side m.2)
  | .fanReset root _ =>
      Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.fanReset root.side root.fanParity
        root.fanWord.bits.length
  | .fanHead root _ =>
      Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.fanHead root.side root.fanParity
  | .fanGate root _ bay =>
      [(pos (-1) 18 (FanStructuralCore.bayZ bay),
        fanTile root.side (FanStructuralCore.gateTile root.fanParity bay))]

def SourcePiece.producer : SourcePiece → Position 3
  | .cbpStation root phase c _ =>
      Position.translate (cbpStationOrigin root.side (root.phaseParity phase.val)
        (root.phaseWord phase.val).bits.length c.val) (pos (-1) 1 0)
  | .cbpExtra root phase exit _ =>
      Position.translate (cbpStationOrigin root.side (root.phaseParity phase.val)
        (root.phaseWord phase.val).bits.length exit.column.val) (pos 31 1 0)
  | .cbpReturn root phase exit _ =>
      Position.translate (cbpStationOrigin root.side (root.phaseParity phase.val)
        (root.phaseWord phase.val).bits.length exit.column.val) (pos 31 2 0)
  | .fupStation root pass c =>
      Position.translate (stationOrigin (PassDriverFupAll.fupDriver (root.fupParity pass))
        (root.fupWord pass).bits.length c.val) (pos (-1) 1 0)
  | .fupPrefix root pass =>
      Position.translate
        (columnOrigin (root.fupWord pass).bits.length ((root.fupWord pass).bits.length-1)) (pos 31 1 0)
  | .fupSegment root pass segment =>
      Position.translate ((PassDriverFupRoute.routeDriver pass (root.fupParity pass)).origin
        ((root.fupWord pass).bits.length-1-segment.val)) (pos 31 8 5)
  | .fupHead _ _ | .fanHead _ _ => pos (-1) 8 5
  | .fanStation root c =>
      Position.translate (stationOrigin (FanStructuralDriver.fanDriver root.fanParity)
        root.fanWord.bits.length c.val) (pos (-1) 1 0)
  | .fanReset root _ =>
      Position.translate (columnOrigin root.fanWord.bits.length (root.fanWord.bits.length-1))
        (pos 31 1 0)
  | .fanGate _ _ bay => pos (-1) 18 (FanStructuralCore.bayZ bay-1)

def SourcePiece.choiceReached : SourcePiece → Nat → Bool
  | .cbpStation root phase _ trace,i =>
      (((cbpData root.side (root.phaseParity phase.val)).slots trace.row.b trace.row.bp).take (i+1)).any
        (fun slot => decide (slot.2.2 = PassDriverSelect.Mode.choice))
  | .cbpExtra ..,_ | .cbpReturn ..,_ => true
  | _,_ => false

structure Occurrence where
  ref : EntryRef
  parent : EntryRef
  source : SourcePiece
  index : Fin source.moves.length
  choice : Option EntryRef
  choice_eq : choice.isSome = source.choiceReached index.val

def Occurrence.frame (r : Occurrence) : NativeFrame := r.source.frame

def Occurrence.word (r : Occurrence) : WordVersion := r.source.word

def Occurrence.owner (r : Occurrence) : Position 2 := r.word.sender

def Occurrence.localMove (r : Occurrence) : StringMove := r.source.moves[r.index.val]'r.index.isLt

def Occurrence.position (r : Occurrence) : Position 3 := r.frame.place r.localMove.1

def Occurrence.tile (r : Occurrence) : PhysicalTile 3 String := r.localMove.2

def Occurrence.predecessorLocal (r : Occurrence) : Position 3 :=
  if h : r.index.val = 0 then r.source.producer
  else (r.source.moves[r.index.val-1]'(by omega)).1

def Occurrence.predecessorPosition (r : Occurrence) : Position 3 :=
  r.frame.place r.predecessorLocal

def Occurrence.inputFace (r : Occurrence) : Direction 3 :=
  r.frame.direction (PassDriverSelect.routeDirection r.localMove.1 r.predecessorLocal)

/-- The choice interpretation is generic in the source header. -/
def choiceBinding (word : WordVersion) (side : Fin 4) (odd : Bool) (start : Nat)
    (column : Fin word.bits.length) (trace : CbpColumn side odd start word.bits column)
    (frame : NativeFrame) (upto : Nat) (ref : EntryRef)
    (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String)) : Prop :=
  ∃ (i : Fin ((cbpData side odd).slots trace.row.b trace.row.bp).length),
    i.val ≤ upto ∧
    let slot := ((cbpData side odd).slots trace.row.b trace.row.bp)[i.val]'i.isLt
    slot.2.2 = PassDriverSelect.Mode.choice ∧
    HistoryBinding seed event ref
      (frame.place (Position.translate (cbpStationOrigin side odd word.bits.length column.val) slot.1))
      (FrozenFrames.tile (CBPElbow.cbpFrameIndex side)
        (GlueLift.liftTile (fun l => FamilySelectSpelling.spell side (odd,l))
          ((cbpData side odd).tile slot.2.1 trace.row)))

def CbpExit.choiceBinding {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : CbpExit word side odd start) (frame : NativeFrame) (ref : EntryRef)
    (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String)) : Prop :=
  Dispatch.choiceBinding word side odd start exit.column exit.trace frame
    ((cbpData side odd).slots exit.trace.row.b exit.trace.row.bp).length ref seed event

def Occurrence.ChoiceBinding (r : Occurrence) (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String)) : Prop :=
  match r.source,r.choice with
  | .cbpStation root phase column trace,some ref =>
      Dispatch.choiceBinding (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
        (root.phaseStart phase.val) column trace r.frame r.index.val ref seed event
  | .cbpExtra _ _ exit _,some ref | .cbpReturn _ _ exit _,some ref =>
      exit.choiceBinding r.frame ref seed event
  | _,none => True
  | _,some _ => False


/-- Fork/reset edges and whole-pass seams are distinct from a serial
source subpath. The final-row output equation retains the actual selected
CBP row rather than reconstructing it from a public reset label. -/
inductive PieceJoin : SourcePiece → SourcePiece → Prop
  | cbpNext (root : Root) (phase : Fin (root.content.n+1))
      (c d : Fin (root.phaseWord phase.val).bits.length)
      (before : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits c)
      (after : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
        (root.phaseWord phase.val).bits d)
      (column : d.val = c.val+1) (control : after.state = before.row.t)
      (written : after.writtenPrefix = before.writtenPrefix ++ [before.row.bp]) :
      PieceJoin (.cbpStation root phase c before) (.cbpStation root phase d after)
  | cbpReset (root : Root) (phase : Fin (root.content.n+1))
      (exit : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
        (root.phaseStart phase.val)) (key : exit.key = root.phaseKey phase.val) :
      PieceJoin (.cbpStation root phase exit.column exit.trace) (.cbpExtra root phase exit key)
  | cbpBody (root : Root) (phase : Fin (root.content.n+1))
      (exit : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
        (root.phaseStart phase.val)) (key : exit.key = root.phaseKey phase.val) :
      PieceJoin (.cbpExtra root phase exit key) (.cbpReturn root phase exit key)
  | cbpPhase (root : Root) (phase next : Fin (root.content.n+1))
      (exit : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
        (root.phaseStart phase.val)) (key : exit.key = root.phaseKey phase.val)
      (step : next.val = phase.val+1)
      (output : exit.output = (root.phaseWord next.val).bits)
      (c : Fin (root.phaseWord next.val).bits.length) (first : c.val = 0)
      (trace : CbpColumn root.side (root.phaseParity next.val) (root.phaseStart next.val)
        (root.phaseWord next.val).bits c) :
      PieceJoin (.cbpReturn root phase exit key) (.cbpStation root next c trace)
  | cbpFup (root : Root) (phase : Fin (root.content.n+1))
      (last : phase.val = root.content.n)
      (exit : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
        (root.phaseStart phase.val)) (key : exit.key = root.phaseKey phase.val)
      (output : exit.output = (root.fupWord 0).bits)
      (c : Fin (root.fupWord 0).bits.length) (first : c.val = 0) :
      PieceJoin (.cbpReturn root phase exit key) (.fupStation root 0 c)
  | fupNext (root : Root) (pass : Fin 9)
      (c d : Fin (root.fupWord pass).bits.length) (column : d.val = c.val+1) :
      PieceJoin (.fupStation root pass c) (.fupStation root pass d)
  | fupReset (root : Root) (pass : Fin 9) (c : Fin (root.fupWord pass).bits.length)
      (last : c.val+1 = (root.fupWord pass).bits.length) :
      PieceJoin (.fupStation root pass c) (.fupPrefix root pass)
  | fupFirstSegment (root : Root) (pass : Fin 9)
      (segment : Fin (root.fupWord pass).bits.length) (first : segment.val = 0) :
      PieceJoin (.fupPrefix root pass) (.fupSegment root pass segment)
  | fupSegment (root : Root) (pass : Fin 9)
      (segment next : Fin (root.fupWord pass).bits.length) (step : next.val = segment.val+1) :
      PieceJoin (.fupSegment root pass segment) (.fupSegment root pass next)
  | fupHead (root : Root) (pass : Fin 9) (segment : Fin (root.fupWord pass).bits.length)
      (last : segment.val+1 = (root.fupWord pass).bits.length) :
      PieceJoin (.fupSegment root pass segment) (.fupHead root pass)
  | fupPass (root : Root) (pass next : Fin 9) (step : next.val = pass.val+1)
      (c : Fin (root.fupWord next).bits.length) (first : c.val = 0) :
      PieceJoin (.fupHead root pass) (.fupStation root next c)
  | fupFan (root : Root) (pass : Fin 9) (last : pass.val = 8)
      (c : Fin root.fanWord.bits.length) (first : c.val = 0) :
      PieceJoin (.fupHead root pass) (.fanStation root c)
  | fanNext (root : Root) (c d : Fin root.fanWord.bits.length) (column : d.val = c.val+1) :
      PieceJoin (.fanStation root c) (.fanStation root d)
  | fanReset (root : Root) (c : Fin root.fanWord.bits.length)
      (last : c.val+1 = root.fanWord.bits.length) (live : root.fanFinalState = .done) :
      PieceJoin (.fanStation root c) (.fanReset root live)
  | fanHead (root : Root) (live : root.fanFinalState = .done) :
      PieceJoin (.fanReset root live) (.fanHead root live)

def ChoiceStep (parent child : Occurrence) : Prop :=
  match parent.choice with
  | some ref => child.choice = some ref
  | none => child.choice = none ∨ child.choice = some child.ref

/-- A pending CBP physical presentation may refine to a different actual
row only with its complete previously held source prefix unchanged. -/
def PendingRefinement (parent child : Occurrence) : Prop :=
  match parent.source,child.source with
  | .cbpStation root phase c before,.cbpStation root' phase' c' after =>
      root = root' ∧ phase.val = phase'.val ∧ c.val = c'.val ∧
      before.state = after.state ∧ before.writtenPrefix = after.writtenPrefix ∧
      parent.choice = none ∧
      parent.source.moves.take (parent.index.val+1) =
        child.source.moves.take (parent.index.val+1)
  | _,_ => False

/-- The final row stays bound through its extra and keyed return. A new
column/pass starts with no choice reference. -/
def JoinChoice (parent child : Occurrence) : Prop :=
  match parent.source,child.source with
  | .cbpStation ..,.cbpExtra .. | .cbpExtra ..,.cbpReturn .. =>
      child.choice = parent.choice
  | _,_ => child.choice = none

/-- The actual FAN fork position, from the structural trunk's source
function. The gate is a branch child and is never the trunk's predecessor. -/
def FanBranch (parent child : Occurrence) : Prop :=
  match parent.source,child.source with
  | .fanHead root live,.fanGate root' live' bay =>
      root = root' ∧ child.index.val = 0 ∧
      ∃ i : Fin (FanStructuralRoute.headPoints (-1)).length,
        parent.index.val = i.val ∧
        FanStructuralRoute.forkBay (-1)
          (FanStructuralRoute.point (FanStructuralRoute.headPoints (-1)) i) = some bay
  | _,_ => False

inductive SourceGraph : Occurrence → Occurrence → Prop
  | serial (parent child : Occurrence) (source : parent.source = child.source)
      (index : child.index.val = parent.index.val+1) (choice : ChoiceStep parent child) :
      SourceGraph parent child
  | pending (parent child : Occurrence) (index : child.index.val = parent.index.val+1)
      (refine : PendingRefinement parent child) (choice : ChoiceStep parent child) :
      SourceGraph parent child
  | join (parent child : Occurrence) (join : PieceJoin parent.source child.source)
      (last : parent.index.val+1 = parent.source.moves.length) (first : child.index.val = 0)
      (choice : JoinChoice parent child) : SourceGraph parent child
  | fanBranch (parent child : Occurrence) (branch : FanBranch parent child) :
      SourceGraph parent child

structure SourceSuccessor (parent child : Occurrence) : Prop where
  graph : SourceGraph parent child
  parent_eq : child.parent = parent.ref
  position : parent.position = child.predecessorPosition
  adjacent : nbr child.position child.inputFace = parent.position
  port : ∃ g : String, child.tile child.inputFace = some g ∧
    parent.tile child.inputFace.opposite = some g

def Occurrence.BoundTo (r : Occurrence) (seed : RawAssembly 3 (GluePort String))
    (event : Nat → Option (Position 3 × PhysicalTile 3 String)) : Prop :=
  HistoryBinding seed event r.ref r.position r.tile ∧ r.ChoiceBinding seed event

/-- The observed bay gate starts the actual OUT source. Its anchor is the
actual earlier bay fork, not a free bay identifier. The receiver is the
real BF launcher tile; only its contact face agrees with the gate output. -/
def OutgoingJoin (parent : Occurrence)
    (child : Tile.Section4.Round3.R5StarOutgoingSource.Occurrence) : Prop :=
  match parent.source,child.source with
  | .fanGate root _ bay,.outStation word side odd column _ =>
      word = root.bayWord bay parent.parent ∧ side = root.side ∧ odd = !root.fanParity ∧
      column.val = 0 ∧ child.index.val = 0 ∧ child.frame = root.bayFrame bay ∧
      child.choice = none ∧
      child.tile = fanTile root.side (FanStructuralCore.bfLauncherTile (!root.fanParity))
  | _,_ => False

structure OutgoingSuccessor (parent : Occurrence)
    (child : Tile.Section4.Round3.R5StarOutgoingSource.Occurrence) : Prop where
  graph : OutgoingJoin parent child
  parent_eq : child.parent = parent.ref
  position : parent.position = child.predecessorPosition
  adjacent : nbr child.position child.inputFace = parent.position
  port : ∃ g : String, child.tile child.inputFace = some g ∧
    parent.tile child.inputFace.opposite = some g

theorem SourceSuccessor.declared_parent {parent child : Occurrence}
    (h : SourceSuccessor parent child) : child.parent = parent.ref := h.parent_eq

theorem SourceSuccessor.full_contact {parent child : Occurrence}
    (h : SourceSuccessor parent child) :
    ∃ g : String, child.tile child.inputFace = some g ∧
      parent.tile child.inputFace.opposite = some g := h.port

end Dispatch


namespace StaticF

attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.E
  DelayDepositRepairStock.N DelayDepositRepairStock.starInventory
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M

/-- Source roles before any actual-word authentication. The controls and
read bits range over the original installed source domains, including
nonproductive controls. The copy family uses its actual bounded source
word parameters. All route counts are positive. -/
inductive Piece where
  | travelStation (parity : DelayStructuralControl.Parity) (state : TravelTrvR5Control.State)
      (read : Bool)
  | travelRoute (parity : DelayStructuralControl.Parity) (key : TravelTrvR5Key.Key) (n0 : Fin 5)
  | delayStation (mode : DelayStructuralControl.Mode) (parity : DelayStructuralControl.Parity)
      (state : DelayStructuralControl.DState) (read : Bool)
  | delayRoute (mode : DelayStructuralControl.Mode) (parity : DelayStructuralControl.Parity)
      (state : DelayStructuralRouteRoles.LiveState) (n0 : Fin 5)
  | delayNew (params : DelayDepositRepairStock.Params)
  | liftStation (parity : DelayStructuralControl.Parity) (state : LiftLft1R5Control.State)
      (read : Bool)
  | liftRoute (parity : DelayStructuralControl.Parity) (key : LiftLft1R5Route.RouteKey)
      (n0 : Fin 5)
  | copy (parity : DelayStructuralControl.Parity) (pass : Fin 2) (mode : Bool)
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
      (TravelTrvR5Station.stationPiece p state read).map fun m => (m.1,plainTile j m.2)
  | .travelRoute p key n0 =>
      (TravelTrvR5Route.routePiece p key n0).map fun m => (m.1,plainTile j m.2)
  | .delayStation mode p state read =>
      (DelayStructuralStation.stationPiece mode p state read).map fun m => (m.1,delayTile j m.2)
  | .delayRoute mode p state n0 =>
      let key := DelayStructuralControl.keyOf state.val
      let n := n0.val+1
      let raw := if DelayStructuralWest.continuing key then
        DelayStructuralRouteContinuation.continuingPiece mode p key 0 0 n
        else DelayStructuralRoutePrefix.prefixPiece mode p key (32*(n : Int)-1) 0
      raw.map fun m => (m.1,delayTile j m.2)
  | .delayNew params =>
      (List.finRange (DelayDepositRepairStock.newPoints params).length).map fun i =>
        let q := DelayStructuralRoutePrefix.point (DelayDepositRepairStock.newPoints params) i
        (pos q.1 q.2.1 q.2.2,DelayDepositRepairStock.newTile params j i)
  | .liftStation p state read =>
      (LiftLft1R5Shear.shearedStationPiece p state read).map fun m => (m.1,plainTile j m.2)
  | .liftRoute p key n0 =>
      (LiftLft1R5Shear.shearedRoutePiece p key n0).map fun m => (m.1,plainTile j m.2)
  | .copy p pass mode n0 first second =>
      (LiftCopyR5Family.shearedPass p pass mode
        (LiftCopyR5Family.sourceBits n0 first second)).map fun m => (m.1,plainTile j m.2)
  | .tdmStation pass mode p read =>
      (Tile.Section4.Round3.R5StarOutgoingSource.tdmStation pass mode p read).map
        fun m => (m.1,plainTile j m.2)
  | .tdmRoute pass mode p n0 =>
      (R5TdnRouteJ.routeBody (GlueLift.liftTile (tdmRouteSpell pass mode p)) (n0.val+1)).map
        fun m => (m.1,plainTile j m.2)
  | .tdnStation pass p read =>
      (R5TdnStructJ.srcStation pass p read).map fun m => (m.1,plainTile j m.2)
  | .tdnRoute pass p n0 =>
      (R5TdnRouteJ.routeBody (GlueLift.liftTile (R5TdnRouteJ.spellT pass p)) (n0.val+1)).map
        fun m => (m.1,plainTile j m.2)

/-- The source-defined producer of the first local role. Routes start at
the final station fork, whose coordinate uses their actual positive count. -/
def Piece.producer : Piece → Position 3
  | .travelRoute _ _ n0 | .delayRoute _ _ _ n0 | .liftRoute _ _ n0
  | .tdmRoute _ _ _ n0 | .tdnRoute _ _ n0 => pos (32*((n0.val+1 : Nat) : Int)-1) 1 0
  | .delayNew _ =>
      let q := DelayDepositRepairGeometry.producer
      pos q.1 q.2.1 q.2.2
  | _ => pos (-1) 1 0

/-- A fixed predicate barrier preserves the installed inventory expression
without exposing its concrete family union to theorem-signature analysis. -/
@[irreducible] def RetainedTile (tile : PhysicalTile 3 String) : Prop :=
  tile ∈ DelayDepositRepairStock.starInventory.stock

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
  (QT.rhoPow r.turn.val).rotateDirection
    (PassDriverSelect.routeDirection r.localPosition r.predecessorLocal)

/-- Local source indices are independent of any proposed chronological
history ranks. Translating a role does not rotate an already rendered tile
a second time. -/
def Role.frame (r : Role) (origin : Position 3) : NativeFrame := ⟨origin,r.turn⟩

def Role.position (r : Role) (origin : Position 3) : Position 3 :=
  (r.frame origin).place r.localPosition

def Role.predecessorPosition (r : Role) (origin : Position 3) : Position 3 :=
  (r.frame origin).place r.predecessorLocal

theorem Role.mem_stock (r : Role) : r.tile ∈ DelayDepositRepairStock.starInventory.stock := by
  have h := r.retained
  unfold RetainedTile at h
  exact h

/-- A literal contact at the declared source input. The classification and
coverage of all actual contacts by these roles remain separate obligations. -/
structure Contact (parent child : Role) (parentOrigin childOrigin : Position 3) : Prop where
  position : parent.position parentOrigin = child.predecessorPosition childOrigin
  adjacent : nbr (child.position childOrigin) child.inputFace = parent.position parentOrigin
  port : ∃ g : String, child.tile child.inputFace = some g ∧
    parent.tile child.inputFace.opposite = some g

end StaticF


namespace StaticReturn

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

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

def Segment.family : Segment → SourceSpell.ChainFamily
  | .start => .start | .ain => .ain | .acont => .acont | .astop => .astop
  | .bin => .bin | .bcont => .bcont | .bstop => .bstop

inductive Port where
  | centre | climb | aEntry | aFork | aCont | aStop
  | bEntry | bFork | bCont | bStop | konn
  | edge (segment : Segment) (index : Nat)

def Port.rawSpell : Port → String
  | .centre => SourceSpell.rlab "R5-centre-port" []
  | .climb => SourceSpell.rlab "win-climb" ["in"]
  | .aEntry => SourceSpell.rlab "ret" ["A","entry"]
  | .aFork => SourceSpell.rlab "ret" ["Ain","fork-in"]
  | .aCont => SourceSpell.rlab "ret" ["Ain","cont"]
  | .aStop => SourceSpell.rlab "ret" ["Ain","stop"]
  | .bEntry => SourceSpell.rlab "ret" ["B","entry"]
  | .bFork => SourceSpell.rlab "ret" ["Bin","fork-in"]
  | .bCont => SourceSpell.rlab "ret" ["Bin","cont"]
  | .bStop => SourceSpell.rlab "ret" ["Bin","stop"]
  | .konn => SourceSpell.rlab "ret" ["konn"]
  | .edge segment k => SourceSpell.chain segment.family k

/-- The source RET driver map has one explicit private PRB climb exception. -/
def Port.nativeSpell : Port → String
  | .climb => "c43-r1-PRB:win-climb[in]"
  | p => SourceSpell.pfx "RET" p.rawSpell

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
  else (PassDriverSelect.routeDirection (segment.point i)
    (segment.path[i.val-1]'(by omega)),.edge segment (i.val-1))

def Segment.output (segment : Segment) (i : Fin segment.path.length) : Direction 3 × Port :=
  if h : i.val+1 < segment.path.length then
    (PassDriverSelect.routeDirection (segment.point i) (segment.path[i.val+1]'h),.edge segment i.val)
  else segment.last

def Segment.faces (segment : Segment) (i : Fin segment.path.length) : PhysicalTile 3 Port :=
  fun e => if e = (segment.output i).1 then some (segment.output i).2
    else if e = (segment.input i).1 then some (segment.input i).2 else none

/-- The two source demo seeds are the complete post-LINK cell maps already
emitted from `demo_seed` and placed in actual `spanning_tree` order. -/
inductive DemoCase where
  | one | two

def DemoCase.seed : DemoCase → List PassDriverReturnGenerated.Entry
  | .one => PassDriverReturnGenerated.seedN1M1
  | .two => PassDriverReturnGenerated.seedN2M2

def DemoCase.parents : DemoCase → List (Tile.Checker.FiniteSeed.ParentStep 3)
  | .one => PassDriverReturnGenerated.treeN1M1Parents
  | .two => PassDriverReturnGenerated.treeN2M2Parents

/-- Every source tree incidence is retained, even when several cases or
vertices yield an equal complete six-face function. Parent and child sites
are tied to the exact emitted source objects, not selected nonblank faces. -/
structure Fixture where
  demo : DemoCase
  edge : Fin demo.parents.length
  cell : Fin demo.seed.length
  nonclaim : cell.val ≠ 0
  site : (PassDriverReturnGenerated.decodeEntry (demo.seed[cell.val]'cell.isLt)).1 =
    nbr (demo.parents[edge.val]'edge.isLt).parent (demo.parents[edge.val]'edge.isLt).direction

def Fixture.position (fixture : Fixture) : Position 3 :=
  (PassDriverReturnGenerated.decodeEntry (fixture.demo.seed[fixture.cell.val]'fixture.cell.isLt)).1

def Fixture.tile (fixture : Fixture) : PhysicalTile 3 String :=
  GlueLift.liftTile ReturnStructural.sourceName
    (PassDriverReturnGenerated.decodeEntry (fixture.demo.seed[fixture.cell.val]'fixture.cell.isLt)).2

def Fixture.input (fixture : Fixture) : Direction 3 :=
  (fixture.demo.parents[fixture.edge.val]'fixture.edge.isLt).direction.opposite

inductive NativeRole where
  | walk (segment : Segment) (index : Fin segment.path.length)
  | aFork | bFork | claim
  | fixture (source : Fixture)

def NativeRole.position : NativeRole → Position 3
  | .walk segment i => segment.point i
  | .aFork => pos (-1) 8 5 | .bFork => pos 0 4 (-1) | .claim => pos 49 39 0
  | .fixture source => source.position

def NativeRole.input : NativeRole → Direction 3
  | .walk segment i => (segment.input i).1
  | .aFork => xm | .bFork => zp | .claim => ym | .fixture source => source.input

def NativeRole.tile : NativeRole → PhysicalTile 3 String
  | .walk segment i => GlueLift.liftTile Port.nativeSpell (segment.faces i)
  | .aFork => fun e =>
      if e = xm then some Port.aFork.nativeSpell else if e = zm then some Port.aCont.nativeSpell
      else if e = zp then some Port.aStop.nativeSpell else none
  | .bFork => fun e =>
      if e = zp then some Port.bFork.nativeSpell else if e = ym then some Port.bCont.nativeSpell
      else if e = xm then some Port.bStop.nativeSpell else none
  | .claim => fun e =>
      if e = ym then some Port.centre.nativeSpell else if e = zp then some Port.climb.nativeSpell else none
  | .fixture source => source.tile

/-- START, CLAIM and fixtures are native-only. Repaired A/B retains the
same source input geometry; complete AIN0 deletion is the fixed stock filter. -/
inductive RepairRole where
  | walk (segment : Segment) (nonstart : segment ≠ .start) (index : Fin segment.path.length)
  | aFork | bFork | cd (source : CDprimeStructural.Role)

def cdInput : CDprimeStructural.Role → Direction 3
  | .c i => (CDprimeStructural.incoming CDprimeStructural.cStep
      CDprimeStructural.Port.cEdge (CDprimeStructural.xp,.konn) i).1
  | .fork => yp
  | .cont i => (CDprimeStructural.incoming CDprimeStructural.contStep
      CDprimeStructural.Port.contEdge (CDprimeStructural.zp,.dCont) i).1
  | .stop => yp

def cdPosition : CDprimeStructural.Role → Position 3
  | .c i => CDprimeStructural.cPos i
  | .fork => pos (-1) 3 0
  | .cont i => CDprimeStructural.contPos i
  | .stop => pos (-1) 2 0

def RepairRole.input : RepairRole → Direction 3
  | .walk segment _ i => (segment.input i).1
  | .aFork => xm | .bFork => zp | .cd source => cdInput source

def RepairRole.position : RepairRole → Position 3
  | .walk segment _ i => segment.point i
  | .aFork => pos (-1) 8 5 | .bFork => pos 0 4 (-1) | .cd source => cdPosition source

def RepairRole.tile : RepairRole → PhysicalTile 3 String
  | .walk segment _ i => GlueLift.liftTile
      (fun p => ReturnStructural.stripDriver p.nativeSpell ++ "#side0") (segment.faces i)
  | .aFork => GlueLift.liftTile (fun g => ReturnStructural.stripDriver g ++ "#side0")
      NativeRole.aFork.tile
  | .bFork => GlueLift.liftTile (fun g => ReturnStructural.stripDriver g ++ "#side0")
      NativeRole.bFork.tile
  | .cd source => GlueLift.liftTile (fun g => ReturnStructural.stripDriver g ++ "#side0")
      (CDprimeSourceSpell.stringFamily.gen source)

inductive Source where
  | native (role : NativeRole)
  | repair (role : RepairRole)
  | side (side : Fin 3) (role : RepairRole)
  | cd (role : CDprimeStructural.Role)

def Source.family : Source → Family String
  | .native _ => ReturnStructural.native255
  | .repair _ => ReturnStructural.repair194
  | .side sid _ => ReturnSideStructural.sideBase (ReturnSideStructural.sideOfId sid)
  | .cd _ => CDprimeSourceSpell.stringFamily

def Source.tile : Source → PhysicalTile 3 String
  | .native role => role.tile
  | .repair role => role.tile
  | .side sid role => ReturnSideStructural.sideTile (ReturnSideStructural.sideOfId sid) role.tile
  | .cd role => CDprimeSourceSpell.stringFamily.gen role

def Source.input : Source → Direction 3
  | .native role => role.input
  | .repair role => role.input
  | .side sid role => (QT.rhoPow (ReturnSideStructural.sideOfId sid).val).rotateDirection role.input
  | .cd role => cdInput role

/-- The original-family filter and the repaired global filter are both
physical functions. No source-image or finite-direction bridge is assumed. -/
@[irreducible] def Installed (source : Source) (turn : Fin 4) : Prop :=
  source.tile ∈ source.family.stock ∧
    StaticF.RetainedTile (FrozenFrames.tile turn source.tile)

structure Role where
  source : Source
  turn : Fin 4
  installed : Installed source turn

def Role.tile (role : Role) : PhysicalTile 3 String := FrozenFrames.tile role.turn role.source.tile

def Role.input (role : Role) : Direction 3 :=
  (QT.rhoPow role.turn.val).rotateDirection role.source.input

end StaticReturn


namespace StaticOrigin

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory

/-- The nonbridge, nonblank reset phases actually retained by the origin
export's `private_inventory` filter. The terminal R1_BRIDGE is absent. -/
inductive Phase where
  | tail | lowerFirst | lowerMiddle | west | head

def Phase.source : Phase → Q6StructuralProbeResetLN.Phase
  | .tail => .tail | .lowerFirst => .lowerFirst | .lowerMiddle => .lowerMiddle
  | .west => .west | .head => .head

/-- Keep source length formulas from expanding during the dependent
constructor's positivity check, as in FamilySeedTdn12Runtime.stationCount. -/
@[irreducible] def stationCount (p : Bool) (state : Q6StructuralProbeState.State) (read : Bool) : Nat :=
  (Q6StructuralProbeStation.stationPiece p state read).length

@[irreducible] def resetCount (phase : Phase) : Nat :=
  (Q6StructuralProbeResetLN.points phase.source).length

inductive ProbeRole where
  | station (parity : Bool) (state : Q6StructuralProbeState.State) (read : Bool)
      (index : Fin (stationCount parity state read))
  | serial (parity : Bool) (phase : Phase)
      (index : Fin (resetCount phase))
  | fork (parity first : Bool)

def ProbeRole.tile : ProbeRole → PhysicalTile 3 String
  | .station p state read index => Q6StructuralProbeReader.physicalSpell
      ((Q6StructuralProbeStation.stationPiece p state read)[index.val]'(by
        simpa only [stationCount] using index.isLt)).2
  | .serial p phase index => Q6StructuralProbeResetLN.faces
      (.serial p phase.source ⟨index.val,by simpa only [resetCount] using index.isLt⟩)
  | .fork p first => Q6StructuralProbeResetLN.faces (.fork p first)

def ProbeRole.input : ProbeRole → Direction 3
  | .station p state read index =>
      let path := Q6StructuralProbeStation.stationPiece p state read
      have hi : index.val < path.length := by simpa only [stationCount] using index.isLt
      let here := (path[index.val]'hi).1
      let prev := if h : index.val = 0 then pos (-1) 1 0
                  else (path[index.val-1]'(by omega)).1
      PassDriverSelect.routeDirection here prev
  | .serial _ phase index =>
      let path := Q6StructuralProbeResetLN.points phase.source
      have hi : index.val < path.length := by simpa only [resetCount] using index.isLt
      let q := path[index.val]'hi
      let prev := if h : index.val = 0 then Q6StructuralProbeResetLN.producer phase.source
                  else path[index.val-1]'(by omega)
      PassDriverSelect.routeDirection (pos q.1 q.2.1 q.2.2) (pos prev.1 prev.2.1 prev.2.2)
  | .fork _ _ => xp

def raceInput : Race55Source.Role → Direction 3
  | .fork _ => xm | .apex _ index => Race55Source.aIn index
  | .claim => ym | .start index => Race55Source.sIn index | .ain0 => xp

def raceTile (role : Race55Source.Role) : PhysicalTile 3 String :=
  GlueLift.liftTile Race55Source.baseSpell (Race55Source.nativeTile role)

inductive Source where
  | probe (role : ProbeRole)
  | race (role : Race55Source.Role)
  | ret (role : StaticReturn.NativeRole)
  | cd (role : CDprimeStructural.Role)
  | seal | gate

def Source.family (turn : Fin 4) : Source → Family String
  | .probe _ | .race _ => FamilyOriginE.probeRace turn
  | .ret _ | .cd _ => FamilyOriginE.retCd turn
  | .seal => FamilyOriginE.sealFamily turn
  | .gate => FamilyOriginE.gate turn

/-- Origin tags are added BEFORE its actual frame map. The gate branch
uses the already-framed four source literals, including the BF side digit. -/
def Source.tile (turn : Fin 4) : Source → PhysicalTile 3 String
  | .probe role => FamilyOriginE.rotate turn (GlueLift.liftTile FamilyOriginE.tag role.tile)
  | .race role => FamilyOriginE.rotate turn (GlueLift.liftTile FamilyOriginE.tag (raceTile role))
  | .ret role => FamilyOriginE.rotate turn (GlueLift.liftTile FamilyOriginE.tag role.tile)
  | .cd role => FamilyOriginE.rotate turn
      (GlueLift.liftTile FamilyOriginE.tag (CDprimeSourceSpell.stringFamily.gen role))
  | .seal => FamilyOriginE.rotate turn FamilyOriginE.seal0
  | .gate => FamilyOriginE.gateTile turn

def Source.input (turn : Fin 4) (source : Source) : Direction 3 :=
  (QT.rhoPow turn.val).rotateDirection (match source with
    | .probe role => role.input | .race role => raceInput role
    | .ret role => role.input | .cd role => StaticReturn.cdInput role
    | .seal => ym | .gate => yp)

/-- The exact probe/race or RET/CD source-product filter; the latter is
specifically the 195-type product, not the ordinary RET or RET_SIDE stock.
No equality with CP13's independently computed orientation is asserted. -/
@[irreducible] def Installed (source : Source) (turn : Fin 4) : Prop :=
  source.tile turn ∈ (source.family turn).stock ∧ StaticF.RetainedTile (source.tile turn)

structure Role where
  source : Source
  turn : Fin 4
  installed : Installed source turn

def Role.tile (role : Role) : PhysicalTile 3 String := role.source.tile role.turn

def Role.input (role : Role) : Direction 3 := role.source.input role.turn

end StaticOrigin


namespace PaperStatic

open Tile.Simulation

attribute [local irreducible] Inventory.stock Family.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] DelayDepositRepairLabels.oldStock
  DelayDepositRepairLabels.oldStrings DelayDepositRepairLabels.oldLengths DelayDepositRepairLabels.M
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData

/-- A nonblank complete physical function, checked on the exact six-face ABI. -/
def nonblank (tile : PhysicalTile 3 String) : Bool :=
  (List.finRange 6).any fun face => (tile (FamilySeed.direction face)).isSome

/-- The fixed finite domain is precisely the active physical part of U*.
The certificate never selects a smaller source-control or reachable subset. -/
@[irreducible] noncomputable def nonblankStock : Finset (PhysicalTile 3 String) :=
  DelayDepositRepairStock.starInventory.stock.filter fun tile => nonblank tile = true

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
  tile ∈ DelayDepositRepairStock.starInventory.stock ∧
    ∃ label : String, tileOf role (pred role) = some label ∧
      tile (pred role).opposite = some label

/-- Ordinary Q6 HEAD LU for either parity, under the installed frame map.
`Q6DStructural.reader_eq_raw` pins both to their actual restored LU source. -/
def ordinaryHead (parity : Bool) (turn : Fin 4) : PhysicalTile 3 String :=
  FrozenFrames.tile turn (Q6StructuralSpelling.physicalSpell (Q6DStructural.reader parity false))

/-- The actual singleton initializer's centre, kept separate from any
runtime source-parent interpretation of its support-mask incidences. -/
def initialRoot (code : CanonicalTargetCode 2) (hseed : code.seed.length = 1) : Position 3 :=
  let input := R5CodeBuilderSeedInput.ofSingleton code hseed
  MacroSeedR5Decode.placeR5 code.tiles.length input.origin MacroSeedR5Program.centreRel

/-- Occupancy alone is the paper initial base. No exact matching and no
absence of native RET fixture aliases is asserted. -/
def InitiallyOccupied (certificate : Certificate) (code : CanonicalTargetCode 2)
    (hcode : code.Valid) (hseed : code.seed.length = 1)
    (position : Position 3) (role : Role certificate) : Prop :=
  ∃ tile, (R5StarConstruction.simulator code hcode hseed 0 []).seed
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
    tile ∈ DelayDepositRepairStock.starInventory.stock →
    0 < bondStrength R5Platform.glue.interactionLaw (tileOf role) tile direction →
      (direction = pred role ∧ Prev role tile) ∨
        ∃ child : Role certificate, tile = tileOf child ∧ direction.opposite = pred child
  head : ∀ (parity : Bool) (turn : Fin 4),
    ∃ role : Role certificate, tileOf role = ordinaryHead parity turn ∧ pred role = zm
  root_base : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (_htemp : code.temperature = 1) (hseed : code.seed.length = 1)
    (position : Position 3) (role : Role certificate),
    position = initialRoot code hseed →
    (R5StarConstruction.simulator code hcode hseed 0 []).seed position = some (tileOf role) →
    InitiallyOccupied certificate code hcode hseed position role
  other_base : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (_htemp : code.temperature = 1) (hseed : code.seed.length = 1)
    (position : Position 3) (role : Role certificate),
    position ≠ initialRoot code hseed →
    (R5StarConstruction.simulator code hcode hseed 0 []).seed position = some (tileOf role) →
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
    System.PositiveNeighbourIdentified (R5StarConstruction.simulator code hcode hseed 0 [])
      (@tileOf certificate) (@pred certificate) (@Prev certificate) := by
  intro role neighbour direction hstock hpositive
  have hstock' : neighbour ∈ DelayDepositRepairStock.starInventory.stock := by
    rw [← R5StarConstruction.simulator_stock code hcode hseed 0 []]
    exact hstock
  rw [R5StarConstruction.simulator_glue code hcode hseed 0 []] at hpositive
  exact valid.contact role neighbour direction hstock' hpositive

/-- Forget matching while preserving the fixed all-role orientation. -/
theorem Valid.oriented {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1) :
    System.PositiveNeighbourOriented (R5StarConstruction.simulator code hcode hseed 0 [])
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
      (R5StarConstruction.simulator code hcode hseed 0 []).seedState.val := by
  rw [seedState_raw]
  intro position role hvalue
  have occupied : InitiallyOccupied certificate code hcode hseed position role := by
    by_cases hroot : position = initialRoot code hseed
    · exact valid.root_base code hcode htemp hseed position role hroot hvalue
    · exact valid.other_base code hcode htemp hseed position role hroot hvalue
  obtain ⟨neighbour,hneighbour⟩ := occupied
  change (R5StarConstruction.simulator code hcode hseed 0 []).seed
    (nbr position (pred role)) ≠ none
  rw [hneighbour]
  exact Option.some_ne_none neighbour

/-- Every finite prefix has the weak occupied-predecessor invariant. -/
theorem Valid.finite_occupied {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (htemp : code.temperature = 1)
    (hseed : code.seed.length = 1)
    {finish : (R5StarConstruction.simulator code hcode hseed 0 []).State}
    (history : (R5StarConstruction.simulator code hcode hseed 0 []).FiniteProduces
      (R5StarConstruction.simulator code hcode hseed 0 []).seedState finish) :
    System.PredecessorClosed (@tileOf certificate) (@pred certificate) finish.val :=
  System.PredecessorClosed.finiteProduces _ _ _ (valid.oriented code hcode hseed)
    (valid.seed_closed code hcode htemp hseed) history

/-- The existing finite/omega production API supplies the same weak
invariant without a new scheduler or an omega concatenation. -/
theorem Valid.produces_occupied {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (htemp : code.temperature = 1)
    (hseed : code.seed.length = 1)
    {finish : (R5StarConstruction.simulator code hcode hseed 0 []).State}
    (history : (R5StarConstruction.simulator code hcode hseed 0 []).Produces
      (R5StarConstruction.simulator code hcode hseed 0 []).seedState finish) :
    System.PredecessorClosed (@tileOf certificate) (@pred certificate) finish.val :=
  System.predecessorClosed_of_producible _ _ _ (valid.oriented code hcode hseed)
    (valid.seed_closed code hcode htemp hseed) history

/-- For a NEW attachable role, weak predecessor occupancy suffices to
recover a matching earlier tile. A backwards child would demand occupancy
of the proposed vacant cell, so the supporting neighbour must be the parent. -/
theorem Valid.new_matching {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    {before : (R5StarConstruction.simulator code hcode hseed 0 []).State}
    {position : Position 3} {role : Role certificate}
    (closed : System.PredecessorClosed (@tileOf certificate) (@pred certificate) before.val)
    (attach : (R5StarConstruction.simulator code hcode hseed 0 []).CanAttach
      before position (tileOf role)) :
    ∃ neighbour, before.val (nbr position (pred role)) = some neighbour ∧ Prev role neighbour := by
  rcases (R5StarConstruction.simulator code hcode hseed 0 []).exists_supporting_neighbour attach with
    ⟨direction,neighbour,hneighbour,hpositive⟩
  have hstock : neighbour ∈ (R5StarConstruction.simulator code hcode hseed 0 []).tileSet :=
    before.property.1 _ neighbour hneighbour
  rcases valid.identified code hcode hseed role neighbour direction hstock hpositive with
    ⟨hpred,hprev⟩ | ⟨child,htile,hchild⟩
  · refine ⟨neighbour,?_,hprev⟩
    rw [← hpred]
    exact hneighbour
  · have hvalue : before.val (nbr position direction) = some (tileOf child) := by
      rw [← htile]
      exact hneighbour
    have hback := closed (nbr position direction) child hvalue
    change before.val (nbr (nbr position direction) (pred child)) ≠ none at hback
    rw [← hchild,nbr_nbr_opposite] at hback
    exact False.elim (hback attach.2.1)

/-- In particular every actual new placement after any finite source
prefix has its complete matching predecessor fibre occupied. -/
theorem Valid.finite_new_matching {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (htemp : code.temperature = 1)
    (hseed : code.seed.length = 1)
    {before : (R5StarConstruction.simulator code hcode hseed 0 []).State}
    (history : (R5StarConstruction.simulator code hcode hseed 0 []).FiniteProduces
      (R5StarConstruction.simulator code hcode hseed 0 []).seedState before)
    {position : Position 3} {role : Role certificate}
    (attach : (R5StarConstruction.simulator code hcode hseed 0 []).CanAttach
      before position (tileOf role)) :
    ∃ neighbour, before.val (nbr position (pred role)) = some neighbour ∧ Prev role neighbour :=
  valid.new_matching code hcode hseed (valid.finite_occupied code hcode htemp hseed history) attach

/-- If matching is separately known at a starting seed, the existing held
API preserves it. This conditional theorem does NOT derive seed matching
from the weaker occupancy fields of `Valid`. -/
theorem Valid.finite_held {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    (held : System.PredecessorHeld (@tileOf certificate) (@pred certificate) (@Prev certificate)
      (R5StarConstruction.simulator code hcode hseed 0 []).seedState.val)
    {finish : (R5StarConstruction.simulator code hcode hseed 0 []).State}
    (history : (R5StarConstruction.simulator code hcode hseed 0 []).FiniteProduces
      (R5StarConstruction.simulator code hcode hseed 0 []).seedState finish) :
    System.PredecessorHeld (@tileOf certificate) (@pred certificate) (@Prev certificate) finish.val :=
  System.PredecessorHeld.finiteProduces _ _ _ _ (valid.identified code hcode hseed) held history

/-- The ordinary HEAD witness chooses its pred-zm role once from the fixed
certificate. A new HEAD therefore has an actual matching tile below it. -/
theorem Valid.head_new_matching {certificate : Certificate} (valid : Valid certificate)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)
    {before : (R5StarConstruction.simulator code hcode hseed 0 []).State}
    (closed : System.PredecessorClosed (@tileOf certificate) (@pred certificate) before.val)
    (parity : Bool) (turn : Fin 4) {position : Position 3}
    (attach : (R5StarConstruction.simulator code hcode hseed 0 []).CanAttach
      before position (ordinaryHead parity turn)) :
    ∃ neighbour, before.val (nbr position zm) = some neighbour ∧
      neighbour ∈ DelayDepositRepairStock.starInventory.stock ∧
      ∃ label : String, ordinaryHead parity turn zm = some label ∧ neighbour zp = some label := by
  obtain ⟨role,htile,hpred⟩ := valid.head parity turn
  have attach' : (R5StarConstruction.simulator code hcode hseed 0 []).CanAttach
      before position (tileOf role) := by
    rw [htile]
    exact attach
  obtain ⟨neighbour,hneighbour,hprev⟩ := valid.new_matching code hcode hseed closed attach'
  refine ⟨neighbour,?_,?_⟩
  · simpa only [hpred] using hneighbour
  · have opposite_zm : (zm : Direction 3).opposite = zp := rfl
    simpa only [Prev,htile,hpred,opposite_zm] using hprev

end PaperStatic

end Tile.Section4.Round3.R5StarOutgoingSource

#check Tile.Section4.Round3.R5StarOutgoingSource.EntryRef
#check Tile.Section4.Round3.R5StarOutgoingSource.WordVersion
#check Tile.Section4.Round3.R5StarOutgoingSource.EntryRef.reindex
#check Tile.Section4.Round3.R5StarOutgoingSource.EntryRef.reindex_id
#check Tile.Section4.Round3.R5StarOutgoingSource.EntryRef.reindex_comp
#check Tile.Section4.Round3.R5StarOutgoingSource.WordVersion.reindex
#check Tile.Section4.Round3.R5StarOutgoingSource.WordVersion.reindex_id
#check Tile.Section4.Round3.R5StarOutgoingSource.WordVersion.reindex_comp
#check Tile.Section4.Round3.R5StarOutgoingSource.NativeFrame
#check Tile.Section4.Round3.R5StarOutgoingSource.NativeFrame.place
#check Tile.Section4.Round3.R5StarOutgoingSource.NativeFrame.direction
#check Tile.Section4.Round3.R5StarOutgoingSource.HistoryBinding
#check Tile.Section4.Round3.R5StarOutgoingSource.bitRun
#check Tile.Section4.Round3.R5StarOutgoingSource.controlAt
#check Tile.Section4.Round3.R5StarOutgoingSource.Engine
#check Tile.Section4.Round3.R5StarOutgoingSource.Engine.State
#check Tile.Section4.Round3.R5StarOutgoingSource.Engine.initial
#check Tile.Section4.Round3.R5StarOutgoingSource.Engine.delta
#check Tile.Section4.Round3.R5StarOutgoingSource.Engine.stateAt
#check Tile.Section4.Round3.R5StarOutgoingSource.Engine.output
#check Tile.Section4.Round3.R5StarOutgoingSource.Engine.finalState
#check Tile.Section4.Round3.R5StarOutgoingSource.cbpData
#check Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole
#check Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole.sourceSlot
#check Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole.localPosition
#check Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole.rawTile
#check Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole.sourceTile
#check Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole.fullTile
#check Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole.predecessorPosition
#check Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole.inputFace
#check Tile.Section4.Round3.R5StarOutgoingSource.CbpStationSerial
#check Tile.Section4.Round3.R5StarOutgoingSource.CbpColumn
#check Tile.Section4.Round3.R5StarOutgoingSource.OutColumn
#check Tile.Section4.Round3.R5StarOutgoingSource.StringMove
#check Tile.Section4.Round3.R5StarOutgoingSource.plainTile
#check Tile.Section4.Round3.R5StarOutgoingSource.plainTile_eq
#check Tile.Section4.Round3.R5StarOutgoingSource.delayTile
#check Tile.Section4.Round3.R5StarOutgoingSource.stationOrigin
#check Tile.Section4.Round3.R5StarOutgoingSource.cbpStationOrigin
#check Tile.Section4.Round3.R5StarOutgoingSource.columnOrigin
#check Tile.Section4.Round3.R5StarOutgoingSource.cbp_driver_origin_eq
#check Tile.Section4.Round3.R5StarOutgoingSource.cbpStationOrigin_eq
#check Tile.Section4.Round3.R5StarOutgoingSource.shiftMoves
#check Tile.Section4.Round3.R5StarOutgoingSource.tdmNorthBridge
#check Tile.Section4.Round3.R5StarOutgoingSource.tdmReturnBridge
#check Tile.Section4.Round3.R5StarOutgoingSource.tdmStation
#check Tile.Section4.Round3.R5StarOutgoingSource.tdmRouteSpell
#check Tile.Section4.Round3.R5StarOutgoingSource.DelayRun
#check Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.word
#check Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.initial
#check Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.parity
#check Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.frame
#check Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.finalState
#check Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.key
#check Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.next
#check Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.turnedFrame
#check Tile.Section4.Round3.R5StarOutgoingSource.RunKind
#check Tile.Section4.Round3.R5StarOutgoingSource.RunContext
#check Tile.Section4.Round3.R5StarOutgoingSource.OutExit
#check Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece
#check Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece.context
#check Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece.output
#check Tile.Section4.Round3.R5StarOutgoingSource.depositParams
#check Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece.moves
#check Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece.FrameCompatible
#check Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece.choiceReached
#check Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece.producer
#check Tile.Section4.Round3.R5StarOutgoingSource.Occurrence
#check Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.localMove
#check Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.position
#check Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.tile
#check Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.owner
#check Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.word
#check Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.predecessorLocal
#check Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.inputFace
#check Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.predecessorPosition
#check Tile.Section4.Round3.R5StarOutgoingSource.cbpChoiceBinding
#check Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.ChoiceBinding
#check Tile.Section4.Round3.R5StarOutgoingSource.NativeFrame.shift
#check Tile.Section4.Round3.R5StarOutgoingSource.WordVersion.write
#check Tile.Section4.Round3.R5StarOutgoingSource.HandoffTarget
#check Tile.Section4.Round3.R5StarOutgoingSource.travelReceiver
#check Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece.handoff
#check Tile.Section4.Round3.R5StarOutgoingSource.PieceJoin
#check Tile.Section4.Round3.R5StarOutgoingSource.ChoiceStep
#check Tile.Section4.Round3.R5StarOutgoingSource.PendingRefinement
#check Tile.Section4.Round3.R5StarOutgoingSource.JoinChoice
#check Tile.Section4.Round3.R5StarOutgoingSource.SourceGraph
#check Tile.Section4.Round3.R5StarOutgoingSource.SourceSuccessor
#check Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.BoundTo
#check Tile.Section4.Round3.R5StarOutgoingSource.RequirementKind
#check Tile.Section4.Round3.R5StarOutgoingSource.MaterialRequirement
#check Tile.Section4.Round3.R5StarOutgoingSource.readRequirement
#check Tile.Section4.Round3.R5StarOutgoingSource.exitRequirement
#check Tile.Section4.Round3.R5StarOutgoingSource.entryRequirements
#check Tile.Section4.Round3.R5StarOutgoingSource.PieceJoin.context_eq
#check Tile.Section4.Round3.R5StarOutgoingSource.SourceSuccessor.declared_parent
#check Tile.Section4.Round3.R5StarOutgoingSource.SourceSuccessor.full_contact

#print axioms Tile.Section4.Round3.R5StarOutgoingSource.EntryRef
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.WordVersion
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.EntryRef.reindex
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.EntryRef.reindex_id
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.EntryRef.reindex_comp
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.WordVersion.reindex
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.WordVersion.reindex_id
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.WordVersion.reindex_comp
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.NativeFrame
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.NativeFrame.place
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.NativeFrame.direction
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.HistoryBinding
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.bitRun
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.controlAt
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Engine
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Engine.State
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Engine.initial
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Engine.delta
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Engine.stateAt
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Engine.output
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Engine.finalState
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.cbpData
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole.sourceSlot
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole.localPosition
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole.rawTile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole.sourceTile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole.fullTile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole.predecessorPosition
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.CbpStationRole.inputFace
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.CbpStationSerial
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.CbpColumn
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.OutColumn
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StringMove
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.plainTile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.plainTile_eq
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.delayTile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.stationOrigin
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.cbpStationOrigin
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.columnOrigin
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.cbp_driver_origin_eq
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.cbpStationOrigin_eq
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.shiftMoves
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.tdmNorthBridge
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.tdmReturnBridge
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.tdmStation
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.tdmRouteSpell
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.DelayRun
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.word
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.initial
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.parity
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.frame
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.finalState
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.key
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.next
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.DelayRun.turnedFrame
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.RunKind
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.RunContext
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.OutExit
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece.context
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece.output
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.depositParams
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece.moves
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece.FrameCompatible
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece.choiceReached
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece.producer
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Occurrence
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.localMove
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.position
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.tile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.owner
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.word
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.predecessorLocal
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.inputFace
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.predecessorPosition
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.cbpChoiceBinding
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.ChoiceBinding
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.NativeFrame.shift
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.WordVersion.write
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.HandoffTarget
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.travelReceiver
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.SourcePiece.handoff
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PieceJoin
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.ChoiceStep
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PendingRefinement
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.JoinChoice
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.SourceGraph
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.SourceSuccessor
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Occurrence.BoundTo
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.RequirementKind
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.MaterialRequirement
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.readRequirement
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.exitRequirement
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.entryRequirements
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PieceJoin.context_eq
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.SourceSuccessor.declared_parent
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.SourceSuccessor.full_contact

#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.keyId
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.CbpExit
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.CbpExit.output
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.CbpExit.extraMoves
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.CbpExit.returnMoves
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.rawPhaseWord
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.phaseWord
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.phaseParity
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.phaseFrame
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.phaseStart
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.phaseKey
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fupWord
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fupFirstParity
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fupParity
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fupFirstFrame
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fupFrame
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fanWord
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fanParity
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fanFrame
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fanStateAt
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fanFinalState
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.bayWord
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.bayFrame
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.fupTile
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.fanTile
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.fupMoves
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.fanHead
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.fanReset
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourcePiece
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourcePiece.root
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourcePiece.word
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourcePiece.frame
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourcePiece.moves
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourcePiece.producer
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourcePiece.choiceReached
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.frame
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.word
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.owner
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.localMove
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.position
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.tile
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.predecessorLocal
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.predecessorPosition
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.inputFace
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.choiceBinding
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.CbpExit.choiceBinding
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.ChoiceBinding
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.PieceJoin
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.ChoiceStep
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.PendingRefinement
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.JoinChoice
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.FanBranch
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourceGraph
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourceSuccessor
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.BoundTo
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.OutgoingJoin
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.OutgoingSuccessor
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourceSuccessor.declared_parent
#check Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourceSuccessor.full_contact

#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.keyId
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.CbpExit
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.CbpExit.output
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.CbpExit.extraMoves
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.CbpExit.returnMoves
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.rawPhaseWord
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.phaseWord
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.phaseParity
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.phaseFrame
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.phaseStart
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.phaseKey
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fupWord
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fupFirstParity
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fupParity
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fupFirstFrame
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fupFrame
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fanWord
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fanParity
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fanFrame
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fanStateAt
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.fanFinalState
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.bayWord
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Root.bayFrame
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.fupTile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.fanTile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.fupMoves
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.fanHead
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.fanReset
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourcePiece
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourcePiece.root
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourcePiece.word
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourcePiece.frame
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourcePiece.moves
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourcePiece.producer
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourcePiece.choiceReached
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.frame
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.word
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.owner
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.localMove
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.position
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.tile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.predecessorLocal
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.predecessorPosition
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.inputFace
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.choiceBinding
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.CbpExit.choiceBinding
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.ChoiceBinding
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.PieceJoin
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.ChoiceStep
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.PendingRefinement
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.JoinChoice
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.FanBranch
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourceGraph
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourceSuccessor
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.Occurrence.BoundTo
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.OutgoingJoin
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.OutgoingSuccessor
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourceSuccessor.declared_parent
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.Dispatch.SourceSuccessor.full_contact

#check Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Piece
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Piece.moves
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Piece.producer
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.localMove
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.tile
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.localPosition
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.predecessorLocal
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.inputFace
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.frame
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.position
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.predecessorPosition
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.mem_stock
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Contact

#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Piece
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Piece.moves
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Piece.producer
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.localMove
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.tile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.localPosition
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.predecessorLocal
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.inputFace
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.frame
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.position
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.predecessorPosition
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Role.mem_stock
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticF.Contact

#check Tile.Section4.Round3.R5StarOutgoingSource.StaticF.RetainedTile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticF.RetainedTile

#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.advance
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.pathRuns
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.path
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.family
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Port
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Port.rawSpell
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Port.nativeSpell
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.first
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.last
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.point
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.input
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.output
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.faces
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.DemoCase
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.DemoCase.seed
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.DemoCase.parents
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Fixture
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Fixture.position
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Fixture.tile
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Fixture.input
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.NativeRole
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.NativeRole.position
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.NativeRole.input
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.NativeRole.tile
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.RepairRole
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.cdInput
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.cdPosition
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.RepairRole.input
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.RepairRole.position
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.RepairRole.tile
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Source
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Source.family
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Source.tile
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Source.input
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Installed
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Role
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Role.tile
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Role.input

#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.advance
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.pathRuns
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.path
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.family
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Port
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Port.rawSpell
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Port.nativeSpell
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.first
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.last
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.point
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.input
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.output
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Segment.faces
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.DemoCase
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.DemoCase.seed
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.DemoCase.parents
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Fixture
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Fixture.position
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Fixture.tile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Fixture.input
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.NativeRole
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.NativeRole.position
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.NativeRole.input
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.NativeRole.tile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.RepairRole
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.cdInput
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.cdPosition
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.RepairRole.input
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.RepairRole.position
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.RepairRole.tile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Source
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Source.family
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Source.tile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Source.input
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Installed
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Role
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Role.tile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticReturn.Role.input

#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Phase
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Phase.source
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.ProbeRole
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.ProbeRole.tile
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.ProbeRole.input
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.raceInput
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.raceTile
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Source
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Source.family
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Source.tile
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Source.input
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Installed
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Role
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Role.tile
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Role.input

#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Phase
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Phase.source
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.ProbeRole
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.ProbeRole.tile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.ProbeRole.input
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.raceInput
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.raceTile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Source
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Source.family
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Source.tile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Source.input
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Installed
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Role
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Role.tile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.Role.input

#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.stationCount
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.stationCount
#check Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.resetCount
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.StaticOrigin.resetCount

#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.nonblank
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.nonblankStock
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Tile
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.tileFintype
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Certificate
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Role
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.roleFintype
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.tileOf
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.pred
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Prev
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.ordinaryHead
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.initialRoot
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.InitiallyOccupied
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.ExistsCertificate

#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.nonblank
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.nonblankStock
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Tile
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.tileFintype
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Certificate
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Role
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.roleFintype
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.tileOf
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.pred
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Prev
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.ordinaryHead
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.initialRoot
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.InitiallyOccupied
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.ExistsCertificate

#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.seedState_raw
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.identified
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.oriented
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.seed_closed
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.finite_occupied
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.produces_occupied
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.new_matching
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.finite_new_matching
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.finite_held
#check Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.head_new_matching

#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.seedState_raw
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.identified
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.oriented
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.seed_closed
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.finite_occupied
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.produces_occupied
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.new_matching
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.finite_new_matching
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.finite_held
#print axioms Tile.Section4.Round3.R5StarOutgoingSource.PaperStatic.Valid.head_new_matching
