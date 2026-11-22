/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.GuideFork
public import Tile.Construction.Prefix.ReaderTemplates
public import Tile.Construction.Prefix.SourceStateMap
public import Tile.Construction.Prefix.SourceStateClass
public import Tile.Checker.RouteExposedReceiverTransport
public import Tile.Checker.RouteExposedIndexedReceiverTransport
import all Tile.Construction.Prefix.ReaderTemplates

@[expose] public section


/-! A station-local, occurrence-indexed interface between the typed odd
station constructor and the numeric Q6SER template. No stock-wide label or
tile decoder is involved. The concrete source-to-generated state agreement
and exposed receiver certificates are supplied separately. -/
set_option autoImplicit false

namespace Tile.Construction.Prefix.StationTemplateAgreement

-- Definitions over the Q6ser reader templates (proof data, noncomputable).
noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.State
open Tile.Construction.Prefix.Station
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Prefix.ReaderSchedule
open Tile.Construction.Prefix.Transition

abbrev SourceTile := PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label
abbrev TargetTile := PhysicalTile 3 Q6serGen.Label

/-- Only the positions and tile payloads of one source station participate. -/
def sourceMoves (s : State) (b : Bool) : List (PhysicalMove 3
    Tile.Construction.Prefix.PrefixStructuralReader.Label) :=
  stationPiece true s b

/-- Pair each source occurrence with the original numeric row at that ordinal.
The source/generator order equality is an explicit later certificate. -/
def occurrenceRows (s : State) (q : QState) (b : Bool) : List (SourceTile × Nat) :=
  (sourceMoves s b).map Prod.snd |>.zip (qidx q b)

/-- A source tile is mapped using its first occurrence in this station. The
per-occurrence check below rejects inconsistent reuse of the same source tile. -/
def rowFor (s : State) (q : QState) (b : Bool) (t : SourceTile) : Nat :=
  (((occurrenceRows s q b).find? (fun r => r.1 = t)).map Prod.snd).getD 0

def tileMap (s : State) (q : QState) (b : Bool) (t : SourceTile) : TargetTile :=
  stock.tileAt (N := labelCount) (rowFor s q b t)

/-- A local consistency check, bounded by one station's occurrences. -/
def occurrenceImageCheckB (s : State) (q : QState) (b : Bool) : Bool :=
  (occurrenceRows s q b).all fun r => decide (rowFor s q b r.1 = r.2)

/-- Source and generated coordinates are compared separately from tile image. -/
def positionCheckB (s : State) (q : QState) (b : Bool) : Bool :=
  decide ((sourceMoves s b).map Prod.fst = qgeom (qgeoOf q b))

/-- The same chronological queries in the generated numeric port index.
This is the target route field's index even when an ambient system has more
tiles than the fixture stock. -/
def StationIndexedOpenAgreement (S : System 3 Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (T : System 3 Q6serGen.Label) (s : State) (q : QState)
    (b final : Bool) : Prop :=
  RouteOpenIndexedReceiverAgreement S T (stock.portIndex (N := labelCount))
    (tileMap s q b) (initialOccupied b final) (sourceMoves s b)

/-- The source station route transports directly into the generated index.
Its remaining numeric premise concerns only chronological exposed fibres. -/
structure StationIndexedRouteInputs
    (S : System 3 Tile.Construction.Prefix.PrefixStructuralReader.Label)
        (T : System 3 Q6serGen.Label)
    (s : State) (q : QState) (b final : Bool) : Prop where
  stock : S.tileSet = Tile.Construction.Prefix.OddFamily.stationFamily.stock
  strength : ∀ l, 0 < S.glue.strength l
  position : positionCheckB s q b = true
  length : (sourceMoves s b).length = (qidx q b).length
  image : occurrenceImageCheckB s q b = true
  queries : StationIndexedOpenAgreement S T s q b final

/-- A certificate of the exact generated-index station route, with concrete
source and numeric data retained in its field. -/
structure StationIndexedRouteCert
    (T : System 3 Q6serGen.Label) (q : QState) (b final : Bool) : Prop where
  route : RouteOK T (stock.portIndex (N := labelCount))
    (initialOccupied b final)
    ((qtemplate q b).map (stock.decode (N := labelCount)))

/-- All generated station geometries are indexed by seven source roles:
ordinary bit/output pairs, two tail bits, and the unique trigger. -/
def geometryClass (q : QState) (b : Bool) : Nat :=
  if qcls q b = 2 then 4
  else if qcls q b = 1 then if b then 6 else 5
  else if b then if (qdelta q b).1 then 1 else 2
  else if (qdelta q b).1 then 3 else 0

theorem qgeoOf_eq_geometryClass (q : QState) (b : Bool) :
    qgeoOf q b = geometryClass q b := by
  cases q <;> cases b <;> rfl

end

end Tile.Construction.Prefix.StationTemplateAgreement

#print axioms Tile.Construction.Prefix.StationTemplateAgreement.qgeoOf_eq_geometryClass
#print axioms Tile.Construction.Prefix.StationTemplateAgreement.sourceState_stationClass
#print axioms Tile.Construction.Prefix.StationTemplateAgreement.sourceState_writtenBit
