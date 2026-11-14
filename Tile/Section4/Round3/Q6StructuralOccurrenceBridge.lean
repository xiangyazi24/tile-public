/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralGuideFork
public import Tile.Section4.Round3.Q6serGen.Templates
public import Tile.Section4.Round3.Q6serGen.SourceStateBridge
public import Tile.Checker.RouteExposedReceiverTransport
public import Tile.Checker.RouteExposedIndexedReceiverTransport
import all Tile.Section4.Round3.Q6serGen.Templates

@[expose] public section


/-! A station-local, occurrence-indexed interface between the typed odd
station constructor and the numeric Q6SER template. No stock-wide label or
tile decoder is involved. The concrete source-to-generated state agreement
and exposed receiver certificates are supplied separately. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralOccurrenceBridge

-- Definitions over the Q6ser reader templates (proof data, noncomputable).
noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralStation
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.Q6StructuralReaderSchedule
open Tile.Section4.Round3.Q6StructuralTransition

abbrev SourceTile := PhysicalTile 3 Q6StructuralReader.Label
abbrev TargetTile := PhysicalTile 3 Q6serGen.Label

/-- Only the positions and tile payloads of one source station participate. -/
def sourceMoves (s : State) (b : Bool) : List (PhysicalMove 3 Q6StructuralReader.Label) :=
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

theorem occurrenceImageCheckB_sound (s : State) (q : QState) (b : Bool)
    (h : occurrenceImageCheckB s q b = true) (r : SourceTile × Nat)
    (hr : r ∈ occurrenceRows s q b) :
    tileMap s q b r.1 = stock.tileAt (N := labelCount) r.2 := by
  have he := of_decide_eq_true (List.all_eq_true.mp h r hr)
  exact congrArg (stock.tileAt (N := labelCount)) he

/-- Source and generated coordinates are compared separately from tile image. -/
def positionCheckB (s : State) (q : QState) (b : Bool) : Bool :=
  decide ((sourceMoves s b).map Prod.fst = qgeom (qgeoOf q b))

theorem positionCheckB_sound (s : State) (q : QState) (b : Bool)
    (h : positionCheckB s q b = true) :
    (sourceMoves s b).map Prod.fst = qgeom (qgeoOf q b) := by
  exact of_decide_eq_true h

/-- Pointwise occurrence images and the separate position/order equality
assemble into equality of the actual source and numeric schedules. -/
private theorem map_eq_of_occurrences (f : SourceTile → TargetTile) :
    ∀ (src : List (Position 3 × SourceTile)) (positions : List (Position 3))
      (rows : List Nat),
      src.map Prod.fst = positions → src.length = rows.length →
      (∀ r ∈ (src.map Prod.snd).zip rows,
        f r.1 = stock.tileAt (N := labelCount) r.2) →
      src.map (mapMove f) =
        (positions.zip rows).map (stock.decode (N := labelCount))
  | [], positions, rows, hp, hl, _ => by
      cases positions with
      | nil =>
          cases rows with
          | nil => rfl
          | cons _ _ => simp at hl
      | cons _ _ => simp at hp
  | (p,t) :: rest, positions, rows, hp, hl, himage => by
      cases positions with
      | nil => simp at hp
      | cons p' ps =>
          cases rows with
          | nil => simp at hl
          | cons i is =>
              have hpos : p = p' ∧ rest.map Prod.fst = ps := by
                simpa only [List.map_cons, List.cons.injEq] using hp
              have hlen : rest.length = is.length := by
                simp only [List.length_cons] at hl
                omega
              have hhead : f t = stock.tileAt (N := labelCount) i := by
                apply himage (t,i)
                change (t,i) ∈ (t,i) :: (rest.map Prod.snd).zip is
                exact List.mem_cons_self
              have htail : rest.map (mapMove f) =
                  (ps.zip is).map (stock.decode (N := labelCount)) := by
                apply map_eq_of_occurrences f rest ps is hpos.2 hlen
                intro r hr
                apply himage r
                change r ∈ (t,i) :: (rest.map Prod.snd).zip is
                exact List.mem_cons_of_mem _ hr
              change (p, f t) :: rest.map (mapMove f) =
                (p', stock.tileAt (N := labelCount) i) ::
                  (ps.zip is).map (stock.decode (N := labelCount))
              exact congrArg₂ List.cons (Prod.ext hpos.1 hhead) htail

theorem station_schedule_image (s : State) (q : QState) (b : Bool)
    (hposition : positionCheckB s q b = true)
    (hlength : (sourceMoves s b).length = (qidx q b).length)
    (himage : occurrenceImageCheckB s q b = true) :
    (sourceMoves s b).map (mapMove (tileMap s q b)) =
      (qtemplate q b).map (stock.decode (N := labelCount)) := by
  unfold qtemplate
  apply map_eq_of_occurrences (tileMap s q b) _ _ _
    (positionCheckB_sound s q b hposition) hlength
  intro r hr
  exact occurrenceImageCheckB_sound s q b himage r hr

/-- The typed source proof and numeric driver start from the same three
blockers. This equality is independent of tile/label serialization. -/
theorem initialOccupied_numeric (b final : Bool) :
    initialOccupied b final =
      ({readGuard b, if final then pos 31 1 1 else pos 31 2 0} ∪
        {pos (-1) 1 0} : Finset (Position 3)) := by
  ext p
  cases b <;> cases final <;>
    simp only [initialOccupied, readGuard, Bool.false_eq_true,
      ↓reduceIte, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto

/-- The exact remaining numeric obligation: equality of exposed receiver
fibres along this station's chronological source route. It involves only
queries actually made by the route and leaves the final qLu/qHead exit to the
larger reset stock. -/
def StationOpenAgreement (S : System 3 Q6StructuralReader.Label)
    (T : System 3 Q6serGen.Label) (s : State) (q : QState)
    (b final : Bool) : Prop :=
  RouteOpenReceiverAgreement S T (tileMap s q b)
    (initialOccupied b final) (sourceMoves s b)

/-- The same chronological queries in the generated numeric port index.
This is the target route field's index even when an ambient system has more
tiles than the fixture stock. -/
def StationIndexedOpenAgreement (S : System 3 Q6StructuralReader.Label)
    (T : System 3 Q6serGen.Label) (s : State) (q : QState)
    (b final : Bool) : Prop :=
  RouteOpenIndexedReceiverAgreement S T (stock.portIndex (N := labelCount))
    (tileMap s q b) (initialOccupied b final) (sourceMoves s b)

/-- The target facts needed only at the faces exposed by a source route.
The source local-step witness selects the singleton forward fibre; other
unblocked faces have empty target fibres. The target alphabet is arbitrary,
so numeric and String consumers share the same chronological query boundary. -/
def TargetOpenShape {B : Type} [DecidableEq B]
    (S : System 3 Q6StructuralReader.Label)
    (T : System 3 B) (f : SourceTile → PhysicalTile 3 B) :
    Finset (Position 3) → List (PhysicalMove 3 Q6StructuralReader.Label) → Prop
  | _, [] => True
  | _, [_] => True
  | occupied, current :: next :: rest =>
      (∀ out, LocalStepOK S (canonicalIndex S.tileSet) occupied
          ⟨current, out, next⟩ →
        incomingTiles T (f current.2) out = {f next.2} ∧
        ∀ e, e ≠ out → nbr current.1 e ∉ occupied →
          incomingTiles T (f current.2) e = ∅) ∧
      TargetOpenShape S T f (insert current.1 occupied) (next :: rest)

/-- A checked source route classifies exactly its chronological open-face
queries. Target agreement is equivalent to singleton forward and empty lateral
fibres; occupied input faces and the final route tile are not queried. -/
theorem openAgreement_iff_targetOpenShape {B : Type} [DecidableEq B]
    (S : System 3 Q6StructuralReader.Label)
    (T : System 3 B) (f : SourceTile → PhysicalTile 3 B) :
    ∀ (route : List (PhysicalMove 3 Q6StructuralReader.Label))
      (occupied : Finset (Position 3)),
      RouteOK S (canonicalIndex S.tileSet) occupied route →
      (RouteOpenReceiverAgreement S T f occupied route ↔
        TargetOpenShape S T f occupied route)
  | [], _, _ => Iff.rfl
  | [_], _, _ => Iff.rfl
  | current :: next :: rest, occupied, hroute => by
      obtain ⟨⟨out, hstep⟩, hrest⟩ := hroute
      have hsource := indexedIncoming_eq_incomingTiles S _
        (canonicalIndex_checkB S.tileSet)
      have htail := openAgreement_iff_targetOpenShape S T f
        (next :: rest) (insert current.1 occupied) hrest
      constructor
      · intro h
        refine ⟨?_, htail.mp h.2⟩
        intro direction hlocal
        have hdir : direction = out := by
          have hpos := hlocal.1.trans hstep.1.symm
          change direction.step + current.1 = out.step + current.1 at hpos
          exact Direction.step_injective (add_right_cancel hpos)
        subst direction
        constructor
        · have hfree : nbr current.1 out ∉ occupied := by
            rw [hstep.1]
            exact hstep.2.1
          rw [h.1 out hfree, ← hsource, hstep.2.2.1]
          simp only [Finset.image_singleton]
        · intro e he hfree
          rw [h.1 e hfree, ← hsource]
          rcases hstep.2.2.2 e he with hblocked | hempty
          · exact False.elim (hfree hblocked)
          · rw [hempty, Finset.image_empty]
      · intro h
        refine ⟨?_, htail.mpr h.2⟩
        intro e hfree
        by_cases he : e = out
        · subst e
          rw [(h.1 out hstep).1, ← hsource, hstep.2.2.1]
          simp only [Finset.image_singleton]
        · have hsourceEmpty : incomingTiles S current.2 e = ∅ := by
            rw [← hsource]
            rcases hstep.2.2.2 e he with hblocked | hempty
            · exact False.elim (hfree hblocked)
            · exact hempty
          rw [(h.1 out hstep).2 e he hfree, hsourceEmpty,
            Finset.image_empty]

/-- For the actual odd typed station, all source-side exposed fibres are
already classified by the structural route proof.  The residual premise is
only the numeric singleton/empty fibre shape at those open faces. -/
theorem stationOpenAgreement_iff_targetOpenShape
    (S : System 3 Q6StructuralReader.Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (T : System 3 Q6serGen.Label) (s : State) (q : QState)
    (b final : Bool) :
    StationOpenAgreement S T s q b final ↔
      TargetOpenShape S T (tileMap s q b)
        (initialOccupied b final) (sourceMoves s b) := by
  exact openAgreement_iff_targetOpenShape S T (tileMap s q b)
    (sourceMoves s b) (initialOccupied b final)
    (Q6StructuralGuideFork.stationPiece_routeOK S hstock s b final hstrength)

/-- A source station RouteOK proof transports to the actual numeric station
template once source order, each occurrence image, and the exposed receiver
fibres have been certified. -/
theorem station_route_transport
    (S : System 3 Q6StructuralReader.Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (T : System 3 Q6serGen.Label)
    (s : State) (q : QState) (b final : Bool)
    (hposition : positionCheckB s q b = true)
    (hlength : (sourceMoves s b).length = (qidx q b).length)
    (himage : occurrenceImageCheckB s q b = true)
    (hqueries : StationOpenAgreement S T s q b final) :
    RouteOK T (canonicalIndex T.tileSet) (initialOccupied b final)
      ((qtemplate q b).map (stock.decode (N := labelCount))) := by
  have hsource : RouteOK S (canonicalIndex S.tileSet) (initialOccupied b final)
      (sourceMoves s b) :=
    Q6StructuralGuideFork.stationPiece_routeOK S hstock s b final hstrength
  have htransport := routeOK_transport_open S (canonicalIndex S.tileSet)
    (canonicalIndex_checkB S.tileSet) T (tileMap s q b)
    (sourceMoves s b) (initialOccupied b final) hqueries hsource
  rw [station_schedule_image s q b hposition hlength himage] at htransport
  exact htransport

/-- The source station route transports directly into the generated index.
Its remaining numeric premise concerns only chronological exposed fibres. -/
structure StationIndexedRouteInputs
    (S : System 3 Q6StructuralReader.Label) (T : System 3 Q6serGen.Label)
    (s : State) (q : QState) (b final : Bool) : Prop where
  stock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock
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

theorem station_indexed_route_certificate
    (S : System 3 Q6StructuralReader.Label)
    (T : System 3 Q6serGen.Label)
    (s : State) (q : QState) (b final : Bool)
    (h : StationIndexedRouteInputs S T s q b final) :
    StationIndexedRouteCert T q b final := by
  have hsource : RouteOK S (canonicalIndex S.tileSet) (initialOccupied b final)
      (sourceMoves s b) :=
    Q6StructuralGuideFork.stationPiece_routeOK S h.stock s b final h.strength
  have htransport := routeOK_transport_open_index S (canonicalIndex S.tileSet)
    (canonicalIndex_checkB S.tileSet) T (stock.portIndex (N := labelCount))
    (tileMap s q b) (sourceMoves s b) (initialOccupied b final) h.queries hsource
  rw [station_schedule_image s q b h.position h.length h.image] at htransport
  exact ⟨htransport⟩

theorem station_route_transport_indexed
    (S : System 3 Q6StructuralReader.Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (T : System 3 Q6serGen.Label)
    (s : State) (q : QState) (b final : Bool)
    (hposition : positionCheckB s q b = true)
    (hlength : (sourceMoves s b).length = (qidx q b).length)
    (himage : occurrenceImageCheckB s q b = true)
    (hqueries : StationIndexedOpenAgreement S T s q b final) :
    RouteOK T (stock.portIndex (N := labelCount)) (initialOccupied b final)
      ((qtemplate q b).map (stock.decode (N := labelCount))) :=
  (station_indexed_route_certificate S T s q b final
    ⟨hstock,hstrength,hposition,hlength,himage,hqueries⟩).route

/-- The source station paired with a generated control state is selected by
the constructor adapter, rather than by an independent per-row witness. -/
def generatedPositionCheckB (q : QState) (b : Bool) : Bool :=
  positionCheckB (sourceState q) q b

def generatedImageCheckB (q : QState) (b : Bool) : Bool :=
  occurrenceImageCheckB (sourceState q) q b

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

theorem sourceState_stationClass (q : QState) (b : Bool) :
    stationClass (sourceState q) b = qcls q b := by
  cases q <;> cases b <;> rfl

private theorem symbolStep_written (words : Finset Word) (options : List Word)
    (p : Prefix words) (b : Bool) (output : Word → Word)
    (cont : Prefix words → State) (finish : Word → State) :
    (symbolStep words options p b output cont finish).1 =
      match (options.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (output w).getD p.1.length b := by
  unfold symbolStep
  cases h : (options.filter fun w => p.1 ++ [b] <+: w).head? with
  | none => simp [h]
  | some w => simp [h]; split_ifs <;> rfl

private theorem step_body_written (p : Prefix bodyWords) (b : Bool) :
    (step (.body p) b).1 =
      match (bodyOptions.filter fun w => p.1 ++ [b] <+: w).head? with
      | none => b
      | some w => (bodyOutput w).getD p.1.length b := by
  exact symbolStep_written bodyWords bodyOptions p b bodyOutput State.body
    (fun w => if w == separatorWord false then .probe emptyProbe else .body emptyBody)

def writtenFrom (options : List Word) (pfx : Word) (b : Bool)
    (output : Word → Word) : Bool :=
  match (options.filter fun w => pfx ++ [b] <+: w).head? with
  | none => b
  | some w => (output w).getD pfx.length b

/-- Source output can be computed without evaluating the dependent prefix
membership used to construct the successor control state. -/
def sourceWritten : State → Bool → Bool
  | .head, b | .bad, b | .done, b => b
  | .d0 p, b | .d1 p, b => writtenFrom directionOptions p.1 b id
  | .mark p, b => writtenFrom separatorOptions p.1 b (fun _ => separatorWord false)
  | .a _ saved p, b => writtenFrom bitOptions p.1 b (fun _ => bitWord saved)
  | .b i p, b => writtenFrom (counterOptions i) p.1 b
      (fun w => if isBit w then w else separatorWord false)
  | .body p, b => writtenFrom bodyOptions p.1 b bodyOutput
  | .probe p, b => writtenFrom bitOrZeroSeparatorOptions p.1 b id
  | .ending p, b => writtenFrom [endWord] p.1 b id

theorem step_written_eq (s : State) (b : Bool) :
    (step s b).1 = sourceWritten s b := by
  cases s with
  | head => cases b <;> rfl
  | bad => cases b <;> rfl
  | done => cases b <;> rfl
  | d0 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | d1 p => exact symbolStep_written directionWords directionOptions p b id _ _
  | mark p => exact (symbolStep_written separatorWords separatorOptions p b
      (fun _ => separatorWord false) _ _)
  | a i saved p => exact (symbolStep_written bitWords bitOptions p b
      (fun _ => bitWord saved) _ _)
  | b i p => exact (symbolStep_written (counterWords i) (counterOptions i) p b
      (fun w => if isBit w then w else separatorWord false) _ _)
  | body p => exact step_body_written p b
  | probe p => exact (symbolStep_written bitOrZeroSeparator
      bitOrZeroSeparatorOptions p b id _ _)
  | ending p => exact symbolStep_written endWords [endWord] p b id _ _

theorem sourceState_writtenBit (q : QState) (b : Bool) :
    (step (sourceState q) b).1 = (qdelta q b).1 := by
  rw [step_written_eq]
  cases q <;> cases b <;> decide +kernel

/-- Concrete regression points for the first generated station, using the
original `qgeom` and `qidx` tables without copying any row list. -/
theorem head_checks :
    (∀ b : Bool, generatedPositionCheckB .q_HEAD b = true ∧
      generatedImageCheckB .q_HEAD b = true) := by
  intro b
  cases b <;> constructor <;> decide +kernel

/-- Numeric-state form of the station transport interface. All source
parameters now come from the constructor-level state adapter. -/
theorem generated_station_route_transport
    (S : System 3 Q6StructuralReader.Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (T : System 3 Q6serGen.Label)
    (q : QState) (b final : Bool)
    (hposition : generatedPositionCheckB q b = true)
    (hlength : (sourceMoves (sourceState q) b).length = (qidx q b).length)
    (himage : generatedImageCheckB q b = true)
    (hqueries : StationOpenAgreement S T (sourceState q) q b final) :
    RouteOK T (canonicalIndex T.tileSet) (initialOccupied b final)
      ((qtemplate q b).map (stock.decode (N := labelCount))) := by
  exact station_route_transport S hstock hstrength T (sourceState q) q b final
    hposition hlength himage hqueries

/-- Numeric-state adapter to the exact generated port-index route goal. -/
theorem generated_station_indexed_route_certificate
    (S : System 3 Q6StructuralReader.Label)
    (T : System 3 Q6serGen.Label)
    (q : QState) (b final : Bool)
    (h : StationIndexedRouteInputs S T (sourceState q) q b final) :
    StationIndexedRouteCert T q b final :=
  station_indexed_route_certificate S T (sourceState q) q b final h

theorem generated_station_route_transport_indexed
    (S : System 3 Q6StructuralReader.Label)
    (hstock : S.tileSet = Q6StructuralOddFamily.stationFamily.stock)
    (hstrength : ∀ l, 0 < S.glue.strength l)
    (T : System 3 Q6serGen.Label)
    (q : QState) (b final : Bool)
    (hposition : generatedPositionCheckB q b = true)
    (hlength : (sourceMoves (sourceState q) b).length = (qidx q b).length)
    (himage : generatedImageCheckB q b = true)
    (hqueries : StationIndexedOpenAgreement S T (sourceState q) q b final) :
    RouteOK T (stock.portIndex (N := labelCount)) (initialOccupied b final)
      ((qtemplate q b).map (stock.decode (N := labelCount))) :=
  (generated_station_indexed_route_certificate S T q b final
    ⟨hstock,hstrength,hposition,hlength,himage,hqueries⟩).route

end

end Tile.Section4.Round3.Q6StructuralOccurrenceBridge

#print axioms Tile.Section4.Round3.Q6StructuralOccurrenceBridge.occurrenceImageCheckB_sound
#print axioms Tile.Section4.Round3.Q6StructuralOccurrenceBridge.positionCheckB_sound
#print axioms Tile.Section4.Round3.Q6StructuralOccurrenceBridge.station_schedule_image
#print axioms Tile.Section4.Round3.Q6StructuralOccurrenceBridge.initialOccupied_numeric
#print axioms Tile.Section4.Round3.Q6StructuralOccurrenceBridge.station_route_transport
#print axioms Tile.Section4.Round3.Q6StructuralOccurrenceBridge.stationOpenAgreement_iff_targetOpenShape
#print axioms Tile.Section4.Round3.Q6StructuralOccurrenceBridge.head_checks
#print axioms Tile.Section4.Round3.Q6StructuralOccurrenceBridge.qgeoOf_eq_geometryClass
#print axioms Tile.Section4.Round3.Q6StructuralOccurrenceBridge.sourceState_stationClass
#print axioms Tile.Section4.Round3.Q6StructuralOccurrenceBridge.sourceState_writtenBit
#print axioms Tile.Section4.Round3.Q6StructuralOccurrenceBridge.generated_station_route_transport
#print axioms Tile.Section4.Round3.Q6StructuralOccurrenceBridge.generated_station_route_transport_indexed
#print axioms Tile.Section4.Round3.Q6StructuralOccurrenceBridge.station_indexed_route_certificate
#print axioms Tile.Section4.Round3.Q6StructuralOccurrenceBridge.generated_station_indexed_route_certificate
#check Tile.Section4.Round3.Q6StructuralOccurrenceBridge.generated_station_route_transport_indexed
