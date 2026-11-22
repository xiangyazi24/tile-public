/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Fup.Links
import Tile.Construction.Passes.Fan.J
import Tile.Construction.Intake.MigratedCore
import Tile.Construction.Passes.Fan.SegmentTranslation
import Tile.Construction.Passes.Fan.HeadRanges
import Tile.Construction.Passes.Fan.HeadBays
import Tile.Construction.Passes.Fan.LowerWestRoute
import Tile.Construction.Passes.Fan.ReleaseTailFork
import Tile.Construction.Passes.Fan.DriverRoute
import Tile.Construction.Passes.Fan.MiddleSegmentFirst
import Tile.Construction.Passes.Fan.MiddleForkStep
import Tile.Construction.Passes.Fan.ReleaseHandoff
import Tile.Construction.Labels.StringReplaceCertificate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Tile.Construction.Passes.Fan.LowerWestConsumer

/-!
# Positive links of the FAN part of a dispatch trunk

For a dispatch root with `live : root.fanFinalState = .done` and a bay `bay : Fin 3`, the placed
moves (`Tile.Construction.Passes.Fup.Links.placed`) of

  `fanStation` columns `0, …, L-1`, `fanReset`, `(fanHead).take (bayForkNat bay + 1)`, `fanGate bay`

form one serial chain (`fan_serial`): the gate's parent is the head tile of index
`bayForkNat bay` (`Dispatch.FanBranch`, `Tile.Construction.Passes.Fan.HeadBays.bay_gate_face`).  The
last FUP head tile (pass `8`) links to the first FAN station tile (`fup_fan_seam`,
`PieceJoin.fupFan`), so the whole FUP+FAN trunk is serial (`fupFan_serial`).

Every link inside a FAN piece comes from an installed structural route certificate in the
reference system `Tile.Construction.Passes.Fan.J.refFanS` (structural stock, unit glue):
`Tile.Construction.Passes.Fan.DriverRoute.fan_obligations_route` (stations with their exits),
`Tile.Construction.Passes.Fan.ReleaseTailFork.tailPiece_fork_lower_route` (reset tail, tail fork,
first lower cell), `Tile.Construction.Passes.Fan.LowerSteps.lower_range_route` and
`Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute_ok` (the first segment),
`Tile.Construction.Passes.Fan.MiddleSegmentIdentity.middle_segment_route_ok` (the other segments),
`Tile.Construction.Passes.Fan.HeadRanges.headA/B/C_route` (the head ranges).  A checked step is a
face match (`localStep_link`, through the canonical port index).  The fork seams (middle fork to the
next lower cell, last middle fork to the head, the two continuing head forks, the gate) are
literal face facts of the fork tiles.  Pieces are rigid translates of the `x = 31` normal form
(`segment_piece_shift`, `tail_piece_shift`).

The FUP-to-FAN seam uses the installed handoff check
(`Tile.Construction.Passes.Fup.FanTables.fan_handoff_check`), the literal FUP launch row
(`Tile.Construction.Intake.MigratedCore.fupLaunchTile_row`) and one string identity per side:
`Tile.Construction.Passes.Fan.String.labelName side` of the FAN header port is the FUP handoff label
`Tile.Construction.Passes.Fup.String.fanEven/fanOdd side` (`fan_header_label`), proved with a
replacement certificate (`Tile.Construction.Labels.StringReplaceCertificate`), not by reducing
`String.replace`.

No table, stock or entry list is decided here.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK
  SingletonRow translateMove indexedIncoming)
open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)
open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)
open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed serial_cons_iff serial_of_path
    path_glue path_flatMap
  head?_flatMap head?_append_of serial_append_of_seam seam_congr ne_nil_of_head? phi rawAt
  RLink check_last_link pos_zero stationOrigin_pos shift_place ofsAt_shift)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

/-! ## 1. Header label of the FAN launch, every side -/

end Tile.Construction.Passes.Fan.Links
namespace Tile.Construction.Passes.Fan.Links.HeaderLabel
open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK
  SingletonRow translateMove indexedIncoming)
open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)
open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)
open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed serial_cons_iff serial_of_path
    path_glue path_flatMap
  head?_flatMap head?_append_of serial_append_of_seam seam_congr ne_nil_of_head? phi rawAt
  RLink check_last_link pos_zero stationOrigin_pos shift_place ofsAt_shift)
attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

open Tile.Construction.Passes.Fan.Spelling
open Tile.Construction.Labels.StringReplaceCertificate
open _root_.String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

/-- The two source LO header ports' spellings (51-byte literals). -/
def headerText (q : Bool) : String :=
  if q then "c43-r1-FAN0:north[north17[base,lo[o,o:kFAN0.14,3]]]"
  else "c43-r1-FAN0:north[north17[base,lo[e,e:kFAN0.14,3]]]"

theorem spell_header (q : Bool) :
    spell (.north (.lo q .header 3)) = headerText q := by
  cases q <;> decide +kernel

/-- The side-`k` spelling of the LO header port. -/
def sideHeader (side : Fin 4) (q : Bool) : String :=
  "c43-r1-FAN" ++ toString side.val ++ ":north[north17[base,lo[" ++
    (if q then "o,o" else "e,e") ++ ":kFAN" ++ toString side.val ++ ".14,3]]]"

/-- `FAN0` occurs twice (outer namespace and `kFAN0.14`); a replacement certificate records
both occurrences and the three rejected intervals. -/
theorem fan0_replace (q : Bool) (side : Fin 4) :
    (headerText q).replace "FAN0" ("FAN" ++ toString side.val) = sideHeader side q := by
  let s := headerText q
  let a : s.toSlice.Pos := s.toSlice.pos ⟨7⟩ (by cases q <;> decide)
  let b : s.toSlice.Pos := s.toSlice.pos ⟨11⟩ (by cases q <;> decide)
  let c : s.toSlice.Pos := s.toSlice.pos ⟨39⟩ (by cases q <;> decide)
  let d : s.toSlice.Pos := s.toSlice.pos ⟨43⟩ (by cases q <;> decide)
  have hpre : NoMatchRange s "FAN0" 0 a.offset.byteIdx := by
    cases q <;> decide +kernel
  have hmid : NoMatchRange s "FAN0" b.offset.byteIdx c.offset.byteIdx := by
    cases q <;> decide +kernel
  have hsuf : NoMatchRange s "FAN0" d.offset.byteIdx s.utf8ByteSize := by
    cases q <;> decide +kernel
  have hm1 : s.toByteArray.extract a.offset.byteIdx b.offset.byteIdx = "FAN0".toByteArray := by
    cases q <;> decide +kernel
  have hm2 : s.toByteArray.extract c.offset.byteIdx d.offset.byteIdx = "FAN0".toByteArray := by
    cases q <;> decide +kernel
  have valid : IsValidSearchFrom "FAN0" s.toSlice.startPos
      [.rejected s.toSlice.startPos a, .matched a b,
       .rejected b c, .matched c d,
       .rejected d s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched (by cases q <;> decide)
    · intro x _ hx
      exact noMatchRange_sound s "FAN0" (by decide)
        0 a.offset.byteIdx hpre x (Nat.zero_le _)
        (by simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hx)
    · apply IsValidSearchFrom.matched
      · exact (ForwardStringSearcher.isLongestMatchAt_iff_extract
          (by decide)).mpr (by simpa using hm1)
      · apply IsValidSearchFrom.mismatched (by cases q <;> decide)
        · intro x hx hy
          exact noMatchRange_sound s "FAN0" (by decide)
            b.offset.byteIdx c.offset.byteIdx hmid x
            (by simpa [Slice.Pos.le_iff, Pos.Raw.le_iff] using hx)
            (by simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hy)
        · apply IsValidSearchFrom.matched
          · exact (ForwardStringSearcher.isLongestMatchAt_iff_extract
              (by decide)).mpr (by simpa using hm2)
          · apply IsValidSearchFrom.mismatched (by cases q <;> decide)
            · intro x hx hy
              exact noMatchRange_sound s "FAN0" (by decide)
                d.offset.byteIdx s.utf8ByteSize hsuf x
                (by simpa [Slice.Pos.le_iff, Pos.Raw.le_iff] using hx)
                (by simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hy)
            · exact .endPos
  change s.replace "FAN0" ("FAN" ++ toString side.val) = _
  rw [replace_of_certificate s "FAN0" ("FAN" ++ toString side.val) (by decide) _ valid]
  fin_cases side <;> cases q <;> decide +kernel

theorem no_bf0 (side : Fin 4) (q : Bool) (r : String) :
    (sideHeader side q).replace "BF0" r = sideHeader side q := by
  apply replace_of_noMatch _ _ _ (by decide)
  · fin_cases side <;> cases q <;> decide
  · fin_cases side <;> cases q <;> decide +kernel

/-- **The FAN header port of every side is the FUP handoff label.** -/
theorem fan_header_label (side : Fin 4) (q : Bool) :
    Tile.Construction.Passes.Fan.String.labelName side (.north (.lo q .header 3)) =
      if q then Tile.Construction.Passes.Fup.String.fanOdd side else
                  Tile.Construction.Passes.Fup.String.fanEven side := by
  simp only [Tile.Construction.Passes.Fan.String.labelName,
      Tile.Construction.Passes.Fan.String.sideSpell, spell_header, fan0_replace, no_bf0]
  fin_cases side <;> cases q <;> decide +kernel

end Tile.Construction.Passes.Fan.Links.HeaderLabel
namespace Tile.Construction.Passes.Fan.Links
open Tile.ATAM Tile.Geometry
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)
open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK
  SingletonRow translateMove indexedIncoming)
open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)
open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)
open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed serial_cons_iff serial_of_path
    path_glue path_flatMap
  head?_flatMap head?_append_of serial_append_of_seam seam_congr ne_nil_of_head? phi rawAt
  RLink check_last_link pos_zero stationOrigin_pos shift_place ofsAt_shift)
attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

/-! ## 2. Raw FAN links from the structural route certificates -/

/-- A positioned structural FAN tile. -/
abbrev FMove := PhysicalMove 3 Label

/-- A raw face match: `a` lies on face `e` of `b`, the two facing faces carry one label. -/
def FLink (a b : FMove) : Prop :=
  ∃ e : Direction 3, Position.translate e.step b.1 = a.1 ∧
    ∃ l, b.2 e = some l ∧ a.2 e.opposite = some l

/-- **A checked local step through the canonical index is a face match.** -/
theorem localStep_link {S : System 3 Label} {occ : Finset (Position 3)}
    {row : SingletonRow 3 Label}
    (h : LocalStepOK S (Tile.Checker.FiniteSingletonTrace.canonicalIndex S.tileSet) occ row) :
    FLink row.current row.next := by
  obtain ⟨hnbr, -, hrecv, -⟩ := h
  have hmem : row.next.2 ∈ indexedIncoming S
      (Tile.Checker.FiniteSingletonTrace.canonicalIndex S.tileSet) row.current.2 row.out := by
    rw [hrecv]; exact Finset.mem_singleton_self _
  unfold indexedIncoming at hmem
  cases ha : row.current.2 row.out with
  | none => rw [ha] at hmem; simp at hmem
  | some l =>
    rw [ha] at hmem
    dsimp only at hmem
    split_ifs at hmem with hs
    · rw [Tile.Checker.FiniteSingletonTrace.PortIndex.mem_lookup_iff _ S.tileSet
        (Tile.Checker.FiniteSingletonTrace.canonicalIndex_checkB S.tileSet)] at hmem
      refine ⟨row.out.opposite, ?_, l, hmem.2, ?_⟩
      · rw [← hnbr]
        simp only [nbr, Position.translate, Direction.step_opposite]
        abel
      · rw [Direction.opposite_opposite]; exact ha
    · simp at hmem

/-- A raw FAN chain starting at `x`. -/
def FCh : FMove → List FMove → Prop
  | _, [] => True
  | x, y :: l => FLink x y ∧ FCh y l

theorem routeOK_ch {S : System 3 Label} : ∀ {occ : Finset (Position 3)} {a : FMove}
    {rest : List FMove},
    RouteOK S (Tile.Checker.FiniteSingletonTrace.canonicalIndex S.tileSet) occ (a :: rest) →
      FCh a rest
  | _, _, [], _ => trivial
  | _, _, _ :: _, h => by
    obtain ⟨⟨out, hs⟩, hr⟩ := h
    exact ⟨localStep_link hs, routeOK_ch hr⟩

theorem routeOK_link {S : System 3 Label} : ∀ {occ : Finset (Position 3)} {l : List FMove},
    RouteOK S (Tile.Checker.FiniteSingletonTrace.canonicalIndex S.tileSet) occ l →
      ∀ (i : Nat) (h : i + 1 < l.length), FLink (l[i]'(by omega)) (l[i+1]'h)
  | _, [], _, _, h => absurd h (by simp)
  | _, [_], _, _, h => absurd h (by simp)
  | _, _ :: _ :: _, hr, i, h => by
    obtain ⟨⟨out, hs⟩, hr'⟩ := hr
    cases i with
    | zero => exact localStep_link hs
    | succ i =>
      have := routeOK_link hr' i (by simp at h ⊢; omega)
      simpa using this

theorem flink_translate (v : Position 3) {a b : FMove} (h : FLink a b) :
    FLink (translateMove v a) (translateMove v b) := by
  obtain ⟨e, hpos, l, hb, ha⟩ := h
  refine ⟨e, ?_, l, hb, ha⟩
  show Position.translate e.step (Position.translate v b.1) = Position.translate v a.1
  rw [← hpos]
  simp only [Position.translate]
  abel

theorem fch_translate (v : Position 3) : ∀ {x : FMove} {l : List FMove}, FCh x l →
    FCh (translateMove v x) (l.map (translateMove v))
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨flink_translate v h.1, fch_translate v h.2⟩

/-! ## 3. Placed FAN tiles -/

/-- A raw FAN move placed by a native frame, spelled for side `side`. -/
def phiF (side : Fin 4) (f : NativeFrame) (m : FMove) : Move :=
  (f.place m.1, fanTile side m.2)

theorem sLink_phiF {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fan.String.outerFrame side)
    {a b : FMove} (h : FLink a b) : SLink (phiF side f a) (phiF side f b) := by
  obtain ⟨e, hpos, l, hb, ha⟩ := h
  have hlink := Tile.Construction.Intake.DeliveryLinks.frame_sLink f a.1 b.1
    (GlueLift.liftTile (Tile.Construction.Passes.Fan.String.labelName side) a.2)
    (GlueLift.liftTile (Tile.Construction.Passes.Fan.String.labelName side) b.2) e hpos
        (Tile.Construction.Passes.Fan.String.labelName side l)
    (by simp [GlueLift.liftTile_apply, hb]) (by simp [GlueLift.liftTile_apply, ha])
  unfold phiF fanTile
  rw [← hf]
  exact hlink

theorem ch_phiF {side : Fin 4} {f : NativeFrame} (hf : f.turn =
    Tile.Construction.Passes.Fan.String.outerFrame side) :
    ∀ {x : FMove} {l : List FMove}, FCh x l → Ch (phiF side f x) (l.map (phiF side f))
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨sLink_phiF hf h.1, ch_phiF hf h.2⟩

theorem serial_of_fch {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fan.String.outerFrame side)
    {x : FMove} {l : List FMove} (h : FCh x l) : Serial ((x :: l).map (phiF side f)) := by
  rw [List.map_cons, serial_cons_iff]
  exact ch_phiF hf h

theorem path_of_route {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fan.String.outerFrame side)
    {S : System 3 Label} {occ : Finset (Position 3)} {l : List FMove} {y : FMove} (v : Position 3)
    (h : RouteOK S (Tile.Checker.FiniteSingletonTrace.canonicalIndex S.tileSet) occ (l ++ [y])) :
    PathTo ((l.map (translateMove v)).map (phiF side f)) (phiF side f (translateMove v y)) := by
  cases l with
  | nil => trivial
  | cons a t =>
    have hc := ch_phiF hf (fch_translate v (routeOK_ch h))
    simpa [PathTo, List.map_append] using hc

theorem translateMove_zero (m : FMove) : translateMove 0 m = m := by
  apply Prod.ext
  · show Position.translate 0 m.1 = m.1
    simp [Position.translate]
  · rfl

/-! ## 4. FAN pieces of a root -/

/-- The reference system of the structural FAN stock. -/
abbrev refS : System 3 Label := Tile.Construction.Passes.Fan.J.refFanS

theorem refS_stock : refS.tileSet =
    Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily.stock :=
  Tile.Construction.Passes.Fan.J.refFanS_tileSet

theorem refS_pos : ∀ g, 0 < refS.glue.strength g := Tile.Construction.Passes.Fan.J.refFanS_pos

section Root

variable (root : Root)

theorem fanFrame_turn : root.fanFrame.turn = Tile.Construction.Passes.Fan.String.outerFrame
    root.side := by
  rw [show root.fanFrame.turn = root.frame.turn from rfl, root.frame_eq,
    Tile.Construction.Passes.Fup.Links.cbpFrameIndex_eq_outerFrame]
  rfl

theorem fanWord_length_pos : 0 < root.fanWord.bits.length := by
  simp [Root.fanWord, Root.rawPhaseWord]

theorem fanStateAt_zero : root.fanStateAt 0 = .header := rfl

theorem fanStateAt_succ (c : ℕ) (hc : c < root.fanWord.bits.length) :
    root.fanStateAt (c + 1) =
      Tile.Construction.Passes.Fan.StructuralMachine.nextState (root.fanStateAt c)
          (root.fanWord.bits[c]'hc) := by
  unfold Root.fanStateAt
  rw [List.take_succ, List.getElem?_eq_getElem hc, Option.toList_some,
    Tile.Construction.Passes.Fan.StructuralWord.fanRun_append]
  rfl

theorem fanFinal_eq : root.fanFinalState = root.fanStateAt root.fanWord.bits.length := by
  unfold Root.fanFinalState Root.fanStateAt
  rw [List.take_length]

/-! ### Stations -/

theorem fanStation_placed (c : Fin root.fanWord.bits.length) :
    placed (.fanStation root c) =
      ((Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity (root.fanStateAt c.val)
          (root.fanWord.bits[c.val]'c.isLt)).map (translateMove (pos (32 * (c.val : ℤ)) 0 0))).map
        (phiF root.side root.fanFrame) := by
  rw [← stationOrigin_pos (D := Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity) rfl
      c.isLt]
  simp only [placed, SourcePiece.moves, SourcePiece.frame, List.map_map]
  rfl

/-- The finality flag of FAN column `c`. -/
private abbrev fanLast (c : ℕ) : Bool := decide (c + 1 = root.fanWord.bits.length)

theorem fanStation_path (live : root.fanFinalState = .done) (c : Fin root.fanWord.bits.length) :
    PathTo (placed (.fanStation root c))
      (phiF root.side root.fanFrame (translateMove (pos (32 * (c.val : ℤ)) 0 0)
        ((Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity).exit (root.fanStateAt c.val)
          (root.fanWord.bits[c.val]'c.isLt)
          (decide (c.val + 1 = root.fanWord.bits.length))))) := by
  rw [fanStation_placed]
  have hlive : fanLast root c.val = true →
      (Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity).live (root.fanStateAt c.val)
        (root.fanWord.bits[c.val]'c.isLt) = true := by
    intro hf
    have hc : c.val + 1 = root.fanWord.bits.length := by simpa [fanLast] using hf
    apply decide_eq_true
    show Tile.Construction.Passes.Fan.StructuralMachine.nextState _ _ = _
    rw [← fanStateAt_succ root c.val c.isLt, hc, ← fanFinal_eq, live]
  exact path_of_route (fanFrame_turn root) _
    (Tile.Construction.Passes.Fan.DriverRoute.fan_obligations_route refS refS_stock refS_pos
        root.fanParity
      _ _ _ hlive)

theorem fanStation_head (c : Fin root.fanWord.bits.length) :
    (placed (.fanStation root c)).head? =
      some (phiF root.side root.fanFrame (translateMove (pos (32 * (c.val : ℤ)) 0 0)
        (pos (-1) 1 1, Tile.Construction.Passes.Fan.StructuralReader.readerTile root.fanParity
            (root.fanStateAt c.val)
          false .lu))) := by
  rw [fanStation_placed, List.head?_map, List.head?_map]
  have h : (Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity (root.fanStateAt c.val)
      (root.fanWord.bits[c.val]'c.isLt)).head? =
      some (pos (-1) 1 1, Tile.Construction.Passes.Fan.StructuralReader.readerTile root.fanParity
          (root.fanStateAt c.val)
        false .lu) :=
    Tile.Construction.Passes.Fan.Driver.template_head _ _ _
  rw [h]
  rfl

/-- The FAN station row: columns `0, …, L-1`. -/
def fanStations : List Move :=
  (List.finRange root.fanWord.bits.length).flatMap fun c => placed (.fanStation root c)

theorem fanStations_path (live : root.fanFinalState = .done) :
    PathTo (fanStations root)
      (phiF root.side root.fanFrame (translateMove
        (pos (32 * ((root.fanWord.bits.length - 1 : ℕ) : ℤ)) 0 0)
        (pos 31 2 0, Tile.Construction.Passes.Fan.Driver.resetHeadTile root.fanParity))) := by
  have hL := fanWord_length_pos root
  have h := path_flatMap hL (fun c => placed (.fanStation root c))
    (fun c => phiF root.side root.fanFrame (translateMove (pos (32 * (c.val : ℤ)) 0 0)
        ((Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity).exit (root.fanStateAt c.val)
          (root.fanWord.bits[c.val]'c.isLt)
          (decide (c.val + 1 = root.fanWord.bits.length)))))
    (fun c => fanStation_path root live c)
    (fun c d hcd => by
      rw [fanStation_head]
      have hne : ¬ (c.val + 1 = root.fanWord.bits.length) := by
        have := d.isLt
        omega
      rw [decide_eq_false hne]
      have hst : root.fanStateAt d.val = Tile.Construction.Passes.Fan.StructuralMachine.nextState
          (root.fanStateAt c.val)
          (root.fanWord.bits[c.val]'c.isLt) := by
        rw [hcd]; exact fanStateAt_succ root c.val c.isLt
      rw [hst]
      refine congrArg (fun m => some (phiF root.side root.fanFrame m)) ?_
      apply Prod.ext
      · funext a
        fin_cases a <;> simp [translateMove, Tile.Construction.Passes.Fan.Driver.fanDriver, pos,
          Position.translate_apply, hcd] <;> ring
      · rfl)
  simp only [fanStations]
  simp only at h
  have hfin : decide (root.fanWord.bits.length - 1 + 1 = root.fanWord.bits.length) = true := by
    simp only [decide_eq_true_eq]; omega
  rw [hfin] at h
  simpa [Tile.Construction.Passes.Fan.Driver.fanDriver] using h

/-! ### The reset: tail, tail fork, segments -/

theorem tail_piece_shift (p : Parity) (x : Int) :
    Tile.Construction.Passes.Fan.Route.tailPiece p x =
      (Tile.Construction.Passes.Fan.Route.tailPiece p 31).map (translateMove (pos (x-31) 0 0)) := by
  apply List.ext_getElem
  · simp [Tile.Construction.Passes.Fan.Route.tailPiece,
      Tile.Construction.Passes.Fan.Route.serialPiece,
      Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_length]
  · intro i hi hj
    have hbase : i < (Tile.Construction.Passes.Fan.Route.tailPoints 31).length := by
      simpa [Tile.Construction.Passes.Fan.Route.tailPiece,
          Tile.Construction.Passes.Fan.Route.serialPiece,
        Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_length] using hi
    have hx : (31 : Int) + (x-31) = x := by omega
    have hpoints := Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_shiftX 31 (x-31)
    rw [hx] at hpoints
    have hpoint : Tile.Construction.Passes.Fan.Route.point
        (Tile.Construction.Passes.Fan.Route.tailPoints x) ⟨i, by
        simpa only [Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_length x] using
            hbase⟩ =
        Tile.Construction.Passes.Fan.StructuralTranslate.shiftX (x-31)
          (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.tailPoints
              31) ⟨i, hbase⟩) := by
      simp [Tile.Construction.Passes.Fan.Route.point, hpoints]
    simp only [Tile.Construction.Passes.Fan.Route.tailPiece,
        Tile.Construction.Passes.Fan.Route.serialPiece, List.getElem_map,
      List.getElem_finRange]
    simp only [translateMove, Prod.mk.injEq]
    constructor
    · simp [hpoint, Tile.Construction.Passes.Fan.StructuralTranslate.shiftX, Position.translate,
        pos]
      omega
    · exact Tile.Construction.Passes.Fan.StructuralTranslate.tailTile_eq p x ⟨i, by
        simpa only [Tile.Construction.Passes.Fan.StructuralTranslate.tailPoints_length x] using
            hbase⟩

theorem map_flatMap' {α β : Type} (g : ℕ → List α) (φ : α → β) :
    ∀ l : List ℕ, (l.flatMap g).map φ = l.flatMap fun i => (g i).map φ
  | [] => rfl
  | i :: l => by
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, map_flatMap' g φ l]

theorem range_succ_reverse (m : ℕ) :
    (List.range (m + 1)).reverse = m :: (List.range m).reverse := by
  rw [List.range_succ, List.reverse_append]
  rfl

/-- The FAN reset of a root, unfolded. -/
theorem fanReset_placed (live : root.fanFinalState = .done) :
    placed (.fanReset root live) =
      ((Tile.Construction.Passes.Fan.Route.tailPiece root.fanParity
            (32 * ((root.fanWord.bits.length - 1 : ℕ) : ℤ) + 31) ++
          [(pos (32 * ((root.fanWord.bits.length - 1 : ℕ) : ℤ) + 31) 8 5,
            Tile.Construction.Passes.Fan.Route.tailForkTile root.fanParity)]).map
          (phiF root.side root.fanFrame)) ++
        (List.range root.fanWord.bits.length).reverse.flatMap fun i =>
          (Tile.Construction.Passes.Fan.Route.segmentPiece root.fanParity
            (decide (i + 1 = root.fanWord.bits.length)) (i + 1)).map
            (phiF root.side root.fanFrame) := by
  simp only [placed, SourcePiece.moves, SourcePiece.frame,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset, List.map_map, List.map_append,
        map_flatMap']
  rfl

theorem lowerMoveNat_zero (p : Parity) :
    Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat p 0 =
      (pos 31 8 4, Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
        (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex)) := by
  rw [Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat_eq p 0
    Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex.isLt]
  rfl

/-- The first lower cell of a segment normal form. -/
theorem segment_one_head (p : Parity) (first : Bool) :
    ∃ t, (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1).head? = some (pos 31 8 4, t) ∧
      (first = false → t zp = some (.route p (.lowerStart false))) ∧
      (first = true → t = Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
        (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex)) := by
  cases first
  · refine ⟨Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
      (.lowerMiddle Tile.Construction.Passes.Fan.MiddleForkLowerFibre.middleFirstIndex), ?_,
      fun _ => Tile.Construction.Passes.Fan.MiddleForkLowerFibre.middleFirst_receiver p, fun h => by
          cases h⟩
    rw [Tile.Construction.Passes.Fan.MiddleSegmentIdentity.middle_segment_one_eq_route,
      Tile.Construction.Passes.Fan.MiddleSegmentFirst.base_middle_first]
    rfl
  · refine ⟨Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p
      (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex), ?_,
          (fun h => by cases h),
      fun _ => rfl⟩
    rw [Tile.Construction.Passes.Fan.MiddleSegmentIdentity.first_segment_one_eq_tail,
        List.head?_cons,
      lowerMoveNat_zero]

theorem segment_one_last (p : Parity) (first : Bool) :
    (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1).getLast? =
      some (pos (-1) 8 5, Tile.Construction.Passes.Fan.Route.middleForkTile p) := by
  have h : Tile.Construction.Passes.Fan.Route.routeColumn 1 - 32 = -1 := by decide
  simp only [Tile.Construction.Passes.Fan.Route.segmentPiece, h, List.getLast?_append,
      List.getLast?_singleton,
    Option.some_or]

/-- Transport a structural route along its list identity before exposing its first link. -/
private theorem routeOK_ch_of_eq {S : System 3 Label} {occ : Finset (Position 3)}
    {l : List FMove} {x : FMove} {rest : List FMove}
    (h : RouteOK S (Tile.Checker.FiniteSingletonTrace.canonicalIndex S.tileSet) occ l)
    (he : l=x::rest) : FCh x rest := by
  subst l
  exact routeOK_ch h

private theorem fch_cons {x y : FMove} {rest : List FMove}
    (hxy : FLink x y) (hrest : FCh y rest) : FCh x (y::rest) := ⟨hxy,hrest⟩

attribute [local irreducible] FCh

/-- Every segment normal form is a serial chain. -/
private theorem segment_one_fch_of (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily.stock)
    (hpos : ∀ g,0<S.glue.strength g) (p : Parity) (first : Bool) :
    ∃ x rest, Tile.Construction.Passes.Fan.Route.segmentPiece p first
        1 = x :: rest ∧ FCh x rest := by
  cases first
  · have h := Tile.Construction.Passes.Fan.MiddleSegmentIdentity.middle_segment_route_ok S hstock
      hpos
      p 1
    have hb := Tile.Construction.Passes.Fan.MiddleSegmentFirst.base_middle_first p
    rw [← Tile.Construction.Passes.Fan.MiddleSegmentIdentity.middle_segment_one_eq_route] at hb
    cases hs : Tile.Construction.Passes.Fan.Route.segmentPiece p false 1 with
    | nil => rw [hs] at hb; simp at hb
    | cons x rest =>
      exact ⟨x, rest, rfl, routeOK_ch_of_eq h hs⟩
  · have hlw := Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute_ok S hstock hpos p
    have hstep := Tile.Construction.Passes.Fan.ReleaseLowerHandoff.lowerFirst_localStep S hstock
        hpos p
    obtain ⟨rest, hrest⟩ := Tile.Construction.Passes.Fan.LowerWestConsumer.lowerWestPrefix_first p
    have hroute : Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute p =
        Tile.Construction.Passes.Fan.ReleaseLowerHandoff.lowerSecond p ::
          (rest ++ [Tile.Construction.Passes.Fan.WestForkJoint.middleMove p]) := by
      have hh := (Tile.Construction.Passes.Fan.LowerWestConsumer.lowerWestPrefix_exit p).symm
      rw [hrest,List.cons_append] at hh
      exact hh
    refine ⟨Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat p 0,
        Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute p,
      Tile.Construction.Passes.Fan.MiddleSegmentIdentity.first_segment_one_eq_tail p, ?_⟩
    rw [hroute]
    apply fch_cons
    · rw [lowerMoveNat_zero]
      exact localStep_link hstep
    · exact routeOK_ch_of_eq hlw hroute


/-- The reference-system instance of the abstract structural route proof. -/
theorem segment_one_fch (p : Parity) (first : Bool) :
    ∃ x rest, Tile.Construction.Passes.Fan.Route.segmentPiece p first 1=x::rest ∧ FCh x rest :=
  segment_one_fch_of refS refS_stock refS_pos p first

/-- Middle fork `(-1,8,5)` to the next lower cell `(-1,8,4)`. -/
theorem fork_lower_link (p : Parity) (t : PhysicalTile 3 Label)
    (ht : t zp = some (.route p (.lowerStart false))) :
    FLink (pos (-1) 8 5, Tile.Construction.Passes.Fan.Route.middleForkTile p)
        (pos (-1) 8 4, t) := by
  refine ⟨zp, ?_, _, ht, ?_⟩
  · show Position.translate zp.step (pos (-1) 8 4) = pos (-1) 8 5
    decide
  · show Tile.Construction.Passes.Fan.Route.middleForkTile p zm = _
    rfl

/-- The last middle fork to the first head cell
(`Tile.Construction.Passes.Fan.MiddleForkStep.middle_localStep`). -/
theorem fork_head_link (p : Parity) :
    FLink (pos (-1) 8 5, Tile.Construction.Passes.Fan.Route.middleForkTile p)
      (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p 0) :=
  localStep_link (Tile.Construction.Passes.Fan.MiddleForkStep.middle_localStep refS refS_stock
      refS_pos p)

/-- The translated segment `j` of a root's reset. -/
def segP (p : Parity) (L j : ℕ) (side : Fin 4) (f : NativeFrame) : List Move :=
  (Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (j = L)) j).map (phiF side f)

theorem segP_eq (p : Parity) (L j : ℕ) (side : Fin 4) (f : NativeFrame) :
    segP p L j side f =
      ((Tile.Construction.Passes.Fan.Route.segmentPiece p (decide (j = L)) 1).map
        (translateMove (pos (Tile.Construction.Passes.Fan.Route.routeColumn j - 31) 0 0))).map
            (phiF side f) := by
  unfold segP
  rw [Tile.Construction.Passes.Fan.SegmentTranslation.segment_piece_shift]

theorem segP_serial {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fan.String.outerFrame side)
    (p : Parity) (L j : ℕ) : Serial (segP p L j side f) := by
  rw [segP_eq]
  obtain ⟨x, rest, hx, hch⟩ := segment_one_fch p (decide (j = L))
  rw [hx, List.map_cons]
  exact serial_of_fch hf (fch_translate _ hch)

theorem segP_last (p : Parity) (L j : ℕ) (side : Fin 4) (f : NativeFrame) :
    (segP p L j side f).getLast? =
      some (phiF side f (translateMove (pos (Tile.Construction.Passes.Fan.Route.routeColumn j - 31)
          0 0)
        (pos (-1) 8 5, Tile.Construction.Passes.Fan.Route.middleForkTile p))) := by
  rw [segP_eq, List.getLast?_map, List.getLast?_map, segment_one_last]
  rfl

theorem segP_ne_nil (p : Parity) (L j : ℕ) (side : Fin 4) (f : NativeFrame) :
    segP p L j side f ≠ [] := by
  intro h
  have := segP_last p L j side f
  rw [h] at this
  simp at this

/-- The reset's segments `j = m, m-1, …, 1` (`m ≤ L`). -/
def segsP (p : Parity) (L m : ℕ) (side : Fin 4) (f : NativeFrame) : List Move :=
  (List.range m).reverse.flatMap fun i => segP p L (i + 1) side f

theorem segsP_succ (p : Parity) (L m : ℕ) (side : Fin 4) (f : NativeFrame) :
    segsP p L (m + 1) side f = segP p L (m + 1) side f ++ segsP p L m side f := by
  unfold segsP
  rw [range_succ_reverse, List.flatMap_cons]

theorem segsP_props {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fan.String.outerFrame side)
    (p : Parity) (L : ℕ) : ∀ m, 1 ≤ m → m ≤ L →
      Serial (segsP p L m side f) ∧
      (segsP p L m side f).head? = (segP p L m side f).head? ∧
      (segsP p L m side f).getLast? =
        some (phiF side f (pos (-1) 8 5, Tile.Construction.Passes.Fan.Route.middleForkTile p))
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => by
    have hs : segsP p L 1 side f = segP p L 1 side f := by
      rw [segsP_succ]; simp [segsP]
    rw [hs, segP_last]
    refine ⟨segP_serial hf p L 1, rfl, ?_⟩
    have hz : pos (Tile.Construction.Passes.Fan.Route.routeColumn 1 - 31) 0 0 =
        (0 : Position 3) := by
      funext a; fin_cases a <;> decide
    rw [hz, translateMove_zero]
  | m + 2, _, hm => by
    obtain ⟨hser, hhead, hlast⟩ := segsP_props hf p L (m + 1) (by omega) (by omega)
    rw [segsP_succ]
    obtain ⟨t, ht, htz, -⟩ := segment_one_head p false
    have hdec : decide (m + 1 = L) = false := by
      simp only [decide_eq_false_iff_not]; omega
    have hhead' : (segsP p L (m + 1) side f).head? =
        some (phiF side f (translateMove (pos (Tile.Construction.Passes.Fan.Route.routeColumn
            (m + 1) - 31) 0 0)
          (pos 31 8 4, t))) := by
      rw [hhead, segP_eq, hdec, List.head?_map, List.head?_map, ht]
      rfl
    refine ⟨serial_append_of_seam (segP_serial hf p L (m + 2)) hser ?_, ?_, ?_⟩
    · intro a b ha hb
      rw [segP_last] at ha
      rw [hhead'] at hb
      simp only [Option.some.injEq] at ha hb
      subst ha hb
      apply sLink_phiF hf
      have hl := flink_translate (pos (Tile.Construction.Passes.Fan.Route.routeColumn (m + 2) - 31)
          0 0)
        (fork_lower_link p t (htz rfl))
      convert hl using 1
      apply Prod.ext
      · funext a
        fin_cases a <;> simp [translateMove, Tile.Construction.Passes.Fan.Route.routeColumn, pos,
          Position.translate_apply] <;> ring
      · rfl
    · obtain ⟨y, hy⟩ : ∃ y, (segP p L (m + 2) side f).head? = some y := by
        cases h : segP p L (m + 2) side f with
        | nil => exact absurd h (segP_ne_nil _ _ _ _ _)
        | cons y _ => exact ⟨y, rfl⟩
      rw [hy]; exact head?_append_of hy
    · rw [List.getLast?_append, hlast]
      rfl

theorem reset_tail_eq (p : Parity) (L : ℕ) :
    Tile.Construction.Passes.Fan.Route.tailPiece p (32 * ((L - 1 : ℕ) : ℤ) + 31) ++
        [(pos (32 * ((L - 1 : ℕ) : ℤ) + 31) 8 5, Tile.Construction.Passes.Fan.Route.tailForkTile
            p)] =
      (Tile.Construction.Passes.Fan.Route.tailPiece p 31 ++
          [(pos 31 8 5, Tile.Construction.Passes.Fan.Route.tailForkTile p)]).map
        (translateMove (pos (32 * ((L - 1 : ℕ) : ℤ)) 0 0)) := by
  rw [tail_piece_shift p (32 * ((L - 1 : ℕ) : ℤ) + 31), List.map_append]
  have h : 32 * ((L - 1 : ℕ) : ℤ) + 31 - 31 = 32 * ((L - 1 : ℕ) : ℤ) := by ring
  rw [h]
  congr 1
  simp only [List.map_cons, List.map_nil, translateMove, List.cons.injEq, Prod.mk.injEq, and_true]
  funext a; fin_cases a <;> simp [pos, Position.translate_apply] <;> ring

/-! ### The head and the gate -/

theorem fanHead_placed (live : root.fanFinalState = .done) :
    placed (.fanHead root live) =
      ((List.finRange (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length).map
        (Tile.Construction.Passes.Fan.HeadSegments.headMove root.fanParity)).map
        (phiF root.side root.fanFrame) := by
  simp only [placed, SourcePiece.moves, SourcePiece.frame,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead, List.map_map]
  rfl

theorem headMoveNat_get (p : Parity) (k : ℕ) (hk : k <
    (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length)
    (h : k < ((List.finRange (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length).map
      (Tile.Construction.Passes.Fan.HeadSegments.headMove p)).length) :
    ((List.finRange (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length).map
      (Tile.Construction.Passes.Fan.HeadSegments.headMove p))[k]'h =
      Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p k := by
  rw [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat_eq p k hk, List.getElem_map,
      List.getElem_finRange]
  rfl

theorem serial_map_of {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fan.String.outerFrame side)
    {l : List FMove} (h : ∀ (i : ℕ) (hi : i + 1 < l.length), FLink (l[i]'(by omega)) (l[i+1]'hi)) :
    Serial (l.map (phiF side f)) := by
  intro i hi
  simp only [List.getElem_map]
  exact sLink_phiF hf (h i (by simpa using hi))

theorem range_link {S : System 3 Label} {occ : Finset (Position 3)} (p : Parity) (lo n : ℕ)
    (h : RouteOK S (Tile.Checker.FiniteSingletonTrace.canonicalIndex S.tileSet) occ
      ((List.range' lo n).map (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p)))
    (k : ℕ) (hlo : lo ≤ k) (hk : k + 1 < lo + n) :
    FLink (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p k)
      (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p (k + 1)) := by
  have := routeOK_link h (k - lo) (by simp; omega)
  simp only [List.getElem_map, List.getElem_range'] at this
  convert this using 2 <;> omega

theorem headMove_fst (p : Parity) (i : Fin (Tile.Construction.Passes.Fan.Route.headPoints
    (-1)).length) :
    (Tile.Construction.Passes.Fan.HeadSegments.headMove p i).1 =
      pos (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.headPoints
          (-1)) i).1
        (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.headPoints
            (-1)) i).2.1
        (Tile.Construction.Passes.Fan.Route.point (Tile.Construction.Passes.Fan.Route.headPoints
            (-1)) i).2.2 := rfl

/-- A continuing head fork links to the next head cell (bays `0` and `1`). -/
theorem continuing_link (p : Parity) (k : Fin 2) :
    FLink (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p
        (Tile.Construction.Passes.Fan.HeadBays.bayForkNat
        (Tile.Construction.Passes.Fan.HeadBays.continuingBay k)))
      (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p
          (Tile.Construction.Passes.Fan.HeadBays.bayForkNat
        (Tile.Construction.Passes.Fan.HeadBays.continuingBay k) + 1)) := by
  obtain ⟨hzm, hzp⟩ := Tile.Construction.Passes.Fan.HeadBays.continuing_faces p k
  rw [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat_eq p
      (Tile.Construction.Passes.Fan.HeadBays.bayForkNat
          (Tile.Construction.Passes.Fan.HeadBays.continuingBay k) + 1)
      (Tile.Construction.Passes.Fan.HeadBays.continuing_next_lt k),
    Tile.Construction.Passes.Fan.HeadRanges.headMoveNat_eq p _
        (Tile.Construction.Passes.Fan.HeadBays.bayForkNat_lt _)]
  refine ⟨zp, ?_, _, hzp, hzm⟩
  have h1 := (Tile.Construction.Passes.Fan.HeadBays.bay_source_point
      (Tile.Construction.Passes.Fan.HeadBays.continuingBay k)).1
  have h2 := Tile.Construction.Passes.Fan.HeadBays.continuing_source_point k
  change Position.translate zp.step
      (Tile.Construction.Passes.Fan.HeadSegments.headMove p
          (Tile.Construction.Passes.Fan.HeadBays.bayNextIndex k)).1 =
    (Tile.Construction.Passes.Fan.HeadSegments.headMove p
      (Tile.Construction.Passes.Fan.HeadBays.bayForkIndex
          (Tile.Construction.Passes.Fan.HeadBays.continuingBay k))).1
  rw [headMove_fst, headMove_fst, h1, h2]
  fin_cases k <;> decide

/-- **Consecutive head cells link** up to the terminal fork (index `135`). -/
theorem head_link (p : Parity) (k : ℕ) (hk : k + 1 < 136) :
    FLink (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p k)
      (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p (k + 1)) := by
  rcases Nat.lt_or_ge k 49 with h49 | h49
  · exact range_link p 0 50 (Tile.Construction.Passes.Fan.HeadRanges.headA_route refS refS_stock
      refS_pos p) k
      (by omega) (by omega)
  rcases Nat.eq_or_lt_of_le h49 with rfl | h49
  · exact continuing_link p 0
  rcases Nat.lt_or_ge k 92 with h92 | h92
  · exact range_link p 50 43 (Tile.Construction.Passes.Fan.HeadRanges.headB_route refS refS_stock
      refS_pos p) k
      (by omega) (by omega)
  rcases Nat.eq_or_lt_of_le h92 with rfl | h92
  · exact continuing_link p 1
  · exact range_link p 93 43 (Tile.Construction.Passes.Fan.HeadRanges.headC_route refS refS_stock
      refS_pos p) k
      (by omega) (by omega)

theorem bayForkNat_le (bay : Bay) : Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay ≤ 135 := by
  fin_cases bay <;> decide

/-- The head through the fork of `bay` is serial. -/
theorem headTake_serial (live : root.fanFinalState = .done) (bay : Bay) :
    Serial ((placed (.fanHead root live)).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat
        bay + 1)) := by
  rw [fanHead_placed, ← List.map_take]
  apply serial_map_of (fanFrame_turn root)
  intro i hi
  have hb := bayForkNat_le bay
  have hlt := Tile.Construction.Passes.Fan.HeadBays.bayForkNat_lt bay
  simp only [List.length_take, List.length_map, List.length_finRange] at hi
  rw [List.getElem_take, List.getElem_take,
    headMoveNat_get root.fanParity i (by omega), headMoveNat_get root.fanParity (i + 1) (by omega)]
  exact head_link root.fanParity i (by omega)

theorem headTake_head (live : root.fanFinalState = .done) (bay : Bay) :
    ((placed (.fanHead root live)).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay +
        1)).head? =
      some (phiF root.side root.fanFrame (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat
          root.fanParity 0)) := by
  have h0 : 0 < (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length := by
    have := Tile.Construction.Passes.Fan.HeadBays.bayForkNat_lt bay; omega
  rw [List.head?_take, if_neg (Nat.add_one_ne_zero _), fanHead_placed, List.head?_map,
    List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa using h0),
    headMoveNat_get root.fanParity 0 h0]
  rfl

/-- The fork of bay `k` links to its gate. -/
theorem gate_link (p : Parity) (k : Bay) :
    FLink (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat p
        (Tile.Construction.Passes.Fan.HeadBays.bayForkNat k))
      (pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ k),
          Tile.Construction.Passes.Fan.Core.gateTile p k) := by
  rw [Tile.Construction.Passes.Fan.HeadRanges.headMoveNat_eq p _
      (Tile.Construction.Passes.Fan.HeadBays.bayForkNat_lt k)]
  refine ⟨zm, ?_, .gateWire p k, Tile.Construction.Passes.Fan.HeadBays.bay_gate_receiver p k,
    Tile.Construction.Passes.Fan.HeadBays.bay_gate_face p k⟩
  have h1 := (Tile.Construction.Passes.Fan.HeadBays.bay_source_point k).1
  change Position.translate zm.step (pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ k)) =
    (Tile.Construction.Passes.Fan.HeadSegments.headMove p
        (Tile.Construction.Passes.Fan.HeadBays.bayForkIndex k)).1
  rw [headMove_fst, h1]
  fin_cases k <;> decide

theorem take_getLast (live : root.fanFinalState = .done) (bay : Bay) :
    ((placed (.fanHead root live)).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay +
        1)).getLast? =
      some (phiF root.side root.fanFrame
        (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat root.fanParity
          (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay))) := by
  have hlt := Tile.Construction.Passes.Fan.HeadBays.bayForkNat_lt bay
  rw [fanHead_placed, ← List.map_take, List.getLast?_map, List.take_succ,
    List.getElem?_eq_getElem (by simpa using hlt), Option.toList_some, List.getLast?_append,
    List.getLast?_singleton, Option.some_or, Option.map_some,
    headMoveNat_get root.fanParity _ hlt]

/-! ## 5. The FAN trunk -/

/-- **The FAN moves of a live root through the gate of `bay`, in source order.** -/
def fanTrunk (live : root.fanFinalState = .done) (bay : Bay) : List Move :=
  fanStations root ++ placed (.fanReset root live) ++
    (placed (.fanHead root live)).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay + 1) ++
    placed (.fanGate root live bay)

/-- **Item E**: the FAN trunk through any gate is one serial chain. -/
theorem fan_serial (live : root.fanFinalState = .done) (bay : Bay) :
    Serial (fanTrunk root live bay) := by
  have hf := fanFrame_turn root
  have hL := fanWord_length_pos root
  obtain ⟨hsegS, hsegH, hsegL⟩ := segsP_props hf root.fanParity root.fanWord.bits.length
    root.fanWord.bits.length (by omega) le_rfl
  have hsegs : ((List.range root.fanWord.bits.length).reverse.flatMap fun i =>
      (Tile.Construction.Passes.Fan.Route.segmentPiece root.fanParity
        (decide (i + 1 = root.fanWord.bits.length)) (i + 1)).map
        (phiF root.side root.fanFrame)) =
      segsP root.fanParity root.fanWord.bits.length root.fanWord.bits.length root.side
        root.fanFrame := rfl
  have htail := Tile.Construction.Passes.Fan.ReleaseTailFork.tailPiece_fork_lower_route refS
      refS_stock refS_pos
    root.fanParity
  have htail' : RouteOK refS (Tile.Checker.FiniteSingletonTrace.canonicalIndex refS.tileSet)
      {pos 31 8 6, pos 31 1 0}
      ((Tile.Construction.Passes.Fan.Route.tailPiece root.fanParity 31 ++
          [(pos 31 8 5, Tile.Construction.Passes.Fan.Route.tailForkTile root.fanParity)]) ++
        [(pos 31 8 4, Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile root.fanParity
          (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex))]) := by
    simpa only [List.append_assoc, List.singleton_append] using htail
  have hpathT := path_of_route (side := root.side) hf
    (pos (32 * ((root.fanWord.bits.length - 1 : ℕ) : ℤ)) 0 0) htail'
  obtain ⟨t0, ht0, -, ht0e⟩ := segment_one_head root.fanParity true
  have hw : pos (Tile.Construction.Passes.Fan.Route.routeColumn root.fanWord.bits.length - 31) 0 0 =
      pos (32 * ((root.fanWord.bits.length - 1 : ℕ) : ℤ)) 0 0 := by
    apply congrArg (fun z : Int => pos z 0 0)
    have hcalc : ∀ L : Nat, 0<L → Tile.Construction.Passes.Fan.Route.routeColumn L-31=
        32*((L-1 : Nat) : Int) := by
      intro L hL
      simp only [Tile.Construction.Passes.Fan.Route.routeColumn]
      omega
    exact hcalc _ hL
  have hsegHead : (segsP root.fanParity root.fanWord.bits.length root.fanWord.bits.length
      root.side root.fanFrame).head? =
      some (phiF root.side root.fanFrame
        (translateMove (pos (32 * ((root.fanWord.bits.length - 1 : ℕ) : ℤ)) 0 0)
          (pos 31 8 4, Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile root.fanParity
            (.lowerFirst Tile.Construction.Passes.Fan.ReleaseForkBranch.lowerFirstIndex)))) := by
    rw [hsegH, segP_eq, decide_eq_true (rfl : root.fanWord.bits.length = root.fanWord.bits.length),
        List.head?_map,
      List.head?_map, ht0, ht0e rfl, hw]
    rfl
  have hReset : Serial (placed (.fanReset root live)) := by
    rw [fanReset_placed, hsegs, reset_tail_eq]
    exact serial_of_path hpathT hsegS hsegHead
  have hResetHead : (placed (.fanReset root live)).head? =
      some (phiF root.side root.fanFrame (translateMove
        (pos (32 * ((root.fanWord.bits.length - 1 : ℕ) : ℤ)) 0 0)
        (pos 31 2 0, Tile.Construction.Passes.Fan.Driver.resetHeadTile root.fanParity))) := by
    rw [fanReset_placed, reset_tail_eq]
    refine head?_append_of ?_
    rw [List.head?_map, List.head?_map]
    have hh : (Tile.Construction.Passes.Fan.Route.tailPiece root.fanParity 31 ++
        [(pos 31 8 5,Tile.Construction.Passes.Fan.Route.tailForkTile root.fanParity)]).head?=
        some (pos 31 2 0,Tile.Construction.Passes.Fan.Driver.resetHeadTile root.fanParity) :=
      by
        obtain ⟨tail,htail⟩ := List.head?_eq_some_iff.mp
          (Tile.Construction.Passes.Fan.ReleaseHandoff.resetHead_tailFirst root.fanParity)
        rw [htail]
        rfl
    rw [hh]
    rfl
  have hResetLast : (placed (.fanReset root live)).getLast? =
      some (phiF root.side root.fanFrame
        (pos (-1) 8 5, Tile.Construction.Passes.Fan.Route.middleForkTile root.fanParity)) := by
    rw [fanReset_placed, hsegs, List.getLast?_append, hsegL]
    rfl
  have hSR : Serial (fanStations root ++ placed (.fanReset root live)) :=
    serial_of_path (fanStations_path root live) hReset hResetHead
  have hHT : Serial ((placed (.fanHead root live)).take
      (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay + 1)) :=
    headTake_serial root live bay
  have hHTHead : ((placed (.fanHead root live)).take
      (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay + 1)).head? =
      some (phiF root.side root.fanFrame (Tile.Construction.Passes.Fan.HeadRanges.headMoveNat
          root.fanParity 0)) := by
    exact headTake_head root live bay
  have hSRH : Serial (fanStations root ++ placed (.fanReset root live) ++
      (placed (.fanHead root live)).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay +
          1)) := by
    refine serial_append_of_seam hSR hHT ?_
    intro a b ha hb
    rw [List.getLast?_append, hResetLast] at ha
    rw [hHTHead] at hb
    simp only [Option.some_or, Option.some.injEq] at ha hb
    subst ha hb
    exact sLink_phiF hf (fork_head_link root.fanParity)
  refine serial_append_of_seam hSRH (Tile.Construction.Intake.DeliveryLinks.serial_singleton _) ?_
  intro a b ha hb
  rw [List.getLast?_append, take_getLast root live bay] at ha
  simp only [Option.some_or, Option.some.injEq] at ha
  simp only [placed, SourcePiece.moves, SourcePiece.frame, List.map_cons, List.map_nil,
    List.head?_cons, Option.some.injEq] at hb
  subst ha hb
  exact sLink_phiF hf (gate_link root.fanParity bay)

/-! ## 6. The FUP-to-FAN seam -/

theorem fanFrame_place (u : Position 3) :
    root.fanFrame.place u =
      (root.fupFrame 8).place (Position.translate Tile.Construction.Passes.Fup.Seam.V u) := by
  unfold Root.fanFrame Root.fupFrame
  rw [shift_place, shift_place]
  show root.fupFirstFrame.place (Tile.Construction.Passes.Fup.Stage.ofsAt (Position.translate
      Tile.Construction.Passes.Fup.Seam.V 0) 8 + u) = _
  rw [ofsAt_shift]
  simp only [Position.translate]
  congr 1
  change Tile.Construction.Passes.Fup.Seam.V+Tile.Construction.Passes.Fup.Stage.ofsAt 0 8+u=
    Tile.Construction.Passes.Fup.Stage.ofsAt 0 8+(Tile.Construction.Passes.Fup.Seam.V+u)
  abel

theorem fanParity_eq : root.fanParity = !root.fupParity 8 := by
  unfold Root.fanParity Root.fupParity
  exact Tile.Construction.Passes.Fup.Links.parAt_succ _ 8

theorem launch_zm (q : Bool) :
    Tile.Construction.Intake.MigratedCore.fupLaunchTile q zm =
      some (if q then ⟨7884, by decide⟩ else ⟨7885, by decide⟩) := by
  rw [Tile.Construction.Intake.MigratedCore.fupLaunchTile_row]
  cases q <;> decide

theorem launch_label (side : Fin 4) (q : Bool) :
    Tile.Construction.Passes.Fup.String.labelName side
        (if q then ⟨7884, by decide⟩ else ⟨7885, by decide⟩) =
      Tile.Construction.Passes.Fan.String.labelName side (.north (.lo (!q) .header 3)) := by
  rw [HeaderLabel.fan_header_label]
  cases q <;> simp [Tile.Construction.Passes.Fup.String.labelName]

/-- **FUP-to-FAN seam** (`PieceJoin.fupFan`): the last head tile of pass `8` links to the
first tile of FAN station column `0`. -/
theorem fup_fan_seam (pass : Fin 9) (last : pass.val = 8) (c : Fin root.fanWord.bits.length)
    (first : c.val = 0) :
    Seam (placed (.fupHead root pass)) (placed (.fanStation root c)) := by
  have hpass : pass = 8 := Fin.ext last
  subst hpass
  rcases c with ⟨c, hc⟩
  simp only at first
  subst first
  intro a b ha hb
  rw [Tile.Construction.Passes.Fup.Links.getLast?_head] at ha
  rw [fanStation_head] at hb
  simp only [Option.some.injEq] at ha hb
  subst ha hb
  have hcheck := Tile.Construction.Passes.Fup.FanTables.fan_handoff_check (root.fupParity 8)
  rw [← Tile.Construction.Passes.Fup.RouteTables.headBody_append, List.append_assoc] at hcheck
  obtain ⟨e, hpos, l, hb, ha⟩ :=
    check_last_link (Tile.Construction.Passes.Fup.RouteTables.headBody 8 (root.fupParity 8)) hcheck
        0
  have hlast := Tile.Construction.Passes.Fup.RouteTables.headLast_cell 8 (root.fupParity 8)
  have hbpos : (rawAt 0 (Tile.Construction.Passes.Fup.FanTables.fanLU (root.fupParity 8))).1=pos
      (-1) 18 8 := by
    simp [rawAt,Tile.Construction.Passes.Fup.FanTables.fanLU,
        Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell,
      Tile.Construction.Passes.Fup.PieceGenerated.cellPos,
          Tile.Construction.Passes.Fup.PieceGenerated.pos,Position.translate,pos]
  have hapos : (rawAt 0 (Tile.Construction.Passes.Fup.RouteTables.headLast 8
      (root.fupParity 8))).1=pos (-1) 18 7 := by
    change Position.translate 0 (Tile.Construction.Passes.Fup.PieceGenerated.cellPos
      (Tile.Construction.Passes.Fup.RouteTables.headLast 8 (root.fupParity 8)).cell)=_
    rw [hlast]
    simp [Tile.Construction.Passes.Fup.PieceGenerated.cellPos,
        Tile.Construction.Passes.Fup.PieceGenerated.pos,Position.translate,pos]
  have hp := hpos
  rw [hbpos,hapos] at hp
  have he : e = zm := by
    rcases e with ⟨axis,sign⟩
    fin_cases axis <;> cases sign <;> first | rfl | exact absurd hp (by decide)
  subst he
  have hb' : Tile.Construction.Intake.MigratedCore.fupLaunchTile (root.fupParity 8) zm = some l :=
      hb
  have hl : l = if root.fupParity 8 then ⟨7884, by decide⟩ else ⟨7885, by decide⟩ :=
    Option.some.inj (hb'.symm.trans (launch_zm _))
  have hlabel : Tile.Construction.Passes.Fup.String.labelName root.side l =
      Tile.Construction.Passes.Fan.String.labelName root.side
          (.north (.lo root.fanParity .header 3)) := by
    rw [hl, fanParity_eq]
    exact launch_label root.side (root.fupParity 8)
  have ha' := ha
  dsimp only [rawAt] at ha' 
  have hlink := Tile.Construction.Intake.DeliveryLinks.frame_sLink (root.fupFrame 8)
    (Position.translate 0 (Tile.Construction.Passes.Fup.PieceGenerated.cellPos
      (Tile.Construction.Passes.Fup.RouteTables.headLast 8 (root.fupParity 8)).cell))
    (Position.translate 0 (Tile.Construction.Passes.Fup.PieceGenerated.cellPos
      (Tile.Construction.Passes.Fup.FanTables.fanLU (root.fupParity 8)).cell))
    (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName root.side)
      (Tile.Construction.Passes.Fup.PieceGenerated.inventoryTileAt
        (Tile.Construction.Passes.Fup.RouteTables.headLast 8 (root.fupParity 8)).row))
    (GlueLift.liftTile (Tile.Construction.Passes.Fan.String.labelName root.side)
      (Tile.Construction.Passes.Fan.StructuralReader.readerTile root.fanParity .header false .lu))
          zm hpos
    (Tile.Construction.Passes.Fup.String.labelName root.side l)
    (by
      rw [hlabel]
      simp [GlueLift.liftTile_apply, Tile.Construction.Passes.Fan.StructuralReader.readerTile])
    (by simp [GlueLift.liftTile_apply, ha'])
  have hturn := Tile.Construction.Passes.Fup.Links.fupFrame_turn root 8
  convert hlink using 1
  · unfold phi Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fupTile
    rw [hturn]
    rfl
  · unfold phiF
    apply Prod.ext
    · show root.fanFrame.place _ = (root.fupFrame 8).place _
      rw [fanFrame_place]
      apply congrArg (fun q : Position 3 => (root.fupFrame 8).place q)
      funext a
      fin_cases a <;> simp [translateMove, pos, Tile.Construction.Passes.Fup.PieceGenerated.pos,
        Tile.Construction.Passes.Fup.PieceGenerated.cellPos, Position.translate_apply,
        Tile.Construction.Passes.Fup.Seam.V, Tile.Construction.Passes.Fup.FanTables.fanLU,
            Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell]
    · show fanTile root.side _ = Tile.Construction.Frames.Frozen.tile (root.fupFrame 8).turn _
      rw [hturn]
      rfl

/-- The whole FUP+FAN trunk of a live root through the gate of `bay` is serial. -/
theorem fupFan_serial (live : root.fanFinalState = .done) (bay : Bay) :
    Serial ((List.finRange 9).flatMap (Tile.Construction.Passes.Fup.Links.fupPass root) ++
        fanTrunk root live bay) := by
  refine serial_append_of_seam (Tile.Construction.Passes.Fup.Links.fup_trunk_serial root)
      (fan_serial root live bay) ?_
  have hL := fanWord_length_pos root
  refine seam_congr (fup_fan_seam root 8 rfl ⟨0, hL⟩ rfl) ?_ ?_
  · rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
      List.getLast?_append, Tile.Construction.Passes.Fup.Links.fupPass_getLast,
          Tile.Construction.Passes.Fup.Links.getLast?_head,
      Tile.Construction.Passes.Fup.Links.getLast?_head]
    rfl
  · rw [fanStation_head]
    unfold fanTrunk
    rw [List.append_assoc, List.append_assoc]
    exact head?_append_of (head?_flatMap hL _ (fanStation_head root ⟨0, hL⟩))

end Root

end Tile.Construction.Passes.Fan.Links

open Tile.Construction.Passes.Fan.Links in
#print axioms HeaderLabel.fan_header_label
open Tile.Construction.Passes.Fan.Links in
#print axioms localStep_link
open Tile.Construction.Passes.Fan.Links in
#print axioms fan_serial
open Tile.Construction.Passes.Fan.Links in
#print axioms fup_fan_seam
open Tile.Construction.Passes.Fan.Links in
#print axioms fupFan_serial
