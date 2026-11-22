/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Cbp.Level
public import Tile.Geometry.SegmentBoxes
public import Tile.Construction.Passes.Fan.LevelTactic
public import Tile.Construction.Passes.Fan.HeadBays
public import Tile.Construction.Passes.Fup.Level
public import Tile.Construction.Passes.Out.OutgoingDispatch
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderTemplates
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData
import all Init.Data.List.Lemmas
import all Init.Data.Repr
import all Init.Prelude
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.List.Attach
import all Init.Data.UInt.Basic
import all Init.WFExtrinsicFix
import all Init.Control.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.Bool
import all Init.Data.List.Basic
import all Init.Control.Id
import all Init.Data.Zero
import all Mathlib.Algebra.Ring.Defs
import all Init.Data.Array.Basic
import all Init.Data.Iterators.Consumers.Loop
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Algebra.Notation.Prod
import all Init.Data.Cast
import all Mathlib.Algebra.Ring.Int.Defs
import all Init.Data.ByteArray.Bootstrap
import all Init.Data.ByteArray.Basic
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Mathlib.Data.Fin.VecNotation
import all Mathlib.Algebra.Group.Defs
import all Init.Data.Fin.Lemmas
import all Init.Classical
import all Init.Data.BitVec.Basic
import all Init.Data.Nat.Internal.Linear
import all Mathlib.Data.Set.Defs
import all Init.Data.Vector.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Data.List.Perm
import all Init.Data.List.FinRange
import all Mathlib.Data.FunLike.Equiv
import all Init.PropLemmas
import all Init.Data.Iterators.Basic
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Init.Data.UInt.BasicAux
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic
import all Init.Util
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Data.List.Monad
import all Init.GetElem
import all Mathlib.Data.FunLike.Basic
import all Init.Core

@[expose] public section


/-!
# The FAN as a grid level (colored one-step proof §4.6, FAN part)

The FAN of a word of length `L` toward bay `bay`, parity `p`, is, in its own frame, the level
`fanLevel p bay` of `Tile.Construction.Passes.Cbp.GridNodup`:

* station of column `a`: the cells of `Tile.Construction.Passes.Fan.Station.stationPiece p s b`
  (read bit `b`, control state `s`); the cells depend on the state only through `stateClass s`
  (`stationPts_class`: the states `data false 4` and `data true 4` have their own excursion,
  every other state shares the cells of `header`);
* last column: the reset tail, its fork and the first reset segment
  (`Dispatch.fanReset side p 1`);
* not-last columns: a middle reset segment (`Tile.Construction.Passes.Fan.Route.segmentPiece p false
  1`);
* first column: the FAN head up to the bay fork (`bayForkNat bay + 1` roles) and the bay gate.

`fanLevel_ok`: all checks of one FAN level
(`Tile.Construction.Passes.Fan.DriverRoute.fan_obligations` and the head/gate leaves, here for the
source cells).  `fup_fan_ok`: FUP pass 9 and the FAN (offset `(0,17,7)`, same read word, the §5.4
boundary slice).
-/

set_option autoImplicit false
-- Synchronous elaboration: with asynchronous proofs each `decide +kernel` declaration left about
-- 75 MB resident until the end of the file.
set_option Elab.async false

namespace Tile.Construction.Passes.Fan.Level

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Cbp.GridNodup
open Tile.Construction.Passes.Cbp.Level (toPt)
open Tile.Construction.Passes.Fup.Level (fupLevel readRead)

/-- The cells of a list of moves. -/
def pts {α : Type} (l : List (Position 3 × α)) : List Pt := l.map fun m => toPt m.1

/-- The three representative control states of the station cells. -/
def repState : Fin 3 → Tile.Construction.Passes.Fan.Core.State
  | 0 => .header
  | 1 => .data false 4
  | 2 => .data true 4

/-- The class of a control state for the station cells. -/
def stateClass (s : Tile.Construction.Passes.Fan.Core.State) : Fin 3 :=
  if s = .data false 4 then 1 else if s = .data true 4 then 2 else 0

/-- The cells of a station are the source station positions of the transition's written bits
(`Tile.Construction.Passes.Fan.Positions.stationPiece_positions`): the control state enters only
through `output s b`. -/
theorem pts_stationPiece (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    pts (Tile.Construction.Passes.Fan.Station.stationPiece p s b) =
      (Tile.Construction.Passes.Fan.Positions.stationPositions p b
          (Tile.Construction.Passes.Fan.StructuralMachine.output s b)).map toPt := by
  rw [← Tile.Construction.Passes.Fan.Positions.stationPiece_positions, List.map_map]
  rfl

/-- The written bits depend on the state only through its class (the 27-state machine table). -/
theorem output_class : ∀ (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool),
    Tile.Construction.Passes.Fan.StructuralMachine.output s b =
        Tile.Construction.Passes.Fan.StructuralMachine.output (repState (stateClass s)) b := by
  intro s b
  rw [← Tile.Construction.Passes.Fan.StructuralStateCode.stateOfRank_stateRank s]
  generalize Tile.Construction.Passes.Fan.Core.stateRank s = k
  revert k b
  decide

/-- **The station cells depend on the state only through its class.** -/
theorem stationPts_class : ∀ (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool),
    pts (Tile.Construction.Passes.Fan.Station.stationPiece p s b) =
      pts (Tile.Construction.Passes.Fan.Station.stationPiece p (repState (stateClass s)) b) := by
  intro p s b
  rw [pts_stationPiece, pts_stationPiece, output_class]

/-- The bits of a FAN column: read bit and state class. -/
def fanDom : List Bits :=
  [(false, false, 0), (false, false, 1), (false, false, 2),
   (true, false, 0), (true, false, 1), (true, false, 2)]

/-- **The FAN toward `bay` at parity `p` as a level.** -/
def fanLevel (p : Bool) (bay : Fin 3) : LevelData where
  dom := fanDom
  S := fun d => pts (Tile.Construction.Passes.Fan.Station.stationPiece p (repState d.2.2) d.1)
  Lst := pts (Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset 0 p 1)
  NL := pts (Tile.Construction.Passes.Fan.Route.segmentPiece p false 1)
  Fst := pts ((Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead 0 p).take
      (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay + 1)) ++
          [(-1, 18, Tile.Construction.Passes.Fan.Core.bayZ bay)]


/-! ## Box covers of the FAN components (`Tile.Checker.SegmentBoxes`)

The level and pair checks below compare boxes, not cells: the head (`Fst`), the middle segment
(`NL`) and the
reset tail (`Lst`) are covered by the corner boxes of their corner lists, read off the
definitions; a station by
its excursion and guide corners and the straight-run boxes of its short literal parts; the FUP
tables by the
straight-run boxes of their cells (`segsOf`, one `coverB` check). `disjB_of_covers` turns box
separation into
`disjB`, `nodup_of_nodupRunsB` gives `Nodup`. Kept in `Boxes` so that `open
Tile.Construction.Passes.Fan.Level` in the consumers
brings no new names. -/

end Tile.Construction.Passes.Fan.Level
namespace Tile.Construction.Passes.Fan.Level.Boxes
open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Cbp.GridNodup
open Tile.Construction.Passes.Cbp.Level (toPt)
open Tile.Construction.Passes.Fup.Level (fupLevel readRead)

open Tile.Checker.SegmentBoxes (Box Cover inBoxB inBoxB_segBox segBox segBox_left cornerBoxes
  cover_polyline
  segsOf cover_segsOf apartAllB ne_shift_of_covers)

/-! ## Covers by segment boxes -/

theorem disjB_of_covers {A B : List Pt} {S T : List Box} {v : Pt} (hA : Cover A S) (hB : Cover B T)
    (h : apartAllB S T v = true) : disjB A B v = true :=
  Tile.Construction.Passes.Cbp.GridNodup.disjB_of_forall fun _ ha _ hb => ne_shift_of_covers hA hB
    h ha hb

/-- The FAN geometry's `axisSegment` is the library one (same body). -/
theorem axisSegment_eq (a b : Pt) :
    Tile.Construction.Passes.Fan.StructuralGuide.axisSegment a b =
        Tile.Checker.SegmentBoxes.axisSegment
      a b := rfl

/-- The FAN geometry's `polyline` is the library one. -/
theorem polyline_eq : ∀ xs : List Pt,
    Tile.Construction.Passes.Fan.StructuralGuide.polyline xs = Tile.Checker.SegmentBoxes.polyline xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [Tile.Geometry.Segments.polyline_cons_cons]
    simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
    rw [axisSegment_eq, polyline_eq (b :: rest)]

/-- **A FAN polyline lies in the boxes of its corner segments.** -/
theorem cover_fpolyline (xs : List Pt) :
    Cover (Tile.Construction.Passes.Fan.StructuralGuide.polyline xs) (cornerBoxes xs) := by
  rw [polyline_eq]
  exact cover_polyline xs

/-- A single cell in its point box. -/
theorem inBoxB_of_eq {a c : Pt} (h : c = a) : inBoxB (segBox a a) c = true := by
  rw [h]
  exact segBox_left a a

/-! ## The FAN pieces -/

theorem toPt_pos (q : Pt) : toPt (Tile.Checker.TreeStock.pos q.1 q.2.1 q.2.2) = q := by
  obtain ⟨x, y, z⟩ := q
  simp [toPt, Tile.Checker.TreeStock.pos]

theorem mem_pts {α : Type} {l : List (Position 3 × α)} {q : Pt} :
    q ∈ pts l ↔ ∃ m ∈ l, toPt m.1 = q := by
  simp [pts]

/-- The cells of a serial piece are its points. -/
theorem serial_sub (xs : List Pt) (pr : Pt) (inc : _) (edge : _) (fp : _)
    (m : Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 _) (hm : m ∈
      Tile.Construction.Passes.Fan.Route.serialPiece xs pr inc edge fp) :
    toPt m.1 ∈ xs := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  simp only
  rw [toPt_pos]
  exact List.getElem_mem _

/-- The head corners of the FAN at column `-1`. -/
def headCs : List Pt :=
  Tile.Construction.Passes.Fan.Route.headFirstCorners (-1) ++
    Tile.Construction.Passes.Fan.Route.headBayCorners (-1) (-1) (-21) ++
    Tile.Construction.Passes.Fan.Route.headBayCorners (-1) (-22) (-42)

def gate (bay : Fin 3) : Pt := (-1, 18, Tile.Construction.Passes.Fan.Core.bayZ bay)

def segsFst (bay : Fin 3) : List Box := cornerBoxes headCs ++ [segBox (gate bay) (gate bay)]

/-- **The head prefix and the bay gate lie in the head's corner boxes**, for every bay at once. -/
theorem cover_Fst (p : Bool) (bay : Fin 3) : Cover (fanLevel p bay).Fst (segsFst bay) := by
  intro q hq
  simp only [fanLevel, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq | rfl
  · obtain ⟨m, hm, rfl⟩ := mem_pts.mp hq
    have hm' := List.mem_of_mem_take hm
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead, List.mem_map] at hm'
    obtain ⟨i, -, rfl⟩ := hm'
    simp only
    rw [toPt_pos]
    have hmem : Tile.Construction.Passes.Fan.Route.point
      (Tile.Construction.Passes.Fan.Route.headPoints (-1)) i ∈
        Tile.Construction.Passes.Fan.StructuralGuide.polyline headCs := List.getElem_mem _
    obtain ⟨s, hs, hin⟩ := cover_fpolyline headCs _ hmem
    exact ⟨s, List.mem_append_left _ hs, hin⟩
  · exact ⟨segBox (gate bay) (gate bay), List.mem_append_right _ (List.mem_singleton.mpr rfl),
      segBox_left _ _⟩

/-- The west run of a route segment at column `x`: 30 cells `(x - 2 - i, 8, 5)`. -/
theorem west_cover (p : Bool) (x : ℤ) (m : Position 3 ×
  Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 _)
    (hm : m ∈ Tile.Construction.Passes.Fan.Route.westRoutePiece p x) :
    inBoxB (segBox (x - 2, 8, 5) (x - 31, 8, 5)) (toPt m.1) = true := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  have hi := i.isLt
  have e : toPt (Tile.Checker.TreeStock.pos (x - 2 - (i.val : Int)) 8 5) = (x - 2 - (i.val :
    Int), 8, 5) :=
    toPt_pos (x - 2 - (i.val : Int), 8, 5)
  change inBoxB _ (toPt (Tile.Checker.TreeStock.pos (x - 2 - (i.val : Int)) 8 5)) = true
  rw [e]
  apply inBoxB_segBox
  · change (x - 2 ≤ x - 2 - (i.val : Int) ∧ x - 2 - (i.val : Int) ≤ x - 31) ∨
      (x - 31 ≤ x - 2 - (i.val : Int) ∧ x - 2 - (i.val : Int) ≤ x - 2)
    omega
  · exact Tile.Checker.SegmentBoxes.between_left _ _
  · exact Tile.Checker.SegmentBoxes.between_left _ _

/-- The boxes of route segment `1` (`first` selects the first segment's lower corners). -/
def segsSeg (first : Bool) : List Box :=
  cornerBoxes (Tile.Construction.Passes.Fan.Route.lowerCorners first 31) ++
    [segBox (31 - 2, 8, 5) (31 - 31, 8, 5), segBox (31 - 32, 8, 5) (31 - 32, 8, 5)]

theorem cover_segment (p first : Bool) :
    Cover (pts (Tile.Construction.Passes.Fan.Route.segmentPiece p first 1)) (segsSeg first) := by
  intro q hq
  obtain ⟨m, hm, rfl⟩ := mem_pts.mp hq
  simp only [Tile.Construction.Passes.Fan.Route.segmentPiece, List.mem_append,
    List.mem_singleton] at hm
  have hx : Tile.Construction.Passes.Fan.Route.routeColumn 1 = 31 := by
    simp [Tile.Construction.Passes.Fan.Route.routeColumn]
  rcases hm with (hm | hm) | rfl
  · simp only [Tile.Construction.Passes.Fan.Route.lowerPiece] at hm
    have h := serial_sub _ _ _ _ _ m hm
    rw [hx] at h
    obtain ⟨s, hs, hin⟩ := cover_fpolyline _ _ h
    exact ⟨s, List.mem_append_left _ hs, hin⟩
  · have h := west_cover p _ m hm
    rw [hx] at h
    exact ⟨_, List.mem_append_right _ List.mem_cons_self, h⟩
  · refine ⟨segBox (31 - 32, 8, 5) (31 - 32, 8, 5),
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)),
        inBoxB_of_eq ?_⟩
    rw [hx]
    exact toPt_pos (31 - 32, 8, 5)

theorem cover_NL (p : Bool) (bay : Fin 3) : Cover (fanLevel p bay).NL (segsSeg false) := by
  simpa only [fanLevel] using cover_segment p false

/-- The corners of the reset tail at column `31`. -/
def tailCs : List Pt := [(31, 2, 0), (31, 2, 5), (32, 2, 5), (32, 8, 5), (31, 8, 5)]

def segsLst : List Box := cornerBoxes tailCs ++ [segBox (31, 8, 5) (31, 8, 5)] ++ segsSeg true

theorem cover_Lst (p : Bool) (bay : Fin 3) : Cover (fanLevel p bay).Lst segsLst := by
  intro q hq
  obtain ⟨m, hm, rfl⟩ := mem_pts.mp hq
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanReset, List.mem_map] at hm
  obtain ⟨m0, hm0, rfl⟩ := hm
  simp only [List.mem_append, List.mem_singleton] at hm0
  rcases hm0 with (hm0 | rfl) | hm0
  · simp only [Tile.Construction.Passes.Fan.Route.tailPiece] at hm0
    have h := List.mem_of_mem_dropLast (serial_sub _ _ _ _ _ m0 hm0)
    obtain ⟨s, hs, hin⟩ := cover_fpolyline tailCs _ (by simpa [tailCs] using h)
    exact ⟨s, List.mem_append_left _ (List.mem_append_left _ hs), hin⟩
  · exact ⟨segBox (31, 8, 5) (31, 8, 5),
      List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
      inBoxB_of_eq (by
        exact toPt_pos (31, 8, 5))⟩
  · obtain ⟨s, hs, hin⟩ := cover_segment p true (toPt m0.1) (mem_pts.mpr ⟨m0, by simpa using
    hm0, rfl⟩)
    exact ⟨s, List.mem_append_right _ hs, hin⟩

/-! ## The stations -/

/-- The straight-run boxes of the readers, stores and returns (short literal lists, one `coverB`
check per case). -/
theorem cover_readers (b : Bool) :
    Cover ((Tile.Construction.Passes.Fan.Positions.readerPositions b).map toPt)
      (segsOf ((Tile.Construction.Passes.Fan.Positions.readerPositions b).map toPt)) := by
  cases b <;> exact cover_segsOf (by decide +kernel)

theorem cover_stores (p b w : Bool) :
    Cover ((Tile.Construction.Passes.Fan.Positions.nativeStorePositions p b w).map toPt)
      (segsOf ((Tile.Construction.Passes.Fan.Positions.nativeStorePositions p b w).map toPt)) := by
  cases p <;> cases b <;> cases w <;> exact cover_segsOf (by decide +kernel)

theorem cover_returns (p w : Bool) :
    Cover ((Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p w).map toPt)
      (segsOf ((Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p w).map toPt)) := by
  cases p <;> cases w <;> exact cover_segsOf (by decide +kernel)

/-- The guide corners (`Tile.Construction.Passes.Fan.StructuralGuide.guidePoints` is their
polyline). -/
def guideCs : List Pt :=
  [(7,1,0), (12,1,0), (12,6,0), (12,6,7), (31,6,7),
   (31,9,7), (31,9,6), (31,8,6), (31,7,6), (26,7,6),
   (26,7,0), (26,1,0), (31,1,0)]

theorem guidePoints_eq : Tile.Construction.Passes.Fan.StructuralGuide.guidePoints =
    Tile.Construction.Passes.Fan.StructuralGuide.polyline guideCs := rfl

/-- The boxes of a station with read bit `b` and written bits `w`. -/
def segsStation (p b : Bool) (w : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    List Box :=
  segsOf ((Tile.Construction.Passes.Fan.Positions.readerPositions b).map toPt) ++
  segsOf ((Tile.Construction.Passes.Fan.Positions.nativeStorePositions p b w.1).map toPt) ++
  cornerBoxes (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners w) ++
  segsOf ((Tile.Construction.Passes.Fan.Positions.nativeReturnPositions p w.1).map toPt) ++
  cornerBoxes guideCs ++ [segBox (31, 1, 0) (31, 1, 0)]

def segsS (p : Bool) (d : Bits) : List Box :=
  segsStation p d.1 (Tile.Construction.Passes.Fan.StructuralMachine.output (repState d.2.2) d.1)

/-- **A station lies in the boxes of its excursion and guide corners and of its short literal
parts.** -/
theorem cover_S (p : Bool) (bay : Fin 3) (d : Bits) : Cover ((fanLevel p bay).S d) (segsS p d) := by
  intro q hq
  have hq' : q ∈ (Tile.Construction.Passes.Fan.Positions.stationPositions p d.1
      (Tile.Construction.Passes.Fan.StructuralMachine.output (repState d.2.2) d.1)).map toPt := by
    rw [← pts_stationPiece]
    exact hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq'
  simp only [Tile.Construction.Passes.Fan.Positions.stationPositions, List.mem_append,
    List.mem_singleton] at hx
  rcases hx with ((((hx | hx) | hx) | hx) | hx) | rfl
  · obtain ⟨s, hs, hin⟩ := cover_readers _ (toPt x) (List.mem_map_of_mem hx)
    exact ⟨s, List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
      List.mem_append_left _ <| List.mem_append_left _ hs, hin⟩
  · obtain ⟨s, hs, hin⟩ := cover_stores _ _ _ (toPt x) (List.mem_map_of_mem hx)
    exact ⟨s, List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ <|
      List.mem_append_left _ (List.mem_append_right _ hs), hin⟩
  · simp only [Tile.Construction.Passes.Fan.Positions.excursionPositions, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    rw [toPt_pos]
    have hmem : Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint _ i ∈
        Tile.Construction.Passes.Fan.StructuralGuide.polyline
          (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners _) :=
      List.getElem_mem _
    obtain ⟨s, hs, hin⟩ := cover_fpolyline _ _ hmem
    exact ⟨s, List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _
      (List.mem_append_right _ hs), hin⟩
  · obtain ⟨s, hs, hin⟩ := cover_returns _ _ (toPt x) (List.mem_map_of_mem hx)
    exact ⟨s, List.mem_append_left _ <| List.mem_append_left _ (List.mem_append_right _ hs), hin⟩
  · simp only [Tile.Construction.Passes.Fan.Positions.guidePositions, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    rw [toPt_pos]
    have hmem : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i ∈
        Tile.Construction.Passes.Fan.StructuralGuide.polyline guideCs := by
      rw [← guidePoints_eq]
      exact List.getElem_mem _
    obtain ⟨s, hs, hin⟩ := cover_fpolyline _ _ hmem
    exact ⟨s, List.mem_append_left _ (List.mem_append_right _ hs), hin⟩
  · exact ⟨segBox (31, 1, 0) (31, 1, 0), List.mem_append_right _ (List.mem_singleton.mpr rfl),
      inBoxB_of_eq (by
        exact toPt_pos (31, 1, 0))⟩

/-- A cover by unoriented corner pairs gives a cover by normalized boxes. -/
theorem cover_of_covers {L : List Pt} {bs : List (Pt × Pt)}
    (h : Tile.Geometry.Segments.Covers L bs) :
    Cover L (bs.map fun ab => segBox ab.1 ab.2) := by
  intro q hq
  obtain ⟨ab, hab, hin⟩ := h q hq
  refine ⟨segBox ab.1 ab.2, List.mem_map.mpr ⟨ab, hab, rfl⟩, ?_⟩
  apply (Tile.Checker.SegmentBoxes.inBoxB_iff _ _).2
  rcases hin with ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩
  exact ⟨⟨⟨⟨⟨hx0, hx1⟩, hy0⟩, hy1⟩, hz0⟩, hz1⟩

/-- Normalized station boxes of the FUP generator. -/
def fupSegsS (p : Bool) (d : Bits) : List Box :=
  (Tile.Geometry.Shear.shearBoxes
    (Tile.Construction.Passes.Lift.Lift1StationShear.stBoxes (if p then .odd else .even) d.1
        d.1)).map
    fun ab => segBox ab.1 ab.2

def fupSegsLst : List Box :=
  (Tile.Construction.Passes.Lift.Lift1RouteJ.boxT ++
      (Tile.Construction.Passes.Lift.Lift1RouteJ.boxLo true ++
      Tile.Construction.Passes.Lift.Lift1RouteJ.boxW)).map
    fun ab => segBox ab.1 ab.2

def fupSegsNL : List Box :=
  (Tile.Construction.Passes.Lift.Lift1RouteJ.boxLo false ++
      Tile.Construction.Passes.Lift.Lift1RouteJ.boxW).map fun ab => segBox ab.1 ab.2

def fupSegsFst : List Box := Tile.Construction.Passes.Lift.Lift1RouteJ.boxH.map fun ab =>
    segBox ab.1 ab.2

theorem cover_fupGeomS (p : Bool) (d : Bits) :
    Cover ((Tile.Construction.Passes.Fup.Level.fupGeom p).S d) (fupSegsS p d) := by
  exact cover_of_covers (Tile.Construction.Passes.Fup.Cells.coverSt _ _ _)

theorem cover_fupGeomLst (p : Bool) :
    Cover (Tile.Construction.Passes.Fup.Level.fupGeom p).Lst fupSegsLst := by
  exact cover_of_covers Tile.Construction.Passes.Fup.Level.covLst

theorem cover_fupGeomNL (p : Bool) :
    Cover (Tile.Construction.Passes.Fup.Level.fupGeom p).NL fupSegsNL := by
  exact cover_of_covers (Tile.Construction.Passes.Fup.Cells.coverSeg false)

theorem cover_fupGeomFst (p : Bool) :
    Cover (Tile.Construction.Passes.Fup.Level.fupGeom p).Fst fupSegsFst := by
  exact cover_of_covers Tile.Construction.Passes.Fup.Cells.coverHR

/-! ## Domain lemmas used by `fan_grid_close` (`Tile.Construction.Passes.Fan.LevelTactic`) -/

theorem fanLevel_dom (p : Bool) (bay : Fin 3) : (fanLevel p bay).dom = fanDom := rfl

theorem fupLevel_dom (j : Fin 9) (p : Bool) :
    (Tile.Construction.Passes.Fup.Level.fupLevel j p).dom =
      Tile.Construction.Passes.Fup.Level.fupDom := rfl


/-! ## Component checks, one declaration each

The `Nodup` (by runs, `nodupRunsB`) and `boxB` checks of each FAN component, one named
declaration per
component, so that their kernel cost shows per declaration. `fan_grid_close` reads them through the
parametric wrappers below and never decides a component inside a level part. `Lst` and `NL` do not
depend on the bay; a station depends on neither the bay nor the written bit. -/

theorem fanLst_nodup_false : (fanLevel false 0).Lst.Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanLst_boxB_false : boxB (fanLevel false 0).Lst = true := by decide +kernel

theorem fanLst_nodup_true : (fanLevel true 0).Lst.Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanLst_boxB_true : boxB (fanLevel true 0).Lst = true := by decide +kernel

theorem fanNL_nodup_false : (fanLevel false 0).NL.Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanNL_boxB_false : boxB (fanLevel false 0).NL = true := by decide +kernel

theorem fanNL_nodup_true : (fanLevel true 0).NL.Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanNL_boxB_true : boxB (fanLevel true 0).NL = true := by decide +kernel

theorem fanFst_nodup_false_0 : (fanLevel false 0).Fst.Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanFst_boxB_false_0 : boxB (fanLevel false 0).Fst = true := by decide +kernel

theorem fanFst_nodup_false_1 : (fanLevel false 1).Fst.Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanFst_boxB_false_1 : boxB (fanLevel false 1).Fst = true := by decide +kernel

theorem fanFst_nodup_false_2 : (fanLevel false 2).Fst.Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanFst_boxB_false_2 : boxB (fanLevel false 2).Fst = true := by decide +kernel

theorem fanFst_nodup_true_0 : (fanLevel true 0).Fst.Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanFst_boxB_true_0 : boxB (fanLevel true 0).Fst = true := by decide +kernel

theorem fanFst_nodup_true_1 : (fanLevel true 1).Fst.Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanFst_boxB_true_1 : boxB (fanLevel true 1).Fst = true := by decide +kernel

theorem fanFst_nodup_true_2 : (fanLevel true 2).Fst.Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanFst_boxB_true_2 : boxB (fanLevel true 2).Fst = true := by decide +kernel

theorem fanS_nodup_false_false_0 :
    ((fanLevel false 0).S (false, false, 0)).Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanS_boxB_false_false_0 :
    boxB ((fanLevel false 0).S (false, false, 0)) = true := by decide +kernel

theorem fanS_nodup_false_false_1 :
    ((fanLevel false 0).S (false, false, 1)).Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanS_boxB_false_false_1 :
    boxB ((fanLevel false 0).S (false, false, 1)) = true := by decide +kernel

theorem fanS_nodup_false_false_2 :
    ((fanLevel false 0).S (false, false, 2)).Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanS_boxB_false_false_2 :
    boxB ((fanLevel false 0).S (false, false, 2)) = true := by decide +kernel

theorem fanS_nodup_false_true_0 :
    ((fanLevel false 0).S (true, false, 0)).Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanS_boxB_false_true_0 :
    boxB ((fanLevel false 0).S (true, false, 0)) = true := by decide +kernel

theorem fanS_nodup_false_true_1 :
    ((fanLevel false 0).S (true, false, 1)).Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanS_boxB_false_true_1 :
    boxB ((fanLevel false 0).S (true, false, 1)) = true := by decide +kernel

theorem fanS_nodup_false_true_2 :
    ((fanLevel false 0).S (true, false, 2)).Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanS_boxB_false_true_2 :
    boxB ((fanLevel false 0).S (true, false, 2)) = true := by decide +kernel

theorem fanS_nodup_true_false_0 :
    ((fanLevel true 0).S (false, false, 0)).Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanS_boxB_true_false_0 :
    boxB ((fanLevel true 0).S (false, false, 0)) = true := by decide +kernel

theorem fanS_nodup_true_false_1 :
    ((fanLevel true 0).S (false, false, 1)).Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanS_boxB_true_false_1 :
    boxB ((fanLevel true 0).S (false, false, 1)) = true := by decide +kernel

theorem fanS_nodup_true_false_2 :
    ((fanLevel true 0).S (false, false, 2)).Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanS_boxB_true_false_2 :
    boxB ((fanLevel true 0).S (false, false, 2)) = true := by decide +kernel

theorem fanS_nodup_true_true_0 :
    ((fanLevel true 0).S (true, false, 0)).Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanS_boxB_true_true_0 :
    boxB ((fanLevel true 0).S (true, false, 0)) = true := by decide +kernel

theorem fanS_nodup_true_true_1 :
    ((fanLevel true 0).S (true, false, 1)).Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanS_boxB_true_true_1 :
    boxB ((fanLevel true 0).S (true, false, 1)) = true := by decide +kernel

theorem fanS_nodup_true_true_2 :
    ((fanLevel true 0).S (true, false, 2)).Nodup :=
  Tile.Checker.SegmentBoxes.nodup_of_nodupRunsB (by decide +kernel)

theorem fanS_boxB_true_true_2 :
    boxB ((fanLevel true 0).S (true, false, 2)) = true := by decide +kernel

theorem fanLst_nodup (p : Bool) (bay : Fin 3) : (fanLevel p bay).Lst.Nodup := by
  have h : (fanLevel p bay).Lst = (fanLevel p 0).Lst := rfl
  rw [h]
  cases p
  exacts [fanLst_nodup_false, fanLst_nodup_true]

theorem fanLst_boxB (p : Bool) (bay : Fin 3) : boxB (fanLevel p bay).Lst = true := by
  have h : (fanLevel p bay).Lst = (fanLevel p 0).Lst := rfl
  rw [h]
  cases p
  exacts [fanLst_boxB_false, fanLst_boxB_true]

theorem fanNL_nodup (p : Bool) (bay : Fin 3) : (fanLevel p bay).NL.Nodup := by
  have h : (fanLevel p bay).NL = (fanLevel p 0).NL := rfl
  rw [h]
  cases p
  exacts [fanNL_nodup_false, fanNL_nodup_true]

theorem fanNL_boxB (p : Bool) (bay : Fin 3) : boxB (fanLevel p bay).NL = true := by
  have h : (fanLevel p bay).NL = (fanLevel p 0).NL := rfl
  rw [h]
  cases p
  exacts [fanNL_boxB_false, fanNL_boxB_true]

theorem fanFst_nodup (p : Bool) (bay : Fin 3) : (fanLevel p bay).Fst.Nodup := by
  cases p <;> rcases bay with ⟨_ | _ | _ | k, hk⟩
  exacts [fanFst_nodup_false_0, fanFst_nodup_false_1, fanFst_nodup_false_2, absurd hk (by omega),
    fanFst_nodup_true_0, fanFst_nodup_true_1, fanFst_nodup_true_2, absurd hk (by omega)]

theorem fanFst_boxB (p : Bool) (bay : Fin 3) : boxB (fanLevel p bay).Fst = true := by
  cases p <;> rcases bay with ⟨_ | _ | _ | k, hk⟩
  exacts [fanFst_boxB_false_0, fanFst_boxB_false_1, fanFst_boxB_false_2, absurd hk (by omega),
    fanFst_boxB_true_0, fanFst_boxB_true_1, fanFst_boxB_true_2, absurd hk (by omega)]

theorem fanS_nodup (p : Bool) (bay : Fin 3) (d : Bits) : ((fanLevel p bay).S d).Nodup := by
  obtain ⟨b, w, k⟩ := d
  have h : (fanLevel p bay).S (b, w, k) = (fanLevel p 0).S (b, false, k) := rfl
  rw [h]
  cases p <;> cases b <;> rcases k with ⟨_ | _ | _ | k, hk⟩
  exacts [fanS_nodup_false_false_0, fanS_nodup_false_false_1, fanS_nodup_false_false_2, absurd
    hk (by omega),
    fanS_nodup_false_true_0, fanS_nodup_false_true_1, fanS_nodup_false_true_2, absurd hk (by omega),
    fanS_nodup_true_false_0, fanS_nodup_true_false_1, fanS_nodup_true_false_2, absurd hk (by omega),
    fanS_nodup_true_true_0, fanS_nodup_true_true_1, fanS_nodup_true_true_2, absurd hk (by omega)]

theorem fanS_boxB (p : Bool) (bay : Fin 3) (d : Bits) : boxB ((fanLevel p bay).S d) = true := by
  obtain ⟨b, w, k⟩ := d
  have h : (fanLevel p bay).S (b, w, k) = (fanLevel p 0).S (b, false, k) := rfl
  rw [h]
  cases p <;> cases b <;> rcases k with ⟨_ | _ | _ | k, hk⟩
  exacts [fanS_boxB_false_false_0, fanS_boxB_false_false_1, fanS_boxB_false_false_2, absurd hk
    (by omega),
    fanS_boxB_false_true_0, fanS_boxB_false_true_1, fanS_boxB_false_true_2, absurd hk (by omega),
    fanS_boxB_true_false_0, fanS_boxB_true_false_1, fanS_boxB_true_false_2, absurd hk (by omega),
    fanS_boxB_true_true_0, fanS_boxB_true_true_1, fanS_boxB_true_true_2, absurd hk (by omega)]

end Tile.Construction.Passes.Fan.Level.Boxes
namespace Tile.Construction.Passes.Fan.Level
open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Cbp.GridNodup
open Tile.Construction.Passes.Cbp.Level (toPt)
open Tile.Construction.Passes.Fup.Level (fupLevel readRead)

open Boxes

/-! The checks of each FAN level in parts (`LevelData.ok_of_parts`), one declaration each: a whole
level took 31.8 GB. -/

theorem fanLevel_okBase_false_0 : (fanLevel false 0).okBase = true := by fan_grid_close

theorem fanLevel_okOwn_false_0_0 : (fanLevel false 0).okOwn (false, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_0_0 : (fanLevel false 0).okCross (false, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okOwn_false_0_1 : (fanLevel false 0).okOwn (false, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_0_1 : (fanLevel false 0).okCross (false, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okOwn_false_0_2 : (fanLevel false 0).okOwn (false, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_0_2 : (fanLevel false 0).okCross (false, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okOwn_false_0_3 : (fanLevel false 0).okOwn (true, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_0_3 : (fanLevel false 0).okCross (true, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okOwn_false_0_4 : (fanLevel false 0).okOwn (true, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_0_4 : (fanLevel false 0).okCross (true, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okOwn_false_0_5 : (fanLevel false 0).okOwn (true, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_0_5 : (fanLevel false 0).okCross (true, false, 2) = true := by
  fan_grid_close

theorem fanLevel_ok_false_0 : (fanLevel false 0).ok = true := by
  refine LevelData.ok_of_parts fanLevel_okBase_false_0 fun d hd => ?_
  simp only [fanLevel, fanDom, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨fanLevel_okOwn_false_0_0, fanLevel_okCross_false_0_0⟩,
    ⟨fanLevel_okOwn_false_0_1, fanLevel_okCross_false_0_1⟩,
    ⟨fanLevel_okOwn_false_0_2, fanLevel_okCross_false_0_2⟩,
    ⟨fanLevel_okOwn_false_0_3, fanLevel_okCross_false_0_3⟩,
    ⟨fanLevel_okOwn_false_0_4, fanLevel_okCross_false_0_4⟩,
    ⟨fanLevel_okOwn_false_0_5, fanLevel_okCross_false_0_5⟩]

theorem fanLevel_okBase_false_1 : (fanLevel false 1).okBase = true := by fan_grid_close

theorem fanLevel_okOwn_false_1_0 : (fanLevel false 1).okOwn (false, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_1_0 : (fanLevel false 1).okCross (false, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okOwn_false_1_1 : (fanLevel false 1).okOwn (false, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_1_1 : (fanLevel false 1).okCross (false, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okOwn_false_1_2 : (fanLevel false 1).okOwn (false, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_1_2 : (fanLevel false 1).okCross (false, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okOwn_false_1_3 : (fanLevel false 1).okOwn (true, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_1_3 : (fanLevel false 1).okCross (true, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okOwn_false_1_4 : (fanLevel false 1).okOwn (true, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_1_4 : (fanLevel false 1).okCross (true, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okOwn_false_1_5 : (fanLevel false 1).okOwn (true, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_1_5 : (fanLevel false 1).okCross (true, false, 2) = true := by
  fan_grid_close

theorem fanLevel_ok_false_1 : (fanLevel false 1).ok = true := by
  refine LevelData.ok_of_parts fanLevel_okBase_false_1 fun d hd => ?_
  simp only [fanLevel, fanDom, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨fanLevel_okOwn_false_1_0, fanLevel_okCross_false_1_0⟩,
    ⟨fanLevel_okOwn_false_1_1, fanLevel_okCross_false_1_1⟩,
    ⟨fanLevel_okOwn_false_1_2, fanLevel_okCross_false_1_2⟩,
    ⟨fanLevel_okOwn_false_1_3, fanLevel_okCross_false_1_3⟩,
    ⟨fanLevel_okOwn_false_1_4, fanLevel_okCross_false_1_4⟩,
    ⟨fanLevel_okOwn_false_1_5, fanLevel_okCross_false_1_5⟩]

theorem fanLevel_okBase_false_2 : (fanLevel false 2).okBase = true := by fan_grid_close

theorem fanLevel_okOwn_false_2_0 : (fanLevel false 2).okOwn (false, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_2_0 : (fanLevel false 2).okCross (false, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okOwn_false_2_1 : (fanLevel false 2).okOwn (false, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_2_1 : (fanLevel false 2).okCross (false, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okOwn_false_2_2 : (fanLevel false 2).okOwn (false, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_2_2 : (fanLevel false 2).okCross (false, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okOwn_false_2_3 : (fanLevel false 2).okOwn (true, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_2_3 : (fanLevel false 2).okCross (true, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okOwn_false_2_4 : (fanLevel false 2).okOwn (true, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_2_4 : (fanLevel false 2).okCross (true, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okOwn_false_2_5 : (fanLevel false 2).okOwn (true, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okCross_false_2_5 : (fanLevel false 2).okCross (true, false, 2) = true := by
  fan_grid_close

theorem fanLevel_ok_false_2 : (fanLevel false 2).ok = true := by
  refine LevelData.ok_of_parts fanLevel_okBase_false_2 fun d hd => ?_
  simp only [fanLevel, fanDom, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨fanLevel_okOwn_false_2_0, fanLevel_okCross_false_2_0⟩,
    ⟨fanLevel_okOwn_false_2_1, fanLevel_okCross_false_2_1⟩,
    ⟨fanLevel_okOwn_false_2_2, fanLevel_okCross_false_2_2⟩,
    ⟨fanLevel_okOwn_false_2_3, fanLevel_okCross_false_2_3⟩,
    ⟨fanLevel_okOwn_false_2_4, fanLevel_okCross_false_2_4⟩,
    ⟨fanLevel_okOwn_false_2_5, fanLevel_okCross_false_2_5⟩]

theorem fanLevel_okBase_true_0 : (fanLevel true 0).okBase = true := by fan_grid_close

theorem fanLevel_okOwn_true_0_0 : (fanLevel true 0).okOwn (false, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_0_0 : (fanLevel true 0).okCross (false, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okOwn_true_0_1 : (fanLevel true 0).okOwn (false, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_0_1 : (fanLevel true 0).okCross (false, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okOwn_true_0_2 : (fanLevel true 0).okOwn (false, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_0_2 : (fanLevel true 0).okCross (false, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okOwn_true_0_3 : (fanLevel true 0).okOwn (true, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_0_3 : (fanLevel true 0).okCross (true, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okOwn_true_0_4 : (fanLevel true 0).okOwn (true, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_0_4 : (fanLevel true 0).okCross (true, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okOwn_true_0_5 : (fanLevel true 0).okOwn (true, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_0_5 : (fanLevel true 0).okCross (true, false, 2) = true := by
  fan_grid_close

theorem fanLevel_ok_true_0 : (fanLevel true 0).ok = true := by
  refine LevelData.ok_of_parts fanLevel_okBase_true_0 fun d hd => ?_
  simp only [fanLevel, fanDom, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨fanLevel_okOwn_true_0_0, fanLevel_okCross_true_0_0⟩,
    ⟨fanLevel_okOwn_true_0_1, fanLevel_okCross_true_0_1⟩,
    ⟨fanLevel_okOwn_true_0_2, fanLevel_okCross_true_0_2⟩,
    ⟨fanLevel_okOwn_true_0_3, fanLevel_okCross_true_0_3⟩,
    ⟨fanLevel_okOwn_true_0_4, fanLevel_okCross_true_0_4⟩,
    ⟨fanLevel_okOwn_true_0_5, fanLevel_okCross_true_0_5⟩]

theorem fanLevel_okBase_true_1 : (fanLevel true 1).okBase = true := by fan_grid_close

theorem fanLevel_okOwn_true_1_0 : (fanLevel true 1).okOwn (false, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_1_0 : (fanLevel true 1).okCross (false, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okOwn_true_1_1 : (fanLevel true 1).okOwn (false, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_1_1 : (fanLevel true 1).okCross (false, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okOwn_true_1_2 : (fanLevel true 1).okOwn (false, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_1_2 : (fanLevel true 1).okCross (false, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okOwn_true_1_3 : (fanLevel true 1).okOwn (true, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_1_3 : (fanLevel true 1).okCross (true, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okOwn_true_1_4 : (fanLevel true 1).okOwn (true, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_1_4 : (fanLevel true 1).okCross (true, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okOwn_true_1_5 : (fanLevel true 1).okOwn (true, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_1_5 : (fanLevel true 1).okCross (true, false, 2) = true := by
  fan_grid_close

theorem fanLevel_ok_true_1 : (fanLevel true 1).ok = true := by
  refine LevelData.ok_of_parts fanLevel_okBase_true_1 fun d hd => ?_
  simp only [fanLevel, fanDom, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨fanLevel_okOwn_true_1_0, fanLevel_okCross_true_1_0⟩,
    ⟨fanLevel_okOwn_true_1_1, fanLevel_okCross_true_1_1⟩,
    ⟨fanLevel_okOwn_true_1_2, fanLevel_okCross_true_1_2⟩,
    ⟨fanLevel_okOwn_true_1_3, fanLevel_okCross_true_1_3⟩,
    ⟨fanLevel_okOwn_true_1_4, fanLevel_okCross_true_1_4⟩,
    ⟨fanLevel_okOwn_true_1_5, fanLevel_okCross_true_1_5⟩]

theorem fanLevel_okBase_true_2 : (fanLevel true 2).okBase = true := by fan_grid_close

theorem fanLevel_okOwn_true_2_0 : (fanLevel true 2).okOwn (false, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_2_0 : (fanLevel true 2).okCross (false, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okOwn_true_2_1 : (fanLevel true 2).okOwn (false, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_2_1 : (fanLevel true 2).okCross (false, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okOwn_true_2_2 : (fanLevel true 2).okOwn (false, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_2_2 : (fanLevel true 2).okCross (false, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okOwn_true_2_3 : (fanLevel true 2).okOwn (true, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_2_3 : (fanLevel true 2).okCross (true, false, 0) = true := by
  fan_grid_close

theorem fanLevel_okOwn_true_2_4 : (fanLevel true 2).okOwn (true, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_2_4 : (fanLevel true 2).okCross (true, false, 1) = true := by
  fan_grid_close

theorem fanLevel_okOwn_true_2_5 : (fanLevel true 2).okOwn (true, false, 2) = true := by
  fan_grid_close

theorem fanLevel_okCross_true_2_5 : (fanLevel true 2).okCross (true, false, 2) = true := by
  fan_grid_close

theorem fanLevel_ok_true_2 : (fanLevel true 2).ok = true := by
  refine LevelData.ok_of_parts fanLevel_okBase_true_2 fun d hd => ?_
  simp only [fanLevel, fanDom, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨fanLevel_okOwn_true_2_0, fanLevel_okCross_true_2_0⟩,
    ⟨fanLevel_okOwn_true_2_1, fanLevel_okCross_true_2_1⟩,
    ⟨fanLevel_okOwn_true_2_2, fanLevel_okCross_true_2_2⟩,
    ⟨fanLevel_okOwn_true_2_3, fanLevel_okCross_true_2_3⟩,
    ⟨fanLevel_okOwn_true_2_4, fanLevel_okCross_true_2_4⟩,
    ⟨fanLevel_okOwn_true_2_5, fanLevel_okCross_true_2_5⟩]

theorem fanLevel_ok (p : Bool) (bay : Fin 3) : (fanLevel p bay).OK := by
  apply LevelData.ok_sound
  fin_cases bay <;> cases p
  · exact fanLevel_ok_false_0
  · exact fanLevel_ok_true_0
  · exact fanLevel_ok_false_1
  · exact fanLevel_ok_true_1
  · exact fanLevel_ok_false_2
  · exact fanLevel_ok_true_2

/-! FUP pass 9 against the FAN in parts (`pairOK_of_parts`), one declaration each, like the FAN
levels above. -/

theorem fup_fan_ok_false_0_same_0 :
    pairSameAt (fupLevel 8 false) (fanLevel true 0) 7 readRead (false, false, 0) = true := by
  fan_grid_close

theorem fup_fan_ok_false_0_same_1 :
    pairSameAt (fupLevel 8 false) (fanLevel true 0) 7 readRead (true, false, 0) = true := by
  fan_grid_close

theorem fup_fan_ok_false_0_rest : pairSameRest (fupLevel 8 false) (fanLevel true 0) 7 = true := by
  fan_grid_close

theorem fup_fan_ok_false_0_right_geom :
    pairRight (Tile.Construction.Passes.Fup.Level.fupGeom false) (fanLevel true 0) 7 = true := by
  simp only [pairRight, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _)
      (by decide +kernel))

theorem fup_fan_ok_false_0_right : pairRight (fupLevel 8 false) (fanLevel true 0) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_false_0_right_geom

theorem fup_fan_ok_false_0_left_geom :
    pairLeft (Tile.Construction.Passes.Fup.Level.fupGeom false) (fanLevel true 0) 7 = true := by
  simp only [pairLeft, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _
        | with_reducible exact Boxes.cover_fupGeomLst _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _)
      (by decide +kernel))

theorem fup_fan_ok_false_0_left : pairLeft (fupLevel 8 false) (fanLevel true 0) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_false_0_left_geom

theorem fup_fan_ok_false_0 : pairOK (fupLevel 8 false) (fanLevel true 0) 7 readRead = true := by
  refine pairOK_of_parts (fun d hd => ?_)
    fup_fan_ok_false_0_rest fup_fan_ok_false_0_right fup_fan_ok_false_0_left
  simp only [fupLevel, Tile.Construction.Passes.Fup.Level.fupDom, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  exacts [fup_fan_ok_false_0_same_0, fup_fan_ok_false_0_same_1]

theorem fup_fan_ok_false_1_same_0 :
    pairSameAt (fupLevel 8 false) (fanLevel true 1) 7 readRead (false, false, 0) = true := by
  fan_grid_close

theorem fup_fan_ok_false_1_same_1 :
    pairSameAt (fupLevel 8 false) (fanLevel true 1) 7 readRead (true, false, 0) = true := by
  fan_grid_close

theorem fup_fan_ok_false_1_rest : pairSameRest (fupLevel 8 false) (fanLevel true 1) 7 = true := by
  fan_grid_close

theorem fup_fan_ok_false_1_right_geom :
    pairRight (Tile.Construction.Passes.Fup.Level.fupGeom false) (fanLevel true 1) 7 = true := by
  simp only [pairRight, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _)
      (by decide +kernel))

theorem fup_fan_ok_false_1_right : pairRight (fupLevel 8 false) (fanLevel true 1) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_false_1_right_geom

theorem fup_fan_ok_false_1_left_geom :
    pairLeft (Tile.Construction.Passes.Fup.Level.fupGeom false) (fanLevel true 1) 7 = true := by
  simp only [pairLeft, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _
        | with_reducible exact Boxes.cover_fupGeomLst _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _)
      (by decide +kernel))

theorem fup_fan_ok_false_1_left : pairLeft (fupLevel 8 false) (fanLevel true 1) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_false_1_left_geom

theorem fup_fan_ok_false_1 : pairOK (fupLevel 8 false) (fanLevel true 1) 7 readRead = true := by
  refine pairOK_of_parts (fun d hd => ?_)
    fup_fan_ok_false_1_rest fup_fan_ok_false_1_right fup_fan_ok_false_1_left
  simp only [fupLevel, Tile.Construction.Passes.Fup.Level.fupDom, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  exacts [fup_fan_ok_false_1_same_0, fup_fan_ok_false_1_same_1]

theorem fup_fan_ok_false_2_same_0 :
    pairSameAt (fupLevel 8 false) (fanLevel true 2) 7 readRead (false, false, 0) = true := by
  fan_grid_close

theorem fup_fan_ok_false_2_same_1 :
    pairSameAt (fupLevel 8 false) (fanLevel true 2) 7 readRead (true, false, 0) = true := by
  fan_grid_close

theorem fup_fan_ok_false_2_rest : pairSameRest (fupLevel 8 false) (fanLevel true 2) 7 = true := by
  fan_grid_close

theorem fup_fan_ok_false_2_right_geom :
    pairRight (Tile.Construction.Passes.Fup.Level.fupGeom false) (fanLevel true 2) 7 = true := by
  simp only [pairRight, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _)
      (by decide +kernel))

theorem fup_fan_ok_false_2_right : pairRight (fupLevel 8 false) (fanLevel true 2) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_false_2_right_geom

theorem fup_fan_ok_false_2_left_geom :
    pairLeft (Tile.Construction.Passes.Fup.Level.fupGeom false) (fanLevel true 2) 7 = true := by
  simp only [pairLeft, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _
        | with_reducible exact Boxes.cover_fupGeomLst _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _)
      (by decide +kernel))

theorem fup_fan_ok_false_2_left : pairLeft (fupLevel 8 false) (fanLevel true 2) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_false_2_left_geom

theorem fup_fan_ok_false_2 : pairOK (fupLevel 8 false) (fanLevel true 2) 7 readRead = true := by
  refine pairOK_of_parts (fun d hd => ?_)
    fup_fan_ok_false_2_rest fup_fan_ok_false_2_right fup_fan_ok_false_2_left
  simp only [fupLevel, Tile.Construction.Passes.Fup.Level.fupDom, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  exacts [fup_fan_ok_false_2_same_0, fup_fan_ok_false_2_same_1]

theorem fup_fan_ok_true_0_same_0 :
    pairSameAt (fupLevel 8 true) (fanLevel false 0) 7 readRead (false, false, 0) = true := by
  fan_grid_close

theorem fup_fan_ok_true_0_same_1 :
    pairSameAt (fupLevel 8 true) (fanLevel false 0) 7 readRead (true, false, 0) = true := by
  fan_grid_close

theorem fup_fan_ok_true_0_rest : pairSameRest (fupLevel 8 true) (fanLevel false 0) 7 = true := by
  fan_grid_close

theorem fup_fan_ok_true_0_right_geom :
    pairRight (Tile.Construction.Passes.Fup.Level.fupGeom true) (fanLevel false 0) 7 = true := by
  simp only [pairRight, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _)
      (by decide +kernel))

theorem fup_fan_ok_true_0_right : pairRight (fupLevel 8 true) (fanLevel false 0) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_true_0_right_geom

theorem fup_fan_ok_true_0_left_geom :
    pairLeft (Tile.Construction.Passes.Fup.Level.fupGeom true) (fanLevel false 0) 7 = true := by
  simp only [pairLeft, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _
        | with_reducible exact Boxes.cover_fupGeomLst _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _)
      (by decide +kernel))

theorem fup_fan_ok_true_0_left : pairLeft (fupLevel 8 true) (fanLevel false 0) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_true_0_left_geom

theorem fup_fan_ok_true_0 : pairOK (fupLevel 8 true) (fanLevel false 0) 7 readRead = true := by
  refine pairOK_of_parts (fun d hd => ?_)
    fup_fan_ok_true_0_rest fup_fan_ok_true_0_right fup_fan_ok_true_0_left
  simp only [fupLevel, Tile.Construction.Passes.Fup.Level.fupDom, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  exacts [fup_fan_ok_true_0_same_0, fup_fan_ok_true_0_same_1]

theorem fup_fan_ok_true_1_same_0 :
    pairSameAt (fupLevel 8 true) (fanLevel false 1) 7 readRead (false, false, 0) = true := by
  fan_grid_close

theorem fup_fan_ok_true_1_same_1 :
    pairSameAt (fupLevel 8 true) (fanLevel false 1) 7 readRead (true, false, 0) = true := by
  fan_grid_close

theorem fup_fan_ok_true_1_rest : pairSameRest (fupLevel 8 true) (fanLevel false 1) 7 = true := by
  fan_grid_close

theorem fup_fan_ok_true_1_right_geom :
    pairRight (Tile.Construction.Passes.Fup.Level.fupGeom true) (fanLevel false 1) 7 = true := by
  simp only [pairRight, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _)
      (by decide +kernel))

theorem fup_fan_ok_true_1_right : pairRight (fupLevel 8 true) (fanLevel false 1) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_true_1_right_geom

theorem fup_fan_ok_true_1_left_geom :
    pairLeft (Tile.Construction.Passes.Fup.Level.fupGeom true) (fanLevel false 1) 7 = true := by
  simp only [pairLeft, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _
        | with_reducible exact Boxes.cover_fupGeomLst _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _)
      (by decide +kernel))

theorem fup_fan_ok_true_1_left : pairLeft (fupLevel 8 true) (fanLevel false 1) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_true_1_left_geom

theorem fup_fan_ok_true_1 : pairOK (fupLevel 8 true) (fanLevel false 1) 7 readRead = true := by
  refine pairOK_of_parts (fun d hd => ?_)
    fup_fan_ok_true_1_rest fup_fan_ok_true_1_right fup_fan_ok_true_1_left
  simp only [fupLevel, Tile.Construction.Passes.Fup.Level.fupDom, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  exacts [fup_fan_ok_true_1_same_0, fup_fan_ok_true_1_same_1]

theorem fup_fan_ok_true_2_same_0 :
    pairSameAt (fupLevel 8 true) (fanLevel false 2) 7 readRead (false, false, 0) = true := by
  fan_grid_close

theorem fup_fan_ok_true_2_same_1 :
    pairSameAt (fupLevel 8 true) (fanLevel false 2) 7 readRead (true, false, 0) = true := by
  fan_grid_close

theorem fup_fan_ok_true_2_rest : pairSameRest (fupLevel 8 true) (fanLevel false 2) 7 = true := by
  fan_grid_close

theorem fup_fan_ok_true_2_right_geom :
    pairRight (Tile.Construction.Passes.Fup.Level.fupGeom true) (fanLevel false 2) 7 = true := by
  simp only [pairRight, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _)
      (by decide +kernel))

theorem fup_fan_ok_true_2_right : pairRight (fupLevel 8 true) (fanLevel false 2) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_true_2_right_geom

theorem fup_fan_ok_true_2_left_geom :
    pairLeft (Tile.Construction.Passes.Fup.Level.fupGeom true) (fanLevel false 2) 7 = true := by
  simp only [pairLeft, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true,
    Boxes.fanLevel_dom, Tile.Construction.Passes.Fup.Level.fupGeom_dom, fanDom,
        Tile.Construction.Passes.Fup.Level.fupDom]
  repeat' apply And.intro
  all_goals
    with_reducible exact (Boxes.disjB_of_covers
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _
        | with_reducible exact Boxes.cover_Lst _ _
        | with_reducible exact Boxes.cover_fupGeomS _ _
        | with_reducible exact Boxes.cover_fupGeomFst _
        | with_reducible exact Boxes.cover_fupGeomNL _
        | with_reducible exact Boxes.cover_fupGeomLst _)
      (by first
        | with_reducible exact Boxes.cover_S _ _ _
        | with_reducible exact Boxes.cover_Fst _ _
        | with_reducible exact Boxes.cover_NL _ _)
      (by decide +kernel))

theorem fup_fan_ok_true_2_left : pairLeft (fupLevel 8 true) (fanLevel false 2) 7 = true := by
  rw [← Tile.Construction.Passes.Fup.Level.fupGeom_eq 8]
  exact fup_fan_ok_true_2_left_geom

theorem fup_fan_ok_true_2 : pairOK (fupLevel 8 true) (fanLevel false 2) 7 readRead = true := by
  refine pairOK_of_parts (fun d hd => ?_)
    fup_fan_ok_true_2_rest fup_fan_ok_true_2_right fup_fan_ok_true_2_left
  simp only [fupLevel, Tile.Construction.Passes.Fup.Level.fupDom, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  exacts [fup_fan_ok_true_2_same_0, fup_fan_ok_true_2_same_1]

theorem fup_fan_ok (p : Bool) (bay : Fin 3) :
    pairOK (fupLevel 8 p) (fanLevel (!p) bay) 7 readRead = true := by
  fin_cases bay <;> cases p
  · exact fup_fan_ok_false_0
  · exact fup_fan_ok_true_0
  · exact fup_fan_ok_false_1
  · exact fup_fan_ok_true_1
  · exact fup_fan_ok_false_2
  · exact fup_fan_ok_true_2

end Tile.Construction.Passes.Fan.Level

#print axioms Tile.Construction.Passes.Fan.Level.stationPts_class
#print axioms Tile.Construction.Passes.Fan.Level.fanLevel_ok
#print axioms Tile.Construction.Passes.Fan.Level.fup_fan_ok
