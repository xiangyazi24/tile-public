/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Align.ApBox
import Tile.Construction.Passes.Out.WindowGate
import Tile.Construction.Passes.Fan.ForkSiteNative
import Tile.Construction.Passes.Delay.StageGeometry
import Tile.Construction.Passes.Fan.SegmentSeparation
import Tile.Construction.Native.DispDataPB
import Tile.Construction.Select.TraceProved
import Tile.Geometry.Shear
import Tile.Construction.Passes.Lift.PolylineShear

/-!
# The dispatch envelope, tail part: FUP and FAN

Part T of the producer witness (the paper proof is the docstring of `R5DispEnvWitness`).

* **T0** `postWord_length`: `|postWord v| + 1 = L` (the `h4` step of
  `Tile.Construction.Align.ApBox.mW_add_one` at pass `n + 1`, the final marks).
* **T1** the bases `u = (-49, -A + 52 + 17n, 0)` and `F = u + 9·(0,17,7)`.
* **T2** FUP: every placement is `ofsAt u l + slot(e, k)` (`l ≤ 8`, `placed_desc`), the piece
  cells `x ∈ [-3, 32]` (`pieceOf_x`), `y ∈ [-1, 25]`, `z ∈ [-1, 18]` (`fup_yz`: the slabs of the
  pieces, `Tile.Construction.Passes.Fup.Cells`, read off their sheared box covers),
  `k ≤ ℓ` (`Role`).
* **T3/T4** FAN: stations (template `y ∈ [-1,22]`, `z ∈ [-44,7]`; the positions depend only on
  the parity, read bit and output, `station_fst`; the cells lie in boxes read off the pieces,
  `cover_station`, checked on the corners, `stBoxes_ok`), release prefix,
  `lowerWestRoute` and the head (literal checks), segments (corner boxes of `lowerCorners` and
  the polyline bound `polyline_yz_bounds`, `segment_x_bounds`).
* **T5** gates: FUP below the gate row; stations by the station fact `x = -1 ∧ z ≤ 0 → y ∈ {-1,3}`
  (literal check); release and lower-west by `x`; segments by `segment_left_boundary`; the head
  by a literal check.

No `sorry`, `axiom` or `native_decide`; `decide +kernel` only on fixed literal lists (the FAN
station box corners, the release / lower-west / head point lists).
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Tile.Construction.Intake.DispEnvTail

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Chain.RetentionHome (place vec Lz hz)
open Tile.Construction.Model.Scale (Pt rot)
open Tile.ATAM.R5Service (Macro)
open Tile.Construction.Passes.Fan.StructuralGuide (axisSegment polyline)

/-! ## 1. Literal checks -/

section Literal

open Tile.Construction.Passes.Fup.Tables
open Tile.Construction.Passes.Fup.PassTables
open Tile.Construction.Passes.Fup.RouteTables
open Tile.Construction.Passes.Fup.SeamTables

/-- **FUP piece cells: `y ∈ [-1, 25]`, `z ∈ [-1, 18]`** (all passes, parities, kinds). -/
theorem fup_yz (j : Fin 9) (p : Bool) (a : PieceId) :
    ∀ e ∈ pieceOf j p a, -1 ≤ e.cell.2.1 ∧ e.cell.2.1 ≤ 25 ∧ -1 ≤ e.cell.2.2 ∧
      e.cell.2.2 ≤ 18 := by
  have hyz : ∀ {T : List Tile.Construction.Passes.Fup.PieceGenerated.Entry}
      {L : List Tile.Construction.Passes.Lift.Lift1J.Pt} {x0 x1 : ℤ},
      T.map Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell = L →
      (∀ q ∈ L, Tile.Geometry.Segments.InReg x0 x1 (-1) 25 (-1) 18 q) →
      ∀ e ∈ T, -1 ≤ e.cell.2.1 ∧ e.cell.2.1 ≤ 25 ∧ -1 ≤ e.cell.2.2 ∧ e.cell.2.2 ≤ 18 := by
    intro T L x0 x1 hT hL e he
    have h := slab_of_cells hT hL e he
    simp only [Tile.Geometry.Segments.InReg] at h
    omega
  cases a
  · exact hyz ((stationTable_cells j p false).trans (stationTable_cells0 p false))
      (Tile.Construction.Passes.Fup.Cells.station_slab _ false false)
  · exact hyz ((stationTable_cells j p true).trans (stationTable_cells0 p true))
      (Tile.Construction.Passes.Fup.Cells.station_slab _ true true)
  · exact hyz ((prefixTable_cells j p).trans (prefixTable_cells0 p))
      Tile.Construction.Passes.Fup.Cells.TR_slab
  · exact hyz ((segTable_cells j p false).trans (segTable_cells0 p false))
      (Tile.Construction.Passes.Fup.Cells.seg_slab false)
  · exact hyz ((segTable_cells j p true).trans (segTable_cells0 p true))
      (Tile.Construction.Passes.Fup.Cells.seg_slab true)
  · exact hyz ((headTable_cells j p).trans (headTable_cells0 p))
      Tile.Construction.Passes.Fup.Cells.HR_slab

open Tile.Construction.Passes.Fan.Driver in
/-- The station check of one template (the box and the low-face fact), as a Boolean. -/
def stationOK (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) : Bool :=
  ((fanDriver p).template s b).all fun q =>
    decide ((-1 ≤ q.1 1 ∧ q.1 1 ≤ 22 ∧ -44 ≤ q.1 2 ∧ q.1 2 ≤ 7) ∧
        (q.1 0 = -1 → q.1 2 ≤ 0 → q.1 1 = -1 ∨ q.1 1 = 3))

/-! ### The station positions depend only on the parity, the read bit and the output

A FAN station template (`Tile.Construction.Passes.Fan.Station.stationPiece p s b`) places its tiles
at positions that depend on the control state `s` only through the output `output s b` (the three
written bits): the reader by the read bit, the store column and its terminal by the first written
bit, the excursion by all three, the return path by the first, the guide and the fork not at
all.  `stationPos` lists those positions (the same composition, positions only) and
`station_fst` proves the equality piece by piece, for every state.  The box is then read off
the pieces' boxes (`cover_station`, `stBoxes_ok`), for every parity, read bit and output, with no
template or position list computed. -/

section FanPos

open Tile.Checker.TreeStock (pos)

/-- The position of every element of a mapped list. -/
theorem map_fst_map {α β : Type} (l : List α) (f : α → Position 3 × β) :
    (l.map f).map Prod.fst = l.map (fun a => (f a).1) := by
  rw [List.map_map]
  rfl

/-- Positions of a `flatMap` whose blocks' positions depend only on the position. -/
theorem map_fst_flatMap {α β : Type} (g : Position 3 × α → List (Position 3 × β))
    (h : Position 3 → List (Position 3)) (hg : ∀ x, (g x).map Prod.fst = h x.1) :
    ∀ l : List (Position 3 × α), (l.flatMap g).map Prod.fst = (l.map Prod.fst).flatMap h
  | [] => rfl
  | x :: l => by
      simp only [List.flatMap_cons, List.map_append, List.map_cons, hg x,
        map_fst_flatMap g h hg l]

/-- Positions of a `flatMap` over any list. -/
theorem map_flatMap_any {α β γ : Type} (f : β → γ) (g : α → List β) :
    ∀ l : List α, (l.flatMap g).map f = l.flatMap (fun a => (g a).map f)
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, List.map_append, map_flatMap_any f g l]

theorem all_map_any {α β : Type} (f : α → β) (q : β → Bool) :
    ∀ l : List α, (l.map f).all q = l.all (fun a => q (f a))
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.all_cons, all_map_any f q l]

/-- The reader positions. -/
def readerPosL (b : Bool) : List (Position 3) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
      List Tile.Construction.Passes.Fan.StructuralReader.Role).map
    (Tile.Construction.Passes.Fan.StructuralReader.readerPos b)

theorem reader_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.StructuralReader.readerPiece p s b).map Prod.fst =
        readerPosL b := by
  unfold Tile.Construction.Passes.Fan.StructuralReader.readerPiece readerPosL
  rw [map_fst_map]

/-- The raw store positions, from the read bit `b` and the output `o`. -/
def rawStorePos (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    List (Position 3) :=
  let ys := Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b
  let x := Tile.Construction.Passes.Fan.StructuralStore.storeX p
  let y := Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1
  ([pos 0 ys 0] ++ (if p then [pos (-1) ys 0] else []) ++ [pos x ys 1, pos x ys 2]) ++
    (List.finRange (Tile.Construction.Passes.Fan.StructuralStore.northRunCount b o.1)).map
      (fun i => pos x (ys + 1 + (i.val : ℤ)) 2) ++
    (if p then [pos (-1) y 2, pos (-1) y 1, pos 0 y 1, pos 1 y 1, pos 2 y 1, pos 2 y 0]
      else [pos 0 y 2, pos 1 y 2, pos 2 y 2, pos 2 y 1, pos 2 y 0])

theorem rawStore_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.StructuralStore.rawStorePiece p s b).map Prod.fst =
      rawStorePos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.StructuralStore.rawStorePiece rawStorePos
  cases p
  · simp only [List.map_append, map_fst_map]
    rfl
  · simp only [List.map_append, map_fst_map]
    rfl

/-- The store positions after the north17 shift, with the store bridge. -/
def nativeStorePos (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    List (Position 3) :=
  let y := Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1
  (rawStorePos p b o).flatMap fun q =>
    if q = pos (Tile.Construction.Passes.Fan.StructuralStore.storeX p) y 2 then
      [pos (Tile.Construction.Passes.Fan.StructuralStore.storeX p) y 2,
          Tile.Construction.Passes.Fan.Station.northShift y q]
    else [Tile.Construction.Passes.Fan.Station.northShift y q]

theorem nativeStore_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.Station.nativeStorePiece p s b).map Prod.fst =
      nativeStorePos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.Station.nativeStorePiece nativeStorePos
  dsimp only
  rw [map_fst_flatMap _ _ ?_, rawStore_fst]
  rintro ⟨q, t⟩
  dsimp only
  split_ifs <;> rfl

/-- The excursion positions. -/
def excursionPos (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) : List (Position 3) :=
  (List.finRange (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints o).length).map
      fun i =>
    let q := Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint o i
    pos q.1 q.2.1 q.2.2

theorem excursion_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPiece p s b).map Prod.fst =
      excursionPos (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.StructuralExcursion.excursionPiece excursionPos
  rw [map_fst_map]

/-- The return positions after the north17 shift, with the return bridge, then the LO tail. -/
def nativeReturnPos (p : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    List (Position 3) :=
  let w := o.1
  let y := Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w
  ((List.finRange (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w).length).flatMap
      fun i =>
    let q := Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p w i
    if Tile.Construction.Passes.Fan.Station.crossesDown p w i then
      [Tile.Construction.Passes.Fan.Station.northShift y (pos q.1 q.2.1 q.2.2),
          pos (if p then 5 else 3) y 3]
    else [Tile.Construction.Passes.Fan.Station.northShift y (pos q.1 q.2.1 q.2.2)]) ++
  (if p then [pos 7 1 0] else [pos 5 1 0, pos 6 1 0, pos 7 1 0])

theorem nativeReturn_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.Station.nativeReturnPiece p s b).map Prod.fst =
      nativeReturnPos p (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.Station.nativeReturnPiece
      Tile.Construction.Passes.Fan.Station.nativeReturnPath
    nativeReturnPos
  dsimp only
  rw [List.map_append, map_flatMap_any]
  congr 1
  · congr 1
    funext i
    -- `split_ifs` also splits the bridge's `if p then 5 else 3` on the right only (the left
    -- keeps it inside `returnBridge`), so fix `p` and close the inconsistent branches.
    split_ifs <;> cases p <;> first | rfl | contradiction | simp_all
  · cases p <;> rfl

/-- The guide positions. -/
def guidePos : List (Position 3) :=
  (List.finRange 63).map fun i =>
    let q := Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i
    pos q.1 q.2.1 q.2.2

theorem guide_fst (p : Bool) (next : Tile.Construction.Passes.Fan.Core.State) :
    (Tile.Construction.Passes.Fan.StructuralGuide.guidePiece p next).map Prod.fst = guidePos := by
  unfold Tile.Construction.Passes.Fan.StructuralGuide.guidePiece guidePos
  rw [map_fst_map]

/-- **The positions of a FAN station** of parity `p`, read bit `b` and output `o`. -/
def stationPos (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    List (Position 3) :=
  readerPosL b ++ nativeStorePos p b o ++ excursionPos o ++ nativeReturnPos p o ++ guidePos ++
    [pos 31 1 0]

/-- **The station template's positions are `stationPos`**, for every control state. -/
theorem station_fst (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    (Tile.Construction.Passes.Fan.Station.stationPiece p s b).map Prod.fst =
      stationPos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b) := by
  unfold Tile.Construction.Passes.Fan.Station.stationPiece
      Tile.Construction.Passes.Fan.Station.nativeStationPiece stationPos
  simp only [List.map_append, reader_fst, nativeStore_fst, excursion_fst, nativeReturn_fst,
    guide_fst, List.map_cons, List.map_nil]
  all_goals rfl

/-- The box and the low-face fact on one position. -/
def posOK (x : Position 3) : Bool :=
  decide ((-1 ≤ x 1 ∧ x 1 ≤ 22 ∧ -44 ≤ x 2 ∧ x 2 ≤ 7) ∧
    (x 0 = -1 → x 2 ≤ 0 → x 1 = -1 ∨ x 1 = 3))

/-! ### The station cells lie in boxes, piece by piece

The cells of `stationPos p b o` are covered by the boxes `stBoxes p b o`, read off the pieces
with no cell list computed: point boxes for the reader, the store start and terminal, the LO
tail and the fork; a run box for the store column; their north shifts (`Shear.nsB`) and the
bridge cells for the lifted store and return (`Shear.covers_ins`); the return column by a run
box; the excursion and the guide by the segment boxes of their corners. The station check then
holds box by box (`fanBox`, corners only), for every parity, read bit and output. -/

/-- A lattice position as a cell. -/
def ofPos (x : Position 3) : ℤ × ℤ × ℤ := (x 0, x 1, x 2)

theorem ofPos_pos (a b c : ℤ) : ofPos (pos a b c) = (a, b, c) := rfl

/-- Point boxes of a cell list. -/
def pts (L : List (ℤ × ℤ × ℤ)) : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) := L.map fun q => (q, q)

/-- The store start positions. -/
def startP (p b : Bool) : List (Position 3) :=
  [pos 0 (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b) 0] ++
    (if p then [pos (-1) (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b) 0] else
                []) ++
    [pos (Tile.Construction.Passes.Fan.StructuralStore.storeX p)
        (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b) 1,
     pos (Tile.Construction.Passes.Fan.StructuralStore.storeX p)
         (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b) 2]

/-- The store column's north run. -/
def runP (p b w : Bool) : List (Position 3) :=
  (List.finRange (Tile.Construction.Passes.Fan.StructuralStore.northRunCount b w)).map fun i =>
    pos (Tile.Construction.Passes.Fan.StructuralStore.storeX p)
        (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b + 1 + (i.val : ℤ)) 2

/-- The store terminal positions. -/
def termP (p w : Bool) : List (Position 3) :=
  if p then
    [pos (-1) (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 2,
        pos (-1) (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 1,
     pos 0 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 1,
         pos 1 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 1,
     pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 1,
         pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 0]
  else
    [pos 0 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 2,
        pos 1 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 2,
     pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 2,
         pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 1,
     pos 2 (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 0]

theorem rawStorePos_eq (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    rawStorePos p b o = startP p b ++ runP p b o.1 ++ termP p o.1 := by
  cases p <;> rfl

/-- The boxes of the source store cells. -/
def rawStoreB (p b w : Bool) : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  pts ((startP p b).map ofPos) ++
    [Shear.upBox (Tile.Construction.Passes.Fan.StructuralStore.storeX p)
        (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b + 1) 2
      (Tile.Construction.Passes.Fan.StructuralStore.northRunCount b w)] ++
    pts ((termP p w).map ofPos)

theorem cover_rawStore (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((rawStorePos p b o).map ofPos) (rawStoreB p b o.1) := by
  rw [rawStorePos_eq, List.map_append, List.map_append]
  refine ((Shear.covers_points _).append ?_).append (Shear.covers_points _)
  unfold runP
  simp only [List.map_map, Function.comp_def, ofPos_pos]
  exact Shear.covers_upF (Tile.Construction.Passes.Fan.StructuralStore.storeX p)
      (Tile.Construction.Passes.Fan.StructuralStore.sourceStartY b + 1) 2
    (Tile.Construction.Passes.Fan.StructuralStore.northRunCount b o.1)

/-- The store bridge cell in front of a lifted source cell. -/
def preS (p w : Bool) (q : Position 3) : List (ℤ × ℤ × ℤ) :=
  if q = pos (Tile.Construction.Passes.Fan.StructuralStore.storeX p)
      (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w) 2 then
    [(Tile.Construction.Passes.Fan.StructuralStore.storeX p,
        Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2)]
  else []

theorem nativeStore_cells (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    (nativeStorePos p b o).map ofPos =
      (rawStorePos p b o).flatMap fun q =>
        preS p o.1 q ++ Shear.nsP (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1)
            (ofPos q) :: [] := by
  unfold nativeStorePos
  try dsimp only
  rw [map_flatMap_any]
  congr 1
  funext q
  try dsimp only
  unfold preS
  split_ifs <;> first | rfl | contradiction

theorem cover_store (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((nativeStorePos p b o).map ofPos)
      ((rawStoreB p b o.1).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
          o.1)) ++
        [((Tile.Construction.Passes.Fan.StructuralStore.storeX p,
            Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 2),
          (Tile.Construction.Passes.Fan.StructuralStore.storeX p,
              Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 2))]) := by
  rw [nativeStore_cells]
  refine Shear.covers_ins (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1) ofPos
      (preS p o.1) (fun _ => [])
    _ (cover_rawStore p b o) ?_
  intro q _ d hd
  simp only [List.append_nil, preS] at hd
  split_ifs at hd
  · rw [List.mem_singleton] at hd
    rw [hd]
    exact ⟨_, List.mem_singleton_self _, Segments.inBox_self _⟩
  · simp at hd

/-- The excursion lies in the segment boxes of its corners. -/
theorem cover_excursion (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((excursionPos o).map ofPos)
      (Segments.pieceBoxes (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners
          o)) := by
  intro q hq
  unfold excursionPos at hq
  rw [List.map_map, List.mem_map] at hq
  obtain ⟨i, -, rfl⟩ := hq
  have h :
      Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint o i ∈
          Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints o := by
    unfold Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint
    exact List.getElem_mem ..
  obtain ⟨bx, hbx, hin⟩ :=
    Tile.Construction.Passes.Lift.PolylineShear.covers_polyline
        (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners o) _ h
  exact ⟨bx, hbx, hin⟩

/-- The guide corners (`Tile.Construction.Passes.Fan.StructuralGuide.guidePoints`). -/
def guideCorners : List (ℤ × ℤ × ℤ) :=
  [(7,1,0), (12,1,0), (12,6,0), (12,6,7), (31,6,7),
   (31,9,7), (31,9,6), (31,8,6), (31,7,6), (26,7,6),
   (26,7,0), (26,1,0), (31,1,0)]

theorem guidePoints_eq : Tile.Construction.Passes.Fan.StructuralGuide.guidePoints =
    polyline guideCorners := rfl

/-- The guide lies in the segment boxes of its corners. -/
theorem cover_guide : Segments.Covers (guidePos.map ofPos) (Segments.pieceBoxes guideCorners) := by
  intro q hq
  unfold guidePos at hq
  rw [List.map_map, List.mem_map] at hq
  obtain ⟨i, -, rfl⟩ := hq
  have h : Tile.Construction.Passes.Fan.StructuralGuide.thisPoint i ∈
      Tile.Construction.Passes.Fan.StructuralGuide.guidePoints := by
    unfold Tile.Construction.Passes.Fan.StructuralGuide.thisPoint
        Tile.Construction.Passes.Fan.StructuralGuide.sourcePoint
    exact List.getElem_mem ..
  rw [guidePoints_eq] at h
  obtain ⟨bx, hbx, hin⟩ := Tile.Construction.Passes.Lift.PolylineShear.covers_polyline guideCorners
      _ h
  exact ⟨bx, hbx, hin⟩

/-- The even return points, by pieces. -/
theorem even_pieces (w : Bool) :
    Tile.Construction.Passes.Fan.StructuralReturn.evenReturnPoints w =
      ((if w then [(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0), (3, 17, 0),
          (3, 18, 0)]
        else [(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0)]) ++
        [(3, 18, 1), (3, 18, 2), (3, 18, 3)]) ++
      (List.range 17).map (fun k : ℕ => ((3 : ℤ), (17 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(3, 1, 2), (3, 1, 1), (3, 1, 0), (4, 1, 0)] := by
  unfold Tile.Construction.Passes.Fan.StructuralReturn.evenReturnPoints
  rfl

/-- The odd return points, by pieces. -/
theorem odd_pieces (w : Bool) :
    Tile.Construction.Passes.Fan.StructuralReturn.oddReturnPoints w =
      ([(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0),
          (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0),
        (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 1),
            (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2),
        (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3)] ++
        (List.range (19 - Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w).toNat).map
          (fun k : ℕ => ((4 : ℤ), Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w + 1 +
                          (k : ℤ), (3 : ℤ))) ++
        [(5, 19, 3)]) ++
      (List.range 18).map (fun k : ℕ => ((5 : ℤ), (18 : ℤ) - (k : ℤ), (3 : ℤ))) ++
      [(5, 1, 2), (5, 1, 1), (5, 1, 0), (6, 1, 0)] := by
  unfold Tile.Construction.Passes.Fan.StructuralReturn.oddReturnPoints
  simp only [Shear.map_bind_cast]

/-- The boxes of the source return cells. -/
def rawReturnB (p w : Bool) : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  if p then
    pts ([(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0),
        (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0),
        (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 1),
            (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2),
        (4, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3)] ++
        (List.range (19 - Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w).toNat).map
          (fun k : ℕ => ((4 : ℤ), Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w + 1 +
                          (k : ℤ), (3 : ℤ))) ++
        [(5, 19, 3)]) ++
      [Shear.downBox 5 18 3 18] ++ pts [(5, 1, 2), (5, 1, 1), (5, 1, 0), (6, 1, 0)]
  else
    pts ((if w then [(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0),
        (3, 17, 0), (3, 18, 0)]
        else [(3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 0)]) ++
        [(3, 18, 1), (3, 18, 2), (3, 18, 3)]) ++
      [Shear.downBox 3 17 3 17] ++ pts [(3, 1, 2), (3, 1, 1), (3, 1, 0), (4, 1, 0)]

theorem cover_return (p w : Bool) :
    Segments.Covers (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w)
        (rawReturnB p w) := by
  cases p
  · change Segments.Covers (Tile.Construction.Passes.Fan.StructuralReturn.evenReturnPoints w) _
    rw [even_pieces]
    exact ((Shear.covers_points _).append (Shear.covers_down 3 17 3 17)).append
      (Shear.covers_points _)
  · change Segments.Covers (Tile.Construction.Passes.Fan.StructuralReturn.oddReturnPoints w) _
    rw [odd_pieces]
    exact ((Shear.covers_points _).append (Shear.covers_down 5 18 3 18)).append
      (Shear.covers_points _)

theorem finRange_returnPoint (p w : Bool) :
    (List.finRange (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w).length).map
      (Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p w) =
          Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w := by
  first
    | exact List.finRange_map_get (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p w)
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp [Tile.Construction.Passes.Fan.StructuralReturn.returnPoint])

/-- The return bridge cell after a lifted return cell. -/
def postR (p w : Bool) (i : Fin (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p
    w).length) :
    List (ℤ × ℤ × ℤ) :=
  if Tile.Construction.Passes.Fan.Station.crossesDown p w i then
    [(if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3)]
  else []

/-- The LO tail cells. -/
def loC (p : Bool) : List (ℤ × ℤ × ℤ) :=
  if p then [(7, 1, 0)] else [(5, 1, 0), (6, 1, 0), (7, 1, 0)]

theorem nativeReturn_cells (p : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    (nativeReturnPos p o).map ofPos =
      (List.finRange (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints p
          o.1).length).flatMap (fun i =>
        ([] : List (ℤ × ℤ × ℤ)) ++
          Shear.nsP (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1)
            (Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p o.1 i) :: postR p o.1 i) ++
                loC p := by
  unfold nativeReturnPos
  dsimp only
  rw [List.map_append, map_flatMap_any]
  congr 1
  · congr 1
    funext i
    try dsimp only
    unfold postR
    cases Tile.Construction.Passes.Fan.Station.crossesDown p o.1 i <;> rfl
  · cases p <;> rfl

theorem cover_nativeReturn (p : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((nativeReturnPos p o).map ofPos)
      (((rawReturnB p o.1).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
          o.1)) ++
        [((if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 3),
          (if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1,
              3))]) ++ pts (loC p)) := by
  rw [nativeReturn_cells]
  refine Segments.Covers.append ?_ (Shear.covers_points _)
  refine Shear.covers_ins (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1)
    (Tile.Construction.Passes.Fan.StructuralReturn.returnPoint p o.1) (fun _ => []) (postR p o.1) _
        ?_ ?_
  · rw [finRange_returnPoint]
    exact cover_return p o.1
  · intro i _ d hd
    simp only [List.nil_append, postR] at hd
    -- case on the crossing only: `split_ifs` would also split the bridge column `if p`
    by_cases hc : Tile.Construction.Passes.Fan.Station.crossesDown p o.1 i = true
    · rw [if_pos hc, List.mem_singleton] at hd
      rw [hd]
      exact ⟨_, List.mem_singleton_self _, Segments.inBox_self _⟩
    · rw [if_neg hc] at hd
      simp at hd

/-- **The boxes of the FAN station** of parity `p`, read bit `b` and output `o`. -/
def stBoxes (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  pts ((readerPosL b).map ofPos) ++
    ((rawStoreB p b o.1).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
        o.1)) ++
      [((Tile.Construction.Passes.Fan.StructuralStore.storeX p,
          Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 2),
        (Tile.Construction.Passes.Fan.StructuralStore.storeX p,
            Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 2))]) ++
    Segments.pieceBoxes (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners o) ++
    (((rawReturnB p o.1).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
        o.1)) ++
      [((if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 3),
        (if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY o.1, 3))]) ++
            pts (loC p)) ++
    Segments.pieceBoxes guideCorners ++ pts ([pos 31 1 0].map ofPos)

/-- **The station cells lie in the station boxes.** -/
theorem cover_station (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    Segments.Covers ((stationPos p b o).map ofPos) (stBoxes p b o) := by
  unfold stationPos stBoxes
  simp only [List.map_append]
  exact (((((Shear.covers_points _).append (cover_store p b o)).append (cover_excursion o)).append
    (cover_nativeReturn p o)).append cover_guide).append (Shear.covers_points _)

/-- A box inside the station box, whose part on the low face `x = -1, z ≤ 0` is a single row
`y = -1` or `y = 3`. -/
def fanBox (bx : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)) : Bool :=
  decide (-1 ≤ min bx.1.2.1 bx.2.2.1 ∧ max bx.1.2.1 bx.2.2.1 ≤ 22 ∧
    -44 ≤ min bx.1.2.2 bx.2.2.2 ∧ max bx.1.2.2 bx.2.2.2 ≤ 7 ∧
    (min bx.1.1 bx.2.1 ≤ -1 → -1 ≤ max bx.1.1 bx.2.1 → min bx.1.2.2 bx.2.2.2 ≤ 0 →
      (min bx.1.2.1 bx.2.2.1 = -1 ∧ max bx.1.2.1 bx.2.2.1 = -1) ∨
        (min bx.1.2.1 bx.2.2.1 = 3 ∧ max bx.1.2.1 bx.2.2.1 = 3)))

theorem posOK_of_box {bx : (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)} {x : Position 3} (h : fanBox bx = true)
    (hc : Segments.InBox bx.1 bx.2 (ofPos x)) : posOK x = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := of_decide_eq_true h
  unfold Segments.InBox at hc
  simp only [ofPos] at hc
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  unfold posOK
  refine decide_eq_true ⟨⟨by omega, by omega, by omega, by omega⟩, fun hx hz => ?_⟩
  rcases h5 (by omega) (by omega) (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; omega
  · right; omega

/-- Every box of a concatenation. -/
theorem ball_append {L M : List ((ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ))}
    (hL : ∀ bx ∈ L, fanBox bx = true) (hM : ∀ bx ∈ M, fanBox bx = true) :
    ∀ bx ∈ L ++ M, fanBox bx = true :=
  fun bx hbx => (List.mem_append.mp hbx).elim (hL bx) (hM bx)

/-! Corner checks, one per piece. -/

theorem reader_boxes (b : Bool) : ∀ bx ∈ pts ((readerPosL b).map ofPos), fanBox bx = true := by
  cases b <;> decide +kernel

theorem store_boxes (p b w : Bool) :
    ∀ bx ∈
        (rawStoreB p b w).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
        w)) ++
      [((Tile.Construction.Passes.Fan.StructuralStore.storeX p,
          Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2),
        (Tile.Construction.Passes.Fan.StructuralStore.storeX p,
            Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 2))],
      fanBox bx = true := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem excursion_boxes (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    ∀ bx ∈ Segments.pieceBoxes (Tile.Construction.Passes.Fan.StructuralExcursion.excursionCorners
        o), fanBox bx = true := by
  obtain ⟨a, c, d⟩ := o
  cases a <;> cases c <;> cases d <;> decide +kernel

theorem return_boxes (p w : Bool) :
    ∀ bx ∈
        ((rawReturnB p w).map (Shear.nsB (Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY
        w)) ++
      [((if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3),
        (if p then 5 else 3, Tile.Construction.Passes.Fan.StructuralStore.sourceStoreY w, 3))]) ++
            pts (loC p),
      fanBox bx = true := by
  cases p <;> cases w <;> decide +kernel

theorem guide_boxes : ∀ bx ∈ Segments.pieceBoxes guideCorners, fanBox bx = true := by
  decide +kernel

theorem fork_boxes : ∀ bx ∈ pts ([pos 31 1 0].map ofPos), fanBox bx = true := by
  decide +kernel

theorem stBoxes_ok (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    ∀ bx ∈ stBoxes p b o, fanBox bx = true := by
  unfold stBoxes
  exact ball_append (ball_append (ball_append (ball_append (ball_append (reader_boxes b)
    (store_boxes p b o.1)) (excursion_boxes o)) (return_boxes p o.1)) guide_boxes) fork_boxes

/-- **Every FAN station shape satisfies the station check**, for every parity, read bit and
output, read off the boxes. -/
theorem stationPos_ok (p b : Bool) (o : Tile.Construction.Passes.Fan.StructuralMachine.Output) :
    (stationPos p b o).all posOK = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨bx, hbx, hin⟩ := cover_station p b o (ofPos x) (List.mem_map_of_mem hx)
  exact posOK_of_box (stBoxes_ok p b o bx hbx) hin

theorem stationOK_all : ∀ (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool),
    stationOK p s b = true := by
  intro p s b
  have h : (stationPos p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b)).all posOK =
      true :=
    stationPos_ok p b (Tile.Construction.Passes.Fan.StructuralMachine.output s b)
  rw [← station_fst, all_map_any] at h
  exact h

end FanPos

open Tile.Construction.Passes.Fan.Driver in
/-- **FAN station templates**: `y ∈ [-1, 22]`, `z ∈ [-44, 7]`, and the station fact on the low
`x` face: `x = -1 ∧ z ≤ 0 → y ∈ {-1, 3}`. -/
theorem station_box (p : Bool) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    ∀ q ∈ (fanDriver p).template s b,
      (-1 ≤ q.1 1 ∧ q.1 1 ≤ 22 ∧ -44 ≤ q.1 2 ∧ q.1 2 ≤ 7) ∧
        (q.1 0 = -1 → q.1 2 ≤ 0 → q.1 1 = -1 ∨ q.1 1 = 3) := by
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp (stationOK_all p s b) q hq)

/-- **The head**: `x ∈ [-3, 1]`, `y ∈ [8, 25]`, `z ∈ [-43, 11]`, and no head cell is a gate. -/
theorem head_box : ∀ j, j < (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length →
    (-3 ≤ Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 0 ∧
      Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 0 ≤ 1 ∧
      8 ≤ Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 1 ∧
      Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 1 ≤ 25 ∧
      -43 ≤ Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 2 ∧
      Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j 2 ≤ 11) ∧
    ∀ k : Fin 3, Tile.Construction.Passes.Fan.HeadSegments.headPositionNat j ≠
      Tile.Checker.TreeStock.pos (-1) 18 (-(21 * (k.val : ℤ))) := by
  decide +kernel

end Literal

/-! ## 2. Polylines keep their corners' `y`/`z` box -/

/-- Axis interpolation keeps the third coordinate between its endpoints. -/
theorem axisSegment_z_between (a b q : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (hq : q ∈ axisSegment a b) : min a.2.2 b.2.2 ≤ q.2.2 ∧ q.2.2 ≤ max a.2.2 b.2.2 := by
  by_cases hx0 : b.1 - a.1 = 0
  · by_cases hy0 : b.2.1 - a.2.1 = 0
    · by_cases hp : 0 < b.2.2 - a.2.2
      · have hlt : a.2.2 < b.2.2 := by omega
        have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun i =>
            (a.1, a.2.1, a.2.2 + ((i + 1 : Nat) : Int))) := by
          simpa [axisSegment, hx0, hy0, hp, hlt] using hq
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
        have hn : i < (b.2.2 - a.2.2).natAbs := List.mem_range.mp hi
        have hn' : (i : Int) < ((b.2.2 - a.2.2).natAbs : Int) := by omega
        rw [Int.natAbs_of_nonneg (le_of_lt hp)] at hn'
        simp only
        omega
      · have hz0 : b.2.2 - a.2.2 ≤ 0 := by omega
        have hnlt : ¬ a.2.2 < b.2.2 := by omega
        have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun (i : Nat) =>
            (a.1, a.2.1, a.2.2 + (-1 + -(i : Int)))) := by
          simpa [axisSegment, hx0, hy0, hp, hnlt] using hq
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
        have hn := List.mem_range.mp hi
        have hn' : (i : Int) < ((b.2.2 - a.2.2).natAbs : Int) := by omega
        rw [show b.2.2 - a.2.2 = -(a.2.2 - b.2.2) by ring, Int.natAbs_neg,
          Int.natAbs_of_nonneg (by omega)] at hn'
        simp only
        omega
    · have hq' : q ∈ (List.range (b.2.1 - a.2.1).natAbs).map (fun i =>
          (a.1, a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * ((i + 1 : Nat) : Int),
            a.2.2)) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      exact ⟨min_le_left _ _, le_max_left _ _⟩
  · have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun i =>
        (a.1 + (if 0 < b.1 - a.1 then 1 else -1) * ((i + 1 : Nat) : Int), a.2.1, a.2.2)) := by
      simpa [axisSegment, hx0] using hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
    exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- **A polyline stays in every `y`/`z` box containing its corners.** -/
theorem polyline_yz_bounds (xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (ylo yhi zlo zhi : Int) :
    (∀ q ∈ xs, ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi ∧ zlo ≤ q.2.2 ∧ q.2.2 ≤ zhi) →
    ∀ q ∈ polyline xs, ylo ≤ q.2.1 ∧ q.2.1 ≤ yhi ∧ zlo ≤ q.2.2 ∧ q.2.2 ≤ zhi := by
  induction xs with
  | nil => simp [polyline]
  | cons a xs ih =>
    intro h q hq
    cases xs with
    | nil =>
      simp only [polyline, List.mem_singleton] at hq
      subst q
      exact h a (by simp)
    | cons b rest =>
      simp only [polyline, List.mem_cons, List.mem_append, or_assoc] at hq
      rcases hq with rfl | hs | ht
      · exact h q (by simp)
      · have ha := h a (by simp)
        have hb := h b (by simp)
        have hy := Tile.Construction.Passes.Delay.StageGeometry.axisSegment_y_between a b q hs
        have hz := axisSegment_z_between a b q hs
        have hyl := le_min ha.1 hb.1
        have hyu := max_le ha.2.1 hb.2.1
        have hzl := le_min ha.2.2.1 hb.2.2.1
        have hzu := max_le ha.2.2.2 hb.2.2.2
        omega
      · exact ih (fun r hr => h r (List.mem_cons_of_mem a hr))
          q (List.mem_of_mem_drop ht)

/-! ## 3. The FUP stage decomposes into passes -/


/-! ## 4. The bases and the word length -/

section Bases



/-- `ofsAt u l = u + l·(0,17,7)` (coordinates). -/
theorem ofsAt_c (u : Position 3) (l : ℕ) :
    Tile.Construction.Passes.Fup.Stage.ofsAt u l 0 = u 0 ∧
      Tile.Construction.Passes.Fup.Stage.ofsAt u l 1 = u 1 + 17 * (l : ℤ) ∧
      Tile.Construction.Passes.Fup.Stage.ofsAt u l 2 = u 2 + 7 * (l : ℤ) := by
  have h := Tile.Construction.Passes.Fan.ForkSiteNative.ofsAt_coords u l
  refine ⟨?_, ?_, ?_⟩ <;> rw [h] <;>
    simp
        [Tile.Construction.Passes.Fup.Seam.V,
        Tile.Construction.Passes.Fup.PieceGenerated.pos] <;> ring

end Bases

end Tile.Construction.Intake.DispEnvTail

#print axioms Tile.Construction.Intake.DispEnvTail.fup_yz
#print axioms Tile.Construction.Intake.DispEnvTail.station_box
#print axioms Tile.Construction.Intake.DispEnvTail.head_box
#print axioms Tile.Construction.Intake.DispEnvTail.polyline_yz_bounds