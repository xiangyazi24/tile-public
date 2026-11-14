/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralCore

@[expose] public section


/-!
The eight source reader tiles of one FAN station. This is the first physical
piece of `c3_row_repair.reader` after the north17/private/FAN0 relabels.
`north.pitch17_path` moves only cells at or above the destination row
(`y=17/19`), so these reader positions remain at their source coordinates.
The later destination, guide and excursion pieces belong to the same station
family but are not asserted by this module.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore

set_option backward.isDefEq.respectTransparency false in
inductive Role where
  | lu | ln | pb | bl | en | branch | branchBack | branchLow
  deriving DecidableEq, Fintype

def branchY (b : Bool) : Int := if b then 2 else 0

def readerPos (b : Bool) : Role → Position 3
  | .lu => pos (-1) 1 1
  | .ln => pos 0 1 1
  | .pb => pos 1 1 1
  | .bl => pos 1 1 0
  | .en => pos 2 1 0
  | .branch => pos 2 (branchY b) 0
  | .branchBack => pos 1 (branchY b) 0
  | .branchLow => pos 1 (if b then 3 else -1) 0

/-- Exact source faces of the eight reader roles; unused faces are blank.
The branch bit appears only on the source labels that actually encode it. -/
def readerTile (p : Parity) (s : State) (b : Bool) : Role → PhysicalTile 3 Label
  | .lu => fun e =>
      if e = zm then some (.north (.lo p s 3))
      else if e = xp then some (.north (.ln p s 0)) else none
  | .ln => fun e =>
      if e = xm then some (.north (.ln p s 0))
      else if e = xp then some (.north (.ln p s 1)) else none
  | .pb => fun e =>
      if e = xm then some (.north (.ln p s 1))
      else if e = zm then some (.north (.bi p s)) else none
  | .bl => fun e =>
      if e = zp then some (.north (.bi p s))
      else if e = xp then some (.north (.cp p s)) else none
  | .en => fun e =>
      if e = xm then some (.north (.cp p s))
      else if e = ym then some (.north (.branch p s false))
      else if e = yp then some (.north (.branch p s true)) else none
  | .branch => fun e =>
      if e = (if b then ym else yp) then some (.north (.branch p s b))
      else if e = xm then some (.north (.q p s b)) else none
  | .branchBack => fun e =>
      if e = xp then some (.north (.q p s b))
      else if e = (if b then yp else ym) then some (.north (.d p s b)) else none
  | .branchLow => fun e =>
      if e = (if b then ym else yp) then some (.north (.d p s b))
      else if e = xm then some (.north (.sa p s b)) else none

def readerFamily (p : Parity) (s : State) (b : Bool) : Family Label where
  Index := Role
  gen := readerTile p s b

def readerPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
    fun role => (readerPos b role, readerTile p s b role)

theorem lu_to_ln (p : Parity) (s : State) (b : Bool) :
    readerTile p s b .lu xp = readerTile p s b .ln xm := by
  simp [readerTile, xp, xm, zm]

theorem en_to_branch (p : Parity) (s : State) (b : Bool) :
    readerTile p s b .en (if b then yp else ym) =
      readerTile p s b .branch (if b then ym else yp) := by
  cases b <;> simp [readerTile, xp, xm, ym, yp]

theorem branch_to_back (p : Parity) (s : State) (b : Bool) :
    readerTile p s b .branch xm = readerTile p s b .branchBack xp := by
  cases b <;> simp [readerTile, xp, xm, ym, yp]

theorem reader_exit (p : Parity) (s : State) (b : Bool) :
    readerTile p s b .branchLow xm = some (.north (.sa p s b)) := by
  cases b <;> simp [readerTile, xp, xm, ym, yp]

end Tile.Section4.U4.FanStructuralReader

#check @Tile.Section4.U4.FanStructuralReader.lu_to_ln
#check @Tile.Section4.U4.FanStructuralReader.en_to_branch
#check @Tile.Section4.U4.FanStructuralReader.branch_to_back
#check @Tile.Section4.U4.FanStructuralReader.reader_exit
#print axioms Tile.Section4.U4.FanStructuralReader.lu_to_ln
#print axioms Tile.Section4.U4.FanStructuralReader.en_to_branch
#print axioms Tile.Section4.U4.FanStructuralReader.branch_to_back
#print axioms Tile.Section4.U4.FanStructuralReader.reader_exit

/-!
The 63 interior guide tiles between the FAN station's LO3 and decision fork.
`c43_r1_restart_concrete.guide_points` interpolates thirteen axis-aligned
corners into 65 points. The guide starts at native LO3 `(7,1,0)` and ends at
the fork `(31,1,0)`; neither endpoint is a guide tile. The guide labels name
the next control state and parity, independent of the read bit.

The fixed ≤65-point geometry checks below concern only local positions. No
stock rows, face labels, or pass words are enumerated by these checks.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore

abbrev Pt := Int × Int × Int

def axisSegment (a b : Pt) : List Pt :=
  let dx := b.1 - a.1
  let dy := b.2.1 - a.2.1
  let dz := b.2.2 - a.2.2
  if dx != 0 then
    (List.range dx.natAbs).map fun i =>
      (a.1 + (if 0 < dx then 1 else -1) * ((i + 1 : Nat) : Int), a.2.1, a.2.2)
  else if dy != 0 then
    (List.range dy.natAbs).map fun i =>
      (a.1, a.2.1 + (if 0 < dy then 1 else -1) * ((i + 1 : Nat) : Int), a.2.2)
  else
    (List.range dz.natAbs).map fun i =>
      (a.1, a.2.1, a.2.2 + (if 0 < dz then 1 else -1) * ((i + 1 : Nat) : Int))

/-- Axis interpolation keeps the first coordinate between its endpoints. -/
theorem axisSegment_x_between (a b q : Pt) (hq : q ∈ axisSegment a b) :
    min a.1 b.1 ≤ q.1 ∧ q.1 ≤ max a.1 b.1 := by
  by_cases hx0 : b.1 - a.1 = 0
  · have hab : a.1 = b.1 := by omega
    by_cases hy0 : b.2.1 - a.2.1 = 0
    · have hq' : q ∈ (List.range (b.2.2 - a.2.2).natAbs).map (fun i =>
          (a.1, a.2.1,
            a.2.2 + (if 0 < b.2.2 - a.2.2 then 1 else -1) * ((i + 1 : Nat) : Int))) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
    · have hq' : q ∈ (List.range (b.2.1 - a.2.1).natAbs).map (fun i =>
          (a.1,
            a.2.1 + (if 0 < b.2.1 - a.2.1 then 1 else -1) * ((i + 1 : Nat) : Int),
            a.2.2)) := by
        simpa [axisSegment, hx0, hy0] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      simp [hab]
  · by_cases hp : 0 < b.1 - a.1
    · have hablt : a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun i =>
          (a.1 + ((i + 1 : Nat) : Int), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn : i < (b.1 - a.1).natAbs := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [Int.natAbs_of_nonneg (le_of_lt hp)] at hn'
      omega
    · have hneg : b.1 - a.1 < 0 := by omega
      have hablt : ¬a.1 < b.1 := by omega
      have hq' : q ∈ (List.range (b.1 - a.1).natAbs).map (fun (i : Nat) =>
          (a.1 + (-1 + -(i : Int)), a.2.1, a.2.2)) := by
        simpa [axisSegment, hx0, hablt] using hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'
      have hn := List.mem_range.mp hi
      have hn' : (i : Int) < ((b.1 - a.1).natAbs : Int) := by omega
      rw [show b.1 - a.1 = -(a.1 - b.1) by ring, Int.natAbs_neg,
        Int.natAbs_of_nonneg (by omega)] at hn'
      omega

def polyline : List Pt → List Pt
  | [] => []
  | [a] => [a]
  | a :: b :: rest => a :: axisSegment a b ++ (polyline (b :: rest)).drop 1

def guidePoints : List Pt := polyline
  [(7,1,0), (12,1,0), (12,6,0), (12,6,7), (31,6,7),
   (31,9,7), (31,9,6), (31,8,6), (31,7,6), (26,7,6),
   (26,7,0), (26,1,0), (31,1,0)]

theorem guide_length : guidePoints.length = 65 := by decide
theorem guide_start : guidePoints.head? = some (7,1,0) := by decide
theorem guide_end : guidePoints.getLast? = some (31,1,0) := by decide

def sourcePoint (i : Fin 65) : Pt :=
  guidePoints[i.val]'(by simpa [guide_length] using i.isLt)

def prevPoint (i : Fin 63) : Pt := sourcePoint ⟨i.val, by omega⟩
def thisPoint (i : Fin 63) : Pt := sourcePoint ⟨i.val + 1, by omega⟩
def nextPoint (i : Fin 63) : Pt := sourcePoint ⟨i.val + 2, by omega⟩

def toward (a b : Pt) : Direction 3 :=
  if b.1 = a.1 + 1 then xp else
  if b.1 = a.1 - 1 then xm else
  if b.2.1 = a.2.1 + 1 then yp else
  if b.2.1 = a.2.1 - 1 then ym else
  if b.2.2 = a.2.2 + 1 then zp else zm

def incoming (i : Fin 63) : GuidePort :=
  if i.val = 0 then .entrance else .edge ⟨i.val - 1, by omega⟩

def outgoing (i : Fin 63) : GuidePort :=
  if h : i.val + 1 < 63 then .edge ⟨i.val, by omega⟩ else .fork

def guideTile (p : Parity) (next : State) (i : Fin 63) : PhysicalTile 3 Label := fun e =>
  if e = toward (thisPoint i) (prevPoint i) then some (.guide p next (incoming i))
  else if e = toward (thisPoint i) (nextPoint i) then some (.guide p next (outgoing i))
  else none

def guideFamily (p : Parity) (next : State) : Family Label where
  Index := Fin 63
  gen := guideTile p next

def guidePiece (p : Parity) (next : State) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange 63).map fun i =>
    let q := thisPoint i
    (pos q.1 q.2.1 q.2.2, guideTile p next i)

/-- The port exposed by guide tile `i` is the port received by tile `i+1`.
This equality depends on source edge indexing, not a tile-table lookup. -/
theorem guide_port_match (p : Parity) (next : State) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    (.guide p next (outgoing i) : Label) =
      .guide p next (incoming ⟨i.val + 1, hi⟩) := by
  simp [incoming, outgoing, hi]

/-- The source's fixed 65-point guide never immediately reverses. This is a
bounded geometry check, independent of tile labels and the station stock. -/
theorem guide_no_reverse (i : Fin 63) :
    toward (thisPoint i) (prevPoint i) ≠
      toward (thisPoint i) (nextPoint i) := by
  decide +revert

/-- The tile's outgoing physical face carries its source edge label. -/
theorem guide_outgoing_face (p : Parity) (next : State) (i : Fin 63) :
    guideTile p next i (toward (thisPoint i) (nextPoint i)) =
      some (.guide p next (outgoing i)) := by
  simp [guideTile, (guide_no_reverse i).symm]

/-- The next tile exposes the same label on its incoming physical face. -/
theorem guide_incoming_face (p : Parity) (next : State) (i : Fin 63) :
    guideTile p next i (toward (thisPoint i) (prevPoint i)) =
      some (.guide p next (incoming i)) := by
  simp [guideTile]

/-- Consecutive source indices name the same point at their common edge. -/
theorem guide_next_is_successor (i : Fin 63) (hi : i.val + 1 < 63) :
    nextPoint i = thisPoint ⟨i.val + 1, hi⟩ ∧
    thisPoint i = prevPoint ⟨i.val + 1, hi⟩ := by
  constructor <;> simp [nextPoint, thisPoint, prevPoint] <;> congr 1 <;> omega

/-- Every source guide step is unit axis-aligned, so its two tile faces are
opposite. This finite check covers only the 62 adjacent point pairs. -/
theorem guide_adjacent_opposite (i : Fin 63) (hi : i.val + 1 < 63) :
    (toward (thisPoint i) (nextPoint i)).opposite =
      toward (nextPoint i) (thisPoint i) := by
  decide +revert

/-- The physical guide successor reads the preceding tile's exact outgoing
port on the opposite face. -/
theorem guide_successor_face (p : Parity) (next : State) (i : Fin 63)
    (hi : i.val + 1 < 63) :
    guideTile p next ⟨i.val + 1, hi⟩
        ((toward (thisPoint i) (nextPoint i)).opposite) =
      guideTile p next i (toward (thisPoint i) (nextPoint i)) := by
  obtain ⟨hnext, hprev⟩ := guide_next_is_successor i hi
  calc
    guideTile p next ⟨i.val + 1, hi⟩
        ((toward (thisPoint i) (nextPoint i)).opposite)
        = guideTile p next ⟨i.val + 1, hi⟩
            (toward (thisPoint ⟨i.val + 1, hi⟩)
              (prevPoint ⟨i.val + 1, hi⟩)) := by
                rw [guide_adjacent_opposite i hi, hnext, hprev]
    _ = some (.guide p next (incoming ⟨i.val + 1, hi⟩)) :=
      guide_incoming_face p next ⟨i.val + 1, hi⟩
    _ = some (.guide p next (outgoing i)) := by
      exact congrArg some (guide_port_match p next i hi).symm
    _ = guideTile p next i (toward (thisPoint i) (nextPoint i)) :=
      (guide_outgoing_face p next i).symm

end Tile.Section4.U4.FanStructuralGuide

/-!
The station-local FAN store excursion from DST0 to the return-adjacent cell.
Its corners are the source `fanout.geom.excursion_points` with the frozen
bay heights 0, -21, -42. `FanStructuralGuide.polyline` supplies the same
axis interpolation used by the Python recipe. Path length varies with the
three written bits; the index is the dependent finite length of that path.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralExcursion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralMachine

def storedY (b : Bool) : Int := if b then 17 else 19
def approachY (b : Bool) : Int := if b then 16 else 20

def excursionCorners (w : Output) : List Pt :=
  let y0 := storedY w.1
  let y1 := storedY w.2.1
  let y3 := storedY w.2.2
  let a1 := approachY w.2.1
  let a3 := approachY w.2.2
  [(2, y0, -1), (2, y0, -4), (2, a1, -4), (2, a1, -21),
   (2, y1, -21), (2, y1, -25), (2, a3, -25), (2, a3, -42),
   (2, y3, -42), (2, y3, -44), (4, y3, -44), (4, 22, -44),
   (4, 22, -2), (3, 22, -2), (3, y0, -2), (3, y0, -1)]

def excursionPoints (w : Output) : List Pt := polyline (excursionCorners w)

def excursionPoint (w : Output) (i : Fin (excursionPoints w).length) : Pt :=
  (excursionPoints w)[i.val]'i.isLt

def predecessor (w : Output) (i : Fin (excursionPoints w).length) : Pt :=
  if h : i.val = 0 then (2, storedY w.1, 0)
  else excursionPoint w ⟨i.val - 1, by omega⟩

def successor (w : Output) (i : Fin (excursionPoints w).length) : Pt :=
  if h : i.val + 1 < (excursionPoints w).length then
    excursionPoint w ⟨i.val + 1, h⟩
  else (3, storedY w.1, 0)

def incoming {w : Output} (i : Fin (excursionPoints w).length) : ExcursionPort :=
  if i.val = 0 then .entrance else .edge (i.val - 1)

def outgoing (w : Output) (i : Fin (excursionPoints w).length) : ExcursionPort :=
  if i.val + 1 < (excursionPoints w).length then .edge i.val else .exit

def excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) : PhysicalTile 3 Label :=
  let w := output s b
  fun e =>
    if e = toward (excursionPoint w i) (predecessor w i) then
      some (.excursion p s b (incoming i))
    else if e = toward (excursionPoint w i) (successor w i) then
      some (.excursion p s b (outgoing w i))
    else none

def excursionFamily (p : Parity) (s : State) (b : Bool) : Family Label where
  Index := Fin (excursionPoints (output s b)).length
  gen := excursionTile p s b

def excursionPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange (excursionPoints (output s b)).length).map fun i =>
    let q := excursionPoint (output s b) i
    (pos q.1 q.2.1 q.2.2, excursionTile p s b i)

end Tile.Section4.U4.FanStructuralExcursion

/-!
The source `c3_row_repair.store` path before the north17 translation. This
module gives a rule for each role, including a dependent north-run index.
The physical FAN station adds the two north17 bridge tiles and replaces the
DST→RA edge with the excursion; those transformations are separate producers.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine

def sourceStartY (b : Bool) : Int := if b then 3 else -1
def sourceStoreY (w : Bool) : Int := if w then 16 else 18
def storeX (p : Parity) : Int := if p then -1 else 0

/-- `Y - ys - 1` in the source, with `Y=16 or 18` and `ys=3 or -1`. -/
def northRunCount (b w : Bool) : Nat :=
  if b then (if w then 12 else 14) else (if w then 16 else 18)

def tile2 (d₁ : Direction 3) (g₁ : Label)
    (d₂ : Direction 3) (g₂ : Label) : PhysicalTile 3 Label := fun e =>
  if e = d₁ then some g₁ else if e = d₂ then some g₂ else none

def transitionOf (p : Parity) (s : State) (b : Bool) : Transition :=
  transition p s b

def startTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transitionOf p s b
  if p then
    tile2 xp (.north (.sa p s b)) xm (.north (.store tr .saSa2))
  else
    tile2 xp (.north (.sa p s b)) zp (.north (.store tr .saSb))

def startSecondTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transitionOf p s b
  tile2 xp (.north (.store tr .saSa2)) zp (.north (.store tr .saSb))

def bridgeStartTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transitionOf p s b
  tile2 zm (.north (.store tr .saSb)) zp (.north (.store tr .sbSc))

def northCornerTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let tr := transitionOf p s b
  tile2 zm (.north (.store tr .sbSc)) yp (.north (.northPath tr 0))

def northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) : PhysicalTile 3 Label :=
  let tr := transitionOf p s b
  tile2 ym (.north (.northPath tr i.val)) yp (.north (.northPath tr (i.val + 1)))

def evenTerminal (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let tr := transitionOf p s b
  let y := sourceStoreY (output s b).1
  let k := northRunCount b (output s b).1
  [(pos 0 y 2, tile2 ym (.north (.northPath tr k)) xp (.north (.evenJog tr 0))),
   (pos 1 y 2, tile2 xm (.north (.evenJog tr 0)) xp (.north (.evenJog tr 1))),
   (pos 2 y 2, tile2 xm (.north (.evenJog tr 1)) zm (.north (.evenDrop tr 0))),
   (pos 2 y 1, tile2 zp (.north (.evenDrop tr 0)) zm (.north (.evenDrop tr 1))),
   (pos 2 y 0, tile2 zp (.north (.evenDrop tr 1)) xp (.north (.returnPath tr 0)))]

def oddTerminal (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let tr := transitionOf p s b
  let y := sourceStoreY (output s b).1
  let k := northRunCount b (output s b).1
  [(pos (-1) y 2, tile2 ym (.north (.northPath tr k)) zm (.north (.oddRepair tr 0))),
   (pos (-1) y 1, tile2 zp (.north (.oddRepair tr 0)) xp (.north (.oddRepair tr 1))),
   (pos 0 y 1, tile2 xm (.north (.oddRepair tr 1)) xp (.north (.oddRepair tr 2))),
   (pos 1 y 1, tile2 xm (.north (.oddRepair tr 2)) xp (.north (.oddRepair tr 3))),
   (pos 2 y 1, tile2 xm (.north (.oddRepair tr 3)) zm (.north (.oddRepair tr 4))),
   (pos 2 y 0, tile2 zp (.north (.oddRepair tr 4)) xp (.north (.returnPath tr 0)))]

def rawStorePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let ys := sourceStartY b
  let x := storeX p
  let start :=
    [(pos 0 ys 0, startTile p s b)] ++
    (if p then [(pos (-1) ys 0, startSecondTile p s b)] else []) ++
    [(pos x ys 1, bridgeStartTile p s b),
     (pos x ys 2, northCornerTile p s b)]
  let run := (List.finRange (northRunCount b (output s b).1)).map fun i =>
    (pos x (ys + 1 + (i.val : Int)) 2, northRunTile p s b i)
  start ++ run ++
    if p then oddTerminal p s b else evenTerminal p s b

end Tile.Section4.U4.FanStructuralStore

/-!
The source `c3_row_repair.return_path` as a coordinate grammar. Its serial
`return` edges are numbered by path step, followed by the successor state's
`lo` edges. This is the raw path before north17 inserts its second bridge and
before FAN replaces the DST→RA contact with the store excursion.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralGuide

def evenReturnPoints (w : Bool) : List Pt :=
  let y := sourceStoreY w
  let rise :=
    if w then [(3,y,0), (3,17,0), (3,18,0)] else [(3,y,0)]
  rise ++
    [(3,18,1), (3,18,2), (3,18,3)] ++
    (List.range 17).map (fun k => (3, 17 - (k : Int), 3)) ++
    [(3,1,2), (3,1,1), (3,1,0), (4,1,0)]

def oddReturnPoints (w : Bool) : List Pt :=
  let y := sourceStoreY w
  [(3,y,0), (4,y,0), (4,y,1), (4,y,2), (4,y,3)] ++
    (List.range (19 - y).toNat).map (fun k => (4, y + 1 + (k : Int), 3)) ++
    [(5,19,3)] ++
    (List.range 18).map (fun k => (5, 18 - (k : Int), 3)) ++
    [(5,1,2), (5,1,1), (5,1,0), (6,1,0)]

def returnPoints (p : Parity) (w : Bool) : List Pt :=
  if p then oddReturnPoints w else evenReturnPoints w

def returnPoint (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  (returnPoints p w)[i.val]'i.isLt

def predecessor (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  if i.val = 0 then (2, sourceStoreY w, 0)
  else returnPoint p w ⟨i.val - 1, by omega⟩

def successor (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Pt :=
  if h : i.val + 1 < (returnPoints p w).length then
    returnPoint p w ⟨i.val + 1, h⟩
  else if p then (7,1,0) else (5,1,0)

def returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) : PhysicalTile 3 Label :=
  let w := (output s b).1
  let tr := transition p s b
  let q := nextState s b
  fun e =>
    if e = toward (returnPoint p w i) (predecessor p w i) then
      some (.north (.returnPath tr i.val))
    else if e = toward (returnPoint p w i) (successor p w i) then
      some (if i.val + 1 < (returnPoints p w).length then
        .north (.returnPath tr (i.val + 1)) else .north (.lo p q 0))
    else none

def returnFamily (p : Parity) (s : State) (b : Bool) : Family Label where
  Index := Fin (returnPoints p (output s b).1).length
  gen := returnTile p s b

def returnPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange (returnPoints p (output s b).1).length).map fun i =>
    let q := returnPoint p (output s b).1 i
    (pos q.1 q.2.1 q.2.2, returnTile p s b i)

def evenLoTail (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let q := nextState s b
  [(pos 5 1 0, tile2 xm (.north (.lo p q 0)) xp (.north (.lo p q 1))),
   (pos 6 1 0, tile2 xm (.north (.lo p q 1)) xp (.north (.lo p q 2))),
   (pos 7 1 0, tile2 xm (.north (.lo p q 2)) zp (.north (.lo p q 3)))]

def oddLoTail (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let q := nextState s b
  [(pos 7 1 0, tile2 xm (.north (.lo p q 0)) zp (.north (.lo p q 3)))]

def rawReturnPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  returnPiece p s b ++ if p then oddLoTail p s b else evenLoTail p s b

end Tile.Section4.U4.FanStructuralReturn

/-!
The source FAN native station path. It composes Reader, raw Store, raw Return,
and the source excursion. `c3_north_phase_repair.pitch17_path` shifts all
cells at y≥Y by one and inserts exactly two bridge tiles: one at the north
store step and one at the descending return step. `fan_station` then replaces
DST→RA by the excursion and `private_native` gives LO3 its guide face.

This is a typed source generator for one transition. Whole FAN stock and
receiver/route obligations still require family assembly and uniqueness.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralMachine
open Tile.Section4.U4.FanStructuralGuide
open Tile.Section4.U4.FanStructuralExcursion
open Tile.Section4.U4.FanStructuralStore
open Tile.Section4.U4.FanStructuralReturn
open Tile.Section4.U4.FanStructuralReader

def northShift (y : Int) (q : Position 3) : Position 3 :=
  pos (q 0) (q 1 + if y ≤ q 1 then 1 else 0) (q 2)

def storeBridge (p : Parity) (s : State) (b : Bool) :
    Position 3 × PhysicalTile 3 Label :=
  let tr := transition p s b
  let y := sourceStoreY (output s b).1
  (pos (storeX p) y 2,
   tile2 ym (.north (.bridge tr 0 false)) yp (.north (.bridge tr 0 true)))

def changedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  let tr := transition p s b
  let y := sourceStoreY (output s b).1
  fun e =>
    if q = pos (storeX p) (y - 1) 2 ∧ e = yp then
      some (.north (.bridge tr 0 false))
    else if q = pos (storeX p) y 2 ∧ e = ym then
      some (.north (.bridge tr 0 true))
    else if q = pos 2 y 0 ∧ e = xp then none
    else if q = pos 2 y 0 ∧ e = zm then
      some (.excursion p s b .entrance)
    else t e

def nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let y := sourceStoreY (output s b).1
  (rawStorePiece p s b).flatMap fun (q, t) =>
    let translated := (northShift y q, changedStoreTile p s b q t)
    if q = pos (storeX p) y 2 then [storeBridge p s b, translated]
    else [translated]

def returnBridge (p : Parity) (s : State) (b : Bool) :
    Position 3 × PhysicalTile 3 Label :=
  let tr := transition p s b
  let y := sourceStoreY (output s b).1
  let x : Int := if p then 5 else 3
  (pos x y 3,
   tile2 yp (.north (.bridge tr 1 false)) ym (.north (.bridge tr 1 true)))

def crossesDown (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Bool :=
  let here := returnPoint p w i
  let next := successor p w i
  decide (here.2.1 = sourceStoreY w ∧ next.2.1 = sourceStoreY w - 1)

def crossesIn (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Bool :=
  let here := returnPoint p w i
  let prev := predecessor p w i
  decide (here.2.1 = sourceStoreY w - 1 ∧ prev.2.1 = sourceStoreY w)

def changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) : PhysicalTile 3 Label :=
  let w := (output s b).1
  let tr := transition p s b
  let original := returnTile p s b i
  fun e =>
    if i.val = 0 ∧ e = xm then none
    else if i.val = 0 ∧ e = zm then some (.excursion p s b .exit)
    else if crossesDown p w i ∧ e = ym then
      some (.north (.bridge tr 1 false))
    else if crossesIn p w i ∧ e = yp then
      some (.north (.bridge tr 1 true))
    else original e

def nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let w := (output s b).1
  let y := sourceStoreY w
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let translated := (northShift y (pos q.1 q.2.1 q.2.2), changedReturnTile p s b i)
    if crossesDown p w i then [translated, returnBridge p s b]
    else [translated]

def changedLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  fun e =>
    if q = pos 7 1 0 ∧ e = zp then none
    else if q = pos 7 1 0 ∧ e = xp then
      some (.guide p (nextState s b) .entrance)
    else t e

def nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  nativeReturnPath p s b ++
    ((if p then oddLoTail p s b else evenLoTail p s b).map fun (q, t) =>
      (q, changedLoTile p s b q t))

def nativeStationPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  readerPiece p s b ++ nativeStorePiece p s b ++
    excursionPiece p s b ++ nativeReturnPiece p s b

def resetKey (s : State) : ResetKey :=
  if s = .done then .live else .dormant s

/-- The guide's decision fork carries the next control state's LU launch and
the source reset key. Only `done` exposes the live `FAN0.OUT` reset key. -/
def forkTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let q := nextState s b
  fun e =>
    if e = xm then some (.guide p q .fork)
    else if e = zp then some (.north (.lo p q 3))
    else if e = yp then some (.resetStart p (resetKey q))
    else none

def stationPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  nativeStationPiece p s b ++
    guidePiece p (nextState s b) ++
    [(pos 31 1 0, forkTile p s b)]

/-- Physical station types are the image of a semantic transition and a
position in its source-generated path. The image intentionally identifies
duplicate LU/guide types across read bits and transitions. -/
abbrev StationParam := Parity × State × Bool

abbrev StationIndex :=
  Sigma fun p : StationParam => Fin (stationPiece p.1 p.2.1 p.2.2).length

def stationTile (i : StationIndex) : PhysicalTile 3 Label :=
  ((stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt).2

opaque stationIndexFintype : Fintype StationIndex := inferInstance

def stationFamily : Family Label where
  Index := StationIndex
  fintype := stationIndexFintype
  gen := stationTile

theorem lo3_guide_bond (p : Parity) (s : State) (b : Bool)
    (lo3 : PhysicalTile 3 Label) :
    changedLoTile p s b (pos 7 1 0) lo3 xp =
      some (.guide p (nextState s b) .entrance) := by
  rfl

theorem fork_guide_bond (p : Parity) (s : State) (b : Bool) :
    forkTile p s b xm = some (.guide p (nextState s b) .fork) := by
  rfl

/-- A station stock tile is exactly the image of one source path role. This
keeps deliberate duplicate types as one physical stock member. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Section4.U4.FanStructuralStation

#check @Tile.Section4.U4.FanStructuralStation.mem_stationFamily_stock_iff
#check @Tile.Section4.U4.FanStructuralStation.stationFamily
#print axioms Tile.Section4.U4.FanStructuralStation.mem_stationFamily_stock_iff
#check @Tile.Section4.U4.FanStructuralStation.lo3_guide_bond
#check @Tile.Section4.U4.FanStructuralStation.fork_guide_bond
#print axioms Tile.Section4.U4.FanStructuralStation.lo3_guide_bond
#print axioms Tile.Section4.U4.FanStructuralStation.fork_guide_bond
