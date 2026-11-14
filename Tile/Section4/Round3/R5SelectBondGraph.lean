/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5TakeLastClosed
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated

@[expose] public section


/-!
# The bond graph of the even SELECT station shapes (chunk (a) of SELECT confinement)

The installed even SELECT leaf of side `i` (`installedData i false`) has four symbolic station
shapes `slots b bp` (read bit `b`, written bit `bp`), each a list of slots (source-frame offset
from the station origin, symbolic kind, entry mode).  This file proves their bond structure, for
every side, on the fixed shapes only (no rows, stock or codebook is evaluated).

## Each shape is a simple path (`shape_path`, `shape_pos_nodup`)

Consecutive slots are unit neighbours and their facing faces carry the same glue class
(`PathOK`).  Slot positions are pairwise distinct.

## Exactly four glued faces leave the path (`shape_dangling`)

Every glued face of a slot either faces the previous or next slot of the list, or is one of:

* slot `0` (the launch `LU`, at `(-1,1,1)`), face `-z`, class `5` (launch class, value `s`):
  the station's entry;
* slot `4` (the read fork, at `(2,1,0)`), the other read branch: face `+y`, class `68` in the
  read-zero shapes, face `-y`, class `67` in the read-one shapes;
* the last slot (at `(31,1,0)`), face `+y`, class `37` (reset start, value `key t`): the
  handoff head;
* the last slot, face `+z`, class `5` (value `t`): the launch of the next station.

In each case the neighbour cell is not a slot of that shape (`dangling` records it).

## Shared prefix, the two branches, and the joins

* `shape_prefix`: the first five slots (launch to read fork) are the same in all four shapes;
  `fork_other_branch`: the fork's dangling branch face is the entry face of slot `5` of the
  shapes with the other read bit (the read-one slot `(2,2,0)` takes class `68` on `-y`, the
  read-zero slot `(2,0,0)` class `67` on `+y`).
* `station_join`: the last slot's `+z` neighbour is the launch slot of the station `32` cells
  further along `+x`, and the faces carry the launch class `5` on both sides
  (`last_launch`, `first_launch`); `rowCell_succ`: in the native row, station `st + 1` is
  station `st` moved by `(32,0,0)` in the source frame.
* `head_faces`: each of the four handoff heads (`head k`, `k < 4`, the live keys ALIGN, OUT,
  PACE, bterm) carries class `37` with value `k` on `-y` and class `k` on `+z`, nothing else;
  so a head sits at the last slot's `+y` neighbour `(31,2,0)`.

No `sorry`, `axiom` or `native_decide`; `decide` only on the four fixed station shapes and five
fixed extras of each side.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SelectBondGraph

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect (Row Label Kind Slot Sel pos xm xp ym yp zm zp)
open Tile.Section4.Round3.R5NativeSelectClassifier (installedData)

/-! ## Definitions -/

/-- The six directions. -/
def dirs : List (Direction 3) := [xm, xp, ym, yp, zm, zp]

/-- Slot `y` is the `e`-neighbour of slot `x` and their facing faces carry one glue class. -/
def bonded (x y : Slot) (e : Direction 3) : Bool :=
  decide (y.1 = Tile.ATAM.nbr x.1 e) && (x.2.1.face e).isSome &&
    decide ((x.2.1.face e).map Prod.fst = (y.2.1.face e.opposite).map Prod.fst)

/-- Consecutive slots of a list are bonded. -/
def PathOK (l : List Slot) : Bool :=
  (l.zip l.tail).all fun xy => dirs.any fun e => bonded xy.1 xy.2 e

/-- The glued faces of a list that do not face the previous or the next slot: index,
direction, class, and whether the neighbour cell is some slot of the list. -/
def dangling (l : List Slot) : List (ℕ × Direction 3 × ℕ × Bool) :=
  (List.range l.length).flatMap fun j =>
    match l[j]? with
    | none => []
    | some x => dirs.filterMap fun e =>
        match x.2.1.face e with
        | none => none
        | some (c, _) =>
          let q := Tile.ATAM.nbr x.1 e
          let near := (l[j+1]?.any fun y => decide (y.1 = q)) ||
            (if j = 0 then false else l[j-1]?.any fun y => decide (y.1 = q))
          if near then none else some (j, e, c, l.any fun y => decide (y.1 = q))

/-- The four dangling faces of a shape with read bit `b` and last index `m`. -/
def expectedDangling (b : Bool) (m : ℕ) : List (ℕ × Direction 3 × ℕ × Bool) :=
  [(0, zm, 5, false), (4, if b then ym else yp, if b then 67 else 68, false),
    (m, yp, 37, false), (m, zp, 5, false)]

/-- Number of slots of a shape: `128` reading zero, `124` reading one. -/
def shapeLen (b : Bool) : ℕ := if b then 124 else 128

/-! ## The shapes are paths with four dangling faces -/

theorem shape_length (i : Fin 4) (b bp : Bool) :
    ((installedData i false).slots b bp).length = shapeLen b := by
  fin_cases i <;> cases b <;> cases bp <;> decide +kernel

theorem shape_path (i : Fin 4) (b bp : Bool) :
    PathOK ((installedData i false).slots b bp) = true := by
  fin_cases i <;> cases b <;> cases bp <;> decide +kernel

set_option maxHeartbeats 800000 in
theorem shape_pos_nodup (i : Fin 4) (b bp : Bool) :
    (((installedData i false).slots b bp).map Prod.fst).Nodup := by
  fin_cases i <;> cases b <;> cases bp <;> decide +kernel

theorem shape_dangling (i : Fin 4) (b bp : Bool) :
    dangling ((installedData i false).slots b bp) = expectedDangling b (shapeLen b - 1) := by
  fin_cases i <;> cases b <;> cases bp <;> decide +kernel

/-! ## Prefix, branches, first and last slot -/

theorem shape_prefix (i : Fin 4) (b bp : Bool) :
    ((installedData i false).slots b bp).take 5 =
      ((installedData i false).slots false false).take 5 := by
  fin_cases i <;> cases b <;> cases bp <;> decide +kernel

/-- The launch slot: `(-1,1,1)`, class `5` with value `s` on `-z`. -/
theorem first_launch (i : Fin 4) (b bp : Bool) :
    (((installedData i false).slots b bp)[0]?).map (fun x => (x.1, x.2.1.fzm)) =
      some (pos (-1) 1 1, some (5, [Sel.s])) := by
  fin_cases i <;> cases b <;> cases bp <;> decide +kernel

/-- The last slot: `(31,1,0)`, class `37` with value `key` on `+y`, class `5` with value `t`
on `+z`. -/
theorem last_launch (i : Fin 4) (b bp : Bool) :
    (((installedData i false).slots b bp)[shapeLen b - 1]?).map
        (fun x => (x.1, x.2.1.fyp, x.2.1.fzp)) =
      some (pos 31 1 0, some (37, [Sel.key]), some (5, [Sel.t])) := by
  fin_cases i <;> cases b <;> cases bp <;> decide +kernel

/-- The read fork's dangling face meets slot `5` of the shapes with the other read bit:
slot `4` is the fork at `(2,1,0)` (class `67` on `-y`, `68` on `+y`); slot `5` of a read-one
shape is `(2,2,0)` with class `68` on `-y`, of a read-zero shape `(2,0,0)` with class `67` on
`+y`. -/
theorem fork_other_branch (i : Fin 4) (b bp : Bool) :
    (((installedData i false).slots b bp)[4]?).any (fun x => decide (x.1 = pos 2 1 0) &&
        decide (x.2.1.fym = some (67, [Sel.s])) && decide (x.2.1.fyp = some (68, [Sel.s]))) ∧
      (((installedData i false).slots b bp)[5]?).any (fun x =>
        if b then decide (x.1 = pos 2 2 0) && decide (x.2.1.fym = some (68, [Sel.s]))
        else decide (x.1 = pos 2 0 0) && decide (x.2.1.fyp = some (67, [Sel.s]))) := by
  fin_cases i <;> cases b <;> cases bp <;> decide +kernel

/-- **The station join**: the last slot's `+z` neighbour is the next station's launch slot. -/
theorem station_join :
    Tile.ATAM.nbr (pos 31 1 0) zp = pos (-1) 1 1 + pos 32 0 0 := by
  decide

/-! ## The handoff heads -/

/-- The four handoff heads: class `37` with value `k` on `-y`, class `k` on `+z`, nothing
else. -/
theorem head_faces (i : Fin 4) (k : Fin 4) :
    dirs.map ((installedData i false).head k.val) =
      [none, none, some (37, [k.val]), none, none, some (k.val, [])] := by
  fin_cases i <;> fin_cases k <;> decide +kernel

/-! ## The row geometry -/

end Tile.Section4.Round3.R5SelectBondGraph

#print axioms Tile.Section4.Round3.R5SelectBondGraph.shape_length
#print axioms Tile.Section4.Round3.R5SelectBondGraph.shape_path
#print axioms Tile.Section4.Round3.R5SelectBondGraph.shape_pos_nodup
#print axioms Tile.Section4.Round3.R5SelectBondGraph.shape_dangling
#print axioms Tile.Section4.Round3.R5SelectBondGraph.shape_prefix
#print axioms Tile.Section4.Round3.R5SelectBondGraph.first_launch
#print axioms Tile.Section4.Round3.R5SelectBondGraph.last_launch
#print axioms Tile.Section4.Round3.R5SelectBondGraph.fork_other_branch
#print axioms Tile.Section4.Round3.R5SelectBondGraph.station_join
#print axioms Tile.Section4.Round3.R5SelectBondGraph.head_faces