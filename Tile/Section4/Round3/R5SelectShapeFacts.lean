/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5SelectFibres
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData

@[expose] public section


/-!
# Static facts of the even SELECT shapes used by confinement (chunk (c), part 1)

All statements are about the four fixed even station shapes `(evenData i).slots b bp` and the five
fixed extras of each side; each is a Boolean check closed by `decide +kernel` per side, then
to be unpacked into Prop form by the confinement induction.

* `recvAll_eq` (receiver position): across any glued face of a slot that is not one of the three
  station boundary faces (`LU` `-z`; last slot `+y`, `+z`), every slot of **any** shape carrying
  the same canonical class on the opposite face sits at the neighbouring position; its value list
  is the same selector list; and the "after the choice" status passes across the bond
  except over the choice cell itself (the commit `(0,-1,0)` of a read-zero shape) or into the
  read-one choice `(2,2,0)` from the fork.
* `extraAll_eq`: no extra carries such a class on the opposite face.
* `selAll_eq`: every glued face other than the last slot's `+y`/`+z` has selector list `[s]`,
  `[s, t]` or `[t]`.  (The station tail carries only `t`: a tail tile does not determine its
  row's source state.)
* `launchAll_eq`: class `5` on `+z` only at the
  last slot `(31,1,0)`, on `-z` only at `LU` `(-1,1,1)`; no slot has class `37` on `-y`; no extra
  has class `5` on `±z`; an extra with class `37` on `-y` carries one value `< 4` (a head).
* `posAll_eq`: slot positions lie in `x ∈ [-1,31]`, `y ∈ [-1,19]`,
  `z ∈ [0,7]`; the only `x = -1` slot is `(-1,1,1)`; no slot is at `(31,1,1)` or `(31,2,0)`.
* `commitAll_eq`: the read-zero shapes have the commit `(0,-1,0)` at index `8` (kind
  `commitKind i false bp`), its entry parent `(1,-1,0)` at `7` and its store parent `(0,-1,1)`
  at `9`; the fork `(2,1,0)` is index `4` and the read-one choice `(2,2,0)` index `5`.

"After the choice": index `> 8` in a read-zero shape, index `≥ 5` in a read-one shape (the
read-one choice itself counts as after: at a site station it is never filled by a correct run).

No `sorry`, `axiom` or `native_decide`; `decide +kernel` only on the fixed shapes and extras.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SelectShapeFacts

open Tile.ATAM Tile.Geometry Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)
open Tile.Section4.Round3.R5SelectFibres (canon)
open Tile.Section4.Round3.R5SelectBondGraph (shapeLen dirs)

/-- The four shapes. -/
def shapes : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

theorem mem_shapes (b bp : Bool) : (b, bp) ∈ shapes := by
  cases b <;> cases bp <;> decide

/-- The three station boundary faces: `LU`'s `-z`, the last slot's `+y` and `+z`. -/
def boundary (b : Bool) (j : ℕ) (f : Direction 3) : Bool :=
  (j == 0 && f == zm) || (j == shapeLen b - 1 && (f == yp || f == zp))

/-- After the choice. -/
def after (b : Bool) (j : ℕ) : Bool := if b then 5 ≤ j else 8 < j

/-- The canonical class of a face. -/
def cls (κ : Kind) (f : Direction 3) : Option ℕ := (κ.face f).map (fun x => canon x.1)

/-- The receiver-position check of one glued face `(A, j, y, f)`. -/
def recvOK (D : Data) (b : Bool) (j : ℕ) (y : Slot) (f : Direction 3) (c : ℕ) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).zipIdx.all fun zj =>
    if cls zj.1.2.1 f.opposite = some (canon c) then
      decide (zj.1.1 = Tile.ATAM.nbr y.1 f) &&
        (!(after bb.1 zj.2) || after b j || (b == false && j == 8) ||
          (j == 4 && bb.1 == true && zj.2 == 5)) &&
        ((zj.1.2.1.face f.opposite).map Prod.snd == (y.2.1.face f).map Prod.snd)
    else true

/-- The receiver-position check over every non-boundary glued face. -/
def recvAll (D : Data) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).zipIdx.all fun yj => dirs.all fun f =>
    match yj.1.2.1.face f with
    | some (c, _) => boundary bb.1 yj.2 f || recvOK D bb.1 yj.2 yj.1 f c
    | none => true

/-- No extra receives a non-boundary glued face. -/
def extraAll (D : Data) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).zipIdx.all fun yj => dirs.all fun f =>
    match yj.1.2.1.face f with
    | some (c, _) => boundary bb.1 yj.2 f ||
        D.extras.all fun t => (t f.opposite).map (fun x => canon x.1) != some (canon c)
    | none => true

/-- Value lists start with `s` except on the last slot's `+y`/`+z`. -/
def selAll (D : Data) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).zipIdx.all fun yj => dirs.all fun f =>
    match yj.1.2.1.face f with
    | some (_, A) => (yj.2 == shapeLen bb.1 - 1 && (f == yp || f == zp)) ||
        A == [Sel.s] || A == [Sel.s, Sel.t] || A == [Sel.t]
    | none => true

/-- The launch and head classes. -/
def launchAll (D : Data) : Bool :=
  (shapes.all fun bb => (D.slots bb.1 bb.2).zipIdx.all fun zj =>
    (cls zj.1.2.1 zp != some 5 ||
      (zj.2 == shapeLen bb.1 - 1 && decide (zj.1.1 = pos 31 1 0))) &&
    (cls zj.1.2.1 zm != some 5 || (zj.2 == 0 && decide (zj.1.1 = pos (-1) 1 1))) &&
    (cls zj.1.2.1 ym != some 37)) &&
  (D.extras.all fun t =>
    (t zp).map (fun x => canon x.1) != some 5 && (t zm).map (fun x => canon x.1) != some 5 &&
    match t ym with
    | some (c, A) => c != 37 || (A.length == 1 && A.all (· < 4))
    | none => true)

/-- Position ranges. -/
def posAll (D : Data) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).all fun z =>
    decide (-1 ≤ z.1 0) && decide (z.1 0 ≤ 31) && decide (-1 ≤ z.1 1) && decide (z.1 1 ≤ 19) &&
      decide (0 ≤ z.1 2) && decide (z.1 2 ≤ 7) &&
      (decide (z.1 0 ≠ -1) || decide (z.1 = pos (-1) 1 1)) &&
      decide (z.1 ≠ pos 31 1 1) && decide (z.1 ≠ pos 31 2 0)

/-- The commit, its parents, the fork and the read-one choice. -/
def commitAll (i : Fin 4) (D : Data) : Bool :=
  ([false, true].all fun bp =>
    ((D.slots false bp)[8]?.any fun z => decide (z.1 = pos 0 (-1) 0) &&
      decide (z.2.1 = R5NativeSelectClassifier.commitKind i false bp)) &&
    ((D.slots false bp)[7]?.any fun z => decide (z.1 = pos 1 (-1) 0)) &&
    ((D.slots false bp)[9]?.any fun z => decide (z.1 = pos 0 (-1) 1))) &&
  (shapes.all fun bb => (D.slots bb.1 bb.2)[4]?.any fun z => decide (z.1 = pos 2 1 0)) &&
  ([false, true].all fun bp =>
    (D.slots true bp)[5]?.any fun z => decide (z.1 = pos 2 2 0))

set_option maxHeartbeats 800000 in
theorem recvAll_eq (i : Fin 4) : recvAll (FamilySelect.evenData i) = true := by
  fin_cases i <;> decide +kernel

theorem extraAll_eq (i : Fin 4) : extraAll (FamilySelect.evenData i) = true := by
  fin_cases i <;> decide +kernel

theorem selAll_eq (i : Fin 4) : selAll (FamilySelect.evenData i) = true := by
  fin_cases i <;> decide +kernel

theorem launchAll_eq (i : Fin 4) : launchAll (FamilySelect.evenData i) = true := by
  fin_cases i <;> decide +kernel

theorem posAll_eq (i : Fin 4) : posAll (FamilySelect.evenData i) = true := by
  fin_cases i <;> decide +kernel

theorem commitAll_eq (i : Fin 4) : commitAll i (FamilySelect.evenData i) = true := by
  fin_cases i <;> decide +kernel

end Tile.Section4.Round3.R5SelectShapeFacts

#print axioms Tile.Section4.Round3.R5SelectShapeFacts.recvAll_eq
#print axioms Tile.Section4.Round3.R5SelectShapeFacts.extraAll_eq
#print axioms Tile.Section4.Round3.R5SelectShapeFacts.selAll_eq
#print axioms Tile.Section4.Round3.R5SelectShapeFacts.launchAll_eq
#print axioms Tile.Section4.Round3.R5SelectShapeFacts.posAll_eq
#print axioms Tile.Section4.Round3.R5SelectShapeFacts.commitAll_eq
