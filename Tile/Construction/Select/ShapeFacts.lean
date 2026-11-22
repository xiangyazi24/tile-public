/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Fibres
public import Tile.Construction.Family.SelectStock
import Tile.Construction.Select.SlotGeometry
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
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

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

`extraAll_eq`, `launchAll_eq` and `posAll_eq` read only the shapes and the extras, which the
four sides share (`Tile.Construction.Family.Select.evenData_slots`,
`Tile.Construction.Family.Select.evenData_extras`); they are decided once, on `BF.data`.

No `sorry`, `axiom` or `native_decide`; `decide +kernel` only on the fixed shapes and extras.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.ShapeFacts

open Tile.ATAM Tile.Geometry
open Tile.Construction.Select.Select (Row Label Kind Slot Sel Data PTile pos xm xp ym yp zm zp)
open Tile.Construction.Select.Fibres (canon)
open Tile.Construction.Select.BondGraph (shapeLen dirs)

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
      decide (z.2.1 = Tile.Construction.Native.SelectClassifier.commitKind i false bp)) &&
    ((D.slots false bp)[7]?.any fun z => decide (z.1 = pos 1 (-1) 0)) &&
    ((D.slots false bp)[9]?.any fun z => decide (z.1 = pos 0 (-1) 1))) &&
  (shapes.all fun bb => (D.slots bb.1 bb.2)[4]?.any fun z => decide (z.1 = pos 2 1 0)) &&
  ([false, true].all fun bp =>
    (D.slots true bp)[5]?.any fun z => decide (z.1 = pos 2 2 0))

theorem evenData_side (i : Fin 4) :
    Tile.Construction.Family.Select.evenData i =
      { Tile.Construction.Family.Select.evenData 0 with optTable :=
          (Tile.Construction.Family.Select.evenData i).optTable } := by
  fin_cases i <;> rfl

theorem recvAll_opt (D : Data) (o : List (List (Bool × ℕ))) :
    recvAll { D with optTable := o } = recvAll D := rfl

theorem extraAll_opt (D : Data) (o : List (List (Bool × ℕ))) :
    extraAll { D with optTable := o } = extraAll D := rfl

theorem selAll_opt (D : Data) (o : List (List (Bool × ℕ))) :
    selAll { D with optTable := o } = selAll D := rfl

theorem launchAll_opt (D : Data) (o : List (List (Bool × ℕ))) :
    launchAll { D with optTable := o } = launchAll D := rfl

theorem posAll_opt (D : Data) (o : List (List (Bool × ℕ))) :
    posAll { D with optTable := o } = posAll D := rfl

theorem recvAll_eq (i : Fin 4) : recvAll (Tile.Construction.Family.Select.evenData i) = true := by
  have h : recvAll (Tile.Construction.Family.Select.evenData i) =
      recvAll Tile.Construction.Select.Select.BF.data := by
    simp only [recvAll, recvOK, Tile.Construction.Family.Select.evenData_slots i]
  rw [h]
  decide +kernel

theorem extraAll_eq (i : Fin 4) : extraAll (Tile.Construction.Family.Select.evenData i) = true := by
  have h : extraAll (Tile.Construction.Family.Select.evenData i) =
      extraAll Tile.Construction.Select.Select.BF.data := by
    unfold extraAll
    rw [Tile.Construction.Family.Select.evenData_slots i,
        Tile.Construction.Family.Select.evenData_extras i]
  rw [h]
  decide +kernel

theorem launchAll_eq (i : Fin 4) : launchAll (Tile.Construction.Family.Select.evenData i) =
    true := by
  have h : launchAll (Tile.Construction.Family.Select.evenData i) =
      launchAll Tile.Construction.Select.Select.BF.data := by
    unfold launchAll
    rw [Tile.Construction.Family.Select.evenData_slots i,
        Tile.Construction.Family.Select.evenData_extras i]
  rw [h]
  decide +kernel

/-- The position ranges of the even shapes, read off the station corners
(`Tile.Construction.Select.SlotGeometry`). -/
theorem posAll_eq (i : Fin 4) : posAll (Tile.Construction.Family.Select.evenData i) = true := by
  unfold posAll
  rw [Tile.Construction.Family.Select.evenData_slots i]
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
  intro bb _ z hz
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Tile.Construction.Select.SlotGeometry.even_slot_box bb.1 bb.2 z
      hz
  obtain ⟨h8, h9⟩ := Tile.Construction.Select.SlotGeometry.even_off bb.1 bb.2 z hz
  exact ⟨h1, h2, h3, h4, h5, h6, Tile.Construction.Select.SlotGeometry.even_west bb.1 bb.2 z hz, h8,
      h9⟩

/-- The first ten points of an even station polyline, read off its reader corners
(`Tile.Construction.Passes.Cbp.Level.Boxes.readerCorners`): the launch cell, the read fork at index
`4`, the read branch, the commit `(0, y, 0)` at index `8` and the first store cell above it. -/
private def readerPts : Bool → List Tile.Geometry.Segments.Pt
  | false => [(-1, 1, 1), (0, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0), (2, 0, 0), (1, 0, 0),
      (1, -1, 0), (0, -1, 0), (0, -1, 1)]
  | true => [(-1, 1, 1), (0, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0), (2, 2, 0), (1, 2, 0),
      (1, 3, 0), (0, 3, 0), (0, 3, 1)]

/-- The station polyline begins with the reader points (a computation on the corners only). -/
private theorem reader_take (b bp : Bool) :
    (Tile.Geometry.Segments.polyline (Tile.Construction.Passes.Cbp.Level.Boxes.stationCorners false
        b bp)).take 10 =
      readerPts b := by
  cases b <;> cases bp <;> decide

/-- Slot `j < 10` of an even shape sits at reader point `j`
(`Tile.Construction.Select.SlotGeometry.even_points`). -/
private theorem slot_pt (i : Fin 4) (b bp : Bool) (j : ℕ) (hj : j < 10) :
    (((Tile.Construction.Family.Select.evenData i).slots b bp)[j]?).map
        (fun z => Tile.Construction.Passes.Cbp.Level.toPt z.1) =
      (readerPts b)[j]? := by
  rw [Tile.Construction.Family.Select.evenData_slots i, ← List.getElem?_map,
      Tile.Construction.Select.SlotGeometry.even_points,
    ← reader_take b bp, List.getElem?_take_of_lt hj]

/-- A slot position below index `10`, from the reader points. -/
private theorem slot_any (i : Fin 4) (b bp : Bool) (j : ℕ) (hj : j < 10) (x y w : ℤ)
    (h : (readerPts b)[j]? = some (x, y, w)) :
    (((Tile.Construction.Family.Select.evenData i).slots b bp)[j]?).any
        (fun z => decide (z.1 = pos x y w)) =
      true := by
  have h1 := slot_pt i b bp j hj
  rw [h] at h1
  cases hz : ((Tile.Construction.Family.Select.evenData i).slots b bp)[j]? with
  | none => rw [hz] at h1; simp at h1
  | some z =>
      rw [hz] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      have hz1 : z.1 = pos x y w :=
        Tile.Construction.Select.SlotGeometry.toPt_inj (h1.trans
            (Tile.Construction.Select.SlotGeometry.toPt_pos x y w).symm)
      simp [hz1]

/-- The commit slot `8` of a read-zero shape: the installed choice slot
(`Tile.Construction.Native.SelectClassifier.even_commit_getElem`). -/
private theorem commit_slot (i : Fin 4) (bp : Bool) :
    (((Tile.Construction.Family.Select.evenData i).slots false bp)[8]?).any (fun z =>
      decide (z.1 = pos 0 (-1) 0) &&
        decide (z.2.1 = Tile.Construction.Native.SelectClassifier.commitKind i false bp)) =
            true := by
  rw [Tile.Construction.Native.SelectClassifier.even_commit_getElem i bp]
  simp

/-- The commit, its parents, the fork and the read-one choice: the commit slot is the installed
choice slot `8` (`Tile.Construction.Native.SelectClassifier.even_commit_getElem`), the other cells
are reader points of the station corners. -/
theorem commitAll_eq (i : Fin 4) : commitAll i (Tile.Construction.Family.Select.evenData i) =
    true := by
  have h8 := commit_slot i
  unfold commitAll
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, and_assoc]
  refine ⟨h8 false, slot_any i false false 7 (by omega) 1 (-1) 0 rfl,
    slot_any i false false 9 (by omega) 0 (-1) 1 rfl,
    h8 true, slot_any i false true 7 (by omega) 1 (-1) 0 rfl,
    slot_any i false true 9 (by omega) 0 (-1) 1 rfl, ?_,
    slot_any i true false 5 (by omega) 2 2 0 rfl, slot_any i true true 5 (by omega) 2 2 0 rfl⟩
  intro bb _
  cases hb : bb.1
  · exact slot_any i false bb.2 4 (by omega) 2 1 0 rfl
  · exact slot_any i true bb.2 4 (by omega) 2 1 0 rfl

end Tile.Construction.Select.ShapeFacts

#print axioms Tile.Construction.Select.ShapeFacts.recvAll_eq
#print axioms Tile.Construction.Select.ShapeFacts.extraAll_eq
#print axioms Tile.Construction.Select.ShapeFacts.launchAll_eq
#print axioms Tile.Construction.Select.ShapeFacts.posAll_eq
#print axioms Tile.Construction.Select.ShapeFacts.commitAll_eq
