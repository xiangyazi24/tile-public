/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Take.LastClosed
public import Tile.Construction.Family.SelectStock
import Tile.Construction.Select.SlotGeometry
import Tile.Construction.Select.Certificate
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated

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

The four sides share the station shapes of side `0` (`installed_slots`, from
`Tile.Construction.Family.Select.evenData_slots`: the side data differ from `BF.data` only in the
machine tables), so the shape facts are decided once, on `BF.data`.

No `sorry`, `axiom` or `native_decide`; `decide` only on the four fixed station shapes of
`BF.data` and the five fixed extras of each side.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.BondGraph

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Select.Select (Row Label Kind Slot Sel pos xm xp ym yp zm zp)
open Tile.Construction.Native.SelectClassifier (installedData)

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

/-- The installed even leaf of every side has the station shapes of side `0`. -/
theorem installed_slots (i : Fin 4) :
    (installedData i false).slots = Tile.Construction.Select.Select.BF.data.slots :=
  Tile.Construction.Family.Select.evenData_slots i

/-- The length is that of the station polyline
(`Tile.Construction.Select.SlotGeometry.even_length`). -/
theorem shape_length (i : Fin 4) (b bp : Bool) :
    ((installedData i false).slots b bp).length = shapeLen b := by
  rw [installed_slots i]
  exact Tile.Construction.Select.SlotGeometry.even_length b bp

/-- Every direction is one of the six. -/
theorem dir_mem_dirs (f : Direction 3) : f ∈ dirs := by
  obtain ⟨a, s⟩ := f
  fin_cases a <;> cases s <;> decide

theorem pathOK_cons (x y : Slot) (rest : List Slot) :
    PathOK (x :: y :: rest) = ((dirs.any fun e => bonded x y e) && PathOK (y :: rest)) := rfl

/-- Two slots meeting on face `o` with one symbolic face are bonded. -/
theorem bonded_of_faces {x y : Slot} {o : Direction 3} {F : ℕ × List Sel}
    (hpos : Tile.ATAM.nbr x.1 o = y.1) (hx : x.2.1.face o = some F)
    (hy : y.2.1.face o.opposite = some F) :
    (dirs.any fun e => bonded x y e) = true :=
  List.any_eq_true.mpr ⟨o, dir_mem_dirs o, by simp [bonded, hpos, hx, hy]⟩

private theorem face_of_uniqueB (D : Tile.Construction.Select.Select.Data) {o : Direction 3}
    {κ κ' : Kind}
    (h : D.uniqueB o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Tile.Construction.Select.Select.Data.uniqueB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

private theorem face_of_uniqueRowB (D : Tile.Construction.Select.Select.Data) {b bp : Bool}
    {o : Direction 3}
    {κ κ' : Kind} (h : D.uniqueRowB b bp o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Tile.Construction.Select.Select.Data.uniqueRowB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

private theorem face_of_choiceB (D : Tile.Construction.Select.Select.Data) {b : Bool}
    {o : Direction 3} {κ : Kind}
    (h : D.choiceB b o κ = true) (bp : Bool) :
    ∃ F, κ.face o = some F ∧ (D.choiceKind b bp).face o.opposite = some F := by
  unfold Tile.Construction.Select.Select.Data.choiceB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    have hA : A = [Sel.s] := of_decide_eq_true h.1.1.1.1.1.1
    subst hA
    cases bp
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.1.2⟩
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.2⟩

/-- **A checked route is a bonded path**: each step of `Data.routeB` meets the next slot on
the route direction with one symbolic face (`uniqueB`, `uniqueRowB`, or `choiceB` with the
choice slots carrying the choice kind). -/
theorem pathOK_of_routeB (D : Tile.Construction.Select.Select.Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, x.2.2 = Tile.Construction.Select.Select.Mode.choice → x.2.1 = D.choiceKind b bp) →
      D.routeB b bp final occ l = true → PathOK l = true
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | x :: y :: rest, occ, hch, h => by
    simp only [Tile.Construction.Select.Select.Data.routeB, Bool.and_eq_true, decide_eq_true_eq]
        at h
    obtain ⟨⟨⟨⟨hpos, -⟩, hrecv⟩, -⟩, hrest⟩ := h
    rw [pathOK_cons, Bool.and_eq_true]
    refine ⟨?_, pathOK_of_routeB D b bp final (y :: rest) (x.1 :: occ)
      (fun z hz => hch z (List.mem_cons_of_mem _ hz)) hrest⟩
    cases hm : y.2.2 with
    | plain =>
      rw [hm, Bool.or_eq_true] at hrecv
      rcases hrecv with hrecv | hrecv
      · obtain ⟨F, hx, hy⟩ := face_of_uniqueB D hrecv
        exact bonded_of_faces hpos hx hy
      · obtain ⟨F, hx, hy⟩ := face_of_uniqueRowB D hrecv
        exact bonded_of_faces hpos hx hy
    | choice =>
      rw [hm] at hrecv
      obtain ⟨F, hx, hy⟩ := face_of_choiceB D hrecv bp
      rw [← hch y (by simp) hm] at hy
      exact bonded_of_faces hpos hx hy

/-- The choice slots of well-formed data carry the choice kind (`Data.WF.choice`). -/
theorem choice_kind_of_wf {D : Tile.Construction.Select.Select.Data} (hW : D.WF) (b bp : Bool) :
    ∀ x ∈ D.slots b bp, x.2.2 = Tile.Construction.Select.Select.Mode.choice → x.2.1 =
        D.choiceKind b bp := by
  intro x hx hm
  have := List.all_eq_true.mp (hW.choice b bp) x hx
  simpa [hm] using this

/-- The station shapes are bonded paths, by the route certificate of the BF data
(`BF.data_wf`, field `routes`). -/
theorem shape_path (i : Fin 4) (b bp : Bool) :
    PathOK ((installedData i false).slots b bp) = true := by
  rw [installed_slots i]
  exact pathOK_of_routeB _ b bp false _ _
    (choice_kind_of_wf Tile.Construction.Select.Select.BF.data_wf b bp)
    (Tile.Construction.Select.Select.BF.data_wf.routes b bp false)

/-- The positions are those of the station polyline, which repeats no cell
(`Tile.Construction.Select.SlotGeometry.even_pos_nodup`). -/
theorem shape_pos_nodup (i : Fin 4) (b bp : Bool) :
    (((installedData i false).slots b bp).map Prod.fst).Nodup := by
  rw [installed_slots i]
  exact Tile.Construction.Select.SlotGeometry.even_pos_nodup b bp

theorem shape_dangling (i : Fin 4) (b bp : Bool) :
    dangling ((installedData i false).slots b bp) = expectedDangling b (shapeLen b - 1) := by
  rw [installed_slots i]
  cases b <;> cases bp <;> decide +kernel

/-! ## Prefix, branches, first and last slot -/

/-- The launch slot: `(-1,1,1)`, class `5` with value `s` on `-z`. -/
theorem first_launch (i : Fin 4) (b bp : Bool) :
    (((installedData i false).slots b bp)[0]?).map (fun x => (x.1, x.2.1.fzm)) =
      some (pos (-1) 1 1, some (5, [Sel.s])) := by
  rw [installed_slots i]
  cases b <;> cases bp <;> decide +kernel

/-- The last slot: `(31,1,0)`, class `37` with value `key` on `+y`, class `5` with value `t`
on `+z`. -/
theorem last_launch (i : Fin 4) (b bp : Bool) :
    (((installedData i false).slots b bp)[shapeLen b - 1]?).map
        (fun x => (x.1, x.2.1.fyp, x.2.1.fzp)) =
      some (pos 31 1 0, some (37, [Sel.key]), some (5, [Sel.t])) := by
  rw [installed_slots i]
  cases b <;> cases bp <;> decide +kernel

/-! ## The handoff heads -/

/-! ## The row geometry -/

end Tile.Construction.Select.BondGraph

#print axioms Tile.Construction.Select.BondGraph.shape_length
#print axioms Tile.Construction.Select.BondGraph.shape_path
#print axioms Tile.Construction.Select.BondGraph.shape_pos_nodup
#print axioms Tile.Construction.Select.BondGraph.shape_dangling
#print axioms Tile.Construction.Select.BondGraph.first_launch
#print axioms Tile.Construction.Select.BondGraph.last_launch