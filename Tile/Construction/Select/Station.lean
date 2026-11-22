/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Fast
public import Tile.Construction.Select.Generated
public import Tile.Construction.Select.BF0oGenerated
public import Tile.Geometry.Segments
import all Tile.Construction.Select.Generated
import all Tile.Construction.Select.BF0oGenerated

@[expose] public section

/-!
# The BF station shapes as corner polylines

The four shapes `(b, bp)` of the two side-`0` station stocks (`BF` for parity `e`, `BF0o` for
parity `o`) are one rule: the cells of a shape are the polyline through its corners

* the reader, through the read-bit choice `b` (`readerCorners`);
* the store and return run, through the written bit `bp` (`storeCorners`; the parity-`o`
  stock enters its store at `x = -1`, the elbow is applied later by
  `Tile.Construction.Passes.Cbp.Elbow.elbow`);
* the guide shared by all shapes (`guideCorners`);

and the only slot that is not `Mode.plain` is the fork `forkIdx b`, entered as `Mode.choice`.

`station_rule` is the one comparison of the installed stocks with this rule. From the rule:

* `station_nodup`: no shape repeats a cell (its segment boxes are pairwise apart,
  `Segments.nodup_polyline`);
* `station_geom`: every cell satisfies the zero-origin extent `geomPt` (every segment box
  does, `geomBox_sound`);
* `exit_not_mem`: neither exit cell lies on a shape;
* `slot_mode_choice`: a slot entered as `Mode.choice` is the fork slot.

The corner lists of the parity-`e` stock are those of `Tile.Construction.Passes.Cbp.Level.Boxes`
(reader, store, guide).
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BFStation

open Tile.Geometry
open Tile.Geometry.Segments (Pt polyline polyFrom segPairs pieceBoxes InBox Covers
  covers_polyline nodup_polyline)
open Tile.Checker.TreeStock (tripleKey)

/-! ## 1. The rule -/

/-- Reader corners through the read-bit choice `b`. -/
def readerCorners (b : Bool) : List Pt :=
  let y : Int := if b then 3 else -1
  let c : Int := if b then 2 else 0
  [(-1, 1, 1), (1, 1, 1), (1, 1, 0), (2, 1, 0),
    (2, c, 0), (1, c, 0), (1, y, 0), (0, y, 0)]

/-- Store and return corners of the stock of parity `odd` (before the elbow). -/
def storeCorners (odd b bp : Bool) : List Pt :=
  let y : Int := if b then 3 else -1
  let h : Int := if bp then 17 else 19
  if odd then
    [(-1, y, 0), (-1, y, 2), (-1, h, 2), (-1, h, 1),
      (2, h, 1), (2, h, 0), (4, h, 0), (4, h, 3), (4, 20, 3),
      (5, 20, 3), (5, 1, 3), (5, 1, 0)]
  else
    [(0, y, 2), (0, h, 2), (2, h, 2), (2, h, 0), (3, h, 0)] ++
      (if bp then [(3, 19, 0)] else []) ++
      [(3, 19, 3), (3, 1, 3), (3, 1, 0)]

/-- The guide corners shared by all shapes. -/
def guideCorners : List Pt :=
  [(12, 1, 0), (12, 6, 0), (12, 6, 7), (31, 6, 7), (31, 9, 7),
    (31, 9, 6), (31, 7, 6), (26, 7, 6), (26, 7, 0), (26, 1, 0), (31, 1, 0)]

/-- The corners of shape `(b, bp)` of the stock of parity `odd`. -/
def stationCorners (odd b bp : Bool) : List Pt :=
  readerCorners b ++ storeCorners odd b bp ++ guideCorners

/-- The index of the fork (the choice slot): the last reader corner for `b = false`, the
read-bit branch cell `(2, 2, 0)` for `b = true`. -/
def forkIdx (b : Bool) : ℕ := if b then 5 else 8

/-- The entry modes of a shape: `Mode.choice` at the fork, `Mode.plain` elsewhere. -/
def modeRule (odd b bp : Bool) : List Mode :=
  (List.replicate (polyline (stationCorners odd b bp)).length Mode.plain).set (forkIdx b)
    Mode.choice

/-- The station stock of parity `odd` on side `0`. -/
def stock : Bool → Data
  | false => BF.data
  | true => BF0o.data

/-! ## 2. The installed stocks are the rule -/

/-- **The installed shapes are the rule**: the cells are the corner polyline, the modes are
`modeRule`. The one comparison with the installed literal shapes. -/
theorem station_rule (odd b bp : Bool) :
    (((stock odd).slots b bp).map Prod.fst).map tripleKey = polyline (stationCorners odd b bp) ∧
      ((stock odd).slots b bp).map (fun s => s.2.2) = modeRule odd b bp := by
  cases odd <;> cases b <;> cases bp <;> exact ⟨rfl, by decide +kernel⟩

/-- The fork slot carries the choice kind (one entry per shape). -/
theorem fork_kind (odd b bp : Bool) :
    (((stock odd).slots b bp)[forkIdx b]?).map (fun s => s.2.1) =
      some ((stock odd).choiceKind b bp) := by
  cases odd <;> cases b <;> cases bp <;> rfl

/-! ## 3. Facts from the rule -/

/-- **No shape repeats a cell**: the half-open segment boxes are pairwise apart and the first
corner lies in none of them. -/
theorem station_nodup (odd b bp : Bool) : (polyline (stationCorners odd b bp)).Nodup := by
  cases odd <;> cases b <;> cases bp <;>
    exact nodup_polyline (by decide +kernel) (by decide +kernel)

/-- `Data.geomB` on a coordinate triple. -/
def geomPt (q : Pt) : Bool :=
  decide (-1 ≤ q.1) && decide (q.1 ≤ 31) &&
  (!(decide (q.1 = -1)) || (decide (q.2.2 ≤ 2) && !(decide (q = (-1, 1, 0))))) &&
  (!(decide (q.1 = 31)) || decide (q = (31, 1, 0)) || decide (6 ≤ q.2.2))

theorem geomB_eq (p : Position 3) : Data.geomB p = geomPt (tripleKey p) := by
  rw [← geomF_eq]
  have h1 : tripleKey (pos (-1) 1 0) = (-1, 1, 0) := rfl
  have h2 : tripleKey (pos 31 1 0) = (31, 1, 0) := rfl
  unfold geomF geomPt
  rw [h1, h2]
  all_goals rfl

/-- The extent test on a box: every cell of the box passes `geomPt`. -/
def geomBox (bx : Pt × Pt) : Bool :=
  let x0 := min bx.1.1 bx.2.1
  let x1 := max bx.1.1 bx.2.1
  let y0 := min bx.1.2.1 bx.2.2.1
  let y1 := max bx.1.2.1 bx.2.2.1
  let z0 := min bx.1.2.2 bx.2.2.2
  let z1 := max bx.1.2.2 bx.2.2.2
  decide (-1 ≤ x0) && decide (x1 ≤ 31) &&
  (!(decide (x0 = -1)) ||
    (decide (z1 ≤ 2) && !(decide (y0 ≤ 1 ∧ 1 ≤ y1 ∧ z0 ≤ 0 ∧ 0 ≤ z1)))) &&
  (!(decide (x1 = 31)) || (decide (y0 = 1 ∧ y1 = 1 ∧ z0 = 0 ∧ z1 = 0)) || decide (6 ≤ z0))

theorem geomBox_sound {bx : Pt × Pt} {q : Pt} (hq : InBox bx.1 bx.2 q)
    (h : geomBox bx = true) : geomPt q = true := by
  obtain ⟨⟨ax, ay, az⟩, ⟨bvx, bvy, bvz⟩⟩ := bx
  obtain ⟨qx, qy, qz⟩ := q
  simp only [InBox] at hq
  simp only [geomBox, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at h
  simp only [geomPt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Prod.mk.injEq]
  omega

/-- **Every cell of a shape passes the extent test**: so does every segment box. -/
theorem station_geom (odd b bp : Bool) :
    ∀ q ∈ polyline (stationCorners odd b bp), geomPt q = true := by
  have hb : ∀ bx ∈ pieceBoxes (stationCorners odd b bp), geomBox bx = true := by
    apply List.all_eq_true.mp
    cases odd <;> cases b <;> cases bp <;> decide +kernel
  intro q hq
  obtain ⟨bx, hbx, hin⟩ := covers_polyline _ q hq
  exact geomBox_sound hin (hb bx hbx)

/-- Neither exit cell lies on a shape (it fails the extent test). -/
theorem exit_not_mem (odd b bp final : Bool) :
    tripleKey (Data.exitPos final) ∉ polyline (stationCorners odd b bp) := by
  intro h
  have hg := station_geom odd b bp _ h
  cases final <;> revert hg <;> decide

/-- A slot entered as `Mode.choice` is the fork slot. -/
theorem slot_mode_choice (odd b bp : Bool) (i : ℕ) (hi : i < ((stock odd).slots b bp).length)
    (hm : (((stock odd).slots b bp)[i]).2.2 = Mode.choice) : i = forkIdx b := by
  have h := congrArg (fun l => l[i]?) (station_rule odd b bp).2
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi] at h
  by_contra hne
  rw [modeRule, List.getElem?_set_ne (Ne.symm hne), List.getElem?_replicate] at h
  split at h <;> simp_all

/-! ## 4. The `Data.WF` fields of the shapes -/

/-- No shape repeats a cell, and the exit cell is not on it (`Data.WF.nodup`). -/
theorem data_nodup (odd : Bool) : ∀ b bp final : Bool,
    ((((stock odd).slots b bp).map Prod.fst) ++ [Data.exitPos final]).Nodup := by
  intro b bp final
  apply List.Nodup.of_map tripleKey
  rw [List.map_append, List.map_cons, List.map_nil, (station_rule odd b bp).1]
  exact Tile.Geometry.Segments.nodup_append_single (station_nodup odd b bp)
    (exit_not_mem odd b bp final)

/-- Every cell of a shape passes the extent test (`Data.WF.geometry`). -/
theorem data_geometry (odd : Bool) : ∀ b bp : Bool,
    ((stock odd).slots b bp).all (fun x => Data.geomB x.1) = true := by
  intro b bp
  apply List.all_eq_true.mpr
  intro x hx
  simp only [geomB_eq]
  apply station_geom odd b bp
  rw [← (station_rule odd b bp).1]
  exact List.mem_map_of_mem (List.mem_map_of_mem hx)

/-- The fork slot is in its shape and carries the choice kind. -/
theorem fork_mem (odd b bp : Bool) :
    ∃ i, ∃ hi : i < ((stock odd).slots b bp).length, i = forkIdx b ∧
      (((stock odd).slots b bp)[i]).2.1 = (stock odd).choiceKind b bp := by
  have h := fork_kind odd b bp
  rcases hx : ((stock odd).slots b bp)[forkIdx b]? with _ | x
  · rw [hx] at h
    simp at h
  · rw [hx] at h
    obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hx
    refine ⟨forkIdx b, hi, rfl, ?_⟩
    rw [hget]
    simpa using h

/-- A slot entered as `Mode.choice` carries the choice kind (`Data.WF.choice`). -/
theorem data_choice (odd : Bool) : ∀ b bp : Bool, ((stock odd).slots b bp).all (fun x =>
    !(decide (x.2.2 = Mode.choice)) || decide (x.2.1 = (stock odd).choiceKind b bp)) = true := by
  intro b bp
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  by_cases hm : (((stock odd).slots b bp)[i]).2.2 = Mode.choice
  · have hi' := slot_mode_choice odd b bp i hi hm
    obtain ⟨j, hj, hjf, hk⟩ := fork_mem odd b bp
    subst hi' hjf
    simp [hk]
  · simp [hm]

/-- Some slot carries the choice kind (`Data.WF.choiceMem`). -/
theorem data_choiceMem (odd : Bool) : ∀ b bp : Bool,
    ((stock odd).slots b bp).any (fun x => decide (x.2.1 = (stock odd).choiceKind b bp)) =
      true := by
  intro b bp
  obtain ⟨i, hi, -, hk⟩ := fork_mem odd b bp
  apply List.any_eq_true.mpr
  exact ⟨_, List.getElem_mem hi, by simp [hk]⟩

end Tile.Construction.Select.Select.BFStation
