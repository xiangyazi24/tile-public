/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.Lift1RouteJBase
import all Tile.Construction.Passes.Lift.Lift1RouteJBase
import all Init.Prelude
import all Init.Core
import all Init.Data.Bool
import all Init.Data.Zero
import all Init.Data.Cast
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.Int.Basic
import all Init.Data.Fin.Basic
import all Init.Data.Fin.Fold
import all Init.Data.List.Basic
import all Init.Data.List.Lemmas
import all Init.Data.List.FinRange
import all Init.Data.List.OfFn
import all Init.Data.Array.Basic
import all Init.Data.Array.DecidableEq
import all Init.GetElem

@[expose] public section


/-!
# G4 census, the LIFT_1 keyed route families

The pass-`0` route tiles are the five sheared blocks `TR`, `LoR true`, `WR`, `LoR false`, `HR`
(`Tile.Construction.Passes.Fup.TypedFamily.routeTiles`).  Each block is a parameter-free piece; its
labels, shear labels included, are written here family by family from the block definitions:

* tail (`tailPieceR`, `tailForkTileR`): `resetStart`, `tailEdge i` for `i < 12`, `tailFork`,
  `lowerStart true`, `upperStart`;
* lower path (`lowerPieceR first`): `lowerStart first`, `lowerEdge first i` for `i ≤ 45` except the
  two shear crossings `10`, `35` (the path crosses the plane `y = 13` up and back down), whose glue
  becomes `shear (lowerEdge first h) k`, `k < 8`; `westIn`;
* west run (`westPieceR`, `middleForkTileR`): `westIn`, `westEdge i` for `i < 29`, `westArrive`,
  `lowerStart false`, `upperStart`;
* head (`headPieceR`): `upperStart`, `headEdge i` for `i ≤ 49` except the shear crossing `11`
  (`shear (headEdge 11) k`, `k < 8`), `launch`.

`route_census`: a label occurs on the route tiles iff it is in `routeLabs`; one evaluation of the
five blocks.  Checked first on `scripts/data/fup-pass0-typed.tsv` (ranges and holes per family).
Plain file, not imported by `Tile`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4CensusRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1RouteJ

/-- `l` is the label of some face of some move of `ms`. -/
def OccR (l : LR) (ms : List MoveR) : Prop := ∃ m ∈ ms, ∃ e, m.2 e = some l

/-- All labels on the faces of some moves (with repetition). -/
def labsR (ms : List MoveR) : List LR :=
  ms.flatMap fun m => [m.2 xm, m.2 xp, m.2 ym, m.2 yp, m.2 zm, m.2 zp].filterMap id

theorem occR_labs (l : LR) (ms : List MoveR) : OccR l ms ↔ l ∈ labsR ms := by
  unfold labsR
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, e, he⟩
    refine ⟨m, hm, List.mem_filterMap.mpr ⟨m.2 e, ?_, he⟩⟩
    exact Tile.Checker.TreeStock.Stock.dir_cases
      (fun e => m.2 e ∈ [m.2 xm, m.2 xp, m.2 ym, m.2 yp, m.2 zm, m.2 zp])
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) e
  · rintro ⟨m, hm, hl⟩
    obtain ⟨o, ho, hro⟩ := List.mem_filterMap.mp hl
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨m, hm, xm, hro⟩, ⟨m, hm, xp, hro⟩, ⟨m, hm, ym, hro⟩, ⟨m, hm, yp, hro⟩,
      ⟨m, hm, zm, hro⟩, ⟨m, hm, zp, hro⟩]

/-- The labels of `ms` are exactly the list `L`. -/
def censusCheckR (ms : List MoveR) (L : List LR) : Bool :=
  (labsR ms).all (fun x => L.contains x) && L.all (fun x => (labsR ms).contains x)

theorem census_of_checkR (ms : List MoveR) (L : List LR) (h : censusCheckR ms L = true) (l : LR) :
    OccR l ms ↔ l ∈ L := by
  unfold censusCheckR at h
  rw [Bool.and_eq_true] at h
  obtain ⟨ha, hb⟩ := h
  rw [occR_labs]
  constructor
  · intro hm
    have := List.all_eq_true.mp ha l hm
    simpa using this
  · intro hm
    have := List.all_eq_true.mp hb l hm
    simpa using this

/-! ## The route's labels, family by family -/

def rangeBut (n : ℕ) (holes : List ℕ) : List ℕ := (List.range n).filter fun i => !holes.contains i

def shearOf (l : LR) : List LR := (List.range 8).map fun k => LR.shear l k

def tailLabs : List LR :=
  [.resetStart, .tailFork, .lowerStart true, .upperStart] ++
      (List.range 12).map (fun i => LR.tailEdge i)

def lowerLabs (first : Bool) : List LR :=
  [.lowerStart first, .westIn] ++ (rangeBut 46 [10, 35]).map (fun i => LR.lowerEdge first i) ++
    shearOf (.lowerEdge first 10) ++ shearOf (.lowerEdge first 35)

def westLabs : List LR :=
  [.westIn, .westArrive, .lowerStart false, .upperStart] ++
      (List.range 29).map (fun i => LR.westEdge i)

def headLabs : List LR :=
  [.upperStart, .launch] ++ (rangeBut 50 [11]).map (fun i => LR.headEdge i) ++
      shearOf (.headEdge 11)

/-- **The labels of the pass-`0` route tiles.** -/
def routeLabs : List LR := tailLabs ++ lowerLabs true ++ westLabs ++ lowerLabs false ++ headLabs

/-- The route moves of `Tile.Construction.Passes.Fup.TypedFamily.routeTiles`, positions kept. -/
def routeMoves : List MoveR := TR ++ LoR true ++ WR ++ LoR false ++ HR

theorem route_census (l : LR) : OccR l routeMoves ↔ l ∈ routeLabs :=
  census_of_checkR _ _ (by decide +kernel) l

/-! ## Diagnostics -/

deriving instance Repr for LR

end Tile.Construction.Passes.Fup.G4CensusRoute
