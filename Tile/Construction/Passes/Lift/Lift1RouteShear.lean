/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.Lift1RouteJBase
public import Tile.Geometry.Shear
public import Tile.Construction.Passes.Lift.PolylineShear
public import Tile.Construction.Passes.Delay.Route

@[expose] public section

/-!
# The LIFT_1 route blocks lie in the sheared segment boxes of their corners

The route blocks (`Tile.Construction.Passes.Lift.Lift1RouteJBase.TR`, `LoR`, `WR`, `HR`, annotated
as `eT`, `eLo`, `eW`, `eH`) are sheared serial pieces of the source corner polylines (reset tail,
`lowerCorners`, `headCorners`) and the west chain: their cells are the shear
(`Tile.Geometry.Shear.shear`) of those polylines (`eT_cells`, `eLo_cells`, `eH_cells`, by the
generic lemmas `annotateR_cells`, `shearMovesR_cells`, `serialPieceR_cells`), so they lie in the
sheared segment boxes of the corners (`Shear.covers_shear`): `coverT`, `coverLo`, `coverH`,
`coverW`, with no cell computed.

The cells of the five fixed blocks (`cT`, `cS f`, `cH`, the head with the LU cell) and their
bounded facts `geo` (no repeated cell, slabs, which blocks exclude which cells) are here too,
checked once on the fixed blocks; the route over `n` stations
(`Tile.Construction.Passes.Lift.Lift1RouteJ`) and the FUP pass tables
(`Tile.Construction.Passes.Fup.Cells`) both read them.

This module needs only the route generator and the geometry library (no FUP table, no Mathlib),
so the FUP pass tables can read their cells off these boxes.  The station analogue is
`Tile.Construction.Passes.Lift.Lift1StationShear`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lift1J (Parity Pt)
open Tile.Geometry.Segments (pieceBoxes Covers covers_single InBox)
open Tile.Geometry.Shear (shear shearBoxes covers_shear)
open Tile.Construction.Passes.Lift.PolylineShear (covers_polyline step_chain step_chain_append
  isChain_of_alignedB)
open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints
  headCorners headPoints)
open Tile.Construction.Passes.Lift.Lift1J (P3)

/-- The cell of a route move. -/
def cellR (m : MoveR) : Pt := P3 m.1

/-- **Annotating keeps the cells.** -/
theorem annotateR_cells : ∀ (pr : Pt) (L : List MoveR), (annotateR pr L).map EntR.c = L.map cellR
  | _, [] => rfl
  | pr, m :: rest => by
    simp only [annotateR, List.map_cons, cellR, annotateR_cells (P3 m.1) rest]

theorem bridgeMovesR_cells (a b : MoveR) (g : LR) (up : Bool) :
    (bridgeMovesR a b g up).map cellR = Tile.Geometry.Shear.bridge (cellR a) (cellR b) up := by
  simp only [bridgeMovesR, Tile.Geometry.Shear.bridge, List.map_map]
  rfl

/-- **The shear commutes with the cells.** -/
theorem shearGoR_cells : ∀ (L : List MoveR) (prev sprev : MoveR),
    (shearGoR prev sprev L).map cellR =
      Tile.Geometry.Shear.shearGo (cellR prev) (cellR sprev) (L.map cellR)
  | [], _, _ => rfl
  | cur :: rest, prev, sprev => by
    have hu : crossesUpR prev cur = Tile.Geometry.Shear.crossUp (cellR prev) (cellR cur) := rfl
    have hd : crossesDownR prev cur = Tile.Geometry.Shear.crossDown (cellR prev) (cellR cur) :=
      rfl
    have hs : cellR (shiftedR cur) = Tile.Geometry.Shear.shP (cellR cur) := rfl
    have hbb : ∀ (a : MoveR) (g : LR) (up : Bool), cellR (beforeBridgeR a g up) = cellR a :=
      fun _ _ _ => rfl
    have hab : ∀ (a : MoveR) (g : LR) (up : Bool), cellR (afterBridgeR a g up) = cellR a :=
      fun _ _ _ => rfl
    have ih := shearGoR_cells rest
    simp only [shearGoR, Tile.Geometry.Shear.shearGo, List.map_cons, hu, hd]
    split_ifs <;>
      simp only [List.map_cons, List.map_append, bridgeMovesR_cells, hbb, hab, hs, ih]

theorem shearMovesR_cells (L : List MoveR) :
    (shearMovesR L).map cellR = shear (L.map cellR) := by
  cases L with
  | nil => rfl
  | cons a rest =>
    simp only [shearMovesR, shear, List.map_cons]
    exact shearGoR_cells rest a (shiftedR a)

/-- The cells of a serial piece are its points. -/
theorem serialPieceR_cells (xs : List Pt) (producer : Pt) (incoming : LR) (edge : ℕ → LR)
    (finalPort : Option (Direction 3 × LR)) :
    (serialPieceR xs producer incoming edge finalPort).map cellR = xs := by
  have h : (serialPieceR xs producer incoming edge finalPort).map cellR =
      (List.finRange xs.length).map xs.get := by
    simp only [serialPieceR, List.map_map]
    rfl
  rw [h]
  first
    | exact List.finRange_map_get xs
    | (apply List.ext_getElem (by simp)
       intro n h1 h2
       simp)

/-- The corners of the reset tail (`tailPoints 31 0 false`). -/
def tailCR : List Pt := [(31, 2, 0), (31, 2, 5), (32, 2, 5), (32, 8, 5)]

theorem eT_cells :
    eT.map EntR.c =
      shear (Tile.Construction.Passes.Fan.StructuralGuide.polyline tailCR ++ [(31, 8, 5)]) := by
  rw [eT, annotateR_cells, TR, shearMovesR_cells, List.map_append, tailPieceR, serialPieceR_cells]
  all_goals rfl

theorem eLo_cells (first : Bool) :
    (eLo first).map EntR.c = shear (lowerPoints 31 0 first) := by
  rw [eLo, annotateR_cells, LoR, shearMovesR_cells, lowerPieceR, serialPieceR_cells]

theorem eH_cells : eH.map EntR.c = shear (headPoints (-1) 0) := by
  rw [eH, annotateR_cells, HR, shearMovesR_cells, headPieceR, serialPieceR_cells]

/-- The boxes of the reset tail and its fork, sheared. -/
def boxT : List (Pt × Pt) := shearBoxes (pieceBoxes tailCR ++ [((31, 8, 5), (31, 8, 5))])

/-- The boxes of the lower path, sheared. -/
def boxLo (first : Bool) : List (Pt × Pt) := shearBoxes (pieceBoxes (lowerCorners 31 0 first))

/-- The boxes of the head, sheared. -/
def boxH : List (Pt × Pt) := shearBoxes (pieceBoxes (headCorners (-1) 0))

/-- The boxes of the west chain and the middle fork (not sheared: below the cut). -/
def boxW : List (Pt × Pt) := [((29, 8, 5), (0, 8, 5))] ++ [((-1, 8, 5), (-1, 8, 5))]

theorem coverT : Covers (eT.map EntR.c) boxT := by
  rw [eT_cells]
  exact covers_shear
    (step_chain_append (c := (32, 8, 5)) (isChain_of_alignedB _ (by decide)) rfl (by decide))
    ((covers_polyline tailCR).append (covers_single _))

theorem coverLo (first : Bool) : Covers ((eLo first).map EntR.c) (boxLo first) := by
  rw [eLo_cells]
  exact covers_shear (step_chain (isChain_of_alignedB _ (by cases first <;> decide)))
    (covers_polyline _)

theorem coverH : Covers (eH.map EntR.c) boxH := by
  rw [eH_cells]
  exact covers_shear (step_chain (isChain_of_alignedB _ (by decide))) (covers_polyline _)

theorem coverW : Covers (eW.map EntR.c) boxW := by
  rw [eW, annotateR_cells, WR, List.map_append, westPieceR, List.map_map]
  refine Covers.append ?_ (covers_single _)
  intro q hq
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
  have hi := i.isLt
  refine ⟨((29, 8, 5), (0, 8, 5)), by simp, ?_⟩
  show InBox (29, 8, 5) (0, 8, 5) (31 - 2 - ((i.val : ℕ) : ℤ), 8, 5)
  simp only [InBox]
  omega

/-! ## The cells of the five fixed blocks and their bounded facts -/

/-- Cells of the tail block, of segment blocks, of the head and LU. -/
def cT : List Pt := eT.map EntR.c
def cS (f : Bool) : List Pt := (eLo f ++ eW).map EntR.c
def cH : List Pt := (eH ++ [luE]).map EntR.c

theorem geo_nT : cT.Nodup := by decide +kernel
theorem geo_nS : ∀ f, (cS f).Nodup := by decide +kernel
theorem geo_nH : cH.Nodup := by decide +kernel
theorem geo_T : ∀ c ∈ cT, (31 ≤ c.1 ∧ c.1 ≤ 32 ∧ 2 ≤ c.2.1) ∧ c ∉ cS true ∧ c ≠ (31, 8, 6) := by
  decide +kernel
theorem geo_S : ∀ f, ∀ c ∈ cS f, (-1 ≤ c.1 ∧ c.1 ≤ 32 ∧ (c.1 ≤ 0 → c.2 = (8, 5)) ∧
    (31 ≤ c.1 → c.2 ≠ (8, 5)) ∧ 8 ≤ c.2.1) ∧ c ≠ (31, 8, 6) := by decide +kernel
theorem geo_H : ∀ c ∈ cH, (-3 ≤ c.1 ∧ c.1 ≤ 1 ∧ 8 ≤ c.2.1) ∧ (∀ f, c ∉ cS f) ∧
    c ≠ (-1, 8, 4) := by decide +kernel

/-- Bounded facts about the five fixed blocks. -/
structure Geo : Prop where
  nT : cT.Nodup
  nS : ∀ f, (cS f).Nodup
  nH : cH.Nodup
  T : ∀ c ∈ cT, (31 ≤ c.1 ∧ c.1 ≤ 32 ∧ 2 ≤ c.2.1) ∧ c ∉ cS true ∧ c ≠ (31, 8, 6)
  S : ∀ f, ∀ c ∈ cS f, (-1 ≤ c.1 ∧ c.1 ≤ 32 ∧ (c.1 ≤ 0 → c.2 = (8, 5)) ∧
    (31 ≤ c.1 → c.2 ≠ (8, 5)) ∧ 8 ≤ c.2.1) ∧ c ≠ (31, 8, 6)
  H : ∀ c ∈ cH, (-3 ≤ c.1 ∧ c.1 ≤ 1 ∧ 8 ≤ c.2.1) ∧ (∀ f, c ∉ cS f) ∧ c ≠ (-1, 8, 4)

theorem geo : Geo := ⟨geo_nT, geo_nS, geo_nH, geo_T, geo_S, geo_H⟩

end Tile.Construction.Passes.Lift.Lift1RouteJ
