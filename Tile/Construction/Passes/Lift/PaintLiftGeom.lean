/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.PaintLiftCopy
public import Tile.Construction.Chain.LiftOutBox

@[expose] public section


/-!
# G10 paint, LIFT geometry: the source passes sit on the LIFT pieces

The native OUT image places the LIFT slots on the LIFT pieces (polylines
through the `+7`-sheared corners; `Tile.Construction.Chain.LiftOutBox.liftPass odd sh`: station
templates `liftSt odd b b'` at `32 i`, then the keyed return `route pre segE segW head n`), while
the tiles come from the source generator (`Tile.Construction.Passes.Lift.Lft1Shear.shearedPass`,
`Tile.Construction.Passes.Lift.CopyFamily.shearedPass`).  This module identifies the two geometries:

* `station_cells`: the sheared local station of shape `(p, b, w)` sits exactly
  on `liftSt (tabOdd p) b w` (eight kernel checks on the fixed local stations);
* `tb_cells`, `segE_cells`, `segW_cells`, `head_cells`: the four sheared local
  route blocks are the route pieces `pre`, `segE`, `segW`, `head`
  (frame `x + 31`, head `x - 1`), both table parities;
* `route_cells`: hence the sheared local route over any `n ≥ 1` stations is
  the generated `route` over `n`;
* `lift1_pass_cells`, `copy_pass_cells`: the whole source passes sit on
  `liftPass` with the station shapes `(read, written)` of the LIFT_1
  controller (`shapes`), resp. `(b, b)` for the copy passes.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftGeom

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)
open Tile.Construction.Passes.Lift.Lft1Shear (shearedPass)
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)
open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState identity_written)
open Tile.Construction.Passes.Out.BtermLiftJ (P)
open Tile.Construction.Passes.Lift.Lift1J (Parity P3 stationL shearedStationPiece_eq tx relabelMove
  ents_map)
open Tile.Construction.Passes.Lift.Lift1RouteJ (routeR TR LoR WR HR txR MoveR)
open Tile.Construction.Chain.LiftOutBox (stations route sx liftSt liftPre liftSegE liftSegW
  liftHead liftPass)
open Tile.Construction.Passes.Lift.PaintChain
open Tile.Construction.Passes.Lift.PaintLiftStation (stationsAt)
open Tile.Construction.Passes.Lift.PaintLiftPass (lift1_pass_eq)
open Tile.Construction.Passes.Lift.PaintLiftCopy (copyStationsAt copy_pass_eq copy_station_spelled)

noncomputable section

/-- The table parity of a source parity: `even ↔ false`. -/
def tabOdd : Parity → Bool
  | .even => false
  | .odd => true

/-- The cell of a move, as a lattice point. -/
def cellOf {L : Type} (m : Position 3 × PhysicalTile 3 L) : Tile.Construction.Model.Scale.Pt :=
    P3 m.1

/-! ## 1. Stations -/

/-- **The sheared local station sits on the generated station template.** -/
theorem station_cells (p : Parity) (b w : Bool) :
    (stationL p b w).map cellOf = liftSt (tabOdd p) b w := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem cellOf_tx (d : ℤ) (m : SMove) : cellOf (tx d m) = sx d (cellOf m) := rfl

theorem cellOf_relabelMove {L L' : Type} (g : L → L') (m : Position 3 × PhysicalTile 3 L) :
    cellOf (relabelMove g m) = cellOf m := rfl

/-- The sheared source station of context `(p, s, b)` sits on the template of
shape `(p, b, written s b)`. -/
theorem shearedStation_cells (p : Parity) (s : State) (b : Bool) :
    (Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b).map cellOf =
        liftSt (tabOdd p) b (written s b) := by
  rw [shearedStationPiece_eq, List.map_map, ← station_cells]
  rfl

/-- The station shapes `(read, written)` of a word read from `s`. -/
def shapes (p : Parity) : State → List Bool → List (Bool × Bool)
  | _, [] => []
  | s, b :: w => (b, written s b) :: shapes p (step s b) w

theorem shapes_length (p : Parity) : ∀ (bits : List Bool) (s : State),
    (shapes p s bits).length = bits.length
  | [], _ => rfl
  | b :: w, s => by simp [shapes, shapes_length p w (step s b)]

/-- **The LIFT_1 station list sits on the generated stations of its shapes.** -/
theorem stationsAt_cells (p : Parity) : ∀ (bits : List Bool) (s : State) (i : ℕ),
    (stationsAt p s i bits).map cellOf = stations (liftSt (tabOdd p)) i (shapes p s bits)
  | [], _, _ => rfl
  | b :: w, s, i => by
      simp only [stationsAt, shapes, stations, List.map_append, List.map_map]
      rw [stationsAt_cells p w (step s b) (i + 1)]
      congr 1
      rw [← shearedStation_cells p s b, List.map_map]
      rfl

/-- The copy station sits on the template of shape `(p, b, b)`. -/
theorem copyStation_cells (p : Parity) (j : Pass) (mu : Mode) (b : Bool) :
    (Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b).map cellOf =
        liftSt (tabOdd p) b b := by
  rw [← copy_station_spelled, List.map_map, identity_written]
  have h := congrArg (List.map cellOf) (ents_map p b b)
  rw [List.map_map, station_cells] at h
  exact h

/-- **The copy station list sits on the generated stations of shapes `(b, b)`.** -/
theorem copyStationsAt_cells (p : Parity) (j : Pass) (mu : Mode) :
    ∀ (bits : List Bool) (i : ℕ),
      (copyStationsAt p j mu i bits).map cellOf =
        stations (liftSt (tabOdd p)) i (bits.map fun b => (b, b))
  | [], _ => rfl
  | b :: w, i => by
      simp only [copyStationsAt, List.map_cons, stations, List.map_append, List.map_map]
      rw [copyStationsAt_cells p j mu w (i + 1)]
      congr 1
      rw [← copyStation_cells p j mu b, List.map_map]
      rfl

/-! ## 2. The route blocks -/

theorem tb_cells (odd : Bool) : TR.map cellOf = (liftPre odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem segE_cells (odd : Bool) : (LoR true ++ WR).map cellOf = (liftSegE odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem segW_cells (odd : Bool) : (LoR false ++ WR).map cellOf = (liftSegW odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem head_cells (odd : Bool) : HR.map cellOf = (liftHead odd).map (sx (-1)) := by
  cases odd <;> decide +kernel

theorem txR_cells (d : ℤ) (X : List MoveR) :
    (X.map (txR d)).map cellOf = (X.map cellOf).map (sx d) := by
  simp only [List.map_map]
  rfl

theorem sx_sx (d d' : ℤ) (c : Tile.Construction.Model.Scale.Pt) : sx d (sx d' c) =
    sx (d' + d) c := by
  simp only [sx]
  refine Prod.ext ?_ rfl
  simp only
  ring

theorem flatMap_congr_mem {α β : Type} (L : List α) (f g : α → List β)
    (h : ∀ a ∈ L, f a = g a) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      simp only [List.flatMap_cons, h a (by simp)]
      rw [ih (fun x hx => h x (by simp [hx]))]

/-- One segment block of the local route: the lower path (east-most or not)
and the west chain, shifted to station `i`. -/
def blk (first : Bool) (i : ℕ) : List MoveR := (LoR first ++ WR).map (txR (32 * (i : ℤ)))

theorem sx_shift (L : List Tile.Construction.Model.Scale.Pt) (d d' e : ℤ) (h : d' + d = e) :
    (L.map (sx d')).map (sx d) = L.map (sx e) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp, sx_sx, h]

theorem blk_true_cells (odd : Bool) (i : ℕ) :
    (blk true i).map cellOf = (liftSegE odd).map (sx (32 * ((i + 1 : ℕ) : ℤ) - 1)) := by
  rw [blk, txR_cells, segE_cells, sx_shift]
  push_cast
  ring

theorem blk_false_cells (odd : Bool) (i : ℕ) :
    (blk false i).map cellOf = (liftSegW odd).map (sx (32 * ((i : ℤ) + 1) - 1)) := by
  rw [blk, txR_cells, segW_cells, sx_shift]
  ring

/-- **The sheared local route over `n ≥ 1` stations sits on the generated route.** -/
theorem route_cells (odd : Bool) (n : ℕ) (hn : 1 ≤ n) :
    (routeR n).map cellOf = route (liftPre odd) (liftSegE odd) (liftSegW odd) (liftHead odd) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr : (List.range (m + 1)).reverse = m :: (List.range m).reverse := by
    rw [List.range_succ, List.reverse_append]
    rfl
  have hT : (TR.map (txR (32 * ((m + 1 : ℕ) : ℤ) - 32))).map cellOf =
      (liftPre odd).map (sx (32 * ((m + 1 : ℕ) : ℤ) - 1)) := by
    rw [txR_cells, tb_cells, sx_shift]
    ring
  have hW : ((List.range m).reverse.flatMap fun i => blk (decide (i + 1 = m + 1)) i).map cellOf =
      (List.range (m + 1 - 1)).reverse.flatMap fun (k : ℕ) =>
        (liftSegW odd).map (sx (32 * ((k : ℤ) + 1) - 1)) := by
    rw [Nat.add_sub_cancel, List.map_flatMap]
    apply flatMap_congr_mem
    intro i hi
    have hi' : i < m := List.mem_range.mp (List.mem_reverse.mp hi)
    have hne : decide (i + 1 = m + 1) = false := decide_eq_false (by omega)
    rw [hne, blk_false_cells]
  have hE : (blk (decide (m + 1 = m + 1)) m).map cellOf =
      (liftSegE odd).map (sx (32 * ((m + 1 : ℕ) : ℤ) - 1)) := by
    rw [decide_eq_true rfl, blk_true_cells]
  have hR : routeR (m + 1) = TR.map (txR (32 * ((m + 1 : ℕ) : ℤ) - 32)) ++
      (blk (decide (m + 1 = m + 1)) m ++
        (List.range m).reverse.flatMap fun i => blk (decide (i + 1 = m + 1)) i) ++ HR := by
    rw [routeR, hr, List.flatMap_cons]
    rfl
  rw [hR, List.map_append, List.map_append, List.map_append, hT, hE, hW, head_cells odd, route]
  simp only [List.append_assoc]

/-! ## 3. The whole passes -/

/-- **The source LIFT_1 pass sits on `liftPass` with the controller's shapes.** -/
theorem lift1_pass_cells (p : Parity) (k : RouteKey) (bits : List Bool) (hb : bits ≠ []) :
    (shearedPass p k bits).map cellOf = liftPass (tabOdd p) (shapes p initial bits) := by
  have hn : 1 ≤ bits.length := List.length_pos_of_ne_nil hb
  rw [lift1_pass_eq p k bits hb, List.map_append, stationsAt_cells, liftPass, shapes_length,
    Tile.Construction.Passes.Lift.Lift1RouteJ.shearedRoute_eq p k bits.length hn, List.map_map,
    show cellOf ∘ relabelMove (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k) =
        cellOf from rfl, route_cells (tabOdd p) _ hn]

/-- **The source copy pass sits on `liftPass` with the shapes `(b, b)`.** -/
theorem copy_pass_cells (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool) (hb : bits ≠ []) :
    (Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu bits).map cellOf =
      liftPass (tabOdd p) (bits.map fun b => (b, b)) := by
  have hn : 1 ≤ bits.length := List.length_pos_of_ne_nil hb
  rw [copy_pass_eq p j mu bits hb, List.map_append, copyStationsAt_cells, liftPass,
    List.length_map, List.map_map,
    show cellOf ∘ relabelMove (Tile.Construction.Passes.Lift.Lift1RouteJ.spellWR
        (Tile.Construction.Passes.Lift.PaintLiftCopy.copyBase p j mu)) = cellOf
      from rfl,
    route_cells (tabOdd p) _ hn]

end

end Tile.Construction.Passes.Lift.PaintLiftGeom

#print axioms Tile.Construction.Passes.Lift.PaintLiftGeom.station_cells
#print axioms Tile.Construction.Passes.Lift.PaintLiftGeom.tb_cells
#print axioms Tile.Construction.Passes.Lift.PaintLiftGeom.segE_cells
#print axioms Tile.Construction.Passes.Lift.PaintLiftGeom.segW_cells
#print axioms Tile.Construction.Passes.Lift.PaintLiftGeom.head_cells
#print axioms Tile.Construction.Passes.Lift.PaintLiftGeom.route_cells
#print axioms Tile.Construction.Passes.Lift.PaintLiftGeom.lift1_pass_cells
#print axioms Tile.Construction.Passes.Lift.PaintLiftGeom.copy_pass_cells
