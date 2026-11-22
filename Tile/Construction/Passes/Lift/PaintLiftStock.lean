/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.PaintLiftGeom

@[expose] public section


/-!
# G10 paint, LIFT stock: every source pass tile is a generator of the LIFT family

The LIFT slots of the native OUT image are painted with indices of the
installed LIFT family `Tile.Construction.Passes.Lift.CopyFamily.lftFamily` (`FIdx FPart.lift`).  The
source passes are built from that family's own generators:

* a LIFT_1 station tile is a generator of `shearedStationFamily` by its
  position in `shearedStationPiece p s b` (`lift1_station_mem`);
* a LIFT_1 route tile over any number of stations is a tile of one of the
  five sheared blocks, hence of the two-station route `routePiece p k 1`,
  a generator of `shearedRouteFamily` (`route_block_mem`, `lift1_route_mem`);
* a copy pass tile (station or route) is a tile of the installed two-station
  copy pass over `[true, false]` (`sourceBits 1 false false`), a generator of
  `copyFamily` (`copy_pass_mem`).

`lift1_pass_mem` and `copy_pass_mem` give, for every move of a source pass, an
index whose generator is the move's tile.  No tile family is invented.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control (State step initial)
open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves shearedPass shearedStationPiece
  shearedRoutePiece shearedStationFamily shearedRouteFamily lift1Family)
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN)
open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode lftFamily copyFamily sourceBits)
open Tile.Construction.Passes.Lift.Lift1J (Parity relabelMove tx)
open Tile.Construction.Passes.Lift.Lift1RouteJ (routeR TR LoR WR HR txR MoveR LR shearedRoute_eq)
open Tile.Construction.Passes.Lift.PaintChain
open Tile.Construction.Passes.Lift.PaintLiftStation (stationsAt)
open Tile.Construction.Passes.Lift.PaintLiftPass (lift1_pass_eq)
open Tile.Construction.Passes.Lift.PaintLiftCopy (copyStationsAt copy_pass_eq)

noncomputable section

/-- An index of the installed LIFT family. -/
abbrev LIdx := lftFamily.Index

/-- A generator of the LIFT family equal to the given tile. -/
def Gen (t : PhysicalTile 3 String) : Prop := ∃ idx : LIdx, lftFamily.gen idx = t

/-! ## 1. LIFT_1 stations -/

theorem lift1_station_mem (p : Parity) (s : State) (b : Bool) (m : SMove)
    (hm : m ∈ shearedStationPiece p s b) : Gen m.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  exact ⟨Sum.inl (Sum.inl ⟨(p, s, b), ⟨i, hi⟩⟩), rfl⟩

theorem stationsAt_mem (p : Parity) : ∀ (bits : List Bool) (s : State) (i : ℕ) (m : SMove),
    m ∈ stationsAt p s i bits → Gen m.2
  | [], _, _, _, hm => by simp [stationsAt] at hm
  | b :: w, s, i, m, hm => by
      simp only [stationsAt, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨x, hx, rfl⟩ | hm
      · exact lift1_station_mem p s b x hx
      · exact stationsAt_mem p w (step s b) (i + 1) m hm

/-! ## 2. The route blocks -/

/-- The tiles of a sheared local route over any `n` are tiles of the two-station route. -/
theorem route_block_mem (g : LR → String) (n : ℕ) (m : SMove)
    (hm : m ∈ (routeR n).map (relabelMove g)) :
    ∃ m' ∈ (routeR 2).map (relabelMove g), m'.2 = m.2 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  have h2 : routeR 2 = TR.map (txR 32) ++
      ((LoR true ++ WR).map (txR 32) ++ (LoR false ++ WR).map (txR 0)) ++ HR := by
    simp only [routeR, List.range_succ, List.range_zero, List.nil_append, List.reverse_cons,
      List.reverse_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  simp only [routeR, List.mem_append, List.mem_flatMap, List.mem_map] at hx
  rcases hx with (⟨y, hy, rfl⟩ | ⟨i, hi, y, hy, rfl⟩) | hx
  · refine ⟨relabelMove g (txR 32 y), ?_, rfl⟩
    rw [h2]
    exact List.mem_map_of_mem (by simp [List.mem_map_of_mem hy])
  · cases hd : decide (i + 1 = n)
    · rw [hd] at hy
      refine ⟨relabelMove g (txR 0 y), ?_, rfl⟩
      rw [h2]
      exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_map_of_mem (List.mem_append.mpr hy)))))
    · rw [hd] at hy
      refine ⟨relabelMove g (txR 32 y), ?_, rfl⟩
      rw [h2]
      exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append.mpr hy)))))
  · refine ⟨relabelMove g x, ?_, rfl⟩
    rw [h2]
    exact List.mem_map_of_mem (by simp [hx])

/-- The two-station sheared route is the installed route generator of length index `1`. -/
theorem shearedRoutePiece_two (p : Parity) (k : RouteKey) :
    shearedRoutePiece p k ⟨1, by decide⟩ = (routeR 2).map
        (relabelMove (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k)) :=
  shearedRoute_eq p k 2 (by decide)

theorem lift1_route_mem (p : Parity) (k : RouteKey) (n : ℕ) (hn : 1 ≤ n) (m : SMove)
    (hm : m ∈ shearMoves (routePieceN p k n)) : Gen m.2 := by
  rw [shearedRoute_eq p k n hn] at hm
  obtain ⟨m', hm', hmm⟩ := route_block_mem (Tile.Construction.Passes.Lift.Lift1RouteJ.spellR p k) n
      m hm
  rw [← shearedRoutePiece_two] at hm'
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm'
  exact ⟨Sum.inl (Sum.inr ⟨(p, k, ⟨1, by decide⟩), ⟨i, hi⟩⟩), hmm⟩

/-- **Every move of a source LIFT_1 pass is painted by a generator of the LIFT family.** -/
theorem lift1_pass_mem (p : Parity) (k : RouteKey) (bits : List Bool) (hb : bits ≠ [])
    (m : SMove) (hm : m ∈ shearedPass p k bits) : Gen m.2 := by
  rw [lift1_pass_eq p k bits hb, List.mem_append] at hm
  rcases hm with hm | hm
  · exact stationsAt_mem p bits initial 0 m hm
  · exact lift1_route_mem p k bits.length (List.length_pos_of_ne_nil hb) m hm

/-! ## 3. Copy passes -/

/-- The installed two-station copy pass, over the word `[true, false]`. -/
def copyRef (p : Parity) (j : Pass) (mu : Mode) : List SMove :=
  Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu
      (sourceBits ⟨1, by decide⟩ false false)

theorem sourceBits_one : sourceBits ⟨1, by decide⟩ false false = [true, false] := rfl

theorem copyRef_mem (p : Parity) (j : Pass) (mu : Mode) (m : SMove) (hm : m ∈ copyRef p j mu) :
    Gen m.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  refine ⟨Sum.inr ⟨(p, j, mu, ⟨1, by decide⟩, false, false), ⟨i, hi⟩⟩, ?_⟩
  show ((copyRef p j mu).getD i (pos 0 0 0, fun _ => none)).2 = _
  rw [List.getD_eq_getElem _ _ hi]

/-- Every copy station tile is a tile of the reference copy pass. -/
theorem copyStation_ref (p : Parity) (j : Pass) (mu : Mode) (b : Bool) (m : SMove)
    (hm : m ∈ Tile.Construction.Passes.Lift.CopyFamily.shearedStationPiece p j mu b) :
    ∃ m' ∈ copyRef p j mu, m'.2 = m.2 := by
  rw [copyRef, sourceBits_one, copy_pass_eq p j mu [true, false] (by simp)]
  cases b
  · refine ⟨tx (32 * ((1 : ℕ) : ℤ)) m, ?_, rfl⟩
    simp only [copyStationsAt, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr (Or.inl ⟨m, hm, rfl⟩))
  · refine ⟨tx (32 * ((0 : ℕ) : ℤ)) m, ?_, rfl⟩
    simp only [copyStationsAt, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨m, hm, rfl⟩)

theorem copyStationsAt_ref (p : Parity) (j : Pass) (mu : Mode) :
    ∀ (bits : List Bool) (i : ℕ) (m : SMove), m ∈ copyStationsAt p j mu i bits →
      ∃ m' ∈ copyRef p j mu, m'.2 = m.2
  | [], _, _, hm => by simp [copyStationsAt] at hm
  | b :: w, i, m, hm => by
      simp only [copyStationsAt, List.mem_append, List.mem_map] at hm
      rcases hm with ⟨x, hx, rfl⟩ | hm
      · exact copyStation_ref p j mu b x hx
      · exact copyStationsAt_ref p j mu w (i + 1) m hm

/-- **Every move of a source copy pass is painted by a generator of the LIFT family.** -/
theorem copy_pass_mem (p : Parity) (j : Pass) (mu : Mode) (bits : List Bool) (hb : bits ≠ [])
    (m : SMove) (hm : m ∈ Tile.Construction.Passes.Lift.CopyFamily.shearedPass p j mu bits) :
        Gen m.2 := by
  rw [copy_pass_eq p j mu bits hb, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨m', hm', hmm⟩ := copyStationsAt_ref p j mu bits 0 m hm
    rw [← hmm]
    exact copyRef_mem p j mu m' hm'
  · obtain ⟨m', hm', hmm⟩ := route_block_mem _ bits.length m hm
    rw [← hmm]
    refine copyRef_mem p j mu m' ?_
    rw [copyRef, sourceBits_one, copy_pass_eq p j mu [true, false] (by simp)]
    exact List.mem_append_right _ hm'

end

end Tile.Construction.Passes.Lift.PaintLiftStock

#print axioms Tile.Construction.Passes.Lift.PaintLiftStock.lift1_pass_mem
#print axioms Tile.Construction.Passes.Lift.PaintLiftStock.copy_pass_mem
