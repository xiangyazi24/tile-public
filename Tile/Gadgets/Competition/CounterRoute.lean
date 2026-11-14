/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Gadgets.CertifiedRoute
public import Tile.Gadgets.Primitives.CounterProbe.Seed.Column
public import Tile.ATAM.InventoryExtension
public import Tile.ATAM.QuarterTurnDynamics
public import Tile.Gadgets.Primitives.CounterProbe.Seed

@[expose] public section


/-!
# The native counter row as a certified route

This file assigns the native `CounterProbe.Inventory` tile to every cell of one
ordinary row followed by its end-of-word route.  The bit/borrow premise below
is deliberately explicit: `Frame.placedCycle` is geometric and accepts two
arbitrary bit streams, while the native body tile has to know the borrow that
the preceding column handed east.
-/

set_option autoImplicit false

namespace Tile.Gadgets.Competition

open Tile.ATAM
open Tile.Geometry
open Tile.Gadgets.CounterProbe
open Tile.Gadgets.CounterProbe.Inventory
open Tile.Gadgets.CounterProbe.Layout (pt)
open Tile.Gadgets.CounterProbe.Geometry (columnBase sweepPlane)
open Tile.Gadgets.CounterProbe.Geometry (armCell)
open Tile.Gadgets.CounterProbe.Incidence
open Tile.Gadgets.CounterProbe.EowComposition
open Tile.Gadgets.CounterProbe.EowContact
open Tile.Gadgets.CounterProbe.EowRoute
open Tile.Gadgets.CounterProbe.Frame
open Tile.Gadgets.CounterProbe.Seed
open Tile.Gadgets.SelfSupportedStep


noncomputable section

/-- The borrow entering each column of a native decrement row. -/
def rowBorrow (bIn : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i + 1 => outBorrow (bIn i) (rowBorrow bIn i)

@[simp] theorem rowBorrow_zero (bIn : ℕ → Bool) : rowBorrow bIn 0 = true := rfl

@[simp] theorem rowBorrow_succ (bIn : ℕ → Bool) (i : ℕ) :
    rowBorrow bIn (i + 1) = outBorrow (bIn i) (rowBorrow bIn i) := rfl

/-- `bOut` is the digit actually written by the native body in every column.
This is the serial condition needed to turn the geometric row into the real
counter row; without it the body seam at a column boundary need not bond. -/
def NativeRow (L : Layout.Data) (bIn bOut : ℕ → Bool) : Prop :=
  ∀ i, i < L.width → bOut i = outBit (bIn i) (rowBorrow bIn i)

/-! ## Certified-route assembly -/

universe u

/-- A directed positive bond from the second placement to the first.  The
direction is recorded because `SelfSupported` needs the actual support face,
not merely an undirected adjacency fact. -/
def PositiveBond {d : ℕ} {Label : Type u} [DecidableEq Label]
    (S : System d Label) (a b : S.Placement) : Prop :=
  ∃ direction : Direction d,
    Position.translate direction.step b.position = a.position ∧
      0 < bondStrength S.glue.interactionLaw b.tile a.tile direction

private theorem positiveBond_chain_ofFn
    {S : System 3 Inventory.Glue} {n : ℕ} (f : Fin n → S.Placement)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < n), PositiveBond S
      (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩)) :
    List.IsChain (PositiveBond S) (List.ofFn f) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi' : i + 1 < n := by simpa using hi
  simpa only [List.getElem_ofFn] using hstep i hi'

private theorem translate_opposite_of_translate_eq
    (direction : Direction 3) {first second : Position 3}
    (h : Position.translate direction.step first = second) :
    Position.translate direction.opposite.step second = first := by
  rw [← h]
  funext axis
  simp [Position.translate_apply, Direction.step_opposite]

private theorem placed_reverse_step (L : Layout.Data) (direction : Direction 3)
    {first second : Position 3}
    (h : second = Position.translate direction.step first) :
    Position.translate direction.opposite.step (frameEmbed L second) =
      frameEmbed L first := by
  apply translate_opposite_of_translate_eq direction
  rw [← frameEmbed_translate, h]

private theorem routeTail_getElem_routeCell (L : Layout.Data) (r : ℕ)
    (j : Fin (eowRoute L.width r).tail.length) :
    (eowRoute L.width r).tail[(j : ℕ)] =
      routeCell L.width r ((j : ℕ) + 1) := by
  rw [routeCell, List.getD_eq_getElem _ _]
  exact List.getElem_tail _

private theorem route_head_hub_bond (bLast borrowLast : Bool) :
    0 < physics.bond
      (port (.headPhase 0 (outBorrow bLast borrowLast)) inw)
      (port (hubRole (outBorrow bLast borrowLast)) outw) := by
  rw [GluePhysics.bond_symmetric]
  simpa [hubRole, headStep, bondStrength, roleTile] using
    (bond_pos_state false (outBorrow bLast borrowLast)).2

private theorem route_head_head_bond (j : Fin 35) (borrow : Bool) :
    0 < physics.bond
      (port (.headPhase j.succ borrow) (headStep j.succ).opposite)
      (port (.headPhase j.castSucc borrow) (headStep j.succ)) := by
  rw [GluePhysics.bond_symmetric]
  exact bond_pos_head j borrow

private theorem route_rail_rail_bond :
    0 < physics.bond (port .railTile east) (port .railTile west) := by
  rw [GluePhysics.bond_symmetric]
  exact (rail_stop_interface).1

private theorem route_rail_head_bond (borrow : Bool) :
    0 < physics.bond (port .railTile east)
      (port (.headPhase 35 borrow) west) := by
  obtain ⟨hheadWest, hrailEast, -, -, -⟩ :=
    seam_returnPath_and_suffix borrow
  rw [hrailEast, hheadWest]
  simp [GluePhysics.bond]

private theorem route_railEnd_rail_bond :
    0 < physics.bond (port .railEndTile east) (port .railTile west) := by
  obtain ⟨-, hrailEast, hrailWest, hrailEndEast, -⟩ :=
    seam_returnPath_and_suffix false
  rw [hrailEndEast, hrailWest]
  simp [GluePhysics.bond]

private theorem route_arrival_zero_railEnd_bond :
    0 < physics.bond (port (.arrivalPhase 0) up) (port .railEndTile dn) := by
  obtain ⟨-, -, -, hrailEndEast, hrailEndDown, harrivalUp, -⟩ :=
    seam_returnPath_and_suffix false
  rw [harrivalUp, hrailEndDown]
  simp [GluePhysics.bond]

private theorem route_arrival_arrival_bond (m : Fin 5) :
    0 < physics.bond
      (port (.arrivalPhase m.succ) (arrivalStep m).opposite)
      (port (.arrivalPhase m.castSucc) (arrivalStep m)) := by
  rw [GluePhysics.bond_symmetric]
  exact bond_pos_arrival m

private theorem route_hub_arrival_bond :
    0 < physics.bond
      (port (hubRole true) west)
      (port (.arrivalPhase 5) east) := by
  obtain ⟨-, -, harrivalEast, hhubWest, -⟩ :=
    seam_columnBorrow false true
  rw [hubRole, hhubWest, harrivalEast]
  simp [GluePhysics.bond]

private theorem routeRole_rail (width : ℕ) (bLast borrowLast : Bool)
    {t : ℕ} (h1 : 38 ≤ t) (h2 : t ≤ 4 * width + 43) :
    routeRole width bLast borrowLast t = .railTile := by
  rw [routeRole, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos h2]

private theorem routeRole_arrival (width : ℕ) (bLast borrowLast : Bool)
    {t : ℕ} (h1 : 4 * width + 45 ≤ t) (h2 : t ≤ 4 * width + 50) :
    routeRole width bLast borrowLast t =
      .arrivalPhase ⟨t - (4 * width + 45), by omega⟩ := by
  have ht0 : t ≠ 0 := by omega
  have ht1 : t ≠ 1 := by omega
  have ht37 : ¬ t ≤ 37 := by omega
  have ht43 : ¬ t ≤ 4 * width + 43 := by omega
  have ht44 : t ≠ 4 * width + 44 := by omega
  simp only [routeRole, if_neg ht0, if_neg ht1, if_neg ht37,
    if_neg ht43, if_neg ht44, if_pos h2]
  congr 1
  apply Fin.ext
  dsimp
  rw [Nat.mod_eq_of_lt]
  omega

private theorem routeRole_final (width : ℕ) (bLast borrowLast : Bool) :
    routeRole width bLast borrowLast (4 * width + 51) = hubRole true := by
  have ht0 : 4 * width + 51 ≠ 0 := by omega
  have ht1 : 4 * width + 51 ≠ 1 := by omega
  have ht37 : ¬ 4 * width + 51 ≤ 37 := by omega
  have ht43 : ¬ 4 * width + 51 ≤ 4 * width + 43 := by omega
  have ht44 : 4 * width + 51 ≠ 4 * width + 44 := by omega
  have ht50 : ¬ 4 * width + 51 ≤ 4 * width + 50 := by omega
  simp [routeRole, ht1, ht37, ht43, ht50]

private theorem route_cell_geometry (L : Layout.Data) (r : ℕ)
    {a b : ℕ} (h : routeCell L.width r b =
      Position.translate west.step (routeCell L.width r a)) :
    Position.translate east.step (frameEmbed L (routeCell L.width r b)) =
      frameEmbed L (routeCell L.width r a) := by
  apply placed_reverse_step L west
  simpa [west, east] using h

private theorem routeCell_one_eq_arm (L : Layout.Data) (r : ℕ) :
    routeCell L.width r 1 = armCell L.width r := by
  rw [routeCell_head L.width r (by omega)]
  simp [headCell, headOffset, eowHeadOffsets, placeOffset, armCell,
    columnBase, sweepPlane, Layout.pt]

end

end Tile.Gadgets.Competition
