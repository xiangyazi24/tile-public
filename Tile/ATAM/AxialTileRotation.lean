/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.ATAM.QuarterTurnDynamics

/-!
# A tile live only along the turning axis is fixed by the turn

A quarter turn of the lattice turns about the `z` axis, so it permutes the four
in-plane directions and leaves the two axial ones alone.  A fixed-orientation
tile therefore turns with the assembly -- except for one family: a tile whose
only non-null faces are `zp` and `zm` is literally the same tile after every
quarter turn.

That family is the only way a rotationally symmetric protocol can name a single
tile.  A reader that tests a cell for equality against one name, while the four
sides of a block are quarter-turn copies of one another, can only ever be
answered by an axial tile: anything with a live in-plane face has four distinct
rotations, and at most one of them can carry the name.

So this is the shape of a *publication*: the side-dependent machinery writes
whatever it likes in the plane, and hands its answer upward or downward to a
tile that four sides can share.
-/

set_option autoImplicit false

namespace Tile
namespace ATAM

open Tile.Geometry
open Tile.ATAM.QuarterTurnDynamics

/-! ## 1. The turning axis is fixed -/

/-- The axis a quarter turn sends an axis to is `2` exactly when it was. -/
@[simp]
theorem rotateAxis_eq_two_iff (q : QuarterTurn) (a : Fin 3) :
    q.rotateAxis a = 2 ↔ a = 2 := by
  cases q <;> fin_cases a <;> simp [QuarterTurn.rotateAxis]

/-- Every quarter turn fixes the two directions along the turning axis. -/
@[simp]
theorem rotateDirection_axial (q : QuarterTurn) (s : AxisSign) :
    q.rotateDirection ⟨2, s⟩ = ⟨2, s⟩ := by
  cases q <;> cases s <;>
    simp [QuarterTurn.rotateDirection, QuarterTurn.rotateAxis,
      QuarterTurn.rotateSign]

/-- A quarter turn keeps an in-plane direction in the plane. -/
theorem rotateDirection_axis_ne_two (q : QuarterTurn) (e : Direction 3)
    (h : e.axis ≠ 2) : (q.rotateDirection e).axis ≠ 2 := by
  simpa [QuarterTurn.rotateDirection] using h

/-! ## 2. Axial tiles -/

variable {PortState : Type*}

/-- **A tile is axial when every in-plane face is null.**  The null value is a
parameter: for `GluePort Label` it is `none`. -/
def Axial (null : PortState) (tile : TileType 3 PortState) : Prop :=
  ∀ e : Direction 3, e.axis ≠ 2 → tile e = null

/-- **An axial tile is fixed by every quarter turn.**  This is the whole reason
a single name can serve all four sides. -/
theorem rotateTile_eq_self_of_axial (null : PortState) (q : QuarterTurn)
    (tile : TileType 3 PortState) (h : Axial null tile) :
    rotateTile q tile = tile := by
  funext e
  show tile (q.inverse.rotateDirection e) = tile e
  by_cases he : e.axis = 2
  · obtain ⟨a, s⟩ := e
    subst he
    rw [rotateDirection_axial]
  · rw [h _ (rotateDirection_axis_ne_two q.inverse e he), h e he]

/-- An axial tile is in every rotation of an inventory that contains it. -/
theorem mem_rotateTileSet_of_axial [DecidableEq PortState] (null : PortState)
    (q : QuarterTurn) (tile : TileType 3 PortState)
    (h : Axial null tile) {inventory : Finset (TileType 3 PortState)}
    (hmem : tile ∈ inventory) : tile ∈ rotateTileSet q inventory := by
  rw [← rotateTile_eq_self_of_axial null q tile h]
  exact (rotateTile_mem_rotateTileSet_iff q inventory tile).mpr hmem

/-- **The one-face publication tile.**  Live on a single axial face and null
everywhere else. -/
def axialFace (null : PortState) (s : AxisSign) (payload : PortState) :
    TileType 3 PortState :=
  fun e => if e = ⟨2, s⟩ then payload else null

@[simp]
theorem axialFace_apply_self (null : PortState) (s : AxisSign)
    (payload : PortState) : axialFace null s payload ⟨2, s⟩ = payload := by
  simp [axialFace]

theorem axialFace_apply_of_ne (null : PortState) (s : AxisSign)
    (payload : PortState) {e : Direction 3} (h : e ≠ ⟨2, s⟩) :
    axialFace null s payload e = null := by
  simp [axialFace, h]

/-- A one-face publication tile is axial. -/
theorem axial_axialFace (null : PortState) (s : AxisSign)
    (payload : PortState) : Axial null (axialFace null s payload) := by
  intro e he
  refine axialFace_apply_of_ne null s payload ?_
  intro hEq
  exact he (by rw [hEq])

/-- **The publication tile is fixed by every quarter turn.** -/
theorem rotateTile_axialFace (null : PortState) (q : QuarterTurn)
    (s : AxisSign) (payload : PortState) :
    rotateTile q (axialFace null s payload) = axialFace null s payload :=
  rotateTile_eq_self_of_axial null q _ (axial_axialFace null s payload)

/-! ## 3. Adding the publication face costs nothing

`System.PlacementRun.landAugmented` transports a proved chronology along any
tile map that does not lower a bond.  Handing the gadget's marker an extra
axial face is such a map, provided the face it overwrites was null and the null
glue is inert: every in-plane bond is untouched, and the axial bond it replaces
was zero.

So the gadget keeps every run it had, and gains one face to publish through. -/

/-- Give a tile one extra axial face. -/
def addAxialFace (s : AxisSign) (payload : PortState)
    (tile : TileType 3 PortState) : TileType 3 PortState :=
  fun e => if e = ⟨2, s⟩ then payload else tile e

@[simp]
theorem addAxialFace_apply_self (s : AxisSign) (payload : PortState)
    (tile : TileType 3 PortState) :
    addAxialFace s payload tile ⟨2, s⟩ = payload := by
  simp [addAxialFace]

theorem addAxialFace_apply_of_ne (s : AxisSign) (payload : PortState)
    (tile : TileType 3 PortState) {e : Direction 3} (h : e ≠ ⟨2, s⟩) :
    addAxialFace s payload tile e = tile e := by
  simp [addAxialFace, h]

/-- **The extra face never lowers a bond.**  In the plane nothing changes; on
the published face the old bond was zero, because the old face was null. -/
theorem bondStrength_le_addAxialFace (law : Model.InteractionLaw PortState)
    (null : PortState) (hnull : ∀ x, law.strength null x = 0)
    (s : AxisSign) (payload : PortState)
    (t u : TileType 3 PortState)
    (ht : t ⟨2, s⟩ = null) (hu : u ⟨2, s⟩ = null) (e : Direction 3) :
    bondStrength law t u e
      ≤ bondStrength law (addAxialFace s payload t)
          (addAxialFace s payload u) e := by
  by_cases he : e = ⟨2, s⟩
  · have hL : bondStrength law t u e = 0 := by
      rw [bondStrength, he, ht, hnull]
    rw [hL]
    exact Nat.zero_le _
  · by_cases ho : e.opposite = ⟨2, s⟩
    · have hL : bondStrength law t u e = 0 := by
        rw [bondStrength, ho, hu, law.symmetric (t e) null, hnull]
      rw [hL]
      exact Nat.zero_le _
    · show law.strength (t e) (u e.opposite)
        ≤ law.strength (addAxialFace s payload t e)
            (addAxialFace s payload u e.opposite)
      rw [addAxialFace_apply_of_ne s payload t he,
        addAxialFace_apply_of_ne s payload u ho]

end ATAM
end Tile
