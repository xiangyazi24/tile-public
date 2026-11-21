/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Geometry.QuarterTurn
import Mathlib.Tactic.DeriveFintype

/-!
# Four orientations of a Section 4 superside

The intrinsic-universality construction places one fixed-orientation gadget on
each side of a square macroblock.  A side name is finite construction data; it
does not depend on the simulated system.  This module identifies the four side
names with the four quarter turns about the micro-layer axis and derives every
named direction by rotating one canonical frame.

The canonical north frame agrees with the counter-probe development: inward is
`-y`, the transverse/clockwise direction is `+x`, and the micro-layer direction
is `+z`.  A later physical atlas may translate these directions, but it must not
rotate coordinates without simultaneously rotating tile faces.
-/

namespace Tile.Construction.Orientation

open Geometry

/-- The four macroblock sides on which a superside gadget can occur. -/
inductive Side4 where
  | north
  | east
  | south
  | west
  deriving DecidableEq, Repr

/-- Explicit finite enumeration for Lean 4.33's restricted transparency when
the enum deriver builds its carrier through a list-to-multiset coercion. -/
instance : Fintype Side4 where
  elems := {.north, .east, .south, .west}
  complete side := by cases side <;> simp

namespace Side4

/-- The quarter turn carrying the canonical north frame to a named side. -/
def turn : Side4 → QuarterTurn
  | .north => .zero
  | .east => .one
  | .south => .two
  | .west => .three

/-- Distinct side names induce distinct quarter turns. -/
theorem turn_injective : Function.Injective turn := by
  intro a b h
  cases a <;> cases b <;> simp [turn] at h ⊢

/-- Every quarter turn is represented by exactly one side name. -/
def ofTurn : QuarterTurn → Side4
  | .zero => .north
  | .one => .east
  | .two => .south
  | .three => .west

@[simp]
theorem ofTurn_turn (side : Side4) : ofTurn side.turn = side := by
  cases side <;> rfl

@[simp]
theorem turn_ofTurn (q : QuarterTurn) : (ofTurn q).turn = q := by
  cases q <;> rfl

/-- Side names and quarter turns are the same finite orientation data. -/
def turnEquiv : Side4 ≃ QuarterTurn where
  toFun := turn
  invFun := ofTurn
  left_inv := ofTurn_turn
  right_inv := turn_ofTurn

/-- Canonical direction from a north-side gadget toward the macroblock center. -/
def northTowardCenter : Direction 3 := ⟨1, .negative⟩

/-- Canonical transverse direction used for right-hand turns in a north frame. -/
def northClockwise : Direction 3 := ⟨0, .positive⟩

/-- Direction from a side's probe base toward the macroblock center. -/
def towardCenter (side : Side4) : Direction 3 :=
  side.turn.rotateDirection northTowardCenter

/-- Direction from the macroblock center back toward a side's probe base. -/
def towardBase (side : Side4) : Direction 3 :=
  (side.towardCenter).opposite

/-- Transverse direction obtained by rotating canonical `+x` with the side. -/
def clockwise (side : Side4) : Direction 3 :=
  side.turn.rotateDirection northClockwise

/-- The opposite transverse direction in the same oriented side frame. -/
def counterclockwise (side : Side4) : Direction 3 :=
  (side.clockwise).opposite

/-- Positive micro-layer direction, fixed by every quarter turn. -/
def layerUp : Direction 3 := ⟨2, .positive⟩

/-- Negative micro-layer direction, fixed by every quarter turn. -/
def layerDown : Direction 3 := layerUp.opposite

@[simp]
theorem towardCenter_north : towardCenter .north = northTowardCenter := rfl

@[simp]
theorem clockwise_north : clockwise .north = northClockwise := rfl

@[simp]
theorem towardBase_eq_opposite (side : Side4) :
    side.towardBase = side.towardCenter.opposite := rfl

@[simp]
theorem counterclockwise_eq_opposite (side : Side4) :
    side.counterclockwise = side.clockwise.opposite := rfl

/-- Quarter-turning the canonical inward face gives the named inward face. -/
theorem towardCenter_eq_rotate (side : Side4) :
    side.towardCenter = side.turn.rotateDirection northTowardCenter := rfl

/-- Quarter-turning the canonical transverse face gives the named transverse face. -/
theorem clockwise_eq_rotate (side : Side4) :
    side.clockwise = side.turn.rotateDirection northClockwise := rfl

/-- The micro-layer up face is fixed by all four side rotations. -/
theorem rotate_layerUp (side : Side4) :
    side.turn.rotateDirection layerUp = layerUp := by
  cases side <;> rfl

/-- The micro-layer down face is fixed by all four side rotations. -/
theorem rotate_layerDown (side : Side4) :
    side.turn.rotateDirection layerDown = layerDown := by
  cases side <;> rfl

/-- Inward and outward are distinct faces in every side frame. -/
theorem towardCenter_ne_towardBase (side : Side4) :
    side.towardCenter ≠ side.towardBase := by
  cases side <;> decide

/-- The two transverse directions are distinct in every side frame. -/
theorem clockwise_ne_counterclockwise (side : Side4) :
    side.clockwise ≠ side.counterclockwise := by
  cases side <;> decide

/-- The inward, transverse, and micro-layer axes are pairwise distinct. -/
theorem frame_axes_pairwise_ne (side : Side4) :
    side.towardCenter.axis ≠ side.clockwise.axis ∧
      side.towardCenter.axis ≠ layerUp.axis ∧
        side.clockwise.axis ≠ layerUp.axis := by
  cases side <;> decide

end Side4
end Tile.Construction.Orientation
