/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Geometry.Grid
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Quarter turns of the three-dimensional grid

The Section 4 construction draws one planar superside gadget and uses rotated
copies on the four sides of a three-dimensional macroblock.  A rotation must
act on both lattice positions and oriented faces.  This module defines the
four rotations about the `z` axis and proves the exact transport law for a
directed unit step; later tile-system modules can therefore rotate tile faces
together with their coordinates.

The convention is that one quarter turn sends `+x` to `+y` and `+y` to `-x`.
The micro-layer coordinate `z` is fixed.
-/

namespace Tile
namespace Geometry

/-- The four rotations about the third coordinate axis. -/
inductive QuarterTurn where
  | zero
  | one
  | two
  | three
  deriving DecidableEq, Repr

/-- The four rotations, explicitly enumerated to avoid the enum deriver's
List-to-Multiset coercion under Lean 4.33 implicit transparency. -/
instance : Fintype QuarterTurn where
  elems := {.zero, .one, .two, .three}
  complete q := by cases q <;> simp

namespace QuarterTurn

/-- The inverse rotation in the cyclic group of order four. -/
def inverse : QuarterTurn → QuarterTurn
  | .zero => .zero
  | .one => .three
  | .two => .two
  | .three => .one

@[simp]
theorem inverse_inverse (q : QuarterTurn) : q.inverse.inverse = q := by
  cases q <;> rfl

/-- Rotate a lattice position around the `z` axis. -/
def rotatePosition : QuarterTurn → Position 3 → Position 3
  | .zero, p => ![p 0, p 1, p 2]
  | .one, p => ![-p 1, p 0, p 2]
  | .two, p => ![-p 0, -p 1, p 2]
  | .three, p => ![p 1, -p 0, p 2]

@[simp]
theorem rotatePosition_zero (p : Position 3) :
    rotatePosition .zero p = p := by
  ext i
  fin_cases i <;> rfl

/-- Applying the inverse quarter turn recovers the original lattice point. -/
@[simp]
theorem rotatePosition_inverse (q : QuarterTurn) (p : Position 3) :
    rotatePosition q.inverse (rotatePosition q p) = p := by
  cases q <;> ext i <;> fin_cases i <;> simp [rotatePosition, inverse]

/-- Rotating by an inverse on the right also cancels. -/
@[simp]
theorem rotatePosition_inverse_right (q : QuarterTurn) (p : Position 3) :
    rotatePosition q (rotatePosition q.inverse p) = p := by
  simpa using rotatePosition_inverse q.inverse p

/-- A quarter turn fixes the third coordinate: it turns about the `z` axis. -/
@[simp]
theorem rotatePosition_apply_two (q : QuarterTurn) (p : Position 3) :
    rotatePosition q p 2 = p 2 := by
  cases q <;> rfl

/-- Every quarter turn is injective on lattice positions. -/
theorem rotatePosition_injective (q : QuarterTurn) :
    Function.Injective (rotatePosition q) := by
  intro p r h
  have h' := congrArg (rotatePosition q.inverse) h
  simpa using h'

/-- Quarter turns preserve vector addition coordinatewise. -/
theorem rotatePosition_add (q : QuarterTurn) (p r : Position 3) :
    rotatePosition q (p + r) =
      rotatePosition q p + rotatePosition q r := by
  cases q <;> ext i <;> fin_cases i <;> simp [rotatePosition] <;> ring

/-- Quarter turns preserve vector negation. -/
theorem rotatePosition_neg (q : QuarterTurn) (p : Position 3) :
    rotatePosition q (-p) = -rotatePosition q p := by
  cases q <;> ext i <;> fin_cases i <;> simp [rotatePosition]

/-- Rotation commutes with the additive translation action on the lattice. -/
theorem rotatePosition_translate (q : QuarterTurn) (v p : Position 3) :
    rotatePosition q (Position.translate v p) =
      Position.translate (rotatePosition q v) (rotatePosition q p) := by
  exact rotatePosition_add q v p

/-- Axis permutation of one quarter turn.  The third axis is always fixed. -/
def rotateAxis (q : QuarterTurn) : Fin 3 → Fin 3 :=
  match q with
  | .zero => ![0, 1, 2]
  | .one => ![1, 0, 2]
  | .two => ![0, 1, 2]
  | .three => ![1, 0, 2]

/-- Sign transport accompanying `rotateAxis`. -/
def rotateSign (q : QuarterTurn) (axis : Fin 3) : AxisSign → AxisSign :=
  match q with
  | .zero => fun sign => sign
  | .one => fun sign => if axis = 1 then sign.opposite else sign
  | .two => fun sign => if axis = 2 then sign else sign.opposite
  | .three => fun sign => if axis = 0 then sign.opposite else sign

/-- Rotate an oriented face direction about the `z` axis. -/
def rotateDirection (q : QuarterTurn) (direction : Direction 3) : Direction 3 :=
  ⟨q.rotateAxis direction.axis, q.rotateSign direction.axis direction.sign⟩

/-- Inverse quarter turns cancel on oriented directions. -/
@[simp]
theorem rotateDirection_inverse (q : QuarterTurn) (direction : Direction 3) :
    rotateDirection q.inverse (rotateDirection q direction) = direction := by
  rcases direction with ⟨axis, sign⟩
  cases q <;> fin_cases axis <;> cases sign <;>
    simp [rotateDirection, rotateAxis, rotateSign, inverse]

/-- Inverse cancellation also holds in the opposite order. -/
@[simp]
theorem rotateDirection_inverse_right
    (q : QuarterTurn) (direction : Direction 3) :
    rotateDirection q (rotateDirection q.inverse direction) = direction := by
  simpa using rotateDirection_inverse q.inverse direction

/-- Every quarter turn is injective on oriented directions. -/
theorem rotateDirection_injective (q : QuarterTurn) :
    Function.Injective (rotateDirection q) := by
  intro e f h
  have h' := congrArg (rotateDirection q.inverse) h
  simpa using h'

/-- Rotating a reversed face gives the reversal of the rotated face. -/
@[simp]
theorem rotateDirection_opposite (q : QuarterTurn) (direction : Direction 3) :
    rotateDirection q direction.opposite =
      (rotateDirection q direction).opposite := by
  rcases direction with ⟨axis, sign⟩
  cases q <;> fin_cases axis <;> cases sign <;>
    simp [rotateDirection, rotateAxis, rotateSign, Direction.opposite,
      AxisSign.opposite]

/-- The displacement vector of a rotated face is the rotated displacement
vector.  This is the central bridge between a rotated diagram and an oriented
grid equation. -/
theorem rotateDirection_step (q : QuarterTurn) (direction : Direction 3) :
    (rotateDirection q direction).step =
      rotatePosition q direction.step := by
  rcases direction with ⟨axis, sign⟩
  cases q <;> fin_cases axis <;> cases sign <;> ext i <;> fin_cases i <;>
    simp [rotateDirection, rotateAxis, rotateSign, rotatePosition,
      Direction.step, AxisSign.coefficient, AxisSign.opposite]

/-- An oriented unit step rotates to the corresponding oriented unit step. -/
theorem rotate_step (q : QuarterTurn) (p : Position 3)
    (direction : Direction 3) :
    rotatePosition q (Position.translate direction.step p) =
      Position.translate (rotateDirection q direction).step
        (rotatePosition q p) := by
  rw [rotatePosition_translate, rotateDirection_step]

/-- Grid adjacency is exactly invariant under a quarter turn. -/
theorem adjacent_rotate_iff (q : QuarterTurn) (p r : Position 3) :
    Adjacent (rotatePosition q p) (rotatePosition q r) ↔ Adjacent p r := by
  constructor
  · intro h
    rcases h with ⟨direction, hdirection⟩
    refine ⟨rotateDirection q.inverse direction, ?_⟩
    have hrot := congrArg (rotatePosition q.inverse) hdirection
    simpa [rotate_step] using hrot
  · rintro ⟨direction, rfl⟩
    exact ⟨rotateDirection q direction, rotate_step q p direction⟩

/-- The direction rotations form an explicit equivalence, used to reindex
finite sums over all six faces. -/
def directionEquiv (q : QuarterTurn) : Direction 3 ≃ Direction 3 where
  toFun := rotateDirection q
  invFun := rotateDirection q.inverse
  left_inv := rotateDirection_inverse q
  right_inv := rotateDirection_inverse_right q

end QuarterTurn
end Geometry
end Tile
