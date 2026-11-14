/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Simulation.CanonicalTarget

/-! Canonical target binding semantics, independent of the stream encoding. -/

namespace Tile
namespace Section4
namespace Encoding
namespace BindingMatrix

open ATAM
open Simulation

/-- The four compass directions printed by Figure 13.  Coordinates use axis
`0` for west/east and axis `1` for south/north. -/
inductive DirectionSlot where
  | north
  | east
  | south
  | west
  deriving DecidableEq, Repr

/-- The complete, duplicate-free direction order.  Keeping it as data makes
the later table traversal executable and independent of `Finset` ordering. -/
def directionSlots : List DirectionSlot :=
  [.north, .east, .south, .west]

/-- Decode a first-order direction slot to the corresponding planar face. -/
def DirectionSlot.direction : DirectionSlot → Geometry.Direction 2
  | .north => ⟨1, .positive⟩
  | .east => ⟨0, .positive⟩
  | .south => ⟨1, .negative⟩
  | .west => ⟨0, .negative⟩

private def positivelyBindsBool (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (candidate : ℕ) : Bool :=
  match code.tiles[owner]?, code.tiles[candidate]? with
  | some ownerTile, some candidateTile =>
      decide (0 < bondStrength code.gluePhysics.interactionLaw
        (code.decodeTile ownerTile) (code.decodeTile candidateTile)
        slot.direction)
  | _, _ => false

/-- Two in-range coded target tiles bind positively across the selected face.
The strength is computed by the code's actual standard-glue interaction law,
not by a second, independently supplied binding matrix.  An out-of-range owner
or candidate is rejected rather than decoded through the runtime blank-tile
default. -/
def PositivelyBinds (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (candidate : ℕ) : Prop :=
  positivelyBindsBool code owner slot candidate = true

/-- Positive binding is decidable because coded labels and strengths are
finite first-order data. -/
instance (code : CanonicalTargetCode 2) (owner : ℕ)
    (slot : DirectionSlot) (candidate : ℕ) :
    Decidable (PositivelyBinds code owner slot candidate) :=
  Bool.decEq (positivelyBindsBool code owner slot candidate) true

/-- For in-range row identifiers, the executable predicate is exactly positive
bond strength between the decoded owner and candidate tiles.  This is the
semantic bridge consumed by the target attachment proof. -/
theorem positivelyBinds_iff_bondStrength
    (code : CanonicalTargetCode 2)
    (owner : ℕ) (howner : owner < code.tiles.length)
    (slot : DirectionSlot)
    (candidate : ℕ) (hcandidate : candidate < code.tiles.length) :
    PositivelyBinds code owner slot candidate ↔
      0 < bondStrength code.gluePhysics.interactionLaw
        (code.decodeTile (code.tiles[owner]'howner))
        (code.decodeTile (code.tiles[candidate]'hcandidate))
        slot.direction := by
  unfold PositivelyBinds positivelyBindsBool
  rw [List.getElem?_eq_getElem howner,
    List.getElem?_eq_getElem hcandidate]
  simp

end BindingMatrix
end Encoding
end Section4
end Tile
