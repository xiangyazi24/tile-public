/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Witness.T18.Audit
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# Coordinate normal forms for the eighteen-tile witness

This file replaces the four schematic panels of Figure 4 by total coordinate
functions.  A branch records an unbounded repeat count and one finite control
phase.  `Shape.Valid` is the sole cross-branch constraint: tail growth is
possible only after two completed fingers with the same repeat count.
-/

namespace Tile
namespace Witness
namespace T18

open ATAM

/-- Cartesian notation for the two-dimensional integer lattice. -/
def point (x y : ℤ) : Geometry.Position 2 :=
  fun i => Fin.cases x (fun _ => y) i

@[simp] theorem point_zero (x y : ℤ) : point x y 0 = x := rfl
@[simp] theorem point_one (x y : ℤ) : point x y 1 = y := rfl

@[simp]
theorem translate_point (dx dy x y : ℤ) :
    Geometry.Position.translate (point dx dy) (point x y) =
      point (dx + x) (dy + y) := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨by
    simp [Geometry.Position.translate], by
    simp [Geometry.Position.translate]⟩

@[simp]
theorem point_eq_point {x y x' y' : ℤ} :
    point x y = point x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem point_eq_origin {x y : ℤ} :
    point x y = (Geometry.Position.origin : Geometry.Position 2) ↔
      x = 0 ∧ y = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    apply funext
    exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

@[simp]
theorem origin_eq_point {x y : ℤ} :
    (Geometry.Position.origin : Geometry.Position 2) = point x y ↔
      x = 0 ∧ y = 0 := by
  rw [eq_comm, point_eq_origin]

@[simp] theorem north_step : north.step = point 0 1 := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

@[simp] theorem east_step : east.step = point 1 0 := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

@[simp] theorem south_step : south.step = point 0 (-1) := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

@[simp] theorem west_step : west.step = point (-1) 0 := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

@[simp]
theorem translate_north (x y : ℤ) :
    Geometry.Position.translate north.step (point x y) = point x (y + 1) := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨by simp, by
    simp [Geometry.Position.translate]
    omega⟩

@[simp]
theorem translate_east (x y : ℤ) :
    Geometry.Position.translate east.step (point x y) = point (x + 1) y := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨by
    simp [Geometry.Position.translate]
    omega, by simp⟩

@[simp]
theorem translate_south (x y : ℤ) :
    Geometry.Position.translate south.step (point x y) = point x (y - 1) := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨by simp, by
    simp [Geometry.Position.translate]
    omega⟩

@[simp]
theorem translate_west (x y : ℤ) :
    Geometry.Position.translate west.step (point x y) = point (x - 1) y := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨by
    simp [Geometry.Position.translate]
    omega, by simp⟩

/-- State of one arm/finger branch.  In `open n`, exactly `n` repeat tiles
occupy columns `1,...,n`, and column `n+1` is the nondeterministic frontier. -/
inductive Branch where
  | start
  | stem0
  | stem1
  | open (repeats : ℕ)
  | turn (repeats : ℕ)
  | mid (repeats : ℕ)
  | tip (repeats : ℕ)
  deriving DecidableEq, Repr

/-- Optional cooperative tail phase. -/
inductive TailStage where
  | absent
  | key (repeats : ℕ)
  | pole (repeats : ℕ)
  | flag (repeats : ℕ)
  deriving DecidableEq, Repr

/-- Product control state for the two independently interleaved branches. -/
@[ext]
structure Shape where
  top : Branch
  bottom : Branch
  tail : TailStage
  deriving DecidableEq, Repr

/-- Tail content is permitted exactly at a common completed-finger column. -/
def Shape.Valid (shape : Shape) : Prop :=
  match shape.tail with
  | .absent => True
  | .key n | .pole n | .flag n =>
      shape.top = .tip n ∧ shape.bottom = .tip n

def initialShape : Shape := ⟨.start, .start, .absent⟩

theorem initialShape_valid : initialShape.Valid := trivial

/-- Complete fixed upper stem plus `n` horizontal repeat tiles. -/
def topArmValue (n : ℕ) (p : Geometry.Position 2) : Option Role :=
  if p = point 0 1 then some .topArm0
  else if p = point 0 2 then some .topArm1
  else if p = point 0 3 then some .topArmTurn
  else if p 1 = 3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ) then some .topArmRepeat
  else none

/-- Complete fixed lower stem plus `n` horizontal repeat tiles. -/
def bottomArmValue (n : ℕ) (p : Geometry.Position 2) : Option Role :=
  if p = point 0 (-1) then some .bottomArm0
  else if p = point 0 (-2) then some .bottomArm1
  else if p = point 0 (-3) then some .bottomArmTurn
  else if p 1 = -3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ) then
    some .bottomArmRepeat
  else none

/-- Total role map of one upper branch state. -/
def topValue : Branch → Geometry.Position 2 → Option Role
  | .start, _ => none
  | .stem0, p => if p = point 0 1 then some .topArm0 else none
  | .stem1, p =>
      if p = point 0 1 then some .topArm0
      else if p = point 0 2 then some .topArm1 else none
  | .open n, p => topArmValue n p
  | .turn n, p =>
      if p = point (n + 1) 3 then some .topFingerTurn else topArmValue n p
  | .mid n, p =>
      if p = point (n + 1) 2 then some .topFingerMid
      else if p = point (n + 1) 3 then some .topFingerTurn
      else topArmValue n p
  | .tip n, p =>
      if p = point (n + 1) 1 then some .topFingerTip
      else if p = point (n + 1) 2 then some .topFingerMid
      else if p = point (n + 1) 3 then some .topFingerTurn
      else topArmValue n p

/-- Total role map of one lower branch state. -/
def bottomValue : Branch → Geometry.Position 2 → Option Role
  | .start, _ => none
  | .stem0, p => if p = point 0 (-1) then some .bottomArm0 else none
  | .stem1, p =>
      if p = point 0 (-1) then some .bottomArm0
      else if p = point 0 (-2) then some .bottomArm1 else none
  | .open n, p => bottomArmValue n p
  | .turn n, p =>
      if p = point (n + 1) (-3) then some .bottomFingerTurn
      else bottomArmValue n p
  | .mid n, p =>
      if p = point (n + 1) (-2) then some .bottomFingerMid
      else if p = point (n + 1) (-3) then some .bottomFingerTurn
      else bottomArmValue n p
  | .tip n, p =>
      if p = point (n + 1) (-1) then some .bottomFingerTip
      else if p = point (n + 1) (-2) then some .bottomFingerMid
      else if p = point (n + 1) (-3) then some .bottomFingerTurn
      else bottomArmValue n p

/-- Total role map of the cooperative key/flag tail. -/
def tailValue : TailStage → Geometry.Position 2 → Option Role
  | .absent, _ => none
  | .key n, p => if p = point (n + 1) 0 then some .keystone else none
  | .pole n, p =>
      if p = point (n + 2) 0 then some .flagpole
      else if p = point (n + 1) 0 then some .keystone else none
  | .flag n, p =>
      if p = point (n + 3) 0 then some .flag
      else if p = point (n + 2) 0 then some .flagpole
      else if p = point (n + 1) 0 then some .keystone else none

/-- Exact role at every cell of a normalized shape.  The priority order is
irrelevant for valid shapes because the four supports are disjoint. -/
def roleAt (shape : Shape) (p : Geometry.Position 2) : Option Role :=
  if p = Geometry.Position.origin then some .seed
  else match topValue shape.top p with
  | some role => some role
  | none => match bottomValue shape.bottom p with
    | some role => some role
    | none => tailValue shape.tail p

/-- Interpret a role normal form as the actual Figure-4 tile assembly. -/
def shapeAssembly (shape : Shape) : RawAssembly 2 (GluePort Glue) :=
  fun p => (roleAt shape p).map tile

/-- Which geometric track can carry a role in the Figure-4 coordinate
semantics.  This finite tag lets later proofs eliminate unrelated tracks
without enumerating their control states. -/
inductive RoleTrack where
  | seed | top | bottom | tail
  deriving DecidableEq, Repr

def Role.track : Role → RoleTrack
  | .seed => .seed
  | .topArm0 | .topArm1 | .topArmTurn | .topArmRepeat
  | .topFingerTurn | .topFingerMid | .topFingerTip => .top
  | .bottomArm0 | .bottomArm1 | .bottomArmTurn | .bottomArmRepeat
  | .bottomFingerTurn | .bottomFingerMid | .bottomFingerTip => .bottom
  | .keystone | .flagpole | .flag => .tail

theorem topValue_roleTrack {branch : Branch} {p : Geometry.Position 2}
    {role : Role} (hvalue : topValue branch p = some role) :
    role.track = .top := by
  cases branch <;> simp [topValue, topArmValue] at hvalue <;> aesop

theorem bottomValue_roleTrack {branch : Branch} {p : Geometry.Position 2}
    {role : Role} (hvalue : bottomValue branch p = some role) :
    role.track = .bottom := by
  cases branch <;> simp [bottomValue, bottomArmValue] at hvalue <;> aesop

theorem tailValue_roleTrack {tail : TailStage} {p : Geometry.Position 2}
    {role : Role} (hvalue : tailValue tail p = some role) :
    role.track = .tail := by
  cases tail <;> simp [tailValue] at hvalue <;> aesop

theorem topValue_second_positive {branch : Branch}
    {p : Geometry.Position 2} {role : Role}
    (hvalue : topValue branch p = some role) : 0 < p 1 := by
  cases branch <;> simp [topValue, topArmValue] at hvalue <;> aesop <;> omega

theorem bottomValue_second_negative {branch : Branch}
    {p : Geometry.Position 2} {role : Role}
    (hvalue : bottomValue branch p = some role) : p 1 < 0 := by
  cases branch <;> simp [bottomValue, bottomArmValue] at hvalue <;> aesop <;>
    omega

theorem tailValue_axis {tail : TailStage} {p : Geometry.Position 2}
    {role : Role} (hvalue : tailValue tail p = some role) :
    0 < p 0 ∧ p 1 = 0 := by
  cases tail <;> simp [tailValue] at hvalue <;> aesop <;> omega

@[simp]
theorem initialShape_assembly : shapeAssembly initialShape = rawSeed := by
  funext p
  by_cases hp : p = Geometry.Position.origin
  · subst p
    simp [shapeAssembly, roleAt]
  · simp [shapeAssembly, roleAt, initialShape, topValue, bottomValue,
      tailValue, hp]

/-- One abstract Figure-4 control transition, labeled by the exact new cell
and role. -/
inductive Next : Shape → Geometry.Position 2 → Role → Shape → Prop
  | topStem0 (bottom tail) :
      Next ⟨.start, bottom, tail⟩ (point 0 1) .topArm0
        ⟨.stem0, bottom, tail⟩
  | topStem1 (bottom tail) :
      Next ⟨.stem0, bottom, tail⟩ (point 0 2) .topArm1
        ⟨.stem1, bottom, tail⟩
  | topOpen (bottom tail) :
      Next ⟨.stem1, bottom, tail⟩ (point 0 3) .topArmTurn
        ⟨.open 0, bottom, tail⟩
  | topRepeat (n bottom tail) :
      Next ⟨.open n, bottom, tail⟩ (point (n + 1) 3) .topArmRepeat
        ⟨.open (n + 1), bottom, tail⟩
  | topTurn (n bottom tail) :
      Next ⟨.open n, bottom, tail⟩ (point (n + 1) 3) .topFingerTurn
        ⟨.turn n, bottom, tail⟩
  | topMid (n bottom tail) :
      Next ⟨.turn n, bottom, tail⟩ (point (n + 1) 2) .topFingerMid
        ⟨.mid n, bottom, tail⟩
  | topTip (n bottom tail) :
      Next ⟨.mid n, bottom, tail⟩ (point (n + 1) 1) .topFingerTip
        ⟨.tip n, bottom, tail⟩
  | bottomStem0 (top tail) :
      Next ⟨top, .start, tail⟩ (point 0 (-1)) .bottomArm0
        ⟨top, .stem0, tail⟩
  | bottomStem1 (top tail) :
      Next ⟨top, .stem0, tail⟩ (point 0 (-2)) .bottomArm1
        ⟨top, .stem1, tail⟩
  | bottomOpen (top tail) :
      Next ⟨top, .stem1, tail⟩ (point 0 (-3)) .bottomArmTurn
        ⟨top, .open 0, tail⟩
  | bottomRepeat (n top tail) :
      Next ⟨top, .open n, tail⟩ (point (n + 1) (-3)) .bottomArmRepeat
        ⟨top, .open (n + 1), tail⟩
  | bottomTurn (n top tail) :
      Next ⟨top, .open n, tail⟩ (point (n + 1) (-3)) .bottomFingerTurn
        ⟨top, .turn n, tail⟩
  | bottomMid (n top tail) :
      Next ⟨top, .turn n, tail⟩ (point (n + 1) (-2)) .bottomFingerMid
        ⟨top, .mid n, tail⟩
  | bottomTip (n top tail) :
      Next ⟨top, .mid n, tail⟩ (point (n + 1) (-1)) .bottomFingerTip
        ⟨top, .tip n, tail⟩
  | key (n) :
      Next ⟨.tip n, .tip n, .absent⟩ (point (n + 1) 0) .keystone
        ⟨.tip n, .tip n, .key n⟩
  | pole (n) :
      Next ⟨.tip n, .tip n, .key n⟩ (point (n + 2) 0) .flagpole
        ⟨.tip n, .tip n, .pole n⟩
  | flag (n) :
      Next ⟨.tip n, .tip n, .pole n⟩ (point (n + 3) 0) .flag
        ⟨.tip n, .tip n, .flag n⟩

/-- Abstract transitions cannot violate the only cross-branch invariant. -/
theorem Next.valid {before after : Shape} {p : Geometry.Position 2}
    {role : Role} (hnext : Next before p role after)
    (hvalid : before.Valid) : after.Valid := by
  cases hnext <;> simp_all [Shape.Valid]
  all_goals
    rename_i n other tail
    cases tail <;> simp_all

end T18
end Witness
end Tile
