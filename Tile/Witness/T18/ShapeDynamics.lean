/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Witness.T18.Shape

@[expose] public section


/-!
# Exact one-cell changes of Figure-4 normal forms

Every abstract control transition is proved to change the total coordinate
map at exactly its advertised cell.  These lemmas are purely geometric; legal
attachment strength is established separately.
-/

namespace Tile
namespace Witness
namespace T18

open ATAM

private theorem position_eq_of_coordinates {p : Geometry.Position 2}
    {x y : ℤ} (hx : p 0 = x) (hy : p 1 = y) : p = point x y := by
  apply funext
  exact Fin.forall_fin_two.mpr ⟨hx, hy⟩

/-- Extending the horizontal interval by one changes exactly its new endpoint.
-/
theorem topArmValue_succ (n : ℕ) :
    topArmValue (n + 1) =
      Configuration.place (topArmValue n) (point (n + 1) 3)
        .topArmRepeat := by
  funext p
  by_cases hp : p = point (n + 1) 3
  · subst p
    simp [topArmValue, Configuration.place]
    omega
  · have hinterval :
        (p 1 = 3 ∧ 1 ≤ p 0 ∧ p 0 ≤ ((n + 1 : ℕ) : ℤ)) ↔
          (p 1 = 3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ)) := by
      constructor
      · rintro ⟨hy, hlower, hupper⟩
        refine ⟨hy, hlower, ?_⟩
        have hne : p 0 ≠ ((n + 1 : ℕ) : ℤ) := by
          intro hx
          apply hp
          exact position_eq_of_coordinates hx hy
        omega
      · rintro ⟨hy, hlower, hupper⟩
        exact ⟨hy, hlower, by omega⟩
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    rw [hcast] at hinterval
    simp [topArmValue, Configuration.place, hp, hinterval]

theorem bottomArmValue_succ (n : ℕ) :
    bottomArmValue (n + 1) =
      Configuration.place (bottomArmValue n) (point (n + 1) (-3))
        .bottomArmRepeat := by
  funext p
  by_cases hp : p = point (n + 1) (-3)
  · subst p
    simp [bottomArmValue, Configuration.place]
    omega
  · have hinterval :
        (p 1 = -3 ∧ 1 ≤ p 0 ∧ p 0 ≤ ((n + 1 : ℕ) : ℤ)) ↔
          (p 1 = -3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ)) := by
      constructor
      · rintro ⟨hy, hlower, hupper⟩
        refine ⟨hy, hlower, ?_⟩
        have hne : p 0 ≠ ((n + 1 : ℕ) : ℤ) := by
          intro hx
          apply hp
          exact position_eq_of_coordinates hx hy
        omega
      · rintro ⟨hy, hlower, hupper⟩
        exact ⟨hy, hlower, by omega⟩
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    rw [hcast] at hinterval
    simp [bottomArmValue, Configuration.place, hp, hinterval]

theorem topValue_start_stem0 :
    topValue .stem0 =
      Configuration.place (topValue .start) (point 0 1) .topArm0 := by
  funext p
  by_cases hp : p = point 0 1 <;>
    simp [topValue, Configuration.place, hp]

theorem topValue_stem0_stem1 :
    topValue .stem1 =
      Configuration.place (topValue .stem0) (point 0 2) .topArm1 := by
  funext p
  by_cases hp : p = point 0 2 <;>
    simp [topValue, Configuration.place, hp]

theorem topValue_stem1_open :
    topValue (.open 0) =
      Configuration.place (topValue .stem1) (point 0 3) .topArmTurn := by
  funext p
  by_cases hp : p = point 0 3
  · subst p
    simp [topValue, topArmValue, Configuration.place]
  · have hinterval :
        ¬(p 1 = 3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (0 : ℤ)) := by omega
    simp [topValue, topArmValue, Configuration.place, hp, hinterval]

theorem topValue_open_repeat (n : ℕ) :
    topValue (.open (n + 1)) =
      Configuration.place (topValue (.open n)) (point (n + 1) 3)
        .topArmRepeat :=
  topArmValue_succ n

theorem topValue_open_turn (n : ℕ) :
    topValue (.turn n) =
      Configuration.place (topValue (.open n)) (point (n + 1) 3)
        .topFingerTurn := by
  funext p
  by_cases hp : p = point (n + 1) 3
  · subst p
    simp [topValue, Configuration.place]
  · simp [topValue, Configuration.place, hp]

theorem topValue_turn_mid (n : ℕ) :
    topValue (.mid n) =
      Configuration.place (topValue (.turn n)) (point (n + 1) 2)
        .topFingerMid := by
  funext p
  by_cases hp : p = point (n + 1) 2 <;>
    simp [topValue, Configuration.place, hp]

theorem topValue_mid_tip (n : ℕ) :
    topValue (.tip n) =
      Configuration.place (topValue (.mid n)) (point (n + 1) 1)
        .topFingerTip := by
  funext p
  by_cases hp : p = point (n + 1) 1 <;>
    simp [topValue, Configuration.place, hp]

theorem bottomValue_start_stem0 :
    bottomValue .stem0 =
      Configuration.place (bottomValue .start) (point 0 (-1))
        .bottomArm0 := by
  funext p
  by_cases hp : p = point 0 (-1) <;>
    simp [bottomValue, Configuration.place, hp]

theorem bottomValue_stem0_stem1 :
    bottomValue .stem1 =
      Configuration.place (bottomValue .stem0) (point 0 (-2))
        .bottomArm1 := by
  funext p
  by_cases hp : p = point 0 (-2) <;>
    simp [bottomValue, Configuration.place, hp]

theorem bottomValue_stem1_open :
    bottomValue (.open 0) =
      Configuration.place (bottomValue .stem1) (point 0 (-3))
        .bottomArmTurn := by
  funext p
  by_cases hp : p = point 0 (-3)
  · subst p
    simp [bottomValue, bottomArmValue, Configuration.place]
  · have hinterval :
        ¬(p 1 = -3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (0 : ℤ)) := by omega
    simp [bottomValue, bottomArmValue, Configuration.place, hp, hinterval]

theorem bottomValue_open_repeat (n : ℕ) :
    bottomValue (.open (n + 1)) =
      Configuration.place (bottomValue (.open n))
        (point (n + 1) (-3)) .bottomArmRepeat :=
  bottomArmValue_succ n

theorem bottomValue_open_turn (n : ℕ) :
    bottomValue (.turn n) =
      Configuration.place (bottomValue (.open n))
        (point (n + 1) (-3)) .bottomFingerTurn := by
  funext p
  by_cases hp : p = point (n + 1) (-3)
  · subst p
    simp [bottomValue, Configuration.place]
  · simp [bottomValue, Configuration.place, hp]

theorem bottomValue_turn_mid (n : ℕ) :
    bottomValue (.mid n) =
      Configuration.place (bottomValue (.turn n))
        (point (n + 1) (-2)) .bottomFingerMid := by
  funext p
  by_cases hp : p = point (n + 1) (-2) <;>
    simp [bottomValue, Configuration.place, hp]

theorem bottomValue_mid_tip (n : ℕ) :
    bottomValue (.tip n) =
      Configuration.place (bottomValue (.mid n))
        (point (n + 1) (-1)) .bottomFingerTip := by
  funext p
  by_cases hp : p = point (n + 1) (-1) <;>
    simp [bottomValue, Configuration.place, hp]

theorem tailValue_absent_key (n : ℕ) :
    tailValue (.key n) =
      Configuration.place (tailValue .absent) (point (n + 1) 0)
        .keystone := by
  funext p
  by_cases hp : p = point (n + 1) 0 <;>
    simp [tailValue, Configuration.place, hp]

theorem tailValue_key_pole (n : ℕ) :
    tailValue (.pole n) =
      Configuration.place (tailValue (.key n)) (point (n + 2) 0)
        .flagpole := by
  funext p
  by_cases hp : p = point (n + 2) 0 <;>
    simp [tailValue, Configuration.place, hp]

theorem tailValue_pole_flag (n : ℕ) :
    tailValue (.flag n) =
      Configuration.place (tailValue (.pole n)) (point (n + 3) 0) .flag := by
  funext p
  by_cases hp : p = point (n + 3) 0 <;>
    simp [tailValue, Configuration.place, hp]

/-- Upper-branch support lies strictly above the x-axis. -/
theorem topValue_eq_none_of_nonpositive (branch : Branch)
    (p : Geometry.Position 2) (hy : p 1 ≤ 0) : topValue branch p = none := by
  have h1 (x : ℤ) : p ≠ point x 1 := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have h2 (x : ℤ) : p ≠ point x 2 := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have h3 (x : ℤ) : p ≠ point x 3 := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have hrow : p 1 ≠ 3 := by omega
  cases branch <;> simp [topValue, topArmValue, h1, h2, h3, hrow]

/-- Lower-branch support lies strictly below the x-axis. -/
theorem bottomValue_eq_none_of_nonnegative (branch : Branch)
    (p : Geometry.Position 2) (hy : 0 ≤ p 1) : bottomValue branch p = none := by
  have h1 (x : ℤ) : p ≠ point x (-1) := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have h2 (x : ℤ) : p ≠ point x (-2) := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have h3 (x : ℤ) : p ≠ point x (-3) := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have hrow : p 1 ≠ -3 := by omega
  cases branch <;> simp [bottomValue, bottomArmValue, h1, h2, h3, hrow]

/-- Tail support lies on the x-axis. -/
theorem tailValue_eq_none_of_second_ne_zero (tail : TailStage)
    (p : Geometry.Position 2) (hy : p 1 ≠ 0) : tailValue tail p = none := by
  have hpoint (x : ℤ) : p ≠ point x 0 := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    exact hy hcoord
  cases tail <;> simp [tailValue, hpoint]

/-- An upper-track value is never hidden by the priority order in `roleAt`. -/
theorem roleAt_eq_some_of_topValue {shape : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hvalue : topValue shape.top p = some role) :
    roleAt shape p = some role := by
  have hpositive := topValue_second_positive hvalue
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have := congrFun hp 1
    simp at this
    omega
  simp [roleAt, horigin, hvalue]

/-- A lower-track value is visible because the upper track is confined above
the axis. -/
theorem roleAt_eq_some_of_bottomValue {shape : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hvalue : bottomValue shape.bottom p = some role) :
    roleAt shape p = some role := by
  have hnegative := bottomValue_second_negative hvalue
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have := congrFun hp 1
    simp at this
    omega
  have htop := topValue_eq_none_of_nonpositive shape.top p (by omega)
  simp [roleAt, horigin, htop, hvalue]

/-- A tail value is visible because both arm tracks are off the axis. -/
theorem roleAt_eq_some_of_tailValue {shape : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hvalue : tailValue shape.tail p = some role) :
    roleAt shape p = some role := by
  have haxis := tailValue_axis hvalue
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have := congrFun hp 0
    simp at this
    omega
  have htop := topValue_eq_none_of_nonpositive shape.top p (by omega)
  have hbottom := bottomValue_eq_none_of_nonnegative shape.bottom p (by omega)
  simp [roleAt, horigin, htop, hbottom, hvalue]

/-- Reading strictly above the horizontal axis consults only the upper-track
map. -/
theorem roleAt_eq_topValue_of_second_positive (shape : Shape)
    (p : Geometry.Position 2) (hy : 0 < p 1) :
    roleAt shape p = topValue shape.top p := by
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have := congrFun hp 1
    simp at this
    omega
  cases htop : topValue shape.top p with
  | some role => simp [roleAt, horigin, htop]
  | none =>
      have hbottom := bottomValue_eq_none_of_nonnegative shape.bottom p
        (by omega)
      have htail := tailValue_eq_none_of_second_ne_zero shape.tail p
        (by omega)
      simp [roleAt, horigin, htop, hbottom, htail]

/-- Reading strictly below the horizontal axis consults only the lower-track
map. -/
theorem roleAt_eq_bottomValue_of_second_negative (shape : Shape)
    (p : Geometry.Position 2) (hy : p 1 < 0) :
    roleAt shape p = bottomValue shape.bottom p := by
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have := congrFun hp 1
    simp at this
    omega
  have htop := topValue_eq_none_of_nonpositive shape.top p (by omega)
  cases hbottom : bottomValue shape.bottom p with
  | some role => simp [roleAt, horigin, htop, hbottom]
  | none =>
      have htail := tailValue_eq_none_of_second_ne_zero shape.tail p
        (by omega)
      simp [roleAt, horigin, htop, hbottom, htail]

/-- Away from the origin, reading on the horizontal axis consults only the
tail map. -/
theorem roleAt_eq_tailValue_of_axis (shape : Shape)
    (p : Geometry.Position 2) (hy : p 1 = 0)
    (horigin : p ≠ Geometry.Position.origin) :
    roleAt shape p = tailValue shape.tail p := by
  have htop := topValue_eq_none_of_nonpositive shape.top p (by omega)
  have hbottom := bottomValue_eq_none_of_nonnegative shape.bottom p (by omega)
  simp [roleAt, horigin, htop, hbottom]

@[simp]
theorem roleAt_origin (shape : Shape) :
    roleAt shape Geometry.Position.origin = some .seed := by
  simp [roleAt]

@[simp]
theorem roleAt_point_zero_zero (shape : Shape) :
    roleAt shape (point 0 0) = some .seed := by
  rw [show point 0 0 = (Geometry.Position.origin : Geometry.Position 2) by
    apply funext
    exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩]
  exact roleAt_origin shape

@[simp]
theorem roleAt_point_top_one (shape : Shape) (x : ℤ) :
    roleAt shape (point x 1) = topValue shape.top (point x 1) :=
  roleAt_eq_topValue_of_second_positive shape _ (by simp)

@[simp]
theorem roleAt_point_top_two (shape : Shape) (x : ℤ) :
    roleAt shape (point x 2) = topValue shape.top (point x 2) :=
  roleAt_eq_topValue_of_second_positive shape _ (by simp)

@[simp]
theorem roleAt_point_top_three (shape : Shape) (x : ℤ) :
    roleAt shape (point x 3) = topValue shape.top (point x 3) :=
  roleAt_eq_topValue_of_second_positive shape _ (by simp)

@[simp]
theorem roleAt_point_top_four (shape : Shape) (x : ℤ) :
    roleAt shape (point x 4) = topValue shape.top (point x 4) :=
  roleAt_eq_topValue_of_second_positive shape _ (by simp)

@[simp]
theorem roleAt_point_bottom_one (shape : Shape) (x : ℤ) :
    roleAt shape (point x (-1)) = bottomValue shape.bottom (point x (-1)) :=
  roleAt_eq_bottomValue_of_second_negative shape _ (by simp)

@[simp]
theorem roleAt_point_bottom_two (shape : Shape) (x : ℤ) :
    roleAt shape (point x (-2)) = bottomValue shape.bottom (point x (-2)) :=
  roleAt_eq_bottomValue_of_second_negative shape _ (by simp)

@[simp]
theorem roleAt_point_bottom_three (shape : Shape) (x : ℤ) :
    roleAt shape (point x (-3)) = bottomValue shape.bottom (point x (-3)) :=
  roleAt_eq_bottomValue_of_second_negative shape _ (by simp)

@[simp]
theorem roleAt_point_bottom_four (shape : Shape) (x : ℤ) :
    roleAt shape (point x (-4)) = bottomValue shape.bottom (point x (-4)) :=
  roleAt_eq_bottomValue_of_second_negative shape _ (by simp)

@[simp]
theorem roleAt_point_axis_of_ne (shape : Shape) (x : ℤ) (hx : x ≠ 0) :
    roleAt shape (point x 0) = tailValue shape.tail (point x 0) := by
  apply roleAt_eq_tailValue_of_axis shape
  · simp
  · simpa using hx

@[simp]
theorem roleAt_point_natSucc_axis (shape : Shape) (n : ℕ) :
    roleAt shape (point ((n : ℤ) + 1) 0) =
      tailValue shape.tail (point ((n : ℤ) + 1) 0) :=
  roleAt_point_axis_of_ne shape _ (by omega)

@[simp]
theorem roleAt_point_natAddTwo_axis (shape : Shape) (n : ℕ) :
    roleAt shape (point ((n : ℤ) + 2) 0) =
      tailValue shape.tail (point ((n : ℤ) + 2) 0) :=
  roleAt_point_axis_of_ne shape _ (by omega)

@[simp]
theorem roleAt_point_natAddThree_axis (shape : Shape) (n : ℕ) :
    roleAt shape (point ((n : ℤ) + 3) 0) =
      tailValue shape.tail (point ((n : ℤ) + 3) 0) :=
  roleAt_point_axis_of_ne shape _ (by omega)

/-- Reading a role tagged as upper-track from `roleAt` recovers the upper
branch value; unrelated tracks are ruled out by their finite tags. -/
theorem topValue_eq_some_of_roleAt {shape : Shape}
    {p : Geometry.Position 2} {role : Role} (htrack : role.track = .top)
    (hrole : roleAt shape p = some role) :
    topValue shape.top p = some role := by
  by_cases horigin : p = Geometry.Position.origin
  · subst p
    have hseed : role = .seed := by simpa [roleAt] using hrole.symm
    subst role
    contradiction
  · cases htop : topValue shape.top p with
    | some found =>
        have hfound : found = role := by
          simpa [roleAt, horigin, htop] using hrole
        simpa [hfound] using htop
    | none =>
        cases hbottom : bottomValue shape.bottom p with
        | some found =>
            have hfound : found = role := by
              simpa [roleAt, horigin, htop, hbottom] using hrole
            have hfoundTrack := bottomValue_roleTrack hbottom
            rw [hfound, htrack] at hfoundTrack
            contradiction
        | none =>
            cases htail : tailValue shape.tail p with
            | none => simp [roleAt, horigin, htop, hbottom, htail] at hrole
            | some found =>
                have hfound : found = role := by
                  simpa [roleAt, horigin, htop, hbottom, htail] using hrole
                have hfoundTrack := tailValue_roleTrack htail
                rw [hfound, htrack] at hfoundTrack
                contradiction

theorem bottomValue_eq_some_of_roleAt {shape : Shape}
    {p : Geometry.Position 2} {role : Role} (htrack : role.track = .bottom)
    (hrole : roleAt shape p = some role) :
    bottomValue shape.bottom p = some role := by
  by_cases horigin : p = Geometry.Position.origin
  · subst p
    have hseed : role = .seed := by simpa [roleAt] using hrole.symm
    subst role
    contradiction
  · cases htop : topValue shape.top p with
    | some found =>
        have hfound : found = role := by
          simpa [roleAt, horigin, htop] using hrole
        have hfoundTrack := topValue_roleTrack htop
        rw [hfound, htrack] at hfoundTrack
        contradiction
    | none =>
        cases hbottom : bottomValue shape.bottom p with
        | some found =>
            have hfound : found = role := by
              simpa [roleAt, horigin, htop, hbottom] using hrole
            simpa [hfound] using hbottom
        | none =>
            cases htail : tailValue shape.tail p with
            | none => simp [roleAt, horigin, htop, hbottom, htail] at hrole
            | some found =>
                have hfound : found = role := by
                  simpa [roleAt, horigin, htop, hbottom, htail] using hrole
                have hfoundTrack := tailValue_roleTrack htail
                rw [hfound, htrack] at hfoundTrack
                contradiction

theorem tailValue_eq_some_of_roleAt {shape : Shape}
    {p : Geometry.Position 2} {role : Role} (htrack : role.track = .tail)
    (hrole : roleAt shape p = some role) :
    tailValue shape.tail p = some role := by
  by_cases horigin : p = Geometry.Position.origin
  · subst p
    have hseed : role = .seed := by simpa [roleAt] using hrole.symm
    subst role
    contradiction
  · cases htop : topValue shape.top p with
    | some found =>
        have hfound : found = role := by
          simpa [roleAt, horigin, htop] using hrole
        have hfoundTrack := topValue_roleTrack htop
        rw [hfound, htrack] at hfoundTrack
        contradiction
    | none =>
        cases hbottom : bottomValue shape.bottom p with
        | some found =>
            have hfound : found = role := by
              simpa [roleAt, horigin, htop, hbottom] using hrole
            have hfoundTrack := bottomValue_roleTrack hbottom
            rw [hfound, htrack] at hfoundTrack
            contradiction
        | none =>
            simpa [roleAt, horigin, htop, hbottom] using hrole

/-! ## Coordinate inversion for visual tracks

The following lemmas expose the finite semantic content of reading a role
from a diagram.  Later frontier proofs use these statements instead of
performing a Cartesian-product case split over the whole shape. -/

theorem topArm0_position {branch : Branch} {p : Geometry.Position 2}
    (hvalue : topValue branch p = some .topArm0) : p = point 0 1 := by
  cases branch <;> simp only [topValue, topArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem topArm1_position {branch : Branch} {p : Geometry.Position 2}
    (hvalue : topValue branch p = some .topArm1) : p = point 0 2 := by
  cases branch <;> simp only [topValue, topArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem topArmTurn_position {branch : Branch} {p : Geometry.Position 2}
    (hvalue : topValue branch p = some .topArmTurn) : p = point 0 3 := by
  cases branch <;> simp only [topValue, topArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem topArmRepeat_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : topValue branch p = some .topArmRepeat) :
    ∃ n, (branch = .open n ∨ branch = .turn n ∨ branch = .mid n ∨
      branch = .tip n) ∧ p 1 = 3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ) := by
  cases branch <;> simp only [topValue, topArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem topFingerTurn_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : topValue branch p = some .topFingerTurn) :
    ∃ n, (branch = .turn n ∨ branch = .mid n ∨ branch = .tip n) ∧
      p = point (n + 1) 3 := by
  cases branch <;> simp only [topValue, topArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem topFingerMid_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : topValue branch p = some .topFingerMid) :
    ∃ n, (branch = .mid n ∨ branch = .tip n) ∧
      p = point (n + 1) 2 := by
  cases branch <;> simp only [topValue, topArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem topValue_eq_topFingerTip_iff (branch : Branch)
    (p : Geometry.Position 2) :
    topValue branch p = some .topFingerTip ↔
      ∃ n, branch = .tip n ∧ p = point (n + 1) 1 := by
  constructor
  · intro hvalue
    cases branch <;> simp only [topValue, topArmValue] at hvalue
    all_goals repeat' first | split at hvalue
    all_goals simp_all
  · rintro ⟨n, rfl, rfl⟩
    simp [topValue]

theorem bottomArm0_position {branch : Branch} {p : Geometry.Position 2}
    (hvalue : bottomValue branch p = some .bottomArm0) :
    p = point 0 (-1) := by
  cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem bottomArm1_position {branch : Branch} {p : Geometry.Position 2}
    (hvalue : bottomValue branch p = some .bottomArm1) :
    p = point 0 (-2) := by
  cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem bottomArmTurn_position {branch : Branch} {p : Geometry.Position 2}
    (hvalue : bottomValue branch p = some .bottomArmTurn) :
    p = point 0 (-3) := by
  cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem bottomArmRepeat_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : bottomValue branch p = some .bottomArmRepeat) :
    ∃ n, (branch = .open n ∨ branch = .turn n ∨ branch = .mid n ∨
      branch = .tip n) ∧ p 1 = -3 ∧ 1 ≤ p 0 ∧ p 0 ≤ (n : ℤ) := by
  cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem bottomFingerTurn_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : bottomValue branch p = some .bottomFingerTurn) :
    ∃ n, (branch = .turn n ∨ branch = .mid n ∨ branch = .tip n) ∧
      p = point (n + 1) (-3) := by
  cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem bottomFingerMid_support {branch : Branch} {p : Geometry.Position 2}
    (hvalue : bottomValue branch p = some .bottomFingerMid) :
    ∃ n, (branch = .mid n ∨ branch = .tip n) ∧
      p = point (n + 1) (-2) := by
  cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem bottomValue_eq_bottomFingerTip_iff (branch : Branch)
    (p : Geometry.Position 2) :
    bottomValue branch p = some .bottomFingerTip ↔
      ∃ n, branch = .tip n ∧ p = point (n + 1) (-1) := by
  constructor
  · intro hvalue
    cases branch <;> simp only [bottomValue, bottomArmValue] at hvalue
    all_goals repeat' first | split at hvalue
    all_goals simp_all
  · rintro ⟨n, rfl, rfl⟩
    simp [bottomValue]

theorem keystone_tailSupport {tail : TailStage}
    {p : Geometry.Position 2}
    (hvalue : tailValue tail p = some .keystone) :
    ∃ n, (tail = .key n ∨ tail = .pole n ∨ tail = .flag n) ∧
      p = point (n + 1) 0 := by
  cases tail <;> simp only [tailValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

theorem flagpole_tailSupport {tail : TailStage}
    {p : Geometry.Position 2}
    (hvalue : tailValue tail p = some .flagpole) :
    ∃ n, (tail = .pole n ∨ tail = .flag n) ∧
      p = point (n + 2) 0 := by
  cases tail <;> simp only [tailValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

/-- The terminal flag role occurs only in the final tail phase, one cell east
of the flagpole.  Stating this inversion explicitly keeps later proofs from
recovering a coordinate fact by visually reading Figure 4. -/
theorem flag_tailSupport {tail : TailStage}
    {p : Geometry.Position 2}
    (hvalue : tailValue tail p = some .flag) :
    ∃ n, tail = .flag n ∧ p = point (n + 3) 0 := by
  cases tail <;> simp only [tailValue] at hvalue
  all_goals repeat' first | split at hvalue
  all_goals simp_all

/-- Vacuity of the combined role map projects to the upper track.  This is
the negative counterpart of `roleAt_eq_some_of_topValue`: a diagram cell
cannot be visually empty while an upper-track tile occupies it. -/
theorem topValue_eq_none_of_roleAt_eq_none {shape : Shape}
    {p : Geometry.Position 2} (hrole : roleAt shape p = none) :
    topValue shape.top p = none := by
  cases htop : topValue shape.top p with
  | none => rfl
  | some role =>
      have hvisible := roleAt_eq_some_of_topValue htop
      rw [hrole] at hvisible
      contradiction

/-- Vacuity of the combined role map projects to the lower track. -/
theorem bottomValue_eq_none_of_roleAt_eq_none {shape : Shape}
    {p : Geometry.Position 2} (hrole : roleAt shape p = none) :
    bottomValue shape.bottom p = none := by
  cases hbottom : bottomValue shape.bottom p with
  | none => rfl
  | some role =>
      have hvisible := roleAt_eq_some_of_bottomValue hbottom
      rw [hrole] at hvisible
      contradiction

/-- Vacuity of the combined role map projects to the tail track. -/
theorem tailValue_eq_none_of_roleAt_eq_none {shape : Shape}
    {p : Geometry.Position 2} (hrole : roleAt shape p = none) :
    tailValue shape.tail p = none := by
  cases htail : tailValue shape.tail p with
  | none => rfl
  | some role =>
      have hvisible := roleAt_eq_some_of_tailValue htail
      rw [hrole] at hvisible
      contradiction

/-- The distinguished seed role occurs at exactly the lattice origin.  This
is the coordinate meaning of the seed marker in the schematic figure. -/
@[simp]
theorem roleAt_eq_seed_iff {shape : Shape} {p : Geometry.Position 2} :
    roleAt shape p = some .seed ↔ p = Geometry.Position.origin := by
  constructor
  · intro hseed
    by_contra horigin
    rw [roleAt, if_neg horigin] at hseed
    cases htop : topValue shape.top p with
    | some role =>
        have hrole : role = .seed := by simpa [htop] using hseed
        have htrack := topValue_roleTrack htop
        subst role
        contradiction
    | none =>
        rw [htop] at hseed
        cases hbottom : bottomValue shape.bottom p with
        | some role =>
            have hrole : role = .seed := by simpa [hbottom] using hseed
            have htrack := bottomValue_roleTrack hbottom
            subst role
            contradiction
        | none =>
            rw [hbottom] at hseed
            cases htail : tailValue shape.tail p with
            | none => simp [htail] at hseed
            | some role =>
                have hrole : role = .seed := by simpa [htail] using hseed
                have htrack := tailValue_roleTrack htail
                subst role
                contradiction
  · rintro rfl
    simp [roleAt]

private theorem roleAt_eq_none_above (top bottom : Branch)
    (tail : TailStage) (p : Geometry.Position 2) (hy : 0 < p 1)
    (htop : topValue top p = none) :
    roleAt ⟨top, bottom, tail⟩ p = none := by
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have hbottom := bottomValue_eq_none_of_nonnegative bottom p (by omega)
  have htail := tailValue_eq_none_of_second_ne_zero tail p (by omega)
  simp [roleAt, horigin, htop, hbottom, htail]

private theorem roleAt_eq_none_below (top bottom : Branch)
    (tail : TailStage) (p : Geometry.Position 2) (hy : p 1 < 0)
    (hbottom : bottomValue bottom p = none) :
    roleAt ⟨top, bottom, tail⟩ p = none := by
  have horigin : p ≠ Geometry.Position.origin := by
    intro hp
    have hcoord := congrFun hp 1
    simp at hcoord
    omega
  have htop := topValue_eq_none_of_nonpositive top p (by omega)
  have htail := tailValue_eq_none_of_second_ne_zero tail p (by omega)
  simp [roleAt, horigin, htop, hbottom, htail]

/-- The source cell advertised by every control transition is genuinely
vacant in the preceding role map.  This is the formal no-overlap fact hidden
by the separated tracks in Figure 4. -/
theorem Next.roleAt_before_target_eq_none {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) : roleAt before p = none := by
  cases hnext with
  | topStem0 bottom tail =>
      exact roleAt_eq_none_above .start bottom tail (point 0 1) (by simp)
        (by simp [topValue])
  | topStem1 bottom tail =>
      exact roleAt_eq_none_above .stem0 bottom tail (point 0 2) (by simp)
        (by simp [topValue])
  | topOpen bottom tail =>
      exact roleAt_eq_none_above .stem1 bottom tail (point 0 3) (by simp)
        (by simp [topValue])
  | topRepeat n bottom tail =>
      apply roleAt_eq_none_above (.open n) bottom tail (point (n + 1) 3)
        (by simp)
      simp [topValue, topArmValue]
      omega
  | topTurn n bottom tail =>
      apply roleAt_eq_none_above (.open n) bottom tail (point (n + 1) 3)
        (by simp)
      simp [topValue, topArmValue]
      omega
  | topMid n bottom tail =>
      apply roleAt_eq_none_above (.turn n) bottom tail (point (n + 1) 2)
        (by simp)
      simp [topValue, topArmValue]
      omega
  | topTip n bottom tail =>
      apply roleAt_eq_none_above (.mid n) bottom tail (point (n + 1) 1)
        (by simp)
      simp [topValue, topArmValue]
      omega
  | bottomStem0 top tail =>
      exact roleAt_eq_none_below top .start tail (point 0 (-1)) (by simp)
        (by simp [bottomValue])
  | bottomStem1 top tail =>
      exact roleAt_eq_none_below top .stem0 tail (point 0 (-2)) (by simp)
        (by simp [bottomValue])
  | bottomOpen top tail =>
      exact roleAt_eq_none_below top .stem1 tail (point 0 (-3)) (by simp)
        (by simp [bottomValue])
  | bottomRepeat n top tail =>
      apply roleAt_eq_none_below top (.open n) tail (point (n + 1) (-3))
        (by simp)
      simp [bottomValue, bottomArmValue]
      omega
  | bottomTurn n top tail =>
      apply roleAt_eq_none_below top (.open n) tail (point (n + 1) (-3))
        (by simp)
      simp [bottomValue, bottomArmValue]
      omega
  | bottomMid n top tail =>
      apply roleAt_eq_none_below top (.turn n) tail (point (n + 1) (-2))
        (by simp)
      simp [bottomValue, bottomArmValue]
      omega
  | bottomTip n top tail =>
      apply roleAt_eq_none_below top (.mid n) tail (point (n + 1) (-1))
        (by simp)
      simp [bottomValue, bottomArmValue]
      omega
  | key n =>
      have horigin : point (n + 1) 0 ≠ Geometry.Position.origin := by
        simp <;> omega
      have htop := topValue_eq_none_of_nonpositive (.tip n) (point (n + 1) 0) (by simp)
      have hbottom := bottomValue_eq_none_of_nonnegative (.tip n) (point (n + 1) 0) (by simp)
      simp [roleAt, horigin, htop, hbottom, tailValue]
  | pole n =>
      have horigin : point (n + 2) 0 ≠ Geometry.Position.origin := by
        simp <;> omega
      have htop := topValue_eq_none_of_nonpositive (.tip n) (point (n + 2) 0) (by simp)
      have hbottom := bottomValue_eq_none_of_nonnegative (.tip n) (point (n + 2) 0) (by simp)
      have htail : tailValue (.key n) (point (n + 2) 0) = none := by
        simp [tailValue] <;> omega
      simp [roleAt, horigin, htop, hbottom, htail]
  | flag n =>
      have horigin : point (n + 3) 0 ≠ Geometry.Position.origin := by
        simp <;> omega
      have htop := topValue_eq_none_of_nonpositive (.tip n) (point (n + 3) 0) (by simp)
      have hbottom := bottomValue_eq_none_of_nonnegative (.tip n) (point (n + 3) 0) (by simp)
      have htail : tailValue (.pole n) (point (n + 3) 0) = none := by
        simp [tailValue] <;> omega
      simp [roleAt, horigin, htop, hbottom, htail]

theorem Next.shapeAssembly_before_vacant {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) :
    Configuration.Vacant (shapeAssembly before) p := by
  unfold Configuration.Vacant shapeAssembly
  rw [hnext.roleAt_before_target_eq_none]
  rfl

private theorem roleAt_top_place (top top' bottom : Branch)
    (tail : TailStage) (p : Geometry.Position 2) (role : Role)
    (hp : p ≠ Geometry.Position.origin)
    (htop : topValue top' = Configuration.place (topValue top) p role) :
    roleAt ⟨top', bottom, tail⟩ =
      Configuration.place (roleAt ⟨top, bottom, tail⟩) p role := by
  funext q
  by_cases hqp : q = p
  · subst q
    have hvalue := congrFun htop p
    simp [Configuration.place] at hvalue
    simp [roleAt, hp, hvalue, Configuration.place]
  · have hvalue := congrFun htop q
    rw [Configuration.place_of_ne _ _ hqp] at hvalue
    simp [roleAt, Configuration.place, hqp, hvalue]

private theorem roleAt_bottom_place (top bottom bottom' : Branch)
    (tail : TailStage) (p : Geometry.Position 2) (role : Role)
    (hp : p ≠ Geometry.Position.origin)
    (htop : topValue top p = none)
    (hbottom : bottomValue bottom' =
      Configuration.place (bottomValue bottom) p role) :
    roleAt ⟨top, bottom', tail⟩ =
      Configuration.place (roleAt ⟨top, bottom, tail⟩) p role := by
  funext q
  by_cases hqp : q = p
  · subst q
    have hvalue := congrFun hbottom p
    simp [Configuration.place] at hvalue
    simp [roleAt, hp, htop, hvalue, Configuration.place]
  · have hvalue := congrFun hbottom q
    rw [Configuration.place_of_ne _ _ hqp] at hvalue
    simp [roleAt, Configuration.place, hqp, hvalue]

private theorem roleAt_tail_place (top bottom : Branch)
    (tail tail' : TailStage) (p : Geometry.Position 2) (role : Role)
    (hp : p ≠ Geometry.Position.origin)
    (htop : topValue top p = none)
    (hbottom : bottomValue bottom p = none)
    (htail : tailValue tail' = Configuration.place (tailValue tail) p role) :
    roleAt ⟨top, bottom, tail'⟩ =
      Configuration.place (roleAt ⟨top, bottom, tail⟩) p role := by
  funext q
  by_cases hqp : q = p
  · subst q
    have hvalue := congrFun htail p
    simp [Configuration.place] at hvalue
    simp [roleAt, hp, htop, hbottom, hvalue, Configuration.place]
  · have hvalue := congrFun htail q
    rw [Configuration.place_of_ne _ _ hqp] at hvalue
    simp [roleAt, Configuration.place, hqp, hvalue]

/-- Every abstract transition changes the role map at exactly its labeled
cell. -/
theorem Next.roleAt_place {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) :
    roleAt after = Configuration.place (roleAt before) p role := by
  cases hnext with
  | topStem0 bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) topValue_start_stem0
  | topStem1 bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) topValue_stem0_stem1
  | topOpen bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) topValue_stem1_open
  | topRepeat n bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) (topValue_open_repeat n)
  | topTurn n bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) (topValue_open_turn n)
  | topMid n bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) (topValue_turn_mid n)
  | topTip n bottom tail =>
      exact roleAt_top_place _ _ _ _ _ _ (by simp) (topValue_mid_tip n)
  | bottomStem0 top tail =>
      exact roleAt_bottom_place top .start .stem0 tail (point 0 (-1))
        .bottomArm0 (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        bottomValue_start_stem0
  | bottomStem1 top tail =>
      exact roleAt_bottom_place top .stem0 .stem1 tail (point 0 (-2))
        .bottomArm1 (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        bottomValue_stem0_stem1
  | bottomOpen top tail =>
      exact roleAt_bottom_place top .stem1 (.open 0) tail (point 0 (-3))
        .bottomArmTurn (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        bottomValue_stem1_open
  | bottomRepeat n top tail =>
      exact roleAt_bottom_place top (.open n) (.open (n + 1)) tail
        (point (n + 1) (-3)) .bottomArmRepeat (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        (bottomValue_open_repeat n)
  | bottomTurn n top tail =>
      exact roleAt_bottom_place top (.open n) (.turn n) tail
        (point (n + 1) (-3)) .bottomFingerTurn (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        (bottomValue_open_turn n)
  | bottomMid n top tail =>
      exact roleAt_bottom_place top (.turn n) (.mid n) tail
        (point (n + 1) (-2)) .bottomFingerMid (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        (bottomValue_turn_mid n)
  | bottomTip n top tail =>
      exact roleAt_bottom_place top (.mid n) (.tip n) tail
        (point (n + 1) (-1)) .bottomFingerTip (by simp)
        (topValue_eq_none_of_nonpositive top _ (by simp))
        (bottomValue_mid_tip n)
  | key n =>
      exact roleAt_tail_place (.tip n) (.tip n) .absent (.key n)
        (point (n + 1) 0) .keystone (by simp; omega)
        (topValue_eq_none_of_nonpositive (.tip n) _ (by simp))
        (bottomValue_eq_none_of_nonnegative (.tip n) _ (by simp))
        (tailValue_absent_key n)
  | pole n =>
      exact roleAt_tail_place (.tip n) (.tip n) (.key n) (.pole n)
        (point (n + 2) 0) .flagpole (by simp; omega)
        (topValue_eq_none_of_nonpositive (.tip n) _ (by simp))
        (bottomValue_eq_none_of_nonnegative (.tip n) _ (by simp))
        (tailValue_key_pole n)
  | flag n =>
      exact roleAt_tail_place (.tip n) (.tip n) (.pole n) (.flag n)
        (point (n + 3) 0) .flag (by simp; omega)
        (topValue_eq_none_of_nonpositive (.tip n) _ (by simp))
        (bottomValue_eq_none_of_nonnegative (.tip n) _ (by simp))
        (tailValue_pole_flag n)

/-- Mapping roles to their literal tile records turns the preceding role-map
equation into the exact raw-assembly update equation. -/
theorem Next.shapeAssembly_place {before after : Shape}
    {p : Geometry.Position 2} {role : Role}
    (hnext : Next before p role after) :
    shapeAssembly after = (shapeAssembly before).place p (tile role) := by
  funext q
  have hroles := congrFun hnext.roleAt_place q
  by_cases hqp : q = p
  · subst q
    have hroleAfter : roleAt after p = some role := by
      rw [hnext.roleAt_place]
      exact Configuration.place_same _ _ _
    simp [shapeAssembly, hroleAfter, Configuration.place]
  · rw [Configuration.place_of_ne _ _ hqp] at hroles
    simp [shapeAssembly, Configuration.place, hqp, hroles]

/-- Reading a tile through an included Figure-4 subassembly preserves its
role name.  The conclusion is stronger than mere support inclusion because
the literal eighteen-row table is injective.  This lemma is the semantic
replacement for identifying a drawn tile by its color or glyph. -/
theorem roleAt_eq_of_shapeAssembly_subconfiguration
    {small large : Shape} {q : Geometry.Position 2} {role : Role}
    (hsub : Configuration.IsSubconfiguration
      (shapeAssembly small) (shapeAssembly large))
    (hq : q ∈ (shapeAssembly small).support)
    (hlarge : roleAt large q = some role) :
    roleAt small q = some role := by
  change (roleAt small q).map tile ≠ none at hq
  cases hsmall : roleAt small q with
  | none => simp [hsmall] at hq
  | some found =>
      have hsmallTile : shapeAssembly small q = some (tile found) := by
        simp [shapeAssembly, hsmall]
      have hlargeTile := hsub q (tile found) hsmallTile
      have hlargeExpected : shapeAssembly large q = some (tile role) := by
        simp [shapeAssembly, hlarge]
      rw [hlargeExpected] at hlargeTile
      have hfound : found = role :=
        tile_injective (Option.some.inj hlargeTile.symm)
      simpa [hfound] using hsmall

end T18
end Witness
end Tile
