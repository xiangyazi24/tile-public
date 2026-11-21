/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.UnderpassRailSchedule

/-!
# Exact input-port inversion for the underpass rail

Every owned underpass role has one typed input key.  This module inverts those
keys by both direction and glue and proves soundness against the complete
standalone physical tile set.  Output keys are deliberately not inverted:
several of them are shared by the first and rejoin roles, and the external
entry and exit keys belong to the eventual composed platform boundary.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

/-! ## 1. Typed input keys -/

/-- Direction on which a role consumes its typed predecessor seam. -/
def underpassRailInputDirection : UnderpassRailRole → Geometry.Direction 3
  | .head _ | .rejoin _ | .stop _ => finalDown
  | .first _ | .flat _ _ => finalEast
  | .dip _ stage => underpassRailDipInputDirection stage

/-- Typed predecessor seam consumed by a role. -/
def underpassRailInputGlue : UnderpassRailRole → UnderpassRailGlue
  | .head kind => .entry kind
  | .first kind => .firstIn kind
  | .flat kind stage => .flatIn kind stage
  | .dip kind stage => .dipIn kind stage
  | .rejoin kind => .rejoinIn kind
  | .stop kind => .stopIn kind

/-- Partial inverse of the physical face table on typed input keys. -/
def underpassRailRoleOfInput (direction : Geometry.Direction 3) :
    UnderpassRailGlue → Option UnderpassRailRole
  | .entry kind => if direction = finalDown then some (.head kind) else none
  | .firstIn kind =>
      if direction = finalEast then some (.first kind) else none
  | .flatIn kind stage =>
      if direction = finalEast then some (.flat kind stage) else none
  | .dipIn kind stage =>
      if direction = underpassRailDipInputDirection stage then
        some (.dip kind stage)
      else none
  | .rejoinIn kind =>
      if direction = finalDown then some (.rejoin kind) else none
  | .stopIn kind =>
      if direction = finalDown then some (.stop kind) else none
  | .exit _ => none

/-! ## 2. Completeness and soundness -/

/-- Every physical rail tile exposes its declared typed input key. -/
theorem underpassRailTile_input (role : UnderpassRailRole) :
    underpassRailTile role (underpassRailInputDirection role) =
      some (underpassRailInputGlue role) := by
  cases role with
  | head kind | first kind | rejoin kind | stop kind =>
      simp [underpassRailTile, underpassRailInputDirection,
        underpassRailInputGlue, underpassRailTwoPorts,
        underpassRailThreePorts, finalEast, finalDown]
  | flat kind stage =>
      by_cases last : stage.1 = 16 <;>
        simp [underpassRailTile, underpassRailInputDirection,
          underpassRailInputGlue, underpassRailTwoPorts, last, finalEast]
  | dip kind stage =>
      cases stage <;>
        simp [underpassRailTile, underpassRailInputDirection,
          underpassRailInputGlue, underpassRailTwoPorts,
          underpassRailDipInputDirection,
          finalEast, finalUp]

/-- Looking up a role's own input key returns that role. -/
theorem underpassRailRoleOfInput_self (role : UnderpassRailRole) :
    underpassRailRoleOfInput (underpassRailInputDirection role)
      (underpassRailInputGlue role) = some role := by
  cases role with
  | head kind | first kind | flat kind stage | rejoin kind | stop kind =>
      simp [underpassRailRoleOfInput, underpassRailInputDirection,
        underpassRailInputGlue]
  | dip kind stage =>
      simp [underpassRailRoleOfInput, underpassRailInputDirection,
        underpassRailInputGlue]

/-- At a key exposed by a physical role, the inverse either names that same
role or deliberately declines because the key is an output boundary. -/
theorem underpassRailRoleOfInput_of_face
    {role : UnderpassRailRole} {direction : Geometry.Direction 3}
    {glue : UnderpassRailGlue}
    (face : underpassRailTile role direction = some glue) :
    underpassRailRoleOfInput direction glue = some role ∨
      underpassRailRoleOfInput direction glue = none := by
  cases role
  all_goals try cases_type FinalRailDipStage
  all_goals try by_cases (‹Fin 17›).1 = 16
  all_goals
    simp only [underpassRailTile, underpassRailTwoPorts,
      underpassRailThreePorts] at face
  all_goals split_ifs at face
  all_goals try (simp only [underpassRailTwoPorts] at face)
  all_goals try split_ifs at face
  all_goals have glue_eq := Option.some.inj face
  all_goals subst glue
  all_goals
    simp_all [underpassRailRoleOfInput, underpassRailFlatOutput,
      underpassRailDipInputDirection, underpassRailDipOutputDirection,
      underpassRailDipOutput, finalEast, finalWest, finalUp, finalDown]
  all_goals try
    (have next : (‹Fin 17›).1 + 1 < 17 := by omega
     simp [next])

/-- Soundness over the complete standalone role carrier: if an input lookup
names `expected`, every physical role carrying that key is `expected`. -/
theorem underpassRailRoleOfInput_sound
    {direction : Geometry.Direction 3} {glue : UnderpassRailGlue}
    {role expected : UnderpassRailRole}
    (lookup : underpassRailRoleOfInput direction glue = some expected)
    (face : underpassRailTile role direction = some glue) :
    role = expected := by
  rcases underpassRailRoleOfInput_of_face face with named | declined
  · rw [named] at lookup
    exact Option.some.inj lookup
  · rw [declined] at lookup
    exact absurd lookup nofun

/-- Exact singleton fiber of any successfully inverted input key. -/
theorem underpassRail_input_fiber_iff
    {direction : Geometry.Direction 3} {glue : UnderpassRailGlue}
    {expected role : UnderpassRailRole}
    (lookup : underpassRailRoleOfInput direction glue = some expected) :
    underpassRailTile role direction = some glue ↔ role = expected := by
  constructor
  · exact underpassRailRoleOfInput_sound lookup
  · intro role_eq
    subst role
    cases glue
    all_goals try cases_type FinalRailDipStage
    all_goals simp only [underpassRailRoleOfInput] at lookup
    all_goals try split_ifs at lookup
    all_goals try cases lookup
    all_goals try
      (by_cases last : (‹Fin 17›).1 = 16 <;>
        simp [underpassRailTile, last, underpassRailTwoPorts, finalEast])
    all_goals
      simp_all [underpassRailTile, underpassRailTwoPorts,
        underpassRailThreePorts, underpassRailDipInputDirection,
        finalEast, finalDown]

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
