/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReceiptDetour
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReturnInventory

/-!
# Fixed inventory for the sentinel-safe underpass rail

The rail repeats a twenty-four-edge geometric block, but its physical carrier
is fixed and independent of the counter width.  The initial phase-one tile is
distinguished from later rejoins by its incoming glue.  Both expose the same
westward continuation and upward stop choices; occupancy of the ordinary
selectors or endpoint blocker decides the branch at temperature one.

This module proves the standalone face table and physical decoding.  The
complete platform later embeds these glues into its global carrier and must
reprove every incoming fiber over the full final tile set.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

open Tile.ATAM

/-! ## 1. Fresh finite carriers -/

/-- Glue identities of the standalone underpass rail. -/
inductive UnderpassRailGlue where
  | entry : ReturnKind → UnderpassRailGlue
  | firstIn : ReturnKind → UnderpassRailGlue
  | flatIn : ReturnKind → Fin 17 → UnderpassRailGlue
  | dipIn : ReturnKind → FinalRailDipStage → UnderpassRailGlue
  | rejoinIn : ReturnKind → UnderpassRailGlue
  | stopIn : ReturnKind → UnderpassRailGlue
  | exit : ReturnKind → UnderpassRailGlue
  deriving DecidableEq, Fintype, Repr

/-- The twenty-seven nominal rail roles for each return kind. -/
inductive UnderpassRailRole where
  | head : ReturnKind → UnderpassRailRole
  | first : ReturnKind → UnderpassRailRole
  | flat : ReturnKind → Fin 17 → UnderpassRailRole
  | dip : ReturnKind → FinalRailDipStage → UnderpassRailRole
  | rejoin : ReturnKind → UnderpassRailRole
  | stop : ReturnKind → UnderpassRailRole
  deriving DecidableEq, Fintype, Repr

/-- Every underpass glue has unit strength. -/
def underpassRailPhysics : GluePhysics UnderpassRailGlue where
  strength := fun _ => 1

/-- Return-kind projection from a rail glue. -/
def underpassRailGlueKind : UnderpassRailGlue → ReturnKind
  | .entry kind | .firstIn kind | .rejoinIn kind | .stopIn kind
  | .exit kind => kind
  | .flatIn kind _ | .dipIn kind _ => kind

/-- Return-kind projection from a rail role. -/
def underpassRailRoleKind : UnderpassRailRole → ReturnKind
  | .head kind | .first kind | .rejoin kind | .stop kind => kind
  | .flat kind _ | .dip kind _ => kind

/-! ## 2. Serial seam functions -/

/-- Glue published after a flat stage.  Stage sixteen turns downward into the
underpass; all earlier stages advance to the next flat cell. -/
def underpassRailFlatOutput (kind : ReturnKind) (stage : Fin 17) :
    UnderpassRailGlue :=
  if h : stage.1 + 1 < 17 then
    .flatIn kind ⟨stage.1 + 1, h⟩
  else
    .dipIn kind .s0

/-- Output glue of one dip stage. -/
def underpassRailDipOutput (kind : ReturnKind) : FinalRailDipStage →
    UnderpassRailGlue
  | .s0 => .dipIn kind .s1
  | .s1 => .dipIn kind .s2
  | .s2 => .dipIn kind .s3
  | .s3 => .dipIn kind .s4
  | .s4 => .dipIn kind .s5
  | .s5 => .rejoinIn kind

/-- Input direction of one dip stage. -/
def underpassRailDipInputDirection : FinalRailDipStage →
    Tile.Geometry.Direction 3
  | .s0 | .s1 => finalUp
  | .s2 | .s3 | .s4 => finalEast
  | .s5 => finalDown

/-- Output direction of one dip stage. -/
def underpassRailDipOutputDirection : FinalRailDipStage →
    Tile.Geometry.Direction 3
  | .s0 => finalDown
  | .s1 | .s2 | .s3 => finalWest
  | .s4 | .s5 => finalUp

/-! ## 3. Exact face table -/

/-- A rail tile with two named nonblank faces. -/
def underpassRailTwoPorts (firstDirection : Geometry.Direction 3)
    (firstGlue : UnderpassRailGlue) (secondDirection : Geometry.Direction 3)
    (secondGlue : UnderpassRailGlue) :
    TileType 3 (GluePort UnderpassRailGlue) := fun candidate =>
  if candidate = firstDirection then some firstGlue
  else if candidate = secondDirection then some secondGlue
  else none

/-- A rail tile with three named nonblank faces. -/
def underpassRailThreePorts (firstDirection : Geometry.Direction 3)
    (firstGlue : UnderpassRailGlue) (secondDirection : Geometry.Direction 3)
    (secondGlue : UnderpassRailGlue) (thirdDirection : Geometry.Direction 3)
    (thirdGlue : UnderpassRailGlue) :
    TileType 3 (GluePort UnderpassRailGlue) := fun candidate =>
  if candidate = firstDirection then some firstGlue
  else if candidate = secondDirection then some secondGlue
  else if candidate = thirdDirection then some thirdGlue
  else none

/-- Physical face function of a standalone underpass role. -/
def underpassRailTile :
    UnderpassRailRole → TileType 3 (GluePort UnderpassRailGlue)
  | .head kind => underpassRailTwoPorts finalDown (.entry kind)
      finalWest (.firstIn kind)
  | .first kind => underpassRailThreePorts finalEast (.firstIn kind)
      finalWest (.flatIn kind ⟨0, by omega⟩) finalUp (.stopIn kind)
  | .flat kind stage =>
      if h : stage.1 = 16 then
        underpassRailTwoPorts finalEast (.flatIn kind stage)
          finalDown (underpassRailFlatOutput kind stage)
      else
        underpassRailTwoPorts finalEast (.flatIn kind stage)
          finalWest (underpassRailFlatOutput kind stage)
  | .dip kind stage =>
      underpassRailTwoPorts (underpassRailDipInputDirection stage)
        (.dipIn kind stage) (underpassRailDipOutputDirection stage)
        (underpassRailDipOutput kind stage)
  | .rejoin kind => underpassRailThreePorts finalDown (.rejoinIn kind)
      finalWest (.flatIn kind ⟨0, by omega⟩) finalUp (.stopIn kind)
  | .stop kind => underpassRailTwoPorts finalDown (.stopIn kind)
      finalWest (.exit kind)

/-- Every nonblank face preserves the role's return kind. -/
theorem underpassRailTile_face_kind (role : UnderpassRailRole)
    (direction : Tile.Geometry.Direction 3) (glue : UnderpassRailGlue)
    (hface : underpassRailTile role direction = some glue) :
    underpassRailGlueKind glue = underpassRailRoleKind role := by
  cases role
  all_goals try cases_type FinalRailDipStage
  all_goals try by_cases (‹Fin 17›).1 = 16
  all_goals
    simp_all (config := { decide := true }) [underpassRailTile, underpassRailTwoPorts,
      underpassRailThreePorts, underpassRailFlatOutput,
      underpassRailDipInputDirection, underpassRailDipOutputDirection,
      underpassRailDipOutput, underpassRailGlueKind,
      underpassRailRoleKind]
  all_goals split_ifs at hface <;> simp_all (config := { decide := true })
  all_goals cases glue <;> simp_all (config := { decide := true }) [underpassRailGlueKind]
  all_goals split_ifs at hface <;> simp_all (config := { decide := true }) [Option.some.injEq]

/-- One underpass role carries a named glue on a named face. -/
def UnderpassRailFaceUse (role : UnderpassRailRole)
    (direction : Geometry.Direction 3) (glue : UnderpassRailGlue) : Prop :=
  underpassRailTile role direction = some glue

/-- Complete standalone positive-contact ledger. -/
def DeclaredUnderpassRailPositiveBond (left right : UnderpassRailRole)
    (direction : Geometry.Direction 3) : Prop :=
  ∃ glue, UnderpassRailFaceUse left direction glue ∧
    UnderpassRailFaceUse right direction.opposite glue

/-- Concrete strength is positive exactly when the opposite faces carry the
same named rail glue. -/
theorem underpassRail_positive_bond_iff_declared
    (left right : UnderpassRailRole) (direction : Geometry.Direction 3) :
    0 < bondStrength underpassRailPhysics.interactionLaw
        (underpassRailTile left) (underpassRailTile right) direction ↔
      DeclaredUnderpassRailPositiveBond left right direction := by
  change 0 < underpassRailPhysics.bond
      (underpassRailTile left direction)
      (underpassRailTile right direction.opposite) ↔ _
  rw [GluePhysics.bond_pos_iff]
  simp [DeclaredUnderpassRailPositiveBond, UnderpassRailFaceUse,
    underpassRailPhysics]

/-- A positive standalone rail bond preserves the return kind. -/
theorem underpassRail_positive_bond_kind_eq
    {left right : UnderpassRailRole}
    {direction : Tile.Geometry.Direction 3}
    (positive : 0 < bondStrength underpassRailPhysics.interactionLaw
      (underpassRailTile left) (underpassRailTile right) direction) :
    underpassRailRoleKind left = underpassRailRoleKind right := by
  rw [underpassRail_positive_bond_iff_declared] at positive
  rcases positive with ⟨glue, leftFace, rightFace⟩
  rw [← underpassRailTile_face_kind left direction glue leftFace,
    ← underpassRailTile_face_kind right direction.opposite glue rightFace]

/-- Roles of different kinds cannot form a positive standalone rail bond. -/
theorem no_underpassRail_positive_bond_of_kind_ne
    {left right : UnderpassRailRole}
    (different : underpassRailRoleKind left ≠ underpassRailRoleKind right)
    (direction : Tile.Geometry.Direction 3) :
    ¬ 0 < bondStrength underpassRailPhysics.interactionLaw
      (underpassRailTile left) (underpassRailTile right) direction :=
  fun positive => different (underpassRail_positive_bond_kind_eq positive)

/-! ## 4. Physical decoder -/

/-- Decode a rail role from its unique typed input face. -/
def decodeUnderpassRailTile
    (tile : TileType 3 (GluePort UnderpassRailGlue)) :
    Option UnderpassRailRole :=
  match tile finalDown with
  | some (.entry kind) => some (.head kind)
  | some (.dipIn kind .s5) => some (.dip kind .s5)
  | some (.rejoinIn kind) => some (.rejoin kind)
  | some (.stopIn kind) => some (.stop kind)
  | _ =>
    match tile finalEast with
    | some (.firstIn kind) => some (.first kind)
    | some (.flatIn kind stage) => some (.flat kind stage)
    | some (.dipIn kind .s2) => some (.dip kind .s2)
    | some (.dipIn kind .s3) => some (.dip kind .s3)
    | some (.dipIn kind .s4) => some (.dip kind .s4)
    | _ =>
      match tile finalUp with
      | some (.dipIn kind .s0) => some (.dip kind .s0)
      | some (.dipIn kind .s1) => some (.dip kind .s1)
      | _ => none

/-- Decoding the physical tile of a role recovers that role. -/
theorem decodeUnderpassRailTile_roleTile (role : UnderpassRailRole) :
    decodeUnderpassRailTile (underpassRailTile role) = some role := by
  cases role with
  | head kind | first kind | rejoin kind | stop kind =>
      simp [decodeUnderpassRailTile, underpassRailTile,
        underpassRailTwoPorts, underpassRailThreePorts,
        finalEast, finalWest, finalUp, finalDown]
  | flat kind stage =>
      by_cases last : stage.1 = 16
      · have stage_eq : stage = ⟨16, by omega⟩ := Fin.ext (by omega)
        rw [stage_eq]
        simp [decodeUnderpassRailTile, underpassRailTile,
          underpassRailTwoPorts, underpassRailFlatOutput,
          finalEast, finalDown]
      · simp [decodeUnderpassRailTile, underpassRailTile,
          underpassRailTwoPorts, last,
          finalEast, finalWest, finalDown]
  | dip kind stage =>
      cases stage <;>
        simp [decodeUnderpassRailTile, underpassRailTile,
          underpassRailTwoPorts,
          underpassRailDipInputDirection,
          underpassRailDipOutputDirection, underpassRailDipOutput,
          finalEast, finalWest, finalUp, finalDown]

/-- Distinct nominal rail roles have distinct physical face functions. -/
theorem underpassRailTile_injective : Function.Injective underpassRailTile := by
  intro left right equality
  have decoded := congrArg decodeUnderpassRailTile equality
  simpa [decodeUnderpassRailTile_roleTile] using decoded

/-- Standalone finite physical tile set of the underpass rail. -/
def underpassRailTileSet : Finset (TileType 3 (GluePort UnderpassRailGlue)) :=
  Finset.univ.image underpassRailTile

/-- Membership in the physical tile set has a nominal-role witness. -/
theorem mem_underpassRailTileSet_iff
    (tile : TileType 3 (GluePort UnderpassRailGlue)) :
    tile ∈ underpassRailTileSet ↔
      ∃ role : UnderpassRailRole, underpassRailTile role = tile := by
  simp [underpassRailTileSet]

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
