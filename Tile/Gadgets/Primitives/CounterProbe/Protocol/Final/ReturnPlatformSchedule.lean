/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReturnPlatformInventory
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReturnSchedule
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.ReturnBonds

/-!
# Exact owned schedule of the repaired return platform

This module aligns the fresh platform carrier with the three repaired routes:
the tail-safe receipt bridge, the sentinel-safe underpass rail, and the typed
endpoint return.  The schedule owns every route cell exactly once and stops at
the landing, leaving the next writer hub as an open typed boundary.

The three local words are kept separate before concatenation.  This exposes
the two composition seams—the receipt launcher into the rail head and the
selected rail stop into the first westward return cell—without relying on
`List.zip` truncation or on obsolete straight-rail roles.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

open Tile.ATAM

attribute [local simp] Geometry.Direction.opposite Geometry.AxisSign.opposite

/-! ## 1. Fresh role words -/

/-- Six unchanged inward roles before the private receipt bridge. -/
def returnPlatformReceiptInRoles (kind : ReturnKind) :
    List ReturnPlatformRole :=
  [.receiptIn kind .s0, .receiptIn kind .s1, .receiptIn kind .s2,
    .receiptIn kind .s3, .receiptIn kind .s4, .receiptIn kind .s5]

/-- Four fresh roles on the `up, east, east, down` bridge. -/
def returnPlatformReceiptBridgeRoles (kind : ReturnKind) :
    List ReturnPlatformRole :=
  [.bridge (.up kind), .bridge (.eastFirst kind),
    .bridge (.eastSecond kind), .bridge (.downTurn kind)]

/-- Recursive horizontal receipt word beginning at semantic phase `start`. -/
def returnPlatformReceiptTransitRolesFrom (kind : ReturnKind) (start : ℕ) :
    ℕ → List ReturnPlatformRole
  | 0 => []
  | count + 1 =>
      .receiptEast kind (finalReceiptTransitPhase start) ::
        returnPlatformReceiptTransitRolesFrom kind (start + 1) count

/-- Complete fresh platform word on the repaired receipt route. -/
def returnPlatformReceiptRoles (kind : ReturnKind) (width : ℕ) :
    List ReturnPlatformRole :=
  [.receiptStart kind, .receiptWest kind] ++
    returnPlatformReceiptInRoles kind ++
    returnPlatformReceiptBridgeRoles kind ++
    returnPlatformReceiptTransitRolesFrom kind 3 (20 * width) ++
    [.receiptTurn kind, .receiptExit kind .first,
      .receiptExit kind .second]

/-- The recursive horizontal word owns exactly the requested number of cells. -/
@[simp]
theorem length_returnPlatformReceiptTransitRolesFrom (kind : ReturnKind)
    (start count : ℕ) :
    (returnPlatformReceiptTransitRolesFrom kind start count).length = count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
      simp [returnPlatformReceiptTransitRolesFrom, ih]

/-- The repaired receipt has `20*width+15` fresh platform roles. -/
theorem length_returnPlatformReceiptRoles (kind : ReturnKind) (width : ℕ) :
    (returnPlatformReceiptRoles kind width).length = 20 * width + 15 := by
  simp [returnPlatformReceiptRoles, returnPlatformReceiptInRoles,
    returnPlatformReceiptBridgeRoles]

/-- Fresh platform roles on the underpass rail, in geometric order. -/
def returnPlatformRailRoles (kind : ReturnKind) (width : ℕ) :
    List ReturnPlatformRole :=
  (underpassRailRoles kind width).map ReturnPlatformRole.rail

/-- The underpass rail has `24*width+2` fresh platform roles. -/
theorem length_returnPlatformRailRoles (kind : ReturnKind) (width : ℕ) :
    (returnPlatformRailRoles kind width).length = 24 * width + 2 := by
  simp [returnPlatformRailRoles, length_underpassRailRoles]

/-- Thirteen owned platform roles from the selected stop through the landing. -/
def returnPlatformEndpointRoles (kind : ReturnKind) :
    List ReturnPlatformRole :=
  [.rail (.stop kind),
    .returnWest kind .first, .returnWest kind .second,
    .returnClimb kind .s0, .returnClimb kind .s1,
    .returnClimb kind .s2, .returnClimb kind .s3,
    .returnClimb kind .s4, .returnClimb kind .s5,
    .returnEast kind .s0, .returnEast kind .s1,
    .returnEast kind .s2, .landing kind]

/-- The endpoint return owns thirteen roles and excludes the open writer hub. -/
theorem length_returnPlatformEndpointRoles (kind : ReturnKind) :
    (returnPlatformEndpointRoles kind).length = 13 := by
  rfl

/-- Complete fresh role word of the repaired return platform. -/
def returnPlatformRoles (kind : ReturnKind) (width : ℕ) :
    List ReturnPlatformRole :=
  returnPlatformReceiptRoles kind width ++
    returnPlatformRailRoles kind width ++
    returnPlatformEndpointRoles kind

/-- The repaired platform owns exactly `44*width+30` roles. -/
theorem length_returnPlatformRoles (kind : ReturnKind) (width : ℕ) :
    (returnPlatformRoles kind width).length = 44 * width + 30 := by
  simp [returnPlatformRoles, length_returnPlatformReceiptRoles,
    length_returnPlatformRailRoles, length_returnPlatformEndpointRoles]
  omega

/-! ## 2. Exact cell--role schedules -/

/-- Owned geometric cell word of the repaired return platform. -/
def returnPlatformCells (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3) :=
  finalDetouredReceiptPath plane width ++
    finalDetouredRailPath plane width ++
    finalOwnedTypedReturnPath plane width

/-- The repaired platform owns exactly `44*width+30` cells. -/
theorem length_returnPlatformCells (plane : ℤ) (width : ℕ) :
    (returnPlatformCells plane width).length = 44 * width + 30 := by
  simp [returnPlatformCells, length_finalDetouredReceiptPath,
    length_finalDetouredRailPath, length_finalOwnedTypedReturnPath]
  omega

/-- The cell and role words have equal length before zipping. -/
theorem returnPlatformSchedule_length_exact (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    (returnPlatformCells plane width).length =
      (returnPlatformRoles kind width).length := by
  rw [length_returnPlatformCells, length_returnPlatformRoles]

/-- Exact owned cell--role schedule of the repaired return platform. -/
def returnPlatformSchedule (kind : ReturnKind) (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3 × ReturnPlatformRole) :=
  (returnPlatformCells plane width).zip
    (returnPlatformRoles kind width)

/-- Projecting scheduled cells recovers the complete owned geometric word. -/
theorem returnPlatformSchedule_cells (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    (returnPlatformSchedule kind plane width).map Prod.fst =
      returnPlatformCells plane width := by
  rw [returnPlatformSchedule, List.map_fst_zip]
  exact (returnPlatformSchedule_length_exact kind plane width).le

/-- Projecting scheduled roles recovers the complete fresh platform word. -/
theorem returnPlatformSchedule_roles (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    (returnPlatformSchedule kind plane width).map Prod.snd =
      returnPlatformRoles kind width := by
  rw [returnPlatformSchedule, List.map_snd_zip]
  exact (returnPlatformSchedule_length_exact kind plane width).ge

/-- The complete schedule has exactly `44*width+30` entries. -/
theorem length_returnPlatformSchedule (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    (returnPlatformSchedule kind plane width).length = 44 * width + 30 := by
  rw [returnPlatformSchedule, List.length_zip,
    length_returnPlatformCells, length_returnPlatformRoles]
  exact Nat.min_self _

/-! ## 3. Boundary normal forms -/

/-- The receipt ends directly below the first underpass-rail cell. -/
theorem detouredReceipt_last_adjacent_detouredRail_head
    (plane : ℤ) (width : ℕ) :
    Tile.Geometry.Adjacent
      (finalReceiptHeadCell plane width)
      (finalTypedRailCell plane width 0) := by
  exact finalReceiptHead_adjacent_rail_zero plane width

/-- The detoured rail endpoint is directly below the selected stop that begins
the owned endpoint return. -/
theorem detouredRail_last_adjacent_endpointStop
    (plane : ℤ) (width : ℕ) :
    Tile.Geometry.Adjacent
      (finalTypedRailCell plane width (finalTypedRailEndpoint width))
      (finalTypedRailTerminus plane width) := by
  rw [finalTypedRailTerminus, finalTypedRailStopCell_endpoint]
  refine ⟨finalUp, ?_⟩
  simp [finalTypedRailCell, finalRailHeadLane, finalTypedRailEndpoint]

/-! ## 4. Physical lifting into the composed carrier -/

/-- Two fresh platform roles form a positive directed physical bond. -/
def ReturnPlatformBonded (left right : ReturnPlatformRole)
    (direction : Geometry.Direction 3) : Prop :=
  0 < bondStrength returnPlatformPhysics.interactionLaw
    (returnPlatformTile left) (returnPlatformTile right) direction

private theorem returnPlatformBonded_of_faces
    {left right : ReturnPlatformRole}
    {direction : Geometry.Direction 3} {glue : ReturnPlatformGlue}
    (leftFace : returnPlatformTile left direction = some glue)
    (rightFace :
      returnPlatformTile right direction.opposite = some glue) :
    ReturnPlatformBonded left right direction := by
  rw [ReturnPlatformBonded, returnPlatform_positive_bond_iff_declared]
  exact ⟨glue, leftFace, rightFace⟩

/-- A receipt face survives whenever the composed tile agrees with the
facewise injection at that oriented face.  The explicit equality keeps the
patched launcher face outside this lemma. -/
theorem returnPlatformTile_face_of_receiptBridgeFace
    {origin : ReceiptBridgeOrigin} {role : ReturnPlatformRole}
    {direction : Geometry.Direction 3} {glue : ReceiptBridgeLabel}
    (preserved : returnPlatformTile role direction =
      liftReceiptBridgeTile origin direction)
    (face : receiptBridgeTile origin direction = some glue) :
    returnPlatformTile role direction = some (.inl glue) := by
  rw [preserved]
  simp [liftReceiptBridgeTile, liftReceiptBridgePort, face]

/-- Every positive bond between safe patched receipt origins survives the
facewise injection into the composed platform carrier. -/
theorem returnPlatformBonded_of_receiptBridgeBonded
    {leftOrigin rightOrigin : ReceiptBridgeOrigin}
    {leftRole rightRole : ReturnPlatformRole}
    {direction : Geometry.Direction 3}
    (leftPreserved : returnPlatformTile leftRole direction =
      liftReceiptBridgeTile leftOrigin direction)
    (rightPreserved : returnPlatformTile rightRole direction.opposite =
      liftReceiptBridgeTile rightOrigin direction.opposite)
    (bond : ReceiptBridgeBonded leftOrigin rightOrigin direction) :
    ReturnPlatformBonded leftRole rightRole direction := by
  rw [ReceiptBridgeBonded,
    receiptBridge_positive_bond_iff_declared] at bond
  rcases bond with ⟨glue, leftFace, rightFace⟩
  apply returnPlatformBonded_of_faces (glue := .inl glue)
  · exact returnPlatformTile_face_of_receiptBridgeFace
      leftPreserved leftFace
  · exact returnPlatformTile_face_of_receiptBridgeFace
      rightPreserved rightFace

/-- An underpass face survives whenever the composed tile agrees with the
facewise injection at that oriented face.  The explicit equality excludes the
patched west face of the selected stop. -/
theorem returnPlatformTile_face_of_underpassRailFace
    {role : UnderpassRailRole} {direction : Geometry.Direction 3}
    {glue : UnderpassRailGlue}
    (preserved : returnPlatformTile (.rail role) direction =
      liftUnderpassRailTile role direction)
    (face : underpassRailTile role direction = some glue) :
    returnPlatformTile (.rail role) direction = some (.inr glue) := by
  rw [preserved]
  simp [liftUnderpassRailTile, liftUnderpassRailPort, face]

/-- Every standalone underpass bond survives the platform injection. -/
theorem returnPlatformBonded_of_underpassRailBonded
    {left right : UnderpassRailRole}
    {direction : Geometry.Direction 3}
    (leftPreserved : returnPlatformTile (.rail left) direction =
      liftUnderpassRailTile left direction)
    (rightPreserved : returnPlatformTile (.rail right) direction.opposite =
      liftUnderpassRailTile right direction.opposite)
    (bond : UnderpassRailBonded left right direction) :
    ReturnPlatformBonded (.rail left) (.rail right) direction := by
  rw [UnderpassRailBonded,
    underpassRail_positive_bond_iff_declared] at bond
  rcases bond with ⟨glue, leftFace, rightFace⟩
  apply returnPlatformBonded_of_faces (glue := .inr glue)
  · exact returnPlatformTile_face_of_underpassRailFace
      leftPreserved leftFace
  · exact returnPlatformTile_face_of_underpassRailFace
      rightPreserved rightFace

/-- The patched receipt launcher bonds upward to the fresh underpass head. -/
theorem returnPlatform_receiptExitSecond_railHead_bond
    (kind : ReturnKind) :
    ReturnPlatformBonded (.receiptExit kind .second)
      (.rail (.head kind)) finalUp := by
  apply returnPlatformBonded_of_faces (glue := .inr (.entry kind)) <;>
    simp [returnPlatformTile, returnPlatformTwoPorts,
      liftUnderpassRailTile, liftUnderpassRailPort,
      underpassRailTile, underpassRailTwoPorts,
      finalDown, finalInward, finalUp]

/-- The selected underpass stop turns west into the typed endpoint return. -/
theorem returnPlatform_stop_returnWestFirst_bond (kind : ReturnKind) :
    ReturnPlatformBonded (.rail (.stop kind))
      (.returnWest kind .first) finalWest := by
  apply returnPlatformBonded_of_faces
      (glue := .inl (.inl (.returnWest kind .first))) <;>
    simp [returnPlatformTile, returnPlatformTwoPorts,
      liftReceiptBridgeTile, liftReceiptBridgePort,
      receiptBridgeTile, patchedReturnTile, liftReturnTile,
      liftReturnPort, returnTile, returnTwoPorts,
      finalDown, finalEast, finalWest]

/-- The owned underpass endpoint retains its upward stop input after the stop's
west face is patched for the endpoint return. -/
theorem returnPlatform_railEndpoint_stop_bond (kind : ReturnKind)
    (width : ℕ) :
    ReturnPlatformBonded
      (.rail (underpassRailEndpointRole kind width))
      (.rail (.stop kind)) finalUp := by
  cases width with
  | zero =>
      apply returnPlatformBonded_of_faces (glue := .inr (.stopIn kind)) <;>
        simp [underpassRailEndpointRole, returnPlatformTile,
          liftUnderpassRailTile, liftUnderpassRailPort,
          returnPlatformTwoPorts, underpassRailTile,
          underpassRailThreePorts, finalEast, finalWest, finalUp, finalDown]
  | succ width =>
      apply returnPlatformBonded_of_faces (glue := .inr (.stopIn kind)) <;>
        simp [underpassRailEndpointRole, returnPlatformTile,
          liftUnderpassRailTile, liftUnderpassRailPort,
          returnPlatformTwoPorts, underpassRailTile,
          underpassRailThreePorts, finalWest, finalUp, finalDown]

/-- Positive-bond successor relation used by the complete platform schedule. -/
def ReturnPlatformFollows (left right : ReturnPlatformRole) : Prop :=
  ∃ direction : Geometry.Direction 3,
    ReturnPlatformBonded left right direction

/-! ## 5. Local positive-bond chains -/

private theorem returnPlatformReceiptTransitRolesFrom_isChain
    (kind : ReturnKind) (start count : ℕ) :
    List.IsChain ReturnPlatformFollows
      (returnPlatformReceiptTransitRolesFrom kind start count) := by
  induction count generalizing start with
  | zero => simp [returnPlatformReceiptTransitRolesFrom]
  | succ count ih =>
      cases count with
      | zero =>
          exact List.IsChain.singleton _
      | succ count =>
          rw [returnPlatformReceiptTransitRolesFrom,
            returnPlatformReceiptTransitRolesFrom]
          apply List.IsChain.cons_cons
          · exact ⟨finalEast,
              returnPlatformBonded_of_receiptBridgeBonded rfl rfl
                (by
                  simpa [nextPhase20_finalReceiptTransitPhase] using
                    receiptBridge_transit_successor_bond kind
                      (finalReceiptTransitPhase start))⟩
          · have tailChain := ih (start + 1)
            rw [returnPlatformReceiptTransitRolesFrom] at tailChain
            have indexEq : start + 1 + 1 = start + 2 := by omega
            simpa only [indexEq] using tailChain

private theorem returnPlatformReceiptTransitRolesFrom_last
    (kind : ReturnKind) (start count : ℕ) :
    (returnPlatformReceiptTransitRolesFrom kind start (count + 1)).getLast? =
      some (.receiptEast kind
        (finalReceiptTransitPhase (start + count))) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
      rw [returnPlatformReceiptTransitRolesFrom]
      simpa [returnPlatformReceiptTransitRolesFrom, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using ih (start + 1)

private theorem returnPlatformRail_head_first_follows (kind : ReturnKind) :
    ReturnPlatformFollows (.rail (.head kind)) (.rail (.first kind)) :=
  ⟨finalWest, returnPlatformBonded_of_underpassRailBonded
    rfl rfl (underpassRail_head_first_bond kind)⟩

private theorem returnPlatformRail_first_flatZero_follows (kind : ReturnKind) :
    ReturnPlatformFollows (.rail (.first kind))
      (.rail (.flat kind ⟨0, by omega⟩)) :=
  ⟨finalWest, returnPlatformBonded_of_underpassRailBonded
    rfl rfl (underpassRail_first_flatZero_bond kind)⟩

private theorem returnPlatformRail_flat_successor_follows (kind : ReturnKind)
    (stage : Fin 16) :
    ReturnPlatformFollows
      (.rail (.flat kind ⟨stage.1, by omega⟩))
      (.rail (.flat kind ⟨stage.1 + 1, by omega⟩)) :=
  ⟨finalWest, returnPlatformBonded_of_underpassRailBonded
    rfl rfl (underpassRail_flat_successor_bond kind stage)⟩

private theorem returnPlatformRail_flatLast_dipZero_follows
    (kind : ReturnKind) :
    ReturnPlatformFollows (.rail (.flat kind ⟨16, by omega⟩))
      (.rail (.dip kind .s0)) :=
  ⟨finalDown, returnPlatformBonded_of_underpassRailBonded
    rfl rfl (underpassRail_flatLast_dipZero_bond kind)⟩

private theorem returnPlatformRail_dip0_dip1_follows (kind : ReturnKind) :
    ReturnPlatformFollows (.rail (.dip kind .s0))
      (.rail (.dip kind .s1)) :=
  ⟨finalDown, returnPlatformBonded_of_underpassRailBonded
    rfl rfl (underpassRail_dip_successor_bond kind).1⟩

private theorem returnPlatformRail_dip1_dip2_follows (kind : ReturnKind) :
    ReturnPlatformFollows (.rail (.dip kind .s1))
      (.rail (.dip kind .s2)) :=
  ⟨finalWest, returnPlatformBonded_of_underpassRailBonded
    rfl rfl (underpassRail_dip_successor_bond kind).2.1⟩

private theorem returnPlatformRail_dip2_dip3_follows (kind : ReturnKind) :
    ReturnPlatformFollows (.rail (.dip kind .s2))
      (.rail (.dip kind .s3)) :=
  ⟨finalWest, returnPlatformBonded_of_underpassRailBonded
    rfl rfl (underpassRail_dip_successor_bond kind).2.2.1⟩

private theorem returnPlatformRail_dip3_dip4_follows (kind : ReturnKind) :
    ReturnPlatformFollows (.rail (.dip kind .s3))
      (.rail (.dip kind .s4)) :=
  ⟨finalWest, returnPlatformBonded_of_underpassRailBonded
    rfl rfl (underpassRail_dip_successor_bond kind).2.2.2.1⟩

private theorem returnPlatformRail_dip4_dip5_follows (kind : ReturnKind) :
    ReturnPlatformFollows (.rail (.dip kind .s4))
      (.rail (.dip kind .s5)) :=
  ⟨finalUp, returnPlatformBonded_of_underpassRailBonded
    rfl rfl (underpassRail_dip_successor_bond kind).2.2.2.2⟩

private theorem returnPlatformRail_dipLast_rejoin_follows
    (kind : ReturnKind) :
    ReturnPlatformFollows (.rail (.dip kind .s5))
      (.rail (.rejoin kind)) :=
  ⟨finalUp, returnPlatformBonded_of_underpassRailBonded
    rfl rfl (underpassRail_dipLast_rejoin_bond kind)⟩

private theorem returnPlatformRail_rejoin_flatZero_follows
    (kind : ReturnKind) :
    ReturnPlatformFollows (.rail (.rejoin kind))
      (.rail (.flat kind ⟨0, by omega⟩)) :=
  ⟨finalWest, returnPlatformBonded_of_underpassRailBonded
    rfl rfl (underpassRail_rejoin_flatZero_bond kind)⟩

private theorem returnPlatformRailBlockRoles_isChain (kind : ReturnKind) :
    List.IsChain ReturnPlatformFollows
      ((underpassRailBlockRoles kind).map ReturnPlatformRole.rail) := by
  simp [underpassRailBlockRoles, underpassRailFlatRoles,
    underpassRailDipRoles]
  exact ⟨
    returnPlatformRail_flat_successor_follows kind ⟨0, by omega⟩,
    returnPlatformRail_flat_successor_follows kind ⟨1, by omega⟩,
    returnPlatformRail_flat_successor_follows kind ⟨2, by omega⟩,
    returnPlatformRail_flat_successor_follows kind ⟨3, by omega⟩,
    returnPlatformRail_flat_successor_follows kind ⟨4, by omega⟩,
    returnPlatformRail_flat_successor_follows kind ⟨5, by omega⟩,
    returnPlatformRail_flat_successor_follows kind ⟨6, by omega⟩,
    returnPlatformRail_flat_successor_follows kind ⟨7, by omega⟩,
    returnPlatformRail_flat_successor_follows kind ⟨8, by omega⟩,
    returnPlatformRail_flat_successor_follows kind ⟨9, by omega⟩,
    returnPlatformRail_flat_successor_follows kind ⟨10, by omega⟩,
    returnPlatformRail_flat_successor_follows kind ⟨11, by omega⟩,
    returnPlatformRail_flat_successor_follows kind ⟨12, by omega⟩,
    returnPlatformRail_flat_successor_follows kind ⟨13, by omega⟩,
    returnPlatformRail_flat_successor_follows kind ⟨14, by omega⟩,
    returnPlatformRail_flat_successor_follows kind ⟨15, by omega⟩,
    returnPlatformRail_flatLast_dipZero_follows kind,
    returnPlatformRail_dip0_dip1_follows kind,
    returnPlatformRail_dip1_dip2_follows kind,
    returnPlatformRail_dip2_dip3_follows kind,
    returnPlatformRail_dip3_dip4_follows kind,
    returnPlatformRail_dip4_dip5_follows kind,
    returnPlatformRail_dipLast_rejoin_follows kind⟩

private theorem returnPlatformRailBlocksRoles_isChain (kind : ReturnKind)
    (width : ℕ) :
    List.IsChain ReturnPlatformFollows
      ((underpassRailBlocksRoles kind width).map ReturnPlatformRole.rail) := by
  induction width with
  | zero => simp [underpassRailBlocksRoles]
  | succ width ih =>
      rw [underpassRailBlocksRoles, List.map_append]
      apply (returnPlatformRailBlockRoles_isChain kind).append ih
      intro lastRole lastMem firstRole firstMem
      cases width with
      | zero => simp [underpassRailBlocksRoles] at firstMem
      | succ width =>
          simp [underpassRailBlockRoles, underpassRailFlatRoles,
            underpassRailDipRoles, underpassRailBlocksRoles] at lastMem firstMem
          subst lastRole
          subst firstRole
          exact returnPlatformRail_rejoin_flatZero_follows kind

private theorem returnPlatformReceiptPrefix_isChain (kind : ReturnKind) :
    List.IsChain ReturnPlatformFollows
      ([.receiptStart kind, .receiptWest kind] ++
        returnPlatformReceiptInRoles kind ++
        returnPlatformReceiptBridgeRoles kind) := by
  simp [returnPlatformReceiptInRoles,
    returnPlatformReceiptBridgeRoles, ReturnPlatformFollows]
  exact ⟨
    ⟨finalWest, returnPlatformBonded_of_receiptBridgeBonded rfl rfl
      (receiptBridge_start_west_bond kind)⟩,
    ⟨finalInward, returnPlatformBonded_of_receiptBridgeBonded rfl rfl
      (receiptBridge_west_inZero_bond kind)⟩,
    ⟨finalInward, returnPlatformBonded_of_receiptBridgeBonded rfl rfl
      (receiptBridge_inward_successor_bonds kind).1⟩,
    ⟨finalInward, returnPlatformBonded_of_receiptBridgeBonded rfl rfl
      (receiptBridge_inward_successor_bonds kind).2.1⟩,
    ⟨finalInward, returnPlatformBonded_of_receiptBridgeBonded rfl rfl
      (receiptBridge_inward_successor_bonds kind).2.2.1⟩,
    ⟨finalInward, returnPlatformBonded_of_receiptBridgeBonded rfl rfl
      (receiptBridge_inward_successor_bonds kind).2.2.2.1⟩,
    ⟨finalInward, returnPlatformBonded_of_receiptBridgeBonded rfl rfl
      (receiptBridge_inward_successor_bonds kind).2.2.2.2⟩,
    ⟨finalUp, returnPlatformBonded_of_receiptBridgeBonded rfl rfl
      (receiptBridge_source_up_bond kind)⟩,
    ⟨finalEast, returnPlatformBonded_of_receiptBridgeBonded rfl rfl
      (receiptBridge_up_eastFirst_bond kind)⟩,
    ⟨finalEast, returnPlatformBonded_of_receiptBridgeBonded rfl rfl
      (receiptBridge_east_successor_bond kind)⟩,
    ⟨finalDown, returnPlatformBonded_of_receiptBridgeBonded rfl rfl
      (receiptBridge_eastSecond_downTurn_bond kind)⟩⟩

private theorem returnPlatformReceiptSuffix_isChain (kind : ReturnKind) :
    List.IsChain ReturnPlatformFollows
      ([.receiptTurn kind, .receiptExit kind .first,
        .receiptExit kind .second] : List ReturnPlatformRole) := by
  simp [ReturnPlatformFollows]
  exact ⟨
    ⟨finalOutward, returnPlatformBonded_of_receiptBridgeBonded rfl rfl
      (receiptBridge_turn_exitFirst_bond kind)⟩,
    ⟨finalOutward, returnPlatformBonded_of_receiptBridgeBonded rfl rfl
      (receiptBridge_exit_successor_bond kind)⟩⟩

/-- The complete repaired receipt role word is a positive-bond chain at every
width, including the zero-width immediate downward turn. -/
theorem returnPlatformReceiptRoles_isChain (kind : ReturnKind) (width : ℕ) :
    List.IsChain ReturnPlatformFollows
      (returnPlatformReceiptRoles kind width) := by
  cases width with
  | zero =>
      change List.IsChain ReturnPlatformFollows
        (([.receiptStart kind, .receiptWest kind] ++
            returnPlatformReceiptInRoles kind ++
            returnPlatformReceiptBridgeRoles kind) ++
          [.receiptTurn kind, .receiptExit kind .first,
            .receiptExit kind .second])
      apply (returnPlatformReceiptPrefix_isChain kind).append
        (returnPlatformReceiptSuffix_isChain kind)
      intro lastRole lastMem firstRole firstMem
      simp [returnPlatformReceiptInRoles,
        returnPlatformReceiptBridgeRoles] at lastMem firstMem
      subst lastRole
      subst firstRole
      exact ⟨finalDown,
        returnPlatformBonded_of_receiptBridgeBonded rfl rfl
          (receiptBridge_downTurn_turn_bond kind)⟩
  | succ width =>
      have countPositive : 20 * (width + 1) = (20 * width + 19) + 1 := by
        omega
      have transitChain :
          List.IsChain ReturnPlatformFollows
            (returnPlatformReceiptTransitRolesFrom kind 3
              (20 * (width + 1))) :=
        returnPlatformReceiptTransitRolesFrom_isChain kind 3 _
      have prefixTransit :
          List.IsChain ReturnPlatformFollows
            (([.receiptStart kind, .receiptWest kind] ++
                returnPlatformReceiptInRoles kind ++
                returnPlatformReceiptBridgeRoles kind) ++
              returnPlatformReceiptTransitRolesFrom kind 3
                (20 * (width + 1))) := by
        apply (returnPlatformReceiptPrefix_isChain kind).append transitChain
        intro lastRole lastMem firstRole firstMem
        simp [returnPlatformReceiptInRoles,
          returnPlatformReceiptBridgeRoles] at lastMem
        rw [countPositive,
          returnPlatformReceiptTransitRolesFrom] at firstMem
        subst lastRole
        have firstRole_eq : firstRole =
            .receiptEast kind (finalReceiptTransitPhase 3) :=
          (Option.some.inj firstMem).symm
        subst firstRole
        exact ⟨finalEast,
          returnPlatformBonded_of_receiptBridgeBonded rfl rfl
            (receiptBridge_downTurn_transit_bond kind)⟩
      rw [returnPlatformReceiptRoles]
      apply prefixTransit.append (returnPlatformReceiptSuffix_isChain kind)
      intro lastRole lastMem firstRole firstMem
      have lastTransit :
          (returnPlatformReceiptTransitRolesFrom kind 3
            (20 * (width + 1))).getLast? =
          some (.receiptEast kind
            (finalReceiptTransitPhase (20 * (width + 1) + 2))) := by
        conv_lhs => rw [countPositive]
        have result := returnPlatformReceiptTransitRolesFrom_last kind 3
          (20 * width + 19)
        have phaseEq : finalReceiptTransitPhase (3 + (20 * width + 19)) =
            finalReceiptTransitPhase (20 * (width + 1) + 2) := by
          congr 1
          omega
        rw [phaseEq] at result
        exact result
      rw [List.getLast?_append_of_ne_nil] at lastMem
      · rw [lastTransit] at lastMem
        simp at firstMem
        have lastRole_eq : lastRole =
            .receiptEast kind
              (finalReceiptTransitPhase (20 * (width + 1) + 2)) := by
          simpa using lastMem.symm
        have firstRole_eq : firstRole = .receiptTurn kind := firstMem.symm
        subst lastRole
        subst firstRole
        exact ⟨finalDown,
          returnPlatformBonded_of_receiptBridgeBonded rfl rfl
            (receiptBridge_transitLast_turn_bond kind (width + 1))⟩
      · simp [countPositive, returnPlatformReceiptTransitRolesFrom]

/-- The complete underpass role word remains a positive-bond chain after
injection into the fresh platform carrier. -/
theorem returnPlatformRailRoles_isChain (kind : ReturnKind) (width : ℕ) :
    List.IsChain ReturnPlatformFollows
      (returnPlatformRailRoles kind width) := by
  cases width with
  | zero =>
      change List.IsChain ReturnPlatformFollows
        [.rail (.head kind), .rail (.first kind)]
      exact List.isChain_pair.mpr (returnPlatformRail_head_first_follows kind)
  | succ width =>
      rw [returnPlatformRailRoles, underpassRailRoles, List.map_append]
      apply (List.isChain_pair.mpr
        (returnPlatformRail_head_first_follows kind)).append
          (returnPlatformRailBlocksRoles_isChain kind (width + 1))
      intro lastRole lastMem firstRole firstMem
      simp [underpassRailBlocksRoles, underpassRailBlockRoles,
        underpassRailFlatRoles, underpassRailDipRoles] at lastMem firstMem
      subst lastRole
      subst firstRole
      exact returnPlatformRail_first_flatZero_follows kind

/-- An unchanged old return face survives both carrier injections. -/
theorem returnPlatformTile_face_of_returnFace
    {oldRole : ReturnRole} {role : ReturnPlatformRole}
    {direction : Geometry.Direction 3} {glue : ReturnGlue}
    (platformPreserved : returnPlatformTile role direction =
      liftReceiptBridgeTile (.base oldRole) direction)
    (unchanged : patchedReturnTile oldRole = liftReturnTile oldRole)
    (face : returnTile oldRole direction = some glue) :
    returnPlatformTile role direction = some (.inl (.inl glue)) := by
  apply returnPlatformTile_face_of_receiptBridgeFace platformPreserved
  rw [receiptBridgeTile, unchanged, liftReturnTile, face]
  rfl

/-- A positive bond between unchanged old return roles survives both carrier
injections into the fresh platform. -/
theorem returnPlatformBonded_of_returnBonded
    {leftOld rightOld : ReturnRole}
    {left right : ReturnPlatformRole}
    {direction : Geometry.Direction 3}
    (leftPlatformPreserved : returnPlatformTile left direction =
      liftReceiptBridgeTile (.base leftOld) direction)
    (rightPlatformPreserved : returnPlatformTile right direction.opposite =
      liftReceiptBridgeTile (.base rightOld) direction.opposite)
    (leftUnchanged : patchedReturnTile leftOld = liftReturnTile leftOld)
    (rightUnchanged : patchedReturnTile rightOld = liftReturnTile rightOld)
    (bond : ReturnBonded leftOld rightOld direction) :
    ReturnPlatformBonded left right direction := by
  rw [ReturnBonded, return_positive_bond_iff_declared] at bond
  rcases bond with ⟨glue, leftFace, rightFace⟩
  apply returnPlatformBonded_of_faces (glue := .inl (.inl glue))
  · exact returnPlatformTile_face_of_returnFace
      leftPlatformPreserved leftUnchanged leftFace
  · exact returnPlatformTile_face_of_returnFace
      rightPlatformPreserved rightUnchanged rightFace

/-- The thirteen-role endpoint return is one positive-bond chain in the fresh
platform inventory. -/
theorem returnPlatformEndpointRoles_isChain (kind : ReturnKind) :
    List.IsChain ReturnPlatformFollows
      (returnPlatformEndpointRoles kind) := by
  simp [returnPlatformEndpointRoles, ReturnPlatformFollows]
  exact ⟨
    ⟨finalWest, returnPlatform_stop_returnWestFirst_bond kind⟩,
    ⟨finalWest, returnPlatformBonded_of_returnBonded rfl rfl rfl rfl
      (returnWest_successor_bond kind)⟩,
    ⟨finalOutward, returnPlatformBonded_of_returnBonded rfl rfl rfl rfl
      (returnWestSecond_climb0_bond kind)⟩,
    ⟨finalOutward, returnPlatformBonded_of_returnBonded rfl rfl rfl rfl
      (returnClimb_successor_bond kind).1⟩,
    ⟨finalOutward, returnPlatformBonded_of_returnBonded rfl rfl rfl rfl
      (returnClimb_successor_bond kind).2.1⟩,
    ⟨finalOutward, returnPlatformBonded_of_returnBonded rfl rfl rfl rfl
      (returnClimb_successor_bond kind).2.2.1⟩,
    ⟨finalOutward, returnPlatformBonded_of_returnBonded rfl rfl rfl rfl
      (returnClimb_successor_bond kind).2.2.2.1⟩,
    ⟨finalOutward, returnPlatformBonded_of_returnBonded rfl rfl rfl rfl
      (returnClimb_successor_bond kind).2.2.2.2⟩,
    ⟨finalEast, returnPlatformBonded_of_returnBonded rfl rfl rfl rfl
      (returnClimb5_returnEast0_bond kind)⟩,
    ⟨finalEast, returnPlatformBonded_of_returnBonded rfl rfl rfl rfl
      (returnEast_successor_bond kind).1⟩,
    ⟨finalEast, returnPlatformBonded_of_returnBonded rfl rfl rfl rfl
      (returnEast_successor_bond kind).2⟩,
    ⟨finalDown, returnPlatformBonded_of_returnBonded rfl rfl rfl rfl
      (returnEast2_landing_bond kind)⟩⟩

/-- The repaired receipt word ends at its patched rail launcher. -/
theorem returnPlatformReceiptRoles_last (kind : ReturnKind) (width : ℕ) :
    (returnPlatformReceiptRoles kind width).getLast? =
      some (.receiptExit kind .second) := by
  rw [returnPlatformReceiptRoles,
    List.getLast?_append_of_ne_nil _ (by simp)]
  rfl

/-- The underpass word begins at its dedicated receipt-facing head. -/
theorem returnPlatformRailRoles_head (kind : ReturnKind) (width : ℕ) :
    (returnPlatformRailRoles kind width).head? =
      some (.rail (.head kind)) := by
  simp [returnPlatformRailRoles, underpassRailRoles]

/-- The underpass word ends at the role immediately below the selected stop. -/
theorem returnPlatformRailRoles_last (kind : ReturnKind) (width : ℕ) :
    (returnPlatformRailRoles kind width).getLast? =
      some (.rail (underpassRailEndpointRole kind width)) := by
  rw [returnPlatformRailRoles, List.getLast?_map,
    underpassRailRoles_last]
  rfl

/-- The endpoint word begins at the selected stop above the rail endpoint. -/
theorem returnPlatformEndpointRoles_head (kind : ReturnKind) :
    (returnPlatformEndpointRoles kind).head? =
      some (.rail (.stop kind)) := by
  rfl

/-- All three role words compose into one positive-bond chain, including both
patched cross-module seams. -/
theorem returnPlatformRoles_isChain (kind : ReturnKind) (width : ℕ) :
    List.IsChain ReturnPlatformFollows
      (returnPlatformRoles kind width) := by
  rw [returnPlatformRoles]
  have receiptRail :
      List.IsChain ReturnPlatformFollows
        (returnPlatformReceiptRoles kind width ++
          returnPlatformRailRoles kind width) := by
    apply (returnPlatformReceiptRoles_isChain kind width).append
      (returnPlatformRailRoles_isChain kind width)
    intro lastRole lastEq firstRole firstEq
    rw [returnPlatformReceiptRoles_last] at lastEq
    rw [returnPlatformRailRoles_head] at firstEq
    have lastRole_eq : lastRole = .receiptExit kind .second := by
      simpa using lastEq.symm
    have firstRole_eq : firstRole = .rail (.head kind) := by
      simpa using firstEq.symm
    subst lastRole
    subst firstRole
    exact ⟨finalUp,
      returnPlatform_receiptExitSecond_railHead_bond kind⟩
  apply receiptRail.append (returnPlatformEndpointRoles_isChain kind)
  intro lastRole lastEq firstRole firstEq
  rw [List.getLast?_append_of_ne_nil,
    returnPlatformRailRoles_last] at lastEq
  · rw [returnPlatformEndpointRoles_head] at firstEq
    have lastRole_eq : lastRole =
        .rail (underpassRailEndpointRole kind width) := by
      simpa using lastEq.symm
    have firstRole_eq : firstRole = .rail (.stop kind) := by
      simpa using firstEq.symm
    subst lastRole
    subst firstRole
    exact ⟨finalUp, returnPlatform_railEndpoint_stop_bond kind width⟩
  · simp [returnPlatformRailRoles, underpassRailRoles]

/-! ## 6. Composed geometric and physical schedule -/

/-- The owned endpoint word begins at the selected rail stop cell. -/
theorem finalOwnedTypedReturnPath_head (plane : ℤ) (width : ℕ) :
    (finalOwnedTypedReturnPath plane width).head? =
      some (finalTypedRailTerminus plane width) := by
  rw [finalOwnedTypedReturnPath, finalTypedReturnPath,
    finalTypedRailTerminus, finalTypedRailStopCell_endpoint]
  norm_num [finalTypedReturnDirections, finalTypedClimbLength_eq_six,
    List.replicate, finalWalkCells, final_translate_west,
    final_translate_outward, final_translate_east, final_translate_down]

/-- The three owned geometric words compose into one unit-step chain. -/
theorem returnPlatformCells_isChain (plane : ℤ) (width : ℕ) :
    List.IsChain Tile.Geometry.Adjacent
      (returnPlatformCells plane width) := by
  rw [returnPlatformCells]
  have receiptRail :
      List.IsChain Tile.Geometry.Adjacent
        (finalDetouredReceiptPath plane width ++
          finalDetouredRailPath plane width) := by
    apply (finalDetouredReceiptPath_isChain plane width).append
      (finalDetouredRailPath_isChain plane width)
    intro lastCell lastEq firstCell firstEq
    rw [finalDetouredReceiptPath_last] at lastEq
    rw [finalDetouredRailPath_head] at firstEq
    have lastCell_eq : lastCell = finalReceiptHeadCell plane width := by
      simpa using lastEq.symm
    have firstCell_eq : firstCell = finalTypedRailCell plane width 0 := by
      simpa using firstEq.symm
    subst lastCell
    subst firstCell
    exact detouredReceipt_last_adjacent_detouredRail_head plane width
  apply receiptRail.append
    ((finalTypedReturnPath_isChain plane width).dropLast)
  intro lastCell lastEq firstCell firstEq
  rw [List.getLast?_append_of_ne_nil,
    finalDetouredRailPath_last] at lastEq
  · change firstCell ∈ (finalOwnedTypedReturnPath plane width).head? at firstEq
    rw [finalOwnedTypedReturnPath_head] at firstEq
    have lastCell_eq : lastCell =
        finalTypedRailCell plane width (finalTypedRailEndpoint width) := by
      simpa using lastEq.symm
    have firstCell_eq : firstCell = finalTypedRailTerminus plane width := by
      simpa using firstEq.symm
    subst lastCell
    subst firstCell
    exact detouredRail_last_adjacent_endpointStop plane width
  · exact List.ne_nil_of_length_pos (by
      rw [length_finalDetouredRailPath]
      omega)

private theorem returnPlatform_zip_isChain
    {α β : Type*} {firstRelation : α → α → Prop}
    {secondRelation : β → β → Prop}
    {first : List α} {second : List β}
    (sameLength : first.length = second.length)
    (firstChain : List.IsChain firstRelation first)
    (secondChain : List.IsChain secondRelation second) :
    List.IsChain
      (fun left right =>
        firstRelation left.1 right.1 ∧ secondRelation left.2 right.2)
      (first.zip second) := by
  induction firstChain generalizing second with
  | nil =>
      cases second <;> simp_all
  | singleton firstValue =>
      cases second with
      | nil => simp_all
      | cons secondValue rest =>
          cases rest with
          | nil => exact List.IsChain.singleton (firstValue, secondValue)
          | cons nextValue tail => simp_all
  | @cons_cons firstValue nextFirst tail firstRel tailChain ih =>
      cases second with
      | nil => simp_all
      | cons secondValue rest =>
          cases rest with
          | nil => simp_all
          | cons nextSecond secondTail =>
              rw [List.isChain_cons_cons] at secondChain
              apply List.IsChain.cons_cons
              · exact ⟨firstRel, secondChain.1⟩
              · change List.IsChain
                  (fun left right => firstRelation left.1 right.1 ∧
                    secondRelation left.2 right.2)
                  ((nextFirst :: tail).zip (nextSecond :: secondTail))
                apply ih
                · simp_all
                · exact secondChain.2

/-- Every consecutive schedule pair is both geometrically adjacent and joined
by a positive platform bond.  This is a route certificate, not a global
candidate-uniqueness or frame-readiness theorem. -/
theorem returnPlatformSchedule_geometryAndBondChain (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    List.IsChain
      (fun left right =>
        Tile.Geometry.Adjacent left.1 right.1 ∧
          ReturnPlatformFollows left.2 right.2)
      (returnPlatformSchedule kind plane width) := by
  exact returnPlatform_zip_isChain
    (returnPlatformSchedule_length_exact kind plane width)
    (returnPlatformCells_isChain plane width)
    (returnPlatformRoles_isChain kind width)

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
