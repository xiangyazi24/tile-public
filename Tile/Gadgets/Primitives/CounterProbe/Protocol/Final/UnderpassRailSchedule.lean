/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Gadgets.Primitives.CounterProbe.Protocol.Final.UnderpassRailInventory

/-!
# Owned schedule of the sentinel-safe underpass rail

The width-dependent route is tiled by a fixed word of twenty-seven nominal
roles per return kind.  The rail head and the first phase-one role begin the
route.  Every counter column then contributes seventeen surface roles, six
underpass roles, and one rejoin role.  The stop role is deliberately excluded:
it is the unique open handoff above the final phase-one endpoint.

This module aligns cells and roles and proves the complete local bond chain.
It does not claim that the required ordinary selectors are occupied or that
the schedule is the global candidate set of a composed final system.
-/

namespace Tile
namespace Gadgets
namespace CounterProbe
namespace Protocol
namespace Final

open Tile.ATAM

attribute [local simp] Geometry.Direction.opposite Geometry.AxisSign.opposite

/-! ## 1. Fixed role words -/

/-- The seventeen surface roles of one underpass period. -/
def underpassRailFlatRoles (kind : ReturnKind) : List UnderpassRailRole :=
  [.flat kind ⟨0, by omega⟩, .flat kind ⟨1, by omega⟩,
    .flat kind ⟨2, by omega⟩, .flat kind ⟨3, by omega⟩,
    .flat kind ⟨4, by omega⟩, .flat kind ⟨5, by omega⟩,
    .flat kind ⟨6, by omega⟩, .flat kind ⟨7, by omega⟩,
    .flat kind ⟨8, by omega⟩, .flat kind ⟨9, by omega⟩,
    .flat kind ⟨10, by omega⟩, .flat kind ⟨11, by omega⟩,
    .flat kind ⟨12, by omega⟩, .flat kind ⟨13, by omega⟩,
    .flat kind ⟨14, by omega⟩, .flat kind ⟨15, by omega⟩,
    .flat kind ⟨16, by omega⟩]

/-- The six roles of one below-sentinel dip. -/
def underpassRailDipRoles (kind : ReturnKind) : List UnderpassRailRole :=
  [.dip kind .s0, .dip kind .s1, .dip kind .s2,
    .dip kind .s3, .dip kind .s4, .dip kind .s5]

/-- The twenty-four new roles contributed by one rail period. -/
def underpassRailBlockRoles (kind : ReturnKind) : List UnderpassRailRole :=
  underpassRailFlatRoles kind ++ underpassRailDipRoles kind ++
    [.rejoin kind]

/-- Recursive owned roles west of the first phase-one cell. -/
def underpassRailBlocksRoles (kind : ReturnKind) : ℕ → List UnderpassRailRole
  | 0 => []
  | width + 1 => underpassRailBlockRoles kind ++
      underpassRailBlocksRoles kind width

/-- Complete owned role word from the receipt-facing head to the endpoint. -/
def underpassRailRoles (kind : ReturnKind) (width : ℕ) :
    List UnderpassRailRole :=
  [.head kind, .first kind] ++ underpassRailBlocksRoles kind width

/-- One underpass period contributes exactly twenty-four new roles. -/
@[simp]
theorem length_underpassRailBlockRoles (kind : ReturnKind) :
    (underpassRailBlockRoles kind).length = 24 := by
  norm_num [underpassRailBlockRoles, underpassRailFlatRoles,
    underpassRailDipRoles]

/-- The recursive block word has exactly twenty-four roles per column. -/
@[simp]
theorem length_underpassRailBlocksRoles (kind : ReturnKind) (width : ℕ) :
    (underpassRailBlocksRoles kind width).length = 24 * width := by
  induction width with
  | zero => rfl
  | succ width ih =>
      simp [underpassRailBlocksRoles, ih]
      omega

/-- A width-`width` owned rail contains `24*width+2` roles. -/
theorem length_underpassRailRoles (kind : ReturnKind) (width : ℕ) :
    (underpassRailRoles kind width).length = 24 * width + 2 := by
  simp [underpassRailRoles]

/-! ## 2. Cell--role alignment -/

/-- Exact owned cell--role schedule of the detoured rail. -/
def underpassRailSchedule (kind : ReturnKind) (plane : ℤ) (width : ℕ) :
    List (Tile.Geometry.Position 3 × UnderpassRailRole) :=
  (finalDetouredRailPath plane width).zip
    (underpassRailRoles kind width)

/-- The cell and role words paired by the schedule have equal length. -/
theorem underpassRailSchedule_length_exact (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    (finalDetouredRailPath plane width).length =
      (underpassRailRoles kind width).length := by
  rw [length_finalDetouredRailPath, length_underpassRailRoles]

/-- The schedule owns every detoured-rail cell, without `List.zip`
truncation. -/
theorem underpassRailSchedule_cells (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    (underpassRailSchedule kind plane width).map Prod.fst =
      finalDetouredRailPath plane width := by
  rw [underpassRailSchedule, List.map_fst_zip]
  exact le_of_eq (underpassRailSchedule_length_exact kind plane width)

/-- The schedule owns every role in its width-dependent role word. -/
theorem underpassRailSchedule_roles (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    (underpassRailSchedule kind plane width).map Prod.snd =
      underpassRailRoles kind width := by
  rw [underpassRailSchedule, List.map_snd_zip]
  exact le_of_eq (underpassRailSchedule_length_exact kind plane width).symm

/-- The exact schedule length is `24*width+2`. -/
theorem length_underpassRailSchedule (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    (underpassRailSchedule kind plane width).length = 24 * width + 2 := by
  rw [underpassRailSchedule, List.length_zip,
    length_finalDetouredRailPath, length_underpassRailRoles]
  omega

/-! ## 3. Open endpoint -/

/-- At width zero, the endpoint uses the distinguished first phase-one role. -/
theorem underpassRailRoles_zero (kind : ReturnKind) :
    underpassRailRoles kind 0 = [.head kind, .first kind] := by
  rfl

private theorem underpassRailBlocksRoles_succ_last
    (kind : ReturnKind) (width : ℕ) :
    (underpassRailBlocksRoles kind (width + 1)).getLast? =
      some (.rejoin kind) := by
  induction width with
  | zero => rfl
  | succ width ih =>
      rw [underpassRailBlocksRoles,
        List.getLast?_append_of_ne_nil _ (by
          simp [underpassRailBlocksRoles, underpassRailBlockRoles,
            underpassRailDipRoles])]
      exact ih

/-- A positive-width role word ends in the rejoin role. -/
theorem underpassRailRoles_succ_last (kind : ReturnKind) (width : ℕ) :
    (underpassRailRoles kind (width + 1)).getLast? =
      some (.rejoin kind) := by
  rw [underpassRailRoles,
    List.getLast?_append_of_ne_nil _ (by
      simp [underpassRailBlocksRoles, underpassRailBlockRoles,
        underpassRailDipRoles])]
  exact underpassRailBlocksRoles_succ_last kind width

/-- The role immediately below the open stop is first at width zero and
rejoin at every positive width. -/
def underpassRailEndpointRole (kind : ReturnKind) (width : ℕ) :
    UnderpassRailRole :=
  match width with
  | 0 => .first kind
  | _ + 1 => .rejoin kind

/-- The endpoint role is the last owned role. -/
theorem underpassRailRoles_last (kind : ReturnKind) (width : ℕ) :
    (underpassRailRoles kind width).getLast? =
      some (underpassRailEndpointRole kind width) := by
  cases width with
  | zero => rfl
  | succ width => exact underpassRailRoles_succ_last kind width

/-! ## 4. Complete local bond chain -/

/-- Two standalone rail roles form a positive directed physical bond. -/
def UnderpassRailBonded (first second : UnderpassRailRole)
    (direction : Geometry.Direction 3) : Prop :=
  0 < bondStrength underpassRailPhysics.interactionLaw
    (underpassRailTile first) (underpassRailTile second) direction

private theorem underpassRailBonded_of_faces
    {first second : UnderpassRailRole}
    {direction : Geometry.Direction 3} {glue : UnderpassRailGlue}
    (firstFace : underpassRailTile first direction = some glue)
    (secondFace :
      underpassRailTile second direction.opposite = some glue) :
    UnderpassRailBonded first second direction := by
  rw [UnderpassRailBonded, underpassRail_positive_bond_iff_declared]
  exact ⟨glue, firstFace, secondFace⟩

/-- The receipt-facing head enters the distinguished first phase-one role. -/
theorem underpassRail_head_first_bond (kind : ReturnKind) :
    UnderpassRailBonded (.head kind) (.first kind) finalWest := by
  apply underpassRailBonded_of_faces (glue := .firstIn kind) <;>
    simp [underpassRailTile, underpassRailTwoPorts,
      underpassRailThreePorts, finalEast, finalWest, finalDown]

/-- The distinguished first phase-one role enters surface stage zero. -/
theorem underpassRail_first_flatZero_bond (kind : ReturnKind) :
    UnderpassRailBonded (.first kind)
      (.flat kind ⟨0, by omega⟩) finalWest := by
  apply underpassRailBonded_of_faces
      (glue := .flatIn kind ⟨0, by omega⟩) <;>
    simp [underpassRailTile, underpassRailTwoPorts,
      underpassRailThreePorts, finalEast, finalWest]

/-- Every nonfinal surface role enters its immediate westward successor. -/
theorem underpassRail_flat_successor_bond (kind : ReturnKind)
    (stage : Fin 16) :
    UnderpassRailBonded
      (.flat kind ⟨stage.1, by omega⟩)
      (.flat kind ⟨stage.1 + 1, by omega⟩) finalWest := by
  have notLast : stage.1 ≠ 16 := by omega
  have hasNext : stage.1 + 1 < 17 := by omega
  apply underpassRailBonded_of_faces
      (glue := .flatIn kind ⟨stage.1 + 1, hasNext⟩)
  · simp [underpassRailTile, underpassRailTwoPorts,
      underpassRailFlatOutput, notLast, hasNext,
      finalEast, finalWest]
  · simp only [underpassRailTile]
    split_ifs <;>
      simp [underpassRailTwoPorts, finalEast, finalWest]

/-- Surface stage sixteen turns downward into dip stage zero. -/
theorem underpassRail_flatLast_dipZero_bond (kind : ReturnKind) :
    UnderpassRailBonded (.flat kind ⟨16, by omega⟩)
      (.dip kind .s0) finalDown := by
  apply underpassRailBonded_of_faces (glue := .dipIn kind .s0) <;>
    simp [underpassRailTile, underpassRailTwoPorts,
      underpassRailFlatOutput, underpassRailDipInputDirection,
      finalEast, finalDown, finalUp]

/-- The first five dip roles enter their immediate typed successors. -/
theorem underpassRail_dip_successor_bond (kind : ReturnKind) :
    (UnderpassRailBonded (.dip kind .s0) (.dip kind .s1) finalDown ∧
      UnderpassRailBonded (.dip kind .s1) (.dip kind .s2) finalWest ∧
      UnderpassRailBonded (.dip kind .s2) (.dip kind .s3) finalWest ∧
      UnderpassRailBonded (.dip kind .s3) (.dip kind .s4) finalWest ∧
      UnderpassRailBonded (.dip kind .s4) (.dip kind .s5) finalUp) := by
  constructor
  · apply underpassRailBonded_of_faces (glue := .dipIn kind .s1) <;>
      simp [underpassRailTile, underpassRailTwoPorts,
        underpassRailDipInputDirection, underpassRailDipOutputDirection,
        underpassRailDipOutput, finalDown, finalUp]
  constructor
  · apply underpassRailBonded_of_faces (glue := .dipIn kind .s2) <;>
      simp [underpassRailTile, underpassRailTwoPorts,
        underpassRailDipInputDirection, underpassRailDipOutputDirection,
        underpassRailDipOutput, finalEast, finalWest, finalUp]
  constructor
  · apply underpassRailBonded_of_faces (glue := .dipIn kind .s3) <;>
      simp [underpassRailTile, underpassRailTwoPorts,
        underpassRailDipInputDirection, underpassRailDipOutputDirection,
        underpassRailDipOutput, finalEast, finalWest]
  constructor
  · apply underpassRailBonded_of_faces (glue := .dipIn kind .s4) <;>
      simp [underpassRailTile, underpassRailTwoPorts,
        underpassRailDipInputDirection, underpassRailDipOutputDirection,
        underpassRailDipOutput, finalEast, finalWest]
  · apply underpassRailBonded_of_faces (glue := .dipIn kind .s5) <;>
      simp [underpassRailTile, underpassRailTwoPorts,
        underpassRailDipInputDirection, underpassRailDipOutputDirection,
        underpassRailDipOutput, finalEast, finalDown, finalUp]

/-- The last dip role rises into the next phase-one rejoin. -/
theorem underpassRail_dipLast_rejoin_bond (kind : ReturnKind) :
    UnderpassRailBonded (.dip kind .s5) (.rejoin kind) finalUp := by
  apply underpassRailBonded_of_faces (glue := .rejoinIn kind) <;>
    simp [underpassRailTile, underpassRailTwoPorts,
      underpassRailThreePorts, underpassRailDipInputDirection,
      underpassRailDipOutputDirection, underpassRailDipOutput,
      finalDown, finalUp]

/-- An internal phase-one rejoin starts the next underpass period. -/
theorem underpassRail_rejoin_flatZero_bond (kind : ReturnKind) :
    UnderpassRailBonded (.rejoin kind)
      (.flat kind ⟨0, by omega⟩) finalWest := by
  apply underpassRailBonded_of_faces
      (glue := .flatIn kind ⟨0, by omega⟩) <;>
    simp [underpassRailTile, underpassRailTwoPorts,
      underpassRailThreePorts, finalEast, finalWest, finalDown]

/-- At width zero the first phase-one role can enter the open stop above it. -/
theorem underpassRail_first_stop_bond (kind : ReturnKind) :
    UnderpassRailBonded (.first kind) (.stop kind) finalUp := by
  apply underpassRailBonded_of_faces (glue := .stopIn kind) <;>
    simp [underpassRailTile, underpassRailTwoPorts,
      underpassRailThreePorts, finalDown, finalEast, finalWest, finalUp]

/-- At positive width the last rejoin can enter the open stop above it. -/
theorem underpassRail_rejoin_stop_bond (kind : ReturnKind) :
    UnderpassRailBonded (.rejoin kind) (.stop kind) finalUp := by
  apply underpassRailBonded_of_faces (glue := .stopIn kind) <;>
    simp [underpassRailTile, underpassRailTwoPorts,
      underpassRailThreePorts, finalDown, finalWest, finalUp]

/-- The last owned role always has the positive stop bond required by the
open handoff. -/
theorem underpassRailEndpointRole_stop_bond (kind : ReturnKind)
    (width : ℕ) :
    UnderpassRailBonded (underpassRailEndpointRole kind width)
      (.stop kind) finalUp := by
  cases width with
  | zero => exact underpassRail_first_stop_bond kind
  | succ _ => exact underpassRail_rejoin_stop_bond kind

/-- Two roles are consecutive when they share a positive bond in some
oriented direction. -/
def UnderpassRailFollows (first second : UnderpassRailRole) : Prop :=
  ∃ direction : Geometry.Direction 3,
    UnderpassRailBonded first second direction

@[simp]
private theorem underpassRail_head_first_follows (kind : ReturnKind) :
    UnderpassRailFollows (.head kind) (.first kind) :=
  ⟨finalWest, underpassRail_head_first_bond kind⟩

@[simp]
private theorem underpassRail_first_flatZero_follows (kind : ReturnKind) :
    UnderpassRailFollows (.first kind) (.flat kind ⟨0, by omega⟩) :=
  ⟨finalWest, underpassRail_first_flatZero_bond kind⟩

@[simp]
private theorem underpassRail_flat_successor_follows (kind : ReturnKind)
    (stage : Fin 16) :
    UnderpassRailFollows
      (.flat kind ⟨stage.1, by omega⟩)
      (.flat kind ⟨stage.1 + 1, by omega⟩) :=
  ⟨finalWest, underpassRail_flat_successor_bond kind stage⟩

@[simp]
private theorem underpassRail_flatLast_dipZero_follows (kind : ReturnKind) :
    UnderpassRailFollows (.flat kind ⟨16, by omega⟩) (.dip kind .s0) :=
  ⟨finalDown, underpassRail_flatLast_dipZero_bond kind⟩

@[simp]
private theorem underpassRail_dip0_dip1_follows (kind : ReturnKind) :
    UnderpassRailFollows (.dip kind .s0) (.dip kind .s1) :=
  ⟨finalDown, (underpassRail_dip_successor_bond kind).1⟩

@[simp]
private theorem underpassRail_dip1_dip2_follows (kind : ReturnKind) :
    UnderpassRailFollows (.dip kind .s1) (.dip kind .s2) :=
  ⟨finalWest, (underpassRail_dip_successor_bond kind).2.1⟩

@[simp]
private theorem underpassRail_dip2_dip3_follows (kind : ReturnKind) :
    UnderpassRailFollows (.dip kind .s2) (.dip kind .s3) :=
  ⟨finalWest, (underpassRail_dip_successor_bond kind).2.2.1⟩

@[simp]
private theorem underpassRail_dip3_dip4_follows (kind : ReturnKind) :
    UnderpassRailFollows (.dip kind .s3) (.dip kind .s4) :=
  ⟨finalWest, (underpassRail_dip_successor_bond kind).2.2.2.1⟩

@[simp]
private theorem underpassRail_dip4_dip5_follows (kind : ReturnKind) :
    UnderpassRailFollows (.dip kind .s4) (.dip kind .s5) :=
  ⟨finalUp, (underpassRail_dip_successor_bond kind).2.2.2.2⟩

@[simp]
private theorem underpassRail_dipLast_rejoin_follows (kind : ReturnKind) :
    UnderpassRailFollows (.dip kind .s5) (.rejoin kind) :=
  ⟨finalUp, underpassRail_dipLast_rejoin_bond kind⟩

@[simp]
private theorem underpassRail_rejoin_flatZero_follows (kind : ReturnKind) :
    UnderpassRailFollows (.rejoin kind) (.flat kind ⟨0, by omega⟩) :=
  ⟨finalWest, underpassRail_rejoin_flatZero_bond kind⟩

/-- Every consecutive pair inside one twenty-four-role block has a positive
physical bond. -/
theorem underpassRailBlockRoles_isChain (kind : ReturnKind) :
    List.IsChain UnderpassRailFollows (underpassRailBlockRoles kind) := by
  simp [underpassRailBlockRoles, underpassRailFlatRoles,
    underpassRailDipRoles]
  exact ⟨
    underpassRail_flat_successor_follows kind ⟨0, by omega⟩,
    underpassRail_flat_successor_follows kind ⟨1, by omega⟩,
    underpassRail_flat_successor_follows kind ⟨2, by omega⟩,
    underpassRail_flat_successor_follows kind ⟨3, by omega⟩,
    underpassRail_flat_successor_follows kind ⟨4, by omega⟩,
    underpassRail_flat_successor_follows kind ⟨5, by omega⟩,
    underpassRail_flat_successor_follows kind ⟨6, by omega⟩,
    underpassRail_flat_successor_follows kind ⟨7, by omega⟩,
    underpassRail_flat_successor_follows kind ⟨8, by omega⟩,
    underpassRail_flat_successor_follows kind ⟨9, by omega⟩,
    underpassRail_flat_successor_follows kind ⟨10, by omega⟩,
    underpassRail_flat_successor_follows kind ⟨11, by omega⟩,
    underpassRail_flat_successor_follows kind ⟨12, by omega⟩,
    underpassRail_flat_successor_follows kind ⟨13, by omega⟩,
    underpassRail_flat_successor_follows kind ⟨14, by omega⟩,
    underpassRail_flat_successor_follows kind ⟨15, by omega⟩,
    underpassRail_flatLast_dipZero_follows kind⟩

/-- Recursive concatenation preserves the positive-bond chain across every
rejoin-to-flat boundary. -/
theorem underpassRailBlocksRoles_isChain (kind : ReturnKind) (width : ℕ) :
    List.IsChain UnderpassRailFollows
      (underpassRailBlocksRoles kind width) := by
  induction width with
  | zero => simp [underpassRailBlocksRoles]
  | succ width ih =>
      rw [underpassRailBlocksRoles]
      apply (underpassRailBlockRoles_isChain kind).append ih
      intro lastRole lastMem firstRole firstMem
      cases width with
      | zero => simp [underpassRailBlocksRoles] at firstMem
      | succ width =>
          simp [underpassRailBlockRoles, underpassRailFlatRoles,
            underpassRailDipRoles, underpassRailBlocksRoles] at lastMem firstMem
          subst lastRole
          subst firstRole
          exact underpassRail_rejoin_flatZero_follows kind

/-- The complete width-dependent role word is one positive-bond chain. -/
theorem underpassRailRoles_isChain (kind : ReturnKind) (width : ℕ) :
    List.IsChain UnderpassRailFollows (underpassRailRoles kind width) := by
  cases width with
  | zero =>
      change List.IsChain UnderpassRailFollows
        [.head kind, .first kind]
      exact List.isChain_pair.mpr (underpassRail_head_first_follows kind)
  | succ width =>
      rw [underpassRailRoles]
      apply (List.isChain_pair.mpr
        (underpassRail_head_first_follows kind)).append
          (underpassRailBlocksRoles_isChain kind (width + 1))
      intro lastRole lastMem firstRole firstMem
      simp [underpassRailBlocksRoles, underpassRailBlockRoles,
        underpassRailFlatRoles, underpassRailDipRoles] at lastMem firstMem
      subst lastRole
      subst firstRole
      exact underpassRail_first_flatZero_follows kind

private theorem zip_isChain_of_isChain_of_length_eq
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

/-- Consecutive schedule entries are adjacent cells and carry consecutive
positive-bond roles.  The named bond lemmas above record each exact oriented
face used by the route. -/
theorem underpassRailSchedule_geometryAndBondChain (kind : ReturnKind)
    (plane : ℤ) (width : ℕ) :
    List.IsChain
      (fun left right =>
        Tile.Geometry.Adjacent left.1 right.1 ∧
          UnderpassRailFollows left.2 right.2)
      (underpassRailSchedule kind plane width) := by
  exact zip_isChain_of_isChain_of_length_eq
    (underpassRailSchedule_length_exact kind plane width)
    (finalDetouredRailPath_isChain plane width)
    (underpassRailRoles_isChain kind width)

end Final
end Protocol
end CounterProbe
end Gadgets
end Tile
