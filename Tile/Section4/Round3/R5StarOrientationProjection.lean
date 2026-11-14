/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOutgoingSource

@[expose] public section


/-!
# Source-role projection into the fixed paper certificate


This module proves the finite projection described in PaperStatic.Certificate.
Its final theorem is explicitly conditional on source coverage, whole-stock
contacts, HEAD coverage and the universal actual-seed occupancy base. It does
not discharge the orientation ledger field by itself.

Only the six directions are filtered. The physical catalog is never evaluated,
enumerated or used as a decision table, and source aliases are not discarded.
-/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationProjection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4
open R5StarOutgoingSource.PaperStatic

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory R5StarConstruction.simulator

/-- Structural six-direction ABI, independent of the catalog. -/
theorem direction_surjective (direction : Direction 3) :
    ∃ face : Fin 6, FamilySeed.direction face = direction := by
  rcases direction with ⟨axis,sign⟩
  fin_cases axis <;> cases sign
  all_goals first
    | exact ⟨0,rfl⟩
    | exact ⟨1,rfl⟩
    | exact ⟨2,rfl⟩
    | exact ⟨3,rfl⟩
    | exact ⟨4,rfl⟩
    | exact ⟨5,rfl⟩

theorem nonblank_of_face (tile : PhysicalTile 3 String) (direction : Direction 3)
    (label : String) (h : tile direction = some label) : nonblank tile = true := by
  obtain ⟨face,hface⟩ := direction_surjective direction
  apply List.any_eq_true.mpr
  refine ⟨face,by simp,?_⟩
  simpa only [hface,h] using
    (show (some label : Option String).isSome = true from rfl)

theorem mem_nonblankStock_iff (tile : PhysicalTile 3 String) :
    tile ∈ nonblankStock ↔
      tile ∈ DelayDepositRepairStock.starInventory.stock ∧ nonblank tile = true := by
  unfold nonblankStock
  exact Finset.mem_filter

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength R5Platform.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < R5Platform.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type} (sourceTile : Source → R5StarOutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

/-- Keep exactly the predecessor directions realized by actual source roles.
Two aliases with different predecessors remain two projected roles. -/
noncomputable def certificate : Certificate := by
  classical
  exact ⟨fun tile => Finset.univ.filter fun direction =>
    ∃ source, sourceTile source = tile ∧ sourcePred source = direction⟩

theorem mem_predecessors (tile : R5StarOutgoingSource.PaperStatic.Tile)
    (direction : Direction 3) :
    direction ∈ (certificate sourceTile sourcePred).predecessors tile ↔
      ∃ source, sourceTile source = tile ∧ sourcePred source = direction := by
  classical
  simp only [certificate,Finset.mem_filter,Finset.mem_univ,true_and]

/-- A concrete source role always survives projection. -/
noncomputable def project (source : Source) : Role (certificate sourceTile sourcePred) :=
  ⟨sourceTile source,sourcePred source,
    (mem_predecessors sourceTile sourcePred _ _).mpr ⟨source,rfl,rfl⟩⟩

@[simp] theorem project_tile (source : Source) :
    tileOf (project sourceTile sourcePred source) = (sourceTile source).val := rfl

@[simp] theorem project_pred (source : Source) :
    pred (project sourceTile sourcePred source) = sourcePred source := rfl

/-- Every projected alias has a source witness before any contact is inspected. -/
theorem role_has_source (role : Role (certificate sourceTile sourcePred)) :
    ∃ source, (sourceTile source).val = tileOf role ∧ sourcePred source = pred role := by
  obtain ⟨source,ht,hp⟩ :=
    (mem_predecessors sourceTile sourcePred role.1 role.2.val).mp role.2.property
  exact ⟨source,congrArg Subtype.val ht,hp⟩

/-- Conditional assembly only: the four substantial source obligations remain
explicit arguments, including every alias in the actual seed. There is no
source-validity parameter, smaller stock, reachable-subset filter or hidden
assumption of PaperStatic.Valid. -/
theorem valid_of_source
    (coverage : ∀ tile : R5StarOutgoingSource.PaperStatic.Tile,
      ∃ source, sourceTile source = tile)
    (input : ∀ source, ∃ label : String,
      (sourceTile source).val (sourcePred source) = some label)
    (contacts : ∀ source (tile : PhysicalTile 3 String) (direction : Direction 3),
      tile ∈ DelayDepositRepairStock.starInventory.stock →
      0 < bondStrength R5Platform.glue.interactionLaw (sourceTile source).val tile direction →
        direction = sourcePred source ∨
          ∃ child, tile = (sourceTile child).val ∧ direction.opposite = sourcePred child)
    (heads : ∀ (parity : Bool) (turn : Fin 4),
      ∃ source, (sourceTile source).val = ordinaryHead parity turn ∧ sourcePred source = zm)
    (seedOccupied : ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid),
      code.temperature = 1 → ∀ (hseed : code.seed.length = 1)
      (position : Position 3) (source : Source),
      (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
        some (sourceTile source).val →
      ∃ tile, (R5StarConstruction.simulator code hcode hseed 0 []).seed
        (nbr position (sourcePred source)) = some tile) :
    Valid (certificate sourceTile sourcePred) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro tile
    obtain ⟨source,ht⟩ := coverage tile
    exact ⟨sourcePred source,
      (mem_predecessors sourceTile sourcePred _ _).mpr ⟨source,ht,rfl⟩⟩
  · intro role
    obtain ⟨source,ht,hp⟩ := role_has_source sourceTile sourcePred role
    simpa only [ht,hp] using input source
  · intro role tile direction hstock hpositive
    obtain ⟨source,ht,hp⟩ := role_has_source sourceTile sourcePred role
    have hpositive' : 0 < bondStrength R5Platform.glue.interactionLaw
        (sourceTile source).val tile direction := by
      simpa only [ht] using hpositive
    rcases contacts source tile direction hstock hpositive' with hparent | ⟨child,he,hchild⟩
    · have hd : direction = pred role := hparent.trans hp
      refine Or.inl ⟨hd,hstock,?_⟩
      obtain ⟨label,hu,hv⟩ := positive_faces (tileOf role) tile direction hpositive
      exact ⟨label,by simpa only [hd] using hu,by simpa only [hd] using hv⟩
    · exact Or.inr ⟨project sourceTile sourcePred child,he,hchild⟩
  · intro parity turn
    obtain ⟨source,ht,hp⟩ := heads parity turn
    exact ⟨project sourceTile sourcePred source,ht,hp⟩
  · intro code hcode htemp hseed position role _hroot hvalue
    obtain ⟨source,ht,hp⟩ := role_has_source sourceTile sourcePred role
    have hvalue' : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
        some (sourceTile source).val := by simpa only [ht] using hvalue
    obtain ⟨tile,hoccupied⟩ := seedOccupied code hcode htemp hseed position source hvalue'
    exact ⟨tile,by simpa only [hp] using hoccupied⟩
  · intro code hcode htemp hseed position role _hother hvalue
    obtain ⟨source,ht,hp⟩ := role_has_source sourceTile sourcePred role
    have hvalue' : (R5StarConstruction.simulator code hcode hseed 0 []).seed position =
        some (sourceTile source).val := by simpa only [ht] using hvalue
    obtain ⟨tile,hoccupied⟩ := seedOccupied code hcode htemp hseed position source hvalue'
    exact ⟨tile,by simpa only [hp] using hoccupied⟩

end Projection

end Tile.Section4.Round3.R5StarOrientationProjection

#check Tile.Section4.Round3.R5StarOrientationProjection.valid_of_source
#print axioms Tile.Section4.Round3.R5StarOrientationProjection.valid_of_source
