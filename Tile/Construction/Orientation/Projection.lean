/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Out.OutgoingSource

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

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Structural six-direction ABI, independent of the catalog. -/
theorem direction_surjective (direction : Direction 3) :
    ∃ face : Fin 6, Tile.Construction.Family.Seed.direction face = direction := by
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
      tile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧ nonblank tile =
          true := by
  unfold nonblankStock
  exact Finset.mem_filter

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

/-- Keep exactly the predecessor directions realized by actual source roles.
Two aliases with different predecessors remain two projected roles. -/
noncomputable def certificate : Certificate := by
  classical
  exact ⟨fun tile => Finset.univ.filter fun direction =>
    ∃ source, sourceTile source = tile ∧ sourcePred source = direction⟩

theorem mem_predecessors (tile : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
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

end Projection

end Tile.Construction.Orientation.Projection
