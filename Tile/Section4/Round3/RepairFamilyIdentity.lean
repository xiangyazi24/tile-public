/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Exact aggregate-repair identities for actual Return and WorkingReset families. -/
module
public import Tile.Section4.U4.SeamRepairTransport
public import Tile.Section4.Round3.RepairKeySupport

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.RepairFamilyIdentity

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4 Tile.Section4.U4.P5SeamRepair Q6StructuralIndex
open Tile.Section4.U4.SeamRepairTransport RepairKeySupport

/-- All source Return roles are fixed, with no restriction on the frame. -/
theorem odd_return_frozen_fixed (j : Fin 4) (r : Q6StructuralReturn.Role) :
    seamRepairAll (FrozenFrames.tile j (Q6StructuralReturn.faces r)) =
      FrozenFrames.tile j (Q6StructuralReturn.faces r) :=
  seamRepairAll_fixed_of_ne _ (frozen_odd_ne_oldFork j r)

theorem even_return_frozen_fixed (j : Fin 4) (r : Q6StructuralReturn.Role) :
    seamRepairAll (FrozenFrames.tile j (Q6StructuralReturn.evenFaces r)) =
      FrozenFrames.tile j (Q6StructuralReturn.evenFaces r) :=
  seamRepairAll_fixed_of_ne _ (frozen_even_ne_oldFork j r)

/-- Actual serial and fork constructors, not an arbitrary support premise. -/
theorem working_reset_frozen_fixed (j : Fin 4) (r : Q6StructuralWorkingReset.ResetRole) :
    seamRepairAll (FrozenFrames.tile j (Q6StructuralWorkingReset.faces r)) =
      FrozenFrames.tile j (Q6StructuralWorkingReset.faces r) := by
  apply seamRepairAll_fixed_of_ne
  intro k b
  rcases r with ⟨p,i⟩ | first
  · exact twoSupported_ne_oldFork _
      (WorkingResetFibres.frozen_resetTile_twoSupported p i j) k b
  · exact frozen_resetFork_ne_oldFork j first k b

theorem odd_return_stock_fixed (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (FrozenFrames.family j Q6StructuralReturn.family).stock) :
    seamRepairAll t = t := by
  rw [FrozenFrames.stock_family] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  change u ∈ Q6StructuralReturn.recipe.family.stock at hu
  rw [Recipe.family_stock] at hu
  obtain ⟨r, rfl⟩ := (Q6StructuralReturn.mem_stock_iff u).mp hu
  exact odd_return_frozen_fixed j r

theorem even_return_stock_fixed (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (FrozenFrames.family j Q6StructuralReturn.evenRecipe.family).stock) :
    seamRepairAll t = t := by
  rw [FrozenFrames.stock_family, Recipe.family_stock] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨r, rfl⟩ := (Q6StructuralReturn.mem_evenStock_iff u).mp hu
  exact even_return_frozen_fixed j r

theorem working_reset_stock_fixed (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (FrozenFrames.family j Q6StructuralWorkingReset.family).stock) :
    seamRepairAll t = t := by
  rw [FrozenFrames.stock_family] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  change u ∈ Q6StructuralWorkingReset.recipe.family.stock at hu
  rw [Recipe.family_stock, Recipe.mem_stock_iff] at hu
  obtain ⟨r, rfl⟩ := hu
  exact working_reset_frozen_fixed j r

/-- Complete fibre equality for arbitrary labels and receiving directions. -/
theorem odd_return_repaired_fibre_eq (j : Fin 4) (d : Direction 3) (g : GluePort String) :
    ((FrozenFrames.family j Q6StructuralReturn.family).map seamRepairAll).fibre d g =
      (FrozenFrames.family j Q6StructuralReturn.family).fibre d g :=
  fibre_map_eq_of_fixed _ _ (odd_return_stock_fixed j) d g

theorem even_return_repaired_fibre_eq (j : Fin 4) (d : Direction 3) (g : GluePort String) :
    ((FrozenFrames.family j Q6StructuralReturn.evenRecipe.family).map seamRepairAll).fibre d g =
      (FrozenFrames.family j Q6StructuralReturn.evenRecipe.family).fibre d g :=
  fibre_map_eq_of_fixed _ _ (even_return_stock_fixed j) d g

theorem working_reset_repaired_fibre_eq (j : Fin 4) (d : Direction 3) (g : GluePort String) :
    ((FrozenFrames.family j Q6StructuralWorkingReset.family).map seamRepairAll).fibre d g =
      (FrozenFrames.family j Q6StructuralWorkingReset.family).fibre d g :=
  fibre_map_eq_of_fixed _ _ (working_reset_stock_fixed j) d g

/-- The real adjacent two-family component is fixed even if it has duplicate
physical images. Membership is split as a Finset union, not an index disjointness. -/
theorem reset_return_stock_fixed (j : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (FrozenFrames.family j
      (Q6StructuralWorkingReset.family.union Q6StructuralReturn.family)).stock) :
    seamRepairAll t = t := by
  rw [FrozenFrames.stock_family] at ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  rw [Family.stock_union] at hu
  rcases Finset.mem_union.mp hu with h | h
  · exact working_reset_stock_fixed j _ (FrozenFrames.mem_stock_image h)
  · exact odd_return_stock_fixed j _ (FrozenFrames.mem_stock_image h)

theorem reset_return_repaired_fibre_eq (j : Fin 4) (d : Direction 3) (g : GluePort String) :
    ((FrozenFrames.family j
      (Q6StructuralWorkingReset.family.union Q6StructuralReturn.family)).map seamRepairAll).fibre d g =
      (FrozenFrames.family j
      (Q6StructuralWorkingReset.family.union Q6StructuralReturn.family)).fibre d g :=
  fibre_map_eq_of_fixed _ _ (reset_return_stock_fixed j) d g

end Tile.Section4.Round3.RepairFamilyIdentity

#print axioms Tile.Section4.Round3.RepairFamilyIdentity.odd_return_frozen_fixed
#print axioms Tile.Section4.Round3.RepairFamilyIdentity.even_return_frozen_fixed
#print axioms Tile.Section4.Round3.RepairFamilyIdentity.working_reset_frozen_fixed
#print axioms Tile.Section4.Round3.RepairFamilyIdentity.odd_return_repaired_fibre_eq
#print axioms Tile.Section4.Round3.RepairFamilyIdentity.even_return_repaired_fibre_eq
#print axioms Tile.Section4.Round3.RepairFamilyIdentity.working_reset_repaired_fibre_eq
#print axioms Tile.Section4.Round3.RepairFamilyIdentity.reset_return_repaired_fibre_eq
