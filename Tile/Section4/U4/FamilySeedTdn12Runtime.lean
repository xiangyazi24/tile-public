/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FamilyF0TdnStructural
public import Tile.Section4.U4.FamilyF0TaggedCore

@[expose] public section


/-! The source-native TDN.12/e runtime envelope used by the macroseed.
This module depends only on source constructors, so the installed inventory
may consume it without depending on the numeric seed importer. -/
set_option autoImplicit false
namespace Tile.Section4.U4.FamilySeedTdn12Runtime
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock

/-- Keep the dependent station index opaque while deriving its finite role type. -/
@[irreducible] def stationCount (b : Bool) : Nat :=
  (TdnStructuralStation.outerBaseMoves 11 false b).length

/-- TDN.12/even source roles, retaining constructor data instead of a table. -/
inductive SourceRole where
  | station (b : Bool)
      (i : Fin (stationCount b))
  | stationBridge (b : Bool) (c : TdnStructuralStation.Crossing) (i : Fin 7)
  | guide (i : Fin 63)
  | fork
  | route (r : TdnStructuralRoute.ShearedRole)
  deriving Fintype

/-- Interpret a source role by its original constructor. -/
@[simp] def sourceTile : SourceRole → PhysicalTile 3 String
  | .station b i => (TdnStructuralStation.outerBaseMoves 11 false b)[i.val]'(by
      simpa only [stationCount] using i.isLt) |>.2
  | .stationBridge b c i => TdnStructuralStation.bridgeTile 11 false b c i
  | .guide i => GlueLift.liftTile (TdnStructuralGuideFork.guideRelabel (11, false))
      (TdmStructuralGuideFamily.baseTile i)
  | .fork => TdnStructuralGuideFork.forkTile 11 false
  | .route r => TdnStructuralRoute.shearedRoleTile 11 false r

/-- The finite source-defined envelope E; this is not an installed family. -/
def sourceFamily : Family String where
  Index := SourceRole
  fintype := inferInstance
  gen := sourceTile

/-- Every role of E is supplied by its original TDN constructor. This native
inclusion does not assert that the half-turned role has an installed owner. -/
theorem sourceTile_mem_component (r : SourceRole) :
    sourceTile r ∈ FamilyF0TdnStructural.componentFamily.stock := by
  rw [FamilyF0TdnStructural.component_stock]
  simp only [Finset.mem_union]
  cases r with
  | station b i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [TdnStructuralStation.shearedStationFamily, Family.stock_union]
    apply Finset.mem_union_left
    exact Family.mem_stock.mpr ⟨⟨((11, false), b), ⟨i.val, by simpa only [stationCount] using i.isLt⟩⟩, rfl⟩
  | stationBridge b c i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [TdnStructuralStation.shearedStationFamily, Family.stock_union]
    apply Finset.mem_union_right
    exact Family.mem_stock.mpr ⟨(((11, false), b), c, i), rfl⟩
  | guide i =>
    exact Or.inl (Or.inl (Or.inr (Family.mem_stock.mpr ⟨((11, false), i), rfl⟩)))
  | fork =>
    exact Or.inl (Or.inr (Family.mem_stock.mpr ⟨(11, false), rfl⟩))
  | route r =>
    exact Or.inr (Family.mem_stock.mpr ⟨((11, false), r), rfl⟩)

/-- The native runtime family, named for catalog-side consumers. -/
abbrev nativeFamily : Family String := sourceFamily

/-- The fixed TDN.12/e envelope is contained in the original all-pass TDN
component, by the source-role constructor inclusion above. -/
theorem native_subset_component :
    nativeFamily.stock ⊆ FamilyF0TdnStructural.componentFamily.stock := by
  intro t ht
  obtain ⟨r, rfl⟩ := Family.mem_stock.mp ht
  exact sourceTile_mem_component r

#print axioms sourceTile_mem_component
#print axioms native_subset_component
end Tile.Section4.U4.FamilySeedTdn12Runtime
