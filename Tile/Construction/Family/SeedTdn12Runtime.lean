/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Family.F0Tdn
public import Tile.Construction.Family.F0TaggedCore

@[expose] public section


/-! The source-native TDN.12/e runtime envelope used by the macroseed.
This module depends only on source constructors, so the installed inventory
may consume it without depending on the numeric seed importer. -/
set_option autoImplicit false
namespace Tile.Construction.Family.SeedTdn12Runtime
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock

/-- Keep the dependent station index opaque while deriving its finite role type. -/
@[irreducible] def stationCount (b : Bool) : Nat :=
  (Tile.Construction.Passes.Tdn.Station.outerBaseMoves 11 false b).length

/-- TDN.12/even source roles, retaining constructor data instead of a table. -/
inductive SourceRole where
  | station (b : Bool)
      (i : Fin (stationCount b))
  | stationBridge (b : Bool) (c : Tile.Construction.Passes.Tdn.Station.Crossing) (i : Fin 7)
  | guide (i : Fin 63)
  | fork
  | route (r : Tile.Construction.Passes.Tdn.Route.ShearedRole)
  deriving Fintype

/-- Interpret a source role by its original constructor. -/
@[simp] def sourceTile : SourceRole → PhysicalTile 3 String
  | .station b i => (Tile.Construction.Passes.Tdn.Station.outerBaseMoves 11 false b)[i.val]'(by
      simpa only [stationCount] using i.isLt) |>.2
  | .stationBridge b c i => Tile.Construction.Passes.Tdn.Station.bridgeTile 11 false b c i
  | .guide i => GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel (11, false))
      (Tile.Construction.Passes.Tdm.GuideFamily.baseTile i)
  | .fork => Tile.Construction.Passes.Tdn.GuideFork.forkTile 11 false
  | .route r => Tile.Construction.Passes.Tdn.Route.shearedRoleTile 11 false r

/-- Every role of E is supplied by its original TDN constructor. This native
inclusion does not assert that the half-turned role has an installed owner. -/
theorem sourceTile_mem_component (r : SourceRole) :
    sourceTile r ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  simp only [Finset.mem_union]
  cases r with
  | station b i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    exact Tile.Construction.Family.Family.mem_stock.mpr
        ⟨⟨((11, false), b), ⟨i.val, by simpa only [stationCount] using i.isLt⟩⟩, rfl⟩
  | stationBridge b c i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_right
    exact Tile.Construction.Family.Family.mem_stock.mpr ⟨(((11, false), b), c, i), rfl⟩
  | guide i =>
    exact Or.inl (Or.inl (Or.inr (Tile.Construction.Family.Family.mem_stock.mpr
        ⟨((11, false), i), rfl⟩)))
  | fork =>
    exact Or.inl (Or.inr (Tile.Construction.Family.Family.mem_stock.mpr ⟨(11, false), rfl⟩))
  | route r =>
    exact Or.inr (Tile.Construction.Family.Family.mem_stock.mpr ⟨((11, false), r), rfl⟩)

#print axioms sourceTile_mem_component
end Tile.Construction.Family.SeedTdn12Runtime
