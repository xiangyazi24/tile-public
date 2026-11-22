/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Orientation.Projection
public import Tile.Construction.Seed.RootedNative

@[expose] public section


/-! CHECK-01 elaboration repairs; awaiting controller reCHECK.
The seed base uses the existing universal exposure theorem, transported by
physical seed equality. It covers the centre and every other initialized site.
No old-system producibility or initial matching statement is imported. -/
set_option autoImplicit false

namespace Tile.Construction.Orientation.Seed

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

theorem exposed_only_ports (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    Tile.Construction.Seed.Ports.ExposedOnlyPorts (Tile.Construction.Platform.Construction.simulator
        code hcode hseed 0 [])
      Tile.Construction.Seed.RootedNative.portP := by
  have hseedEq : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed =
      (Tile.Construction.Native.SeedFieldsAllCode.nativeSeedData code hcode hseed 0
          []).simulator.seed := by
    rw [Tile.Construction.Platform.Construction.simulator_seed_raw,
        Tile.Construction.Seed.RootedNative.native_seed_eq]
  intro q e tile hq ht label hface
  exact Tile.Construction.Seed.RootedNative.native_exposedOnlyPorts code hcode hseed 0 []
    q e tile (by rwa [← hseedEq]) (by rwa [← hseedEq]) label hface

/-- Contrapositive exposure, retaining the actual input label. -/
theorem occupied_of_input (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3)
    (tile : PhysicalTile 3 String) (input : Direction 3) (label : String)
    (hvalue : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
        position = some tile)
    (hface : tile input = some label)
    (hnotExposed : ¬ (input = zp ∧ Tile.Construction.Seed.RootedNative.portP label)) :
    ∃ neighbour, (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
      (nbr position input) = some neighbour := by
  cases hneighbour : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
      (nbr position input) with
  | some neighbour => exact ⟨neighbour,rfl⟩
  | none =>
    have hback : (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
        (Position.translate input.opposite.step (nbr position input)) = some tile := by
      change (Tile.Construction.Platform.Construction.simulator code hcode hseed 0 []).seed
        (nbr (nbr position input) input.opposite) = some tile
      rw [nbr_nbr_opposite]
      exact hvalue
    have hface' : tile input.opposite.opposite = some label := by
      simpa only [Direction.opposite_opposite] using hface
    obtain ⟨hdown,hport⟩ := exposed_only_ports code hcode hseed
      (nbr position input) input.opposite tile hneighbour hback label hface'
    have hup : input = zp := by
      have h := congrArg Direction.opposite hdown
      have hvertical : Tile.Construction.Seed.Rooted.zDown.opposite = (zp : Direction 3) := rfl
      simpa only [Direction.opposite_opposite,hvertical] using h
    exact False.elim (hnotExposed ⟨hup,hport⟩)

end Tile.Construction.Orientation.Seed

#check Tile.Construction.Orientation.Seed.occupied_of_input
#print axioms Tile.Construction.Orientation.Seed.occupied_of_input
