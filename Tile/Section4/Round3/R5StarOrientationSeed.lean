/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5StarOrientationProjection
public import Tile.Section4.Round3.R5SeedRootedNative

@[expose] public section


/-! CHECK-01 elaboration repairs; awaiting controller reCHECK.
The seed base uses the existing universal exposure theorem, transported by
physical seed equality. It covers the centre and every other initialized site.
No old-system producibility or initial matching statement is imported. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOrientationSeed

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.Checker.TreeStock
open Tile.Section4.U4

attribute [local irreducible] Inventory.stock Family.stock
  DelayDepositRepairStock.starInventory R5StarConstruction.simulator

theorem exposed_only_ports (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) :
    R5SeedPorts.ExposedOnlyPorts (R5StarConstruction.simulator code hcode hseed 0 [])
      R5SeedRootedNative.portP := by
  have hseedEq : (R5StarConstruction.simulator code hcode hseed 0 []).seed =
      (R5NativeSeedFieldsAllCode.nativeSeedData code hcode hseed 0 []).simulator.seed := by
    rw [R5StarConstruction.simulator_seed_raw,R5SeedRootedNative.native_seed_eq]
  intro q e tile hq ht label hface
  exact R5SeedRootedNative.native_exposedOnlyPorts code hcode hseed 0 []
    q e tile (by rwa [← hseedEq]) (by rwa [← hseedEq]) label hface

/-- Contrapositive exposure, retaining the actual input label. -/
theorem occupied_of_input (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3)
    (tile : PhysicalTile 3 String) (input : Direction 3) (label : String)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position = some tile)
    (hface : tile input = some label)
    (hnotExposed : ¬ (input = zp ∧ R5SeedRootedNative.portP label)) :
    ∃ neighbour, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position input) = some neighbour := by
  cases hneighbour : (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position input) with
  | some neighbour => exact ⟨neighbour,rfl⟩
  | none =>
    have hback : (R5StarConstruction.simulator code hcode hseed 0 []).seed
        (Position.translate input.opposite.step (nbr position input)) = some tile := by
      change (R5StarConstruction.simulator code hcode hseed 0 []).seed
        (nbr (nbr position input) input.opposite) = some tile
      rw [nbr_nbr_opposite]
      exact hvalue
    have hface' : tile input.opposite.opposite = some label := by
      simpa only [Direction.opposite_opposite] using hface
    obtain ⟨hdown,hport⟩ := exposed_only_ports code hcode hseed
      (nbr position input) input.opposite tile hneighbour hback label hface'
    have hup : input = zp := by
      have h := congrArg Direction.opposite hdown
      have hvertical : R5SeedRooted.zDown.opposite = (zp : Direction 3) := rfl
      simpa only [Direction.opposite_opposite,hvertical] using h
    exact False.elim (hnotExposed ⟨hup,hport⟩)

/-- Every non-upward nonblank source input has an occupied predecessor at
every initialized alias, including the actual singleton centre. -/
theorem occupied_of_input_ne_zp (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (position : Position 3)
    (tile : PhysicalTile 3 String) (input : Direction 3) (label : String)
    (hvalue : (R5StarConstruction.simulator code hcode hseed 0 []).seed position = some tile)
    (hface : tile input = some label) (hinput : input ≠ zp) :
    ∃ neighbour, (R5StarConstruction.simulator code hcode hseed 0 []).seed
      (nbr position input) = some neighbour :=
  occupied_of_input code hcode hseed position tile input label hvalue hface
    (fun h => hinput h.1)

end Tile.Section4.Round3.R5StarOrientationSeed

#check Tile.Section4.Round3.R5StarOrientationSeed.occupied_of_input
#print axioms Tile.Section4.Round3.R5StarOrientationSeed.occupied_of_input
