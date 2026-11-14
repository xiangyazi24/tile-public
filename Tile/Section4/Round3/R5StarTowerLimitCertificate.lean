/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTowerMaterials
import Tile.Simulation.CommitMacrostepCertificate

/-! # The lineage certificate at the tower limit

The limit history, ancestry and chosen materials are the checked level
snapshot constructions. Decoder continuity gives the exact target omega
limit; the existing clean/root producer supplies universal root ownership.
No stage embedding or material choice is replaced here.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.R5StarTowerSites
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Section4.U4
open R5StarHistory R5StarSource R5StarAdm0 R5StarOutgoingSource R5StarRecordReindex
noncomputable section
attribute [local irreducible] Inventory.stock R5Inventory.r5Inventory
  P5SeamRepair.r5InventorySeam DelayDepositRepairStock.starInventory
  DelayDepositRepairStock.E DelayDepositRepairStock.N
attribute [local irreducible] R5StarConstruction.simulator R5StarConstruction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
namespace TowerData
variable (T : TowerData code hcode hseed)

/-- The fixed finite-block decoder commutes with this certified tower's union. -/
theorem limit_decode_eq :
    (representation code hcode hseed).represented Paper.GridLayout.slice T.finish.1 =
      (T.run.limitState (code.system hcode)).1 := by
  rw [T.hfinish]
  change (representation code hcode hseed).represented Paper.GridLayout.slice T.chain.toOmegaChain.limit =
    (T.run.toOmegaChain (code.system hcode)).limit
  rw [← Representation.representedOmega_limit]
  exact CommitMacrostepCertificate.omegaChain_limit_congr (funext fun n => (T.cs n).decode_eq)

/-- The limit is certified by the same snapshot records and actual materials. -/
def lineageL (clean : CleanAndRootOwnership code hcode hseed) :
    LineageCertificate code hcode hseed T.finish (T.run.limitState (code.system hcode)) where
  history := T.LH
  raw := T.rawL
  ancestry := T.ancL
  materials := T.materialsL
  roots := (clean T.finish T.LH T.rawL T.ancL T.materialsL).1
  decode_eq := T.limit_decode_eq
  owner_decoded y := by
    obtain ⟨tile,ht⟩ := T.dec_owner (T.NY y) (T.XY y)
    refine ⟨tile,?_⟩
    rw [← T.limit_decode_eq]
    change (representation code hcode hseed).represented Paper.GridLayout.slice T.finish.1
      (AuthSource.reindex (T.g (T.NY y)) (T.reg _ (T.XY y))).owner = some tile
    rw [owner_reindex]
    exact ht

end TowerData
end
end Tile.Section4.Round3.R5StarTowerSites

open Tile.Section4.Round3.R5StarTowerSites in
#print axioms TowerData.limit_decode_eq
open Tile.Section4.Round3.R5StarTowerSites in
#print axioms TowerData.lineageL
open Tile.Section4.Round3.R5StarTowerSites in
#check @TowerData.lineageL
