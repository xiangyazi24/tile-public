/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Tower.Materials
import Tile.Simulation.CommitMacrostepCertificate

/-! # The lineage certificate at the tower limit

The limit history, ancestry and chosen materials are the checked level
snapshot constructions. Decoder continuity gives the exact target omega
limit; the existing clean/root producer supplies universal root ownership.
No stage embedding or material choice is replaced here.
-/
set_option autoImplicit false
namespace Tile.Construction.Tower.Sites
open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource
open Tile.Construction.Tower.RecordReindex
noncomputable section
attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData
variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
namespace TowerData
variable (T : TowerData code hcode hseed)

/-- The fixed finite-block decoder commutes with this certified tower's union. -/
theorem limit_decode_eq :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        T.finish.1 =
      (T.run.limitState (code.system hcode)).1 := by
  rw [T.hfinish]
  change (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
      T.chain.toOmegaChain.limit =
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
    change (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        T.finish.1
      (AuthSource.reindex (T.g (T.NY y)) (T.reg _ (T.XY y))).owner = some tile
    rw [owner_reindex]
    exact ht

end TowerData
end
end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms TowerData.limit_decode_eq
open Tile.Construction.Tower.Sites in
#print axioms TowerData.lineageL
open Tile.Construction.Tower.Sites in
#check @TowerData.lineageL
