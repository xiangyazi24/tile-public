/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Passes.Tdm.StationRef
import Tile.Construction.Passes.Tdn.RouteOrient

/-!
# The TDM keyed routes are the TDN route blocks, TDM-spelled, and they are oriented

The TDM route roles (`Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile j μ p r`) are the
local role tiles of the TDN route (`Tile.Construction.Passes.Tdn.RouteJ.roleTileL r`, the same role
grammar and shear) spelled by the TDM route spelling `spellTM j μ p` (`roleTileL_spellM`).  Hence
(`mem_route_cases`) every TDM route tile is `rTileM j μ p en = relabel (spellTM j μ p) en.t` for a
block entry `en ∈ Tile.Construction.Passes.Tdn.RouteJ.allE`
(`Tile.Construction.Passes.Tdn.RouteOrient.role_ent`), and (**`route_oriented`**) it is `OrientedBy
RecvTMR` on the entry's receiving face, where `RecvTMR L d` says that `L` is the TDM spelling of the
receiving label of a block entry with receiving face `d`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdm.Core (Pass Mode)
open Tile.Construction.Passes.Lift.Lift1J (relabel)
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tailForkTileR westTileR middleForkTileR)
open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR inFaceR faces_all roleTileU roleTileL
  baseTileL bridgeRoleL tailTileL lowerTileL headTileL clearAndSetL tile2R relabel_setFaceR
  serialTile_relabel crossedL)
open Tile.Construction.Passes.Tdm.RouteFamily (Role)
open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)
open Tile.Construction.Family.FOrientCore (OrientedBy)

/-- The TDM source spelling of a route label of pass `j`, mode `μ`, parity `p`. -/
def spellTM (j : Pass) (μ : Mode) (p : Bool) : LR → String
  | .resetStart => Tile.Construction.Passes.Tdm.RouteFamily.resetStart j μ p
  | .tailEdge i => Tile.Construction.Passes.Tdm.RouteFamily.tailEdge j μ p i
  | .tailFork => Tile.Construction.Passes.Tdm.RouteFamily.tailFork j μ p
  | .lowerStart f => Tile.Construction.Passes.Tdm.RouteFamily.lowerStart j μ p f
  | .lowerEdge f i => Tile.Construction.Passes.Tdm.RouteFamily.lowerEdge j μ p f i
  | .westIn => Tile.Construction.Passes.Tdm.RouteFamily.westIn j μ p
  | .westEdge i => Tile.Construction.Passes.Tdm.RouteFamily.westEdge j μ p i
  | .westArrive => Tile.Construction.Passes.Tdm.RouteFamily.westArrive j μ p
  | .upperStart => Tile.Construction.Passes.Tdm.RouteFamily.upperStart j μ p
  | .headEdge i => Tile.Construction.Passes.Tdm.RouteFamily.headEdge j μ p i
  | .launch => Tile.Construction.Passes.Tdm.RouteFamily.nextLaunch j μ p
  | .shear l k => Tile.Construction.Family.F0Tdm.shearSpelling (spellTM j μ p l) k
  | .missing => "<missing-crossing>"

theorem roleTileU_spellM (j : Pass) (μ : Mode) (p : Bool) (r : Role) :
    relabel (spellTM j μ p) (roleTileU r) = Tile.Construction.Passes.Tdm.RouteFamily.roleTile j μ p
        r := by
  cases r with
  | tail i => rw [roleTileU, tailTileL, serialTile_relabel]; rfl
  | tailFork =>
    funext e; simp only [roleTileU, relabel, tailForkTileR,
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.tailForkTile]; split_ifs <;> rfl
  | lowerFirst i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | lowerMiddle i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | west i =>
    funext e; simp only [roleTileU, relabel, westTileR,
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.westTile]; split_ifs <;> rfl
  | middleFork =>
    funext e; simp only [roleTileU, relabel, middleForkTileR,
        Tile.Construction.Passes.Tdm.RouteFamily.roleTile,
      Tile.Construction.Passes.Tdm.RouteFamily.middleForkTile]; split_ifs <;> rfl
  | head i => rw [roleTileU, headTileL, serialTile_relabel]; rfl

theorem shearBridgeR (j : Pass) (μ : Mode) (p : Bool) (crossed : LR) (k : ℕ)
    (i o : Direction 3) :
    relabel (spellTM j μ p) (tile2R i (.shear crossed k) o (.shear crossed (k + 1))) =
      Tile.Construction.Family.F0Tdm.shearBridgeTile (spellTM j μ p crossed) k i o := by
  funext e
  simp only [relabel, tile2R, Tile.Construction.Family.F0Tdm.shearBridgeTile]
  split_ifs <;> rfl

/-- **The local role tiles spelled are the TDM source role tiles.** -/
theorem roleTileL_spellM (j : Pass) (μ : Mode) (p : Bool) (r : ShearedRole) :
    relabel (spellTM j μ p) (roleTileL r) = Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile
        j μ p r := by
  cases r with
  | base r =>
    have hb := roleTileU_spellM j μ p
    cases r with
    | lowerFirst i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
        Tile.Construction.Passes.Tdm.RouteShear.baseTile]
      have h := hb (.lowerFirst i)
      simp only [roleTileU, Tile.Construction.Passes.Tdm.RouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdm.RouteShear.clearAndSet] <;> rfl
    | lowerMiddle i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
        Tile.Construction.Passes.Tdm.RouteShear.baseTile]
      have h := hb (.lowerMiddle i)
      simp only [roleTileU, Tile.Construction.Passes.Tdm.RouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdm.RouteShear.clearAndSet] <;> rfl
    | head i =>
      simp only [roleTileL, baseTileL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
        Tile.Construction.Passes.Tdm.RouteShear.baseTile]
      have h := hb (.head i)
      simp only [roleTileU, Tile.Construction.Passes.Tdm.RouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, Tile.Construction.Passes.Tdm.RouteShear.clearAndSet] <;> rfl
    | tail i => exact hb (.tail i)
    | tailFork => exact hb .tailFork
    | west i => exact hb (.west i)
    | middleFork => exact hb .middleFork
  | bridge c k =>
    cases c <;>
    simp only [roleTileL, bridgeRoleL, Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile,
      Tile.Construction.Passes.Tdm.RouteShear.bridgeTile] <;>
    split_ifs <;> rw [shearBridgeR] <;> rfl

/-! ## The TDM route tiles are block entry tiles, oriented -/

/-- The String tile of a block entry in the TDM context `(j, μ, p)`. -/
def rTileM (j : Pass) (μ : Mode) (p : Bool) (en : EntR) : PhysicalTile 3 String :=
  relabel (spellTM j μ p) en.t

/-- **Every TDM route tile is a block entry tile.** -/
theorem mem_route_cases (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Passes.Tdm.RouteShear.shearedRouteFamily.stock) :
    ∃ j μ p en, en ∈ allE ∧ t = rTileM j μ p en := by
  obtain ⟨⟨⟨j, μ, p⟩, r⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  obtain ⟨en, hen, he⟩ := Tile.Construction.Passes.Tdn.RouteOrient.role_ent r
  refine ⟨j, μ, p, en, hen, ?_⟩
  change Tile.Construction.Passes.Tdm.RouteShear.shearedRoleTile j μ p r = _
  rw [← roleTileL_spellM, rTileM, he]

/-- `L` is a TDM route label received on `d`. -/
def RecvTMR (L : String) (d : Direction 3) : Prop :=
  ∃ (j : Pass) (μ : Mode) (p : Bool) (en : EntR), en ∈ allE ∧
    spellTM j μ p (inLabR en) = L ∧ en.ind = d

/-- **Every TDM route entry tile is oriented on its receiving face.** -/
theorem route_oriented (j : Pass) (μ : Mode) (p : Bool) (en : EntR) (hen : en ∈ allE) :
    OrientedBy RecvTMR (rTileM j μ p en) en.ind := by
  obtain ⟨hin, hface⟩ := faces_all en hen
  constructor
  · intro L h
    change (en.t en.ind).map (spellTM j μ p) = some L at h
    rw [inFaceR en hin, Option.map_some, Option.some.injEq] at h
    exact ⟨j, μ, p, en, hen, h, rfl⟩
  · intro e L h he
    change (en.t e).map (spellTM j μ p) = some L at h
    rcases hface e with hb | hind | ⟨n, hn, he', hl⟩
    · rw [hb] at h; cases h
    · exact absurd hind he
    · rw [hl, Option.map_some, Option.some.injEq] at h
      refine ⟨j, μ, p, n, hn, h, ?_⟩
      rw [he', Direction.opposite_opposite]

theorem in_some (j : Pass) (μ : Mode) (p : Bool) (en : EntR) (hen : en ∈ allE) :
    (rTileM j μ p en en.ind).isSome = true := by
  change ((en.t en.ind).map (spellTM j μ p)).isSome = true
  rw [Option.isSome_map]
  exact (faces_all en hen).1

end Tile.Construction.Passes.Tdm.RouteRef

#print axioms Tile.Construction.Passes.Tdm.RouteRef.roleTileL_spellM
#print axioms Tile.Construction.Passes.Tdm.RouteRef.mem_route_cases
#print axioms Tile.Construction.Passes.Tdm.RouteRef.route_oriented
