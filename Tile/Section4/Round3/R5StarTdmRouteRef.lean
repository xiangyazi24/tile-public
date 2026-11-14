/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5StarTdmStationRef
import Tile.Section4.Round3.R5StarTdnRouteOrient

/-!
# The TDM keyed routes are the TDN route blocks, TDM-spelled, and they are oriented

The TDM route roles (`TdmStructuralRouteShear.shearedRoleTile j μ p r`) are the local role tiles
of the TDN route (`R5TdnRouteJ.roleTileL r`, the same role grammar and shear) spelled by the TDM
route spelling `spellTM j μ p` (`roleTileL_spellM`).  Hence (`mem_route_cases`) every TDM route
tile is `rTileM j μ p en = relabel (spellTM j μ p) en.t` for a block entry `en ∈ R5TdnRouteJ.allE`
(`R5StarTdnRouteOrient.role_ent`), and (**`route_oriented`**) it is `OrientedBy RecvTMR` on the
entry's receiving face, where `RecvTMR L d` says that `L` is the TDM spelling of the receiving
label of a block entry with receiving face `d`.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarTdmRouteRef

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.U4.TdmStructuralCore (Pass Mode)
open Tile.Section4.Round3.R5Lift1J (relabel)
open Tile.Section4.Round3.R5Lift1RouteJ (LR tailForkTileR westTileR middleForkTileR)
open Tile.Section4.Round3.R5TdnRouteJ (EntR allE inLabR inFaceR faces_all roleTileU roleTileL
  baseTileL bridgeRoleL tailTileL lowerTileL headTileL clearAndSetL tile2R relabel_setFaceR
  serialTile_relabel crossedL)
open Tile.Section4.U4.TdmStructuralRouteFamily (Role)
open Tile.Section4.U4.TdmStructuralRouteShear (ShearedRole Crossing)
open Tile.Section4.Round3.R5StarFOrientCore (OrientedBy)

/-- The TDM source spelling of a route label of pass `j`, mode `μ`, parity `p`. -/
def spellTM (j : Pass) (μ : Mode) (p : Bool) : LR → String
  | .resetStart => TdmStructuralRouteFamily.resetStart j μ p
  | .tailEdge i => TdmStructuralRouteFamily.tailEdge j μ p i
  | .tailFork => TdmStructuralRouteFamily.tailFork j μ p
  | .lowerStart f => TdmStructuralRouteFamily.lowerStart j μ p f
  | .lowerEdge f i => TdmStructuralRouteFamily.lowerEdge j μ p f i
  | .westIn => TdmStructuralRouteFamily.westIn j μ p
  | .westEdge i => TdmStructuralRouteFamily.westEdge j μ p i
  | .westArrive => TdmStructuralRouteFamily.westArrive j μ p
  | .upperStart => TdmStructuralRouteFamily.upperStart j μ p
  | .headEdge i => TdmStructuralRouteFamily.headEdge j μ p i
  | .launch => TdmStructuralRouteFamily.nextLaunch j μ p
  | .shear l k => FamilyF0TdmStructural.shearSpelling (spellTM j μ p l) k
  | .missing => "<missing-crossing>"

theorem roleTileU_spellM (j : Pass) (μ : Mode) (p : Bool) (r : Role) :
    relabel (spellTM j μ p) (roleTileU r) = TdmStructuralRouteFamily.roleTile j μ p r := by
  cases r with
  | tail i => rw [roleTileU, tailTileL, serialTile_relabel]; rfl
  | tailFork =>
    funext e; simp only [roleTileU, relabel, tailForkTileR, TdmStructuralRouteFamily.roleTile,
      TdmStructuralRouteFamily.tailForkTile]; split_ifs <;> rfl
  | lowerFirst i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | lowerMiddle i => rw [roleTileU, lowerTileL, serialTile_relabel]; rfl
  | west i =>
    funext e; simp only [roleTileU, relabel, westTileR, TdmStructuralRouteFamily.roleTile,
      TdmStructuralRouteFamily.westTile]; split_ifs <;> rfl
  | middleFork =>
    funext e; simp only [roleTileU, relabel, middleForkTileR, TdmStructuralRouteFamily.roleTile,
      TdmStructuralRouteFamily.middleForkTile]; split_ifs <;> rfl
  | head i => rw [roleTileU, headTileL, serialTile_relabel]; rfl

theorem shearBridgeR (j : Pass) (μ : Mode) (p : Bool) (crossed : LR) (k : ℕ)
    (i o : Direction 3) :
    relabel (spellTM j μ p) (tile2R i (.shear crossed k) o (.shear crossed (k + 1))) =
      FamilyF0TdmStructural.shearBridgeTile (spellTM j μ p crossed) k i o := by
  funext e
  simp only [relabel, tile2R, FamilyF0TdmStructural.shearBridgeTile]
  split_ifs <;> rfl

/-- **The local role tiles spelled are the TDM source role tiles.** -/
theorem roleTileL_spellM (j : Pass) (μ : Mode) (p : Bool) (r : ShearedRole) :
    relabel (spellTM j μ p) (roleTileL r) = TdmStructuralRouteShear.shearedRoleTile j μ p r := by
  cases r with
  | base r =>
    have hb := roleTileU_spellM j μ p
    cases r with
    | lowerFirst i =>
      simp only [roleTileL, baseTileL, TdmStructuralRouteShear.shearedRoleTile,
        TdmStructuralRouteShear.baseTile]
      have h := hb (.lowerFirst i)
      simp only [roleTileU, TdmStructuralRouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, TdmStructuralRouteShear.clearAndSet] <;> rfl
    | lowerMiddle i =>
      simp only [roleTileL, baseTileL, TdmStructuralRouteShear.shearedRoleTile,
        TdmStructuralRouteShear.baseTile]
      have h := hb (.lowerMiddle i)
      simp only [roleTileU, TdmStructuralRouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, TdmStructuralRouteShear.clearAndSet] <;> rfl
    | head i =>
      simp only [roleTileL, baseTileL, TdmStructuralRouteShear.shearedRoleTile,
        TdmStructuralRouteShear.baseTile]
      have h := hb (.head i)
      simp only [roleTileU, TdmStructuralRouteFamily.roleTile] at h
      split_ifs <;> simp only [clearAndSetL, relabel_setFaceR, h, Option.map_some,
        Option.map_none, TdmStructuralRouteShear.clearAndSet] <;> rfl
    | tail i => exact hb (.tail i)
    | tailFork => exact hb .tailFork
    | west i => exact hb (.west i)
    | middleFork => exact hb .middleFork
  | bridge c k =>
    cases c <;>
    simp only [roleTileL, bridgeRoleL, TdmStructuralRouteShear.shearedRoleTile,
      TdmStructuralRouteShear.bridgeTile] <;>
    split_ifs <;> rw [shearBridgeR] <;> rfl

/-! ## The TDM route tiles are block entry tiles, oriented -/

/-- The String tile of a block entry in the TDM context `(j, μ, p)`. -/
def rTileM (j : Pass) (μ : Mode) (p : Bool) (en : EntR) : PhysicalTile 3 String :=
  relabel (spellTM j μ p) en.t

/-- **Every TDM route tile is a block entry tile.** -/
theorem mem_route_cases (t : PhysicalTile 3 String)
    (ht : t ∈ TdmStructuralRouteShear.shearedRouteFamily.stock) :
    ∃ j μ p en, en ∈ allE ∧ t = rTileM j μ p en := by
  obtain ⟨⟨⟨j, μ, p⟩, r⟩, rfl⟩ := Family.mem_stock.mp ht
  obtain ⟨en, hen, he⟩ := R5StarTdnRouteOrient.role_ent r
  refine ⟨j, μ, p, en, hen, ?_⟩
  change TdmStructuralRouteShear.shearedRoleTile j μ p r = _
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

end Tile.Section4.Round3.R5StarTdmRouteRef

#print axioms Tile.Section4.Round3.R5StarTdmRouteRef.roleTileL_spellM
#print axioms Tile.Section4.Round3.R5StarTdmRouteRef.mem_route_cases
#print axioms Tile.Section4.Round3.R5StarTdmRouteRef.route_oriented
