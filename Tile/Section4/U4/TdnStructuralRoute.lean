/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.TdnStructuralStation
public import Tile.Section4.U4.TdmStructuralRouteOrder

@[expose] public section


/-! R5 TDN keyed return route: generic serial geometry and five shear crossings,
with formulaic TDN keys and direct Q6SER launch on the final pass. -/
set_option autoImplicit false
namespace Tile.Section4.U4.TdnStructuralRoute
open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4.TdnStructuralCore
open Tile.Section4.U4.TdnStructuralStation (shearBridgeTile)
open Tile.Section4.U4.FamilyF0TdmStructural (withFace)
open Tile.Section4.U4.DelayStructuralRouteGeometry
open Tile.Section4.U4.TdmStructuralRouteFamily (serialTile)
abbrev Role := Tile.Section4.U4.TdmStructuralRouteFamily.Role
abbrev Crossing := Tile.Section4.U4.TdmStructuralRouteShear.Crossing
abbrev ShearedRole := Tile.Section4.U4.TdmStructuralRouteShear.ShearedRole
def keyed (j : Pass) (base : String) : String :=
  base ++ "#" ++ keyName j

def routeLabel (j : Pass) (family : String)
    (fields : List String) : String :=
  keyed j ("c43-r1-" ++ family ++ "[" ++ String.intercalate "," fields ++ "]")

def tailEdge (j : Pass) (p : Parity) (i : Nat) : String :=
  routeLabel j "edge" ["tail",parityName p,toString i]

def tailFork (j : Pass) (p : Parity) : String :=
  routeLabel j "reset-tail-fork" [parityName p]

def lowerStart (j : Pass) (p : Parity) (first : Bool) : String :=
  routeLabel j "reset-lower"
    [parityName p, if first then "first" else "middle"]

def lowerEdge (j : Pass) (p : Parity)
    (first : Bool) (i : Nat) : String :=
  routeLabel j "edge"
    ["lower",parityName p,if first then "first" else "middle",toString i]

def westIn (j : Pass) (p : Parity) : String :=
  routeLabel j "reset-west-in" [parityName p]

def westEdge (j : Pass) (p : Parity) (i : Nat) : String :=
  routeLabel j "edge" ["west",parityName p,toString i]

def westArrive (j : Pass) (p : Parity) : String :=
  routeLabel j "reset-arrive" [parityName p]

def upperStart (j : Pass) (p : Parity) : String :=
  routeLabel j "reset-upper" [parityName p]

def headEdge (j : Pass) (p : Parity) (i : Nat) : String :=
  routeLabel j "edge" ["head",parityName p,toString i]

def tailTile (j : Pass) (p : Parity)
    (i : Fin (tailPoints 31 0 false).length) : PhysicalTile 3 String :=
  serialTile (tailPoints 31 0 false) (31,1,0) (resetStart j p)
    (tailEdge j p) (some (xm,tailFork j p)) i

def tailForkTile (j : Pass) (p : Parity) : PhysicalTile 3 String :=
  fun e =>
    if e = xp then some (tailFork j p)
    else if e = zm then some (lowerStart j p true)
    else if e = zp then some (upperStart j p)
    else none

def lowerTile (j : Pass) (p : Parity) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) : PhysicalTile 3 String :=
  serialTile (lowerPoints 31 0 first) (31,8,5)
    (lowerStart j p first) (lowerEdge j p first)
    (some (xm,westIn j p)) i

def westTile (j : Pass) (p : Parity)
    (i : Fin 30) : PhysicalTile 3 String := fun e =>
  let incoming := if i.val = 0 then westIn j p else westEdge j p (i.val - 1)
  let outgoing := if _h : i.val + 1 < 30 then westEdge j p i.val
    else westArrive j p
  if e = xp then some incoming else if e = xm then some outgoing else none

def middleForkTile (j : Pass) (p : Parity) : PhysicalTile 3 String :=
  fun e =>
    if e = xp then some (westArrive j p)
    else if e = zm then some (lowerStart j p false)
    else if e = zp then some (upperStart j p)
    else none

def headTile (j : Pass) (p : Parity)
    (i : Fin (headPoints (-1) 0).length) : PhysicalTile 3 String :=
  serialTile (headPoints (-1) 0) (-1,8,5) (upperStart j p)
    (headEdge j p) (some (zp,nextLaunch j p)) i

def roleTile (j : Pass) (p : Parity) : Role → PhysicalTile 3 String
  | .tail i => tailTile j p i
  | .tailFork => tailForkTile j p
  | .lowerFirst i => lowerTile j p true i
  | .lowerMiddle i => lowerTile j p false i
  | .west i => westTile j p i
  | .middleFork => middleForkTile j p
  | .head i => headTile j p i

def crossed (j : Pass) (p : Parity) : Crossing → String
  | .lowerFirstUp => lowerEdge j p true 10
  | .lowerFirstDown => lowerEdge j p true 35
  | .lowerMiddleUp => lowerEdge j p false 10
  | .lowerMiddleDown => lowerEdge j p false 35
  | .headUp => headEdge j p 11

def shearLabel (j : Pass) (p : Parity)
    (c : Crossing) (k : Nat) : String :=
  shearSpelling (crossed j p c) k

def clearAndSet (t : PhysicalTile 3 String) (old bridge : Direction 3)
    (g : String) : PhysicalTile 3 String :=
  withFace (withFace t old none) bridge (some g)

/-- Route roles after the source shear has changed the five pairs of cut
endpoints. -/
def baseTile (j : Pass) (p : Parity) :
    Role → PhysicalTile 3 String
  | .lowerFirst i =>
      if i.val = 10 then
        withFace (lowerTile j p true i) yp
          (some (shearLabel j p .lowerFirstUp 0))
      else if i.val = 11 then
        clearAndSet (lowerTile j p true i) ym zp
          (shearLabel j p .lowerFirstUp 7)
      else if i.val = 35 then
        withFace (lowerTile j p true i) ym
          (some (shearLabel j p .lowerFirstDown 0))
      else if i.val = 36 then
        clearAndSet (lowerTile j p true i) yp zm
          (shearLabel j p .lowerFirstDown 7)
      else lowerTile j p true i
  | .lowerMiddle i =>
      if i.val = 10 then
        withFace (lowerTile j p false i) yp
          (some (shearLabel j p .lowerMiddleUp 0))
      else if i.val = 11 then
        clearAndSet (lowerTile j p false i) ym zp
          (shearLabel j p .lowerMiddleUp 7)
      else if i.val = 35 then
        withFace (lowerTile j p false i) ym
          (some (shearLabel j p .lowerMiddleDown 0))
      else if i.val = 36 then
        clearAndSet (lowerTile j p false i) yp zm
          (shearLabel j p .lowerMiddleDown 7)
      else lowerTile j p false i
  | .head i =>
      if i.val = 11 then
        withFace (headTile j p i) yp
          (some (shearLabel j p .headUp 0))
      else if i.val = 12 then
        clearAndSet (headTile j p i) ym zp
          (shearLabel j p .headUp 7)
      else headTile j p i
  | r => roleTile j p r

/-- Seven bridge roles per cut crossing.  At an upward crossing the first
bridge enters from `ym`; later bridge tiles enter from `zp`.  A downward
crossing is the reflected case. -/
def bridgeTile (j : Pass) (p : Parity)
    (c : Crossing) (k : Fin 7) : PhysicalTile 3 String :=
  match c with
  | .lowerFirstUp | .lowerMiddleUp | .headUp =>
      if k.val = 0 then
        shearBridgeTile (crossed j p c) 0 ym zm
      else
        shearBridgeTile (crossed j p c) k.val zp zm
  | .lowerFirstDown | .lowerMiddleDown =>
      if k.val = 0 then
        shearBridgeTile (crossed j p c) 0 yp zp
      else
        shearBridgeTile (crossed j p c) k.val zm zp

def shearedRoleTile (j : Pass) (p : Parity) :
    ShearedRole → PhysicalTile 3 String
  | .base r => baseTile j p r
  | .bridge c k => bridgeTile j p c k

abbrev ShearedRouteIndex := (Pass × Parity) × ShearedRole
/-- All keyed route roles, excluding the downstream LAND receiver. -/
def shearedRouteFamily : Family String where
  Index := ShearedRouteIndex
  fintype := inferInstance
  gen q := shearedRoleTile q.1.1 q.1.2 q.2

/-- Every role already occurs in the two-station source instance. -/
theorem role_witnessed_by_two_station_source (j : Pass) (p : Parity) (r : ShearedRole) :
    shearedRoleTile j p r ∈
      (Tile.Section4.U4.TdmStructuralRouteOrder.shearedRoleOrder 1).map
        (shearedRoleTile j p) := by
  exact List.mem_map.mpr
    ⟨r, Tile.Section4.U4.TdmStructuralRouteOrder.shearedRole_mem_two r, rfl⟩
#print axioms role_witnessed_by_two_station_source
theorem tailTile_first_ym (j : Pass) (p : Parity) :
    tailTile j p ⟨0, by decide⟩ ym = some (resetStart j p) := by
  have hin : Tile.Section4.U4.FanStructuralGuide.toward
      (Tile.Section4.U4.TdmStructuralRouteFamily.point (tailPoints 31 0 false) ⟨0,by decide⟩)
      (Tile.Section4.U4.TdmStructuralRouteFamily.prior (tailPoints 31 0 false) (31,1,0) ⟨0,by decide⟩) = ym := by
    decide
  simp [tailTile,serialTile,hin]

theorem headTile_last_zp (j : Pass) (p : Parity) :
    headTile j p
      ⟨(headPoints (-1) 0).length - 1, by
        have : 0 < (headPoints (-1) 0).length := by decide
        omega⟩ zp = some (nextLaunch j p) := by
  let i : Fin (headPoints (-1) 0).length :=
    ⟨(headPoints (-1) 0).length - 1, by
      have : 0 < (headPoints (-1) 0).length := by decide
      omega⟩
  have hlast : ¬ i.val + 1 < (headPoints (-1) 0).length := by
    dsimp [i]
    omega
  have hin : Tile.Section4.U4.FanStructuralGuide.toward
      (Tile.Section4.U4.TdmStructuralRouteFamily.point (headPoints (-1) 0) i)
      (Tile.Section4.U4.TdmStructuralRouteFamily.prior (headPoints (-1) 0) (-1,8,5) i) ≠ zp := by
    decide
  have hni : zp ≠ Tile.Section4.U4.FanStructuralGuide.toward
      (Tile.Section4.U4.TdmStructuralRouteFamily.point (headPoints (-1) 0) i)
      (Tile.Section4.U4.TdmStructuralRouteFamily.prior (headPoints (-1) 0) (-1,8,5) i) := Ne.symm hin
  change headTile j p i zp = some (nextLaunch j p)
  simp [headTile,serialTile,hlast,hni]

#print axioms tailTile_first_ym
#print axioms headTile_last_zp

end Tile.Section4.U4.TdnStructuralRoute
