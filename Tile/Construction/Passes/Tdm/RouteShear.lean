/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Tdm.RouteFamily

@[expose] public section


/-!
The exact `dz = -7` shear of the standard TDM keyed return-route roles.
The source cut `y = 13` crosses each lower-reset path twice and the head
path once.  Each crossing replaces the old serial edge by seven bridge
tiles and private labels numbered zero through seven.

This is a finite role grammar.  It contains no generated physical-row
registry and does not depend on the route occurrence's translated x
coordinate, which never changes a physical tile type.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdm.Core
open Tile.Construction.Family.F0Tdm
open Tile.Construction.Passes.Tdm.RouteFamily

set_option backward.isDefEq.respectTransparency false in
/-- The five source edges at which a single standard keyed route crosses the
shear cut: two in the first lower path, two in a middle lower path, and one
in the head. -/
inductive Crossing where
  | lowerFirstUp
  | lowerFirstDown
  | lowerMiddleUp
  | lowerMiddleDown
  | headUp
  deriving DecidableEq, Fintype

def crossed (j : Pass) (mu : Mode) (p : Parity) : Crossing → String
  | .lowerFirstUp => lowerEdge j mu p true 10
  | .lowerFirstDown => lowerEdge j mu p true 35
  | .lowerMiddleUp => lowerEdge j mu p false 10
  | .lowerMiddleDown => lowerEdge j mu p false 35
  | .headUp => headEdge j mu p 11

def shearLabel (j : Pass) (mu : Mode) (p : Parity)
    (c : Crossing) (k : Nat) : String :=
  shearSpelling (crossed j mu p c) k

def clearAndSet (t : PhysicalTile 3 String) (old bridge : Direction 3)
    (g : String) : PhysicalTile 3 String :=
  withFace (withFace t old none) bridge (some g)

/-- Route roles after the source shear has changed the five pairs of cut
endpoints. -/
def baseTile (j : Pass) (mu : Mode) (p : Parity) :
    Role → PhysicalTile 3 String
  | .lowerFirst i =>
      if i.val = 10 then
        withFace (lowerTile j mu p true i) yp
          (some (shearLabel j mu p .lowerFirstUp 0))
      else if i.val = 11 then
        clearAndSet (lowerTile j mu p true i) ym zp
          (shearLabel j mu p .lowerFirstUp 7)
      else if i.val = 35 then
        withFace (lowerTile j mu p true i) ym
          (some (shearLabel j mu p .lowerFirstDown 0))
      else if i.val = 36 then
        clearAndSet (lowerTile j mu p true i) yp zm
          (shearLabel j mu p .lowerFirstDown 7)
      else lowerTile j mu p true i
  | .lowerMiddle i =>
      if i.val = 10 then
        withFace (lowerTile j mu p false i) yp
          (some (shearLabel j mu p .lowerMiddleUp 0))
      else if i.val = 11 then
        clearAndSet (lowerTile j mu p false i) ym zp
          (shearLabel j mu p .lowerMiddleUp 7)
      else if i.val = 35 then
        withFace (lowerTile j mu p false i) ym
          (some (shearLabel j mu p .lowerMiddleDown 0))
      else if i.val = 36 then
        clearAndSet (lowerTile j mu p false i) yp zm
          (shearLabel j mu p .lowerMiddleDown 7)
      else lowerTile j mu p false i
  | .head i =>
      if i.val = 11 then
        withFace (headTile j mu p i) yp
          (some (shearLabel j mu p .headUp 0))
      else if i.val = 12 then
        clearAndSet (headTile j mu p i) ym zp
          (shearLabel j mu p .headUp 7)
      else headTile j mu p i
  | r => roleTile j mu p r

/-- Seven bridge roles per cut crossing.  At an upward crossing the first
bridge enters from `ym`; later bridge tiles enter from `zp`.  A downward
crossing is the reflected case. -/
def bridgeTile (j : Pass) (mu : Mode) (p : Parity)
    (c : Crossing) (k : Fin 7) : PhysicalTile 3 String :=
  match c with
  | .lowerFirstUp | .lowerMiddleUp | .headUp =>
      if k.val = 0 then
        shearBridgeTile (crossed j mu p c) 0 ym zm
      else
        shearBridgeTile (crossed j mu p c) k.val zp zm
  | .lowerFirstDown | .lowerMiddleDown =>
      if k.val = 0 then
        shearBridgeTile (crossed j mu p c) 0 yp zp
      else
        shearBridgeTile (crossed j mu p c) k.val zm zp

inductive ShearedRole where
  | base (r : Role)
  | bridge (c : Crossing) (k : Fin 7)
  deriving Fintype

def shearedRoleTile (j : Pass) (mu : Mode) (p : Parity) :
    ShearedRole → PhysicalTile 3 String
  | .base r => baseTile j mu p r
  | .bridge c k => bridgeTile j mu p c k

abbrev ShearedRouteIndex := Params × ShearedRole

/-- The complete finite physical-type family of a sheared standard keyed
return route.  Route length selects occurrences of the middle roles; it does
not add new tile types. -/
def shearedRouteFamily : Tile.Construction.Family.Family String where
  Index := ShearedRouteIndex
  fintype := inferInstance
  gen q := shearedRoleTile q.1.1 q.1.2.1 q.1.2.2 q.2

end Tile.Construction.Passes.Tdm.RouteShear
