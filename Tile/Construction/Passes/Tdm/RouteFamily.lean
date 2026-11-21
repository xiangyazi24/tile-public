/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Tdm.ForkFamily
public import Tile.Construction.Passes.Delay.Route
public import Tile.Construction.Passes.Delay.NorthSpelling

@[expose] public section


/-!
The finite physical-role grammar of the standard keyed R1 return route used
by every TDM pass.  Route length changes translated occurrences only.  Its
tile types come from one reset tail, one tail fork, the first and middle
lower-reset shapes, a 30-cell west chain, one middle fork, and one head path.

This follows `design-round4/B/lift.keyed_route`: the `#TDMj` key is appended
before the `~D`/`~T` mode suffix; the first reset-start and last receiver
launch are then the two explicit overrides.  No generated row index or
frozen stock key occurs in the family.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.RouteFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdm.Core
open Tile.Construction.Family.F0Tdm
open Tile.Construction.Passes.Delay.StructuralRouteGeometry

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt
abbrev Params := Pass × Mode × Parity

def point (xs : List Pt) (i : Fin xs.length) : Pt := xs[i.val]'i.isLt

def prior (xs : List Pt) (producer : Pt) (i : Fin xs.length) : Pt :=
  if i.val = 0 then producer else point xs ⟨i.val - 1, by omega⟩

/-- Generic two-face source serial tile, specialized below to exact TDM
String labels. -/
def serialTile (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) : PhysicalTile 3 String :=
  let here := point xs i
  let prev := prior xs producer i
  let inLabel := if i.val = 0 then incoming else edge (i.val - 1)
  let outFace :=
    if h : i.val + 1 < xs.length then
      some (Tile.Construction.Passes.Fan.StructuralGuide.toward here
        (point xs ⟨i.val + 1, h⟩), edge i.val)
    else finalPort
  fun e =>
    if e = Tile.Construction.Passes.Fan.StructuralGuide.toward here prev then
      some inLabel
    else match outFace with
      | some (d,g) => if e = d then some g else none
      | none => none

def routeKey (j : Pass) : String := "TDM" ++ toString (j.val + 1)

def keyed (j : Pass) (mu : Mode) (base : String) : String :=
  modeSpell mu (base ++ "#" ++ routeKey j)

def routeLabel (j : Pass) (mu : Mode) (family : String)
    (fields : List String) : String :=
  keyed j mu ("c43-r1-" ++ family ++ "[" ++ String.intercalate "," fields ++ "]")

def resetStart (j : Pass) (mu : Mode) (p : Parity) : String :=
  modeSpell mu ("c43-r1-reset-start[" ++ parityName p ++ "," ++
    routeKey j ++ "]")

def tailEdge (j : Pass) (mu : Mode) (p : Parity) (i : Nat) : String :=
  routeLabel j mu "edge" ["tail",parityName p,toString i]

def tailFork (j : Pass) (mu : Mode) (p : Parity) : String :=
  routeLabel j mu "reset-tail-fork" [parityName p]

def lowerStart (j : Pass) (mu : Mode) (p : Parity) (first : Bool) : String :=
  routeLabel j mu "reset-lower"
    [parityName p, if first then "first" else "middle"]

def lowerEdge (j : Pass) (mu : Mode) (p : Parity)
    (first : Bool) (i : Nat) : String :=
  routeLabel j mu "edge"
    ["lower",parityName p,if first then "first" else "middle",toString i]

def westIn (j : Pass) (mu : Mode) (p : Parity) : String :=
  routeLabel j mu "reset-west-in" [parityName p]

def westEdge (j : Pass) (mu : Mode) (p : Parity) (i : Nat) : String :=
  routeLabel j mu "edge" ["west",parityName p,toString i]

def westArrive (j : Pass) (mu : Mode) (p : Parity) : String :=
  routeLabel j mu "reset-arrive" [parityName p]

def upperStart (j : Pass) (mu : Mode) (p : Parity) : String :=
  routeLabel j mu "reset-upper" [parityName p]

def headEdge (j : Pass) (mu : Mode) (p : Parity) (i : Nat) : String :=
  routeLabel j mu "edge" ["head",parityName p,toString i]

def delayParity (p : Parity) : Tile.Construction.Passes.Delay.Control.Parity :=
  if p then .odd else .even

def delayMode (mu : Mode) : Tile.Construction.Passes.Delay.Control.Mode :=
  if mu then .T else .D

/-- Exact receiver launch exposed after mode suffixing the route. -/
def nextLaunch (j : Pass) (mu : Mode) (p : Parity) : String :=
  if h : j.val < 2 then
    Tile.Construction.Passes.Tdm.North.lo ⟨j.val + 1, by omega⟩ mu (!p) 3
  else
    Tile.Construction.Passes.Delay.NorthSpelling.spell (delayMode mu)
      (.lo (delayParity (!p))
        Tile.Construction.Passes.Delay.Control.initial 3)

def tailTile (j : Pass) (mu : Mode) (p : Parity)
    (i : Fin (tailPoints 31 0 false).length) : PhysicalTile 3 String :=
  serialTile (tailPoints 31 0 false) (31,1,0) (resetStart j mu p)
    (tailEdge j mu p) (some (xm,tailFork j mu p)) i

def tailForkTile (j : Pass) (mu : Mode) (p : Parity) : PhysicalTile 3 String :=
  fun e =>
    if e = xp then some (tailFork j mu p)
    else if e = zm then some (lowerStart j mu p true)
    else if e = zp then some (upperStart j mu p)
    else none

def lowerTile (j : Pass) (mu : Mode) (p : Parity) (first : Bool)
    (i : Fin (lowerPoints 31 0 first).length) : PhysicalTile 3 String :=
  serialTile (lowerPoints 31 0 first) (31,8,5)
    (lowerStart j mu p first) (lowerEdge j mu p first)
    (some (xm,westIn j mu p)) i

def westTile (j : Pass) (mu : Mode) (p : Parity)
    (i : Fin 30) : PhysicalTile 3 String := fun e =>
  let incoming := if i.val = 0 then westIn j mu p else westEdge j mu p (i.val - 1)
  let outgoing := if _h : i.val + 1 < 30 then westEdge j mu p i.val
    else westArrive j mu p
  if e = xp then some incoming else if e = xm then some outgoing else none

def middleForkTile (j : Pass) (mu : Mode) (p : Parity) : PhysicalTile 3 String :=
  fun e =>
    if e = xp then some (westArrive j mu p)
    else if e = zm then some (lowerStart j mu p false)
    else if e = zp then some (upperStart j mu p)
    else none

def headTile (j : Pass) (mu : Mode) (p : Parity)
    (i : Fin (headPoints (-1) 0).length) : PhysicalTile 3 String :=
  serialTile (headPoints (-1) 0) (-1,8,5) (upperStart j mu p)
    (headEdge j mu p) (some (zp,nextLaunch j mu p)) i

/-- Exactly the physical role types that can occur in any source route of
length one through five. -/
inductive Role where
  | tail (i : Fin (tailPoints 31 0 false).length)
  | tailFork
  | lowerFirst (i : Fin (lowerPoints 31 0 true).length)
  | lowerMiddle (i : Fin (lowerPoints 31 0 false).length)
  | west (i : Fin 30)
  | middleFork
  | head (i : Fin (headPoints (-1) 0).length)
  deriving Fintype

def roleTile (j : Pass) (mu : Mode) (p : Parity) : Role → PhysicalTile 3 String
  | .tail i => tailTile j mu p i
  | .tailFork => tailForkTile j mu p
  | .lowerFirst i => lowerTile j mu p true i
  | .lowerMiddle i => lowerTile j mu p false i
  | .west i => westTile j mu p i
  | .middleFork => middleForkTile j mu p
  | .head i => headTile j mu p i

end Tile.Construction.Passes.Tdm.RouteFamily
