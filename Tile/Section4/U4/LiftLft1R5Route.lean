/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.LiftLft1R5Station
public import Tile.Section4.U4.TdmStructuralRouteFamily

@[expose] public section


/-!
The exact source-occurrence grammar of the two R5 LIFT_1 keyed
return routes.  Route length changes translated occurrences only; every
present source label is keyed by the two productive LFT1 final keys, while
the first reset input and final receiver launch are the two source
overrides from `lift.py:keyed_route`.
-/

set_option autoImplicit false

namespace Tile.Section4.U4.LiftLft1R5Route

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.LiftLft1R5Control
open Tile.Section4.U4.LiftLft1R5Spelling
open Tile.Section4.U4.DelayStructuralRouteGeometry

abbrev Pt := Tile.Section4.U4.FanStructuralGuide.Pt

def point (xs : List Pt) (i : Fin xs.length) : Pt := xs[i.val]'i.isLt

def prior (xs : List Pt) (producer : Pt) (i : Fin xs.length) : Pt :=
  if i.val = 0 then producer else point xs ⟨i.val - 1, by omega⟩

def serialTile (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) : PhysicalTile 3 String :=
  let here := point xs i
  let prev := prior xs producer i
  let inLabel := if i.val = 0 then incoming else edge (i.val - 1)
  let outFace :=
    if h : i.val + 1 < xs.length then
      some (Tile.Section4.U4.FanStructuralGuide.toward here
        (point xs ⟨i.val + 1, h⟩), edge i.val)
    else finalPort
  fun e =>
    if e = Tile.Section4.U4.FanStructuralGuide.toward here prev then
      some inLabel
    else match outFace with
      | some (d, g) => if e = d then some g else none
      | none => none

def serialPiece (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String)) :
    List (Position 3 × PhysicalTile 3 String) :=
  (List.finRange xs.length).map fun i =>
    let q := point xs i
    (pos q.1 q.2.1 q.2.2, serialTile xs producer incoming edge finalPort i)

set_option backward.isDefEq.respectTransparency false in
/-- The two productive LIFT_1 final keys from the unmutated controller. -/
inductive RouteKey where
  | D | T
  deriving DecidableEq, Fintype, Repr

def routeKeyName : RouteKey → String
  | .D => "LFT1D"
  | .T => "LFT1T"

def keyed (k : RouteKey) (base : String) : String := base ++ "#" ++ routeKeyName k

def routeLabel (k : RouteKey) (family : String) (fields : List String) : String :=
  keyed k ("c43-r1-" ++ family ++ "[" ++ String.intercalate "," fields ++ "]")

def resetStart (p : Parity) (k : RouteKey) : String :=
  "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ routeKeyName k ++ "]"

def tailEdge (p : Parity) (k : RouteKey) (i : Nat) : String :=
  routeLabel k "edge" ["tail", paritySpell p, toString i]

def tailFork (p : Parity) (k : RouteKey) : String :=
  routeLabel k "reset-tail-fork" [paritySpell p]

def lowerStart (p : Parity) (k : RouteKey) (first : Bool) : String :=
  routeLabel k "reset-lower"
    [paritySpell p, if first then "first" else "middle"]

def lowerEdge (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) : String :=
  routeLabel k "edge"
    ["lower", paritySpell p, if first then "first" else "middle", toString i]

def westIn (p : Parity) (k : RouteKey) : String :=
  routeLabel k "reset-west-in" [paritySpell p]

def westEdge (p : Parity) (k : RouteKey) (i : Nat) : String :=
  routeLabel k "edge" ["west", paritySpell p, toString i]

def westArrive (p : Parity) (k : RouteKey) : String :=
  routeLabel k "reset-arrive" [paritySpell p]

def upperStart (p : Parity) (k : RouteKey) : String :=
  routeLabel k "reset-upper" [paritySpell p]

def headEdge (p : Parity) (k : RouteKey) (i : Nat) : String :=
  routeLabel k "edge" ["head", paritySpell p, toString i]

/-- `lift.py:launch_for` for the next LFT.2 receiver. LIFT_1 itself is
mode-free; the mode suffix occurs only on the receiver-owned launch. -/
def nextLaunch (p : Parity) (k : RouteKey) : String :=
  "c43-r1-north[north17[base,lo[" ++ paritySpell p.flip ++ "," ++
    paritySpell p.flip ++ ":kLFT.2,3]]]~" ++
    (match k with | .D => "D" | .T => "T")

@[simp] theorem nextLaunch_D (p : Parity) :
    nextLaunch p .D =
      "c43-r1-north[north17[base,lo[" ++ paritySpell p.flip ++ "," ++
      paritySpell p.flip ++ ":kLFT.2,3]]]~D" := by cases p <;> decide

@[simp] theorem nextLaunch_T (p : Parity) :
    nextLaunch p .T =
      "c43-r1-north[north17[base,lo[" ++ paritySpell p.flip ++ "," ++
      paritySpell p.flip ++ ":kLFT.2,3]]]~T" := by cases p <;> decide

def tailPiece (p : Parity) (k : RouteKey) (x : Int) :
    List (Position 3 × PhysicalTile 3 String) :=
  serialPiece (tailPoints x 0 false) (x, 1, 0) (resetStart p k)
    (tailEdge p k) (some (xm, tailFork p k))

def tailForkTile (p : Parity) (k : RouteKey) : PhysicalTile 3 String := fun e =>
  if e = xp then some (tailFork p k)
  else if e = zm then some (lowerStart p k true)
  else if e = zp then some (upperStart p k)
  else none

def lowerPiece (p : Parity) (k : RouteKey) (first : Bool) (x : Int) :
    List (Position 3 × PhysicalTile 3 String) :=
  serialPiece (lowerPoints x 0 first) (x, 8, 5) (lowerStart p k first)
    (lowerEdge p k first) (some (xm, westIn p k))

def westTile (p : Parity) (k : RouteKey) (i : Fin 30) : PhysicalTile 3 String := fun e =>
  let incoming := if i.val = 0 then westIn p k else westEdge p k (i.val - 1)
  let outgoing := if _h : i.val + 1 < 30 then westEdge p k i.val else westArrive p k
  if e = xp then some incoming else if e = xm then some outgoing else none

def westPiece (p : Parity) (k : RouteKey) (x : Int) :
    List (Position 3 × PhysicalTile 3 String) :=
  (List.finRange 30).map fun i =>
    (pos (x - 2 - (i.val : Int)) 8 5, westTile p k i)

def middleForkTile (p : Parity) (k : RouteKey) : PhysicalTile 3 String := fun e =>
  if e = xp then some (westArrive p k)
  else if e = zm then some (lowerStart p k false)
  else if e = zp then some (upperStart p k)
  else none

def headPiece (p : Parity) (k : RouteKey) :
    List (Position 3 × PhysicalTile 3 String) :=
  serialPiece (headPoints (-1) 0) (-1, 8, 5) (upperStart p k)
    (headEdge p k) (some (zp, nextLaunch p k))

def segmentPiece (p : Parity) (k : RouteKey) (first : Bool) (j : Nat) :
    List (Position 3 × PhysicalTile 3 String) :=
  let x : Int := 32 * (j : Int) - 1
  lowerPiece p k first x ++ westPiece p k x ++
    [(pos (x - 32) 8 5, middleForkTile p k)]

/-- Route for an arbitrary positive number of source stations. The frozen
stock needs only lengths one through five because longer routes repeat the
same physical role types at translated x positions. -/
def routePieceN (p : Parity) (k : RouteKey) (n : Nat) :
    List (Position 3 × PhysicalTile 3 String) :=
  let xLast : Int := 32 * (n : Int) - 1
  tailPiece p k xLast ++ [(pos xLast 8 5, tailForkTile p k)] ++
    ((List.range n).reverse.flatMap fun i =>
      let j := i + 1
      segmentPiece p k (decide (j = n)) j) ++
    headPiece p k

def routePiece (p : Parity) (k : RouteKey) (n0 : Fin 5) :
    List (Position 3 × PhysicalTile 3 String) :=
  routePieceN p k (n0.val + 1)

abbrev RouteIndex :=
  Sigma fun x : Parity × RouteKey × Fin 5 => Fin (routePiece x.1 x.2.1 x.2.2).length

def routeTile (i : RouteIndex) : PhysicalTile 3 String :=
  ((routePiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt).2

opaque routeIndexFintype : Fintype RouteIndex := inferInstance

def routeFamily : Family String where
  Index := RouteIndex
  fintype := routeIndexFintype
  gen := routeTile

#print axioms nextLaunch_D
#print axioms nextLaunch_T

end Tile.Section4.U4.LiftLft1R5Route
