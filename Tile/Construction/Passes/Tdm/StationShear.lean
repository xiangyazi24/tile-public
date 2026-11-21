/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Tdm.RouteShear
public import Tile.Construction.Passes.Tdm.North

@[expose] public section


/-!
The outer `dz = -7` shear of every source-native TDM station.  This is
separate from the two one-cell north17 repairs already present in
`nativeStation`.  The outer cut at local `y = 13` crosses the north run once
and the return column once.  We transform the positioned structural station
before projecting its physical types into a finite family.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationShear

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Tdm.Core
open Tile.Construction.Family.F0Tdm
open Tile.Construction.Passes.Tdm.North
open Tile.Construction.Passes.Tdm.RouteFamily

def northCrossed (j : Pass) (mu : Mode) (p : Parity) (b : Bool) : String :=
  transitionLab j mu p b "np" [toString (if b then 9 else 13)]

def returnCrossed (j : Pass) (mu : Mode) (p : Parity) (b : Bool) : String :=
  transitionLab j mu p b "return"
    [toString (9 + (if p then 4 else 0) + (if b then 2 else 0))]

def outerShift (q : Position 3) : Position 3 :=
  pos (q 0) (q 1) (q 2 + if 13 ≤ q 1 then (-7 : Int) else 0)

def northBefore (p : Parity) : Position 3 := pos (storeX p) 12 2
def northAfter (p : Parity) : Position 3 := pos (storeX p) 13 2
def returnX (p : Parity) : Int := if p then 5 else 3
def returnBefore (p : Parity) : Position 3 := pos (returnX p) 13 3
def returnAfter (p : Parity) : Position 3 := pos (returnX p) 12 3

/-- Transform one already-north17-patched station move.  Only the four
outer-cut endpoints change faces; every upper endpoint also moves by -7 in
z. -/
def outerBaseMove (j : Pass) (mu : Mode) (p : Parity) (b : Bool)
    (m : Move) : Move :=
  let q := m.1
  let t := m.2
  let changed :=
    if q = northBefore p then
      withFace t yp (some (shearSpelling (northCrossed j mu p b) 0))
    else if q = northAfter p then
      withFace (withFace t ym none) zp
        (some (shearSpelling (northCrossed j mu p b) 7))
    else if q = returnBefore p then
      withFace t ym (some (shearSpelling (returnCrossed j mu p b) 0))
    else if q = returnAfter p then
      withFace (withFace t yp none) zm
        (some (shearSpelling (returnCrossed j mu p b) 7))
    else t
  (outerShift q, changed)

def outerBaseMoves (j : Pass) (mu : Mode) (p : Parity) (b : Bool) : List Move :=
  (nativeStation j mu p b).map (outerBaseMove j mu p b)

abbrev BaseParam := Params × Bool
abbrev BaseIndex := Σ q : BaseParam,
  Fin (outerBaseMoves q.1.1 q.1.2.1 q.1.2.2 q.2).length

/-- Every nonbridge physical type of the positioned station after the outer
shear endpoint edits. -/
def stationBaseFamily : Tile.Construction.Family.Family String where
  Index := BaseIndex
  fintype := inferInstance
  gen q :=
    (outerBaseMoves q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2)[q.2.val]'q.2.isLt |>.2

set_option backward.isDefEq.respectTransparency false in
inductive Crossing where
  | north
  | returning
  deriving DecidableEq, Fintype

def crossed (j : Pass) (mu : Mode) (p : Parity) (b : Bool) :
    Crossing → String
  | .north => northCrossed j mu p b
  | .returning => returnCrossed j mu p b

/-- Seven exact bridge types for either station crossing. -/
def bridgeTile (j : Pass) (mu : Mode) (p : Parity) (b : Bool)
    (c : Crossing) (k : Fin 7) : PhysicalTile 3 String :=
  match c with
  | .north =>
      if k.val = 0 then shearBridgeTile (crossed j mu p b c) 0 ym zm
      else shearBridgeTile (crossed j mu p b c) k.val zp zm
  | .returning =>
      if k.val = 0 then shearBridgeTile (crossed j mu p b c) 0 yp zp
      else shearBridgeTile (crossed j mu p b c) k.val zm zp

abbrev BridgeIndex := BaseParam × Crossing × Fin 7

def stationBridgeFamily : Tile.Construction.Family.Family String where
  Index := BridgeIndex
  fintype := inferInstance
  gen q := bridgeTile q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2

/-- The complete physical-type image of source-native stations after the
outer shear, including both Fin-7 bridge chains. -/
def shearedStationFamily : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.union stationBaseFamily stationBridgeFamily

end Tile.Construction.Passes.Tdm.StationShear
