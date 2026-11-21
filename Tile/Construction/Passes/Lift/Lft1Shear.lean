/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Lift.Lft1Route

@[expose] public section


/-!
# Ordered LIFT_1 pass and source +7 shear

The R4/R5 source calls `shear(stations ++ keyed_route, 0, 7, "lft")`.
This module keeps that order visible. Every cut crossing replaces one
horizontal edge by seven vertical bridge tiles; the private labels retain
the exact crossed String glue. The station and route stock images below use
the same shear function on the two source enumerations.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1Shear

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control
open Tile.Construction.Passes.Lift.Lft1Spelling
open Tile.Construction.Passes.Lift.Lft1Station
open Tile.Construction.Passes.Lift.Lft1Route

abbrev Move := Position 3 × PhysicalTile 3 String

/-- Source `row.Tile` face replacement. -/
def setFace (t : PhysicalTile 3 String) (d : Direction 3)
    (g : Option String) : PhysicalTile 3 String :=
  fun e => if e = d then g else t e

/-- The `fam_tag="lft"` branch of `lift.py:shear`. -/
def shearLabel (crossed : String) (k : Nat) : String :=
  "c43-r1-shear[lft," ++ crossed ++ "," ++ toString k ++ "]"

def shifted (m : Move) : Move :=
  (pos (m.1 0) (m.1 1) (m.1 2 + if 13 ≤ m.1 1 then 7 else 0), m.2)

def crossesUp (a b : Move) : Bool :=
  decide (a.1 1 < 13 ∧ 13 ≤ b.1 1)

def crossesDown (a b : Move) : Bool :=
  decide (13 ≤ a.1 1 ∧ b.1 1 < 13)

/-- The source asks for the old edge glue and asserts it exists. A missing
glue is rendered visibly so source/frozen comparison catches a bad path. -/
def crossedGlue (a : Move) (up : Bool) : String :=
  (a.2 (if up then yp else ym)).getD "<missing-crossing>"

/-- One of seven +7 bridge tiles, with labels `k` and `k+1`. -/
def bridgeTile (crossed : String) (up : Bool) (k : Fin 7) :
    PhysicalTile 3 String :=
  let incoming := if up then (if k.val = 0 then ym else zm)
                  else (if k.val = 0 then yp else zp)
  let outgoing := if up then zp else zm
  fun d =>
    if d = incoming then some (shearLabel crossed k.val)
    else if d = outgoing then some (shearLabel crossed (k.val + 1))
    else none

def bridgeMoves (a b : Move) (crossed : String) (up : Bool) : List Move :=
  (List.finRange 7).map fun k =>
    (pos (b.1 0) (b.1 1)
      (a.1 2 + if up then (k.val : Int) else -(k.val : Int)),
      bridgeTile crossed up k)

def beforeBridge (a : Move) (crossed : String) (up : Bool) : Move :=
  (a.1, setFace a.2 (if up then yp else ym) (some (shearLabel crossed 0)))

def afterBridge (b : Move) (crossed : String) (up : Bool) : Move :=
  (b.1, setFace
    (setFace b.2 (if up then ym else yp) none)
    (if up then zm else zp) (some (shearLabel crossed 7)))

/-- Stateful list traversal corresponding to the source's `out[-1]` edit.
The previous original move supplies the crossed glue; the previous shifted
move may already carry an incoming bridge edit. -/
def shearGo (oldPrev shiftedPrev : Move) : List Move → List Move
  | [] => [shiftedPrev]
  | cur :: rest =>
      let next := shifted cur
      if crossesUp oldPrev cur then
        let g := crossedGlue oldPrev true
        beforeBridge shiftedPrev g true ::
          bridgeMoves shiftedPrev next g true ++
          shearGo cur (afterBridge next g true) rest
      else if crossesDown oldPrev cur then
        let g := crossedGlue oldPrev false
        beforeBridge shiftedPrev g false ::
          bridgeMoves shiftedPrev next g false ++
          shearGo cur (afterBridge next g false) rest
      else
        shiftedPrev :: shearGo cur next rest

/-- Source-order +7 shear of an arbitrary positioned serial sequence. -/
def shearMoves : List Move → List Move
  | [] => []
  | first :: rest => shearGo first (shifted first) rest

/-- Place a source station at the pass's `32*i` x offset. -/
def stationAt (p : Parity) (s : State) (b : Bool) (i : Nat) : List Move :=
  (stationPiece p s b).map fun (q, t) =>
    (pos (q 0 + 32 * (i : Int)) (q 1) (q 2), t)

/-- Ordered station sequence and final semantic state for a bit word. -/
def stationRun (p : Parity) : State → Nat → List Bool → List Move × State
  | s, _, [] => ([], s)
  | s, i, b :: bs =>
      let rest := stationRun p (step s b) (i + 1) bs
      (stationAt p s b i ++ rest.1, rest.2)

def finalRouteKey (s : State) : Option RouteKey :=
  match finalKey s with
  | some .D => some .D
  | some .T => some .T
  | _ => none

/-- Source order before shearing for an arbitrary bit word. The route length
is the actual station count, not the five representative stock lengths. -/
def orderedPass (p : Parity) (k : RouteKey)
    (bits : List Bool) : List Move :=
  (stationRun p initial 0 bits).1 ++ routePieceN p k bits.length

/-- The whole source LIFT_1 pass receives one shear after concatenation. -/
def shearedPass (p : Parity) (k : RouteKey)
    (bits : List Bool) : List Move :=
  shearMoves (orderedPass p k bits)

/-- The source stock separately enumerates every reachable state/input
station, including states absent from words of at most five bits. -/
def shearedStationPiece (p : Parity) (s : State) (b : Bool) : List Move :=
  shearMoves (stationPiece p s b)

def shearedRoutePiece (p : Parity) (k : RouteKey) (n0 : Fin 5) : List Move :=
  shearMoves (routePiece p k n0)

abbrev StationIndex :=
  Sigma fun q : Parity × State × Bool =>
    Fin (shearedStationPiece q.1 q.2.1 q.2.2).length

opaque stationIndexFintype : Fintype StationIndex := inferInstance

def shearedStationFamily : Tile.Construction.Family.Family String where
  Index := StationIndex
  fintype := stationIndexFintype
  gen i := ((shearedStationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt).2

abbrev RouteIndex :=
  Sigma fun q : Parity × RouteKey × Fin 5 =>
    Fin (shearedRoutePiece q.1 q.2.1 q.2.2).length

opaque routeIndexFintype : Fintype RouteIndex := inferInstance

def shearedRouteFamily : Tile.Construction.Family.Family String where
  Index := RouteIndex
  fintype := routeIndexFintype
  gen i := ((shearedRoutePiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt).2

def lift1Family : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.union shearedStationFamily shearedRouteFamily

@[simp] theorem bridgeMoves_length (a b : Move) (g : String) (up : Bool) :
    (bridgeMoves a b g up).length = 7 := by simp [bridgeMoves]

@[simp] theorem orderedPass_def (p : Parity) (k : RouteKey)
    (bits : List Bool) :
    orderedPass p k bits =
      (stationRun p initial 0 bits).1 ++ routePieceN p k bits.length := by
  simp only [orderedPass]

/-- The stations of `b :: bs`: station `i` for `b`, then the run from the next state. -/
theorem stationRun_cons_fst (p : Parity) (s : State) (i : Nat) (b : Bool) (bs : List Bool) :
    (stationRun p s i (b :: bs)).1 =
      stationAt p s b i ++ (stationRun p (step s b) (i + 1) bs).1 := by
  simp only [stationRun]

/-- The final state of `b :: bs` is the final state of the run from the next state. -/
theorem stationRun_cons_snd (p : Parity) (s : State) (i : Nat) (b : Bool) (bs : List Bool) :
    (stationRun p s i (b :: bs)).2 = (stationRun p (step s b) (i + 1) bs).2 := by
  simp only [stationRun]

/-- The final state of the empty run is the start state. -/
theorem stationRun_nil_snd (p : Parity) (s : State) (i : Nat) :
    (stationRun p s i []).2 = s := by
  simp only [stationRun]

#print axioms bridgeMoves_length
#print axioms orderedPass_def

end Tile.Construction.Passes.Lift.Lft1Shear
