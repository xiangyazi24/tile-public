/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Station

@[expose] public section


/-!
The keyed DELAY return-route prefix from `geo.dly_route`: an idle reset
tail, a non-final deposit excursion joined to that tail, or a final deposit
excursion ending at the rotated gate. The fixed source constants are
`C=17`, `DX=12`, `XV1=3`, `XV2=5`. The source removes only consecutive
equal corners before axis interpolation; no route length or placement
number enters a physical label.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.Control

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

/-- At an output phase `ph`, source `r(ph)` is `(17*ph) mod 32`; the
rotated-row offset is `C-r`. Actual route keys come from `keyOf DState`,
which selects only scheduled output phases. -/
def depositOffset (phase : Nat) : Int :=
  17 - (((17 * phase) % 32 : Nat) : Int)

def tailPoints (x y : Int) (fromZ1 : Bool) : List Pt :=
  Tile.Construction.Passes.Fan.StructuralGuide.polyline
    [(x, y+2, if fromZ1 then 1 else 0), (x,y+2,5),
     (x+1,y+2,5), (x+1,y+8,5)]

def cleanAfter : Pt → List Pt → List Pt
  | _, [] => []
  | previous, q :: rest =>
      if q = previous then cleanAfter previous rest
      else q :: cleanAfter q rest

def cleanCorners : List Pt → List Pt
  | [] => []
  | q :: rest => q :: cleanAfter q rest

def excursionCorners (x y v : Int) (bit first final : Bool) : List Pt := Id.run do
  let X := x + 12
  let OY := y + v
  let Yb := OY - 2
  let bx := X + 2 * (if bit then 0 else 1)
  let xv1 := x + 3
  let xv2 := x + 5
  let mut points : List Pt :=
    [(x,y+2,0), (xv1,y+2,0), (xv1,y+2,-2)]
  if first then
    let Ky := OY - 31
    points := points ++
      [(xv1,Ky-1,-2), (X+1,Ky-1,-2), (X+1,Ky-1,1),
       (X+1,Ky,1), (X+1,Ky,2), (X-2,Ky,2), (X-2,Ky,-2),
       (X-4,Ky,-2), (X-4,Yb,-2)]
  else
    points := points ++ [(xv1,Yb,-2)]
  points := points ++ [(bx,Yb,-2), (bx,Yb,3)]
  if final then
    points := points ++
      [(X,OY+4,3), (X+8,OY+4,3), (X+8,OY+4,4),
       (X+8,OY+1,4), (X+7,OY+1,4), (X+7,OY+1,-1),
       (X+1,OY+1,-1), (X+1,OY+1,0)]
  else
    points := points ++
      [(bx,Yb+3,3), (X+2,Yb+3,3), (X+2,Yb+3,-3),
       (X-2,Yb+3,-3), (X-2,Yb+3,2), (xv2,Yb+3,2),
       (xv2,y+2,2), (xv2,y+2,1), (x,y+2,1)]
  return points

def excursionPoints (x y : Int) (phase : Nat) (bit first final : Bool) :
    List Pt :=
  Tile.Construction.Passes.Fan.StructuralGuide.polyline <|
    cleanCorners (excursionCorners x y (depositOffset phase) bit first final)

/-- The source serial prefix before the reset fork. A final key stops at
the rotated gate; a non-final deposit continues into the common reset tail. -/
def prefixPoints (x y : Int) : DKey → List Pt
  | .idle _ => tailPoints x y false
  | .deposit phase bit first final =>
      let ex := excursionPoints x y phase bit first final
      if final then ex else ex ++ (tailPoints x y true).drop 1
  | .dormant => []

/-- Source `lower_reset_path` corners before axis interpolation.  The first
segment has the cap at `(x, y+18, 1)`; later segments use `(x, y+19, 0)`.
Both end immediately east of the westbound chain. -/
def lowerCorners (x y : Int) (first : Bool) : List Pt :=
  let markerY := y + (if first then 18 else 19)
  let markerZ : Int := if first then 1 else 0
  let initial : List Pt :=
    [(x,y+8,4), (x,y+9,4), (x-1,y+9,4),
     (x-1,y+9,9), (x-1,markerY,9),
     (x-1,markerY,markerZ), (x,markerY,markerZ)]
  let suffix : List Pt :=
    if first then
      [(x+1,markerY,markerZ), (x+1,markerY,-1),
       (x-1,markerY,-1), (x-1,y+8,-1), (x-1,y+8,5)]
    else
      [(x,markerY,-1), (x-1,markerY,-1),
       (x-1,y+8,-1), (x-1,y+8,5)]
  initial ++ suffix

def lowerPoints (x y : Int) (first : Bool) : List Pt :=
  Tile.Construction.Passes.Fan.StructuralGuide.polyline (lowerCorners x y first)

/-- Source `head_path` is the same finite path at every route length. -/
def headCorners (x y : Int) : List Pt :=
  [(x,y+8,6), (x-2,y+8,6), (x-2,y+8,11),
   (x-2,y+24,11), (x-2,y+24,4), (x-2,y+25,4),
   (x,y+25,4), (x+2,y+25,4), (x+2,y+25,-1),
   (x,y+25,-1), (x,y+18,-1), (x,y+18,0)]

def headPoints (x y : Int) : List Pt :=
  Tile.Construction.Passes.Fan.StructuralGuide.polyline (headCorners x y)

end Tile.Construction.Passes.Delay.StructuralRouteGeometry

/-!
The first source serial piece of a keyed DELAY return route. Idle keys use
the reset tail; deposit keys use the phase/bit/first excursion. A final
deposit ends at the rotated gate, while a continuing key emits the reset
fork's incoming port. Every internal port is keyed, mode-suffixed source
`edge[tail,...]` or `edge[dlyx,...]`, independent of route length.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry

abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

def point (xs : List Pt) (i : Fin xs.length) : Pt := xs[i.val]'i.isLt

def prior (xs : List Pt) (producer : Pt) (i : Fin xs.length) : Pt :=
  if i.val = 0 then producer else point xs ⟨i.val - 1, by omega⟩

def serialTile (xs : List Pt) (producer : Pt)
    (incoming : Tile.Construction.Passes.Delay.Core.Label)
    (edge : Nat → Tile.Construction.Passes.Delay.Core.Label)
    (finalPort : Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label))
    (i : Fin xs.length) : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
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
      | some (d, g) => if e = d then some g else none
      | none => none

def prefixEdge (μ : Mode) (p : Parity) (k : DKey) (i : Nat) :
    Tile.Construction.Passes.Delay.Core.Label :=
  match k with
  | .idle _ => .route μ p k (.tailEdge i)
  | .deposit .. => .route μ p k (.excursionEdge i)
  | .dormant => .route μ p k (.tailEdge i)

def prefixFinal (μ : Mode) (p : Parity) (k : DKey) :
    Option (Direction 3 × Tile.Construction.Passes.Delay.Core.Label) :=
  match k with
  | .deposit phase _ _ true => some (zp, .gate μ (uniformLaunch p phase))
  | .dormant => none
  | _ => some (xm, .route μ p k .tailFork)

def prefixTile (μ : Mode) (p : Parity) (k : DKey) (x y : Int)
    (i : Fin (prefixPoints x y k).length) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  serialTile (prefixPoints x y k) (x,y+1,0)
    (.resetStart μ p (.live k)) (prefixEdge μ p k)
    (prefixFinal μ p k) i

def prefixPiece (μ : Mode) (p : Parity) (k : DKey) (x y : Int) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  (List.finRange (prefixPoints x y k).length).map fun i =>
    let q := point (prefixPoints x y k) i
    (pos q.1 q.2.1 q.2.2, prefixTile μ p k x y i)

end Tile.Construction.Passes.Delay.StructuralRoutePrefix

/-!
The length-dependent placement of the finite keyed DELAY return roles.
Each lower, west and middle-fork segment uses the same physical labels at
every column; only the coordinate translates by pitch 32.  The terminal
head launch label is supplied by the next-pass control rule.  This module
does not assert receiver uniqueness or whole-stock route forcing.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix

def lowerTile (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x y : Int)
    (i : Fin (lowerPoints x y first).length) : PhysicalTile 3
        Tile.Construction.Passes.Delay.Core.Label :=
  serialTile (lowerPoints x y first) (x,y+8,5)
    (.route μ p k (.lowerStart first))
    (fun n => .route μ p k (.lowerEdge first n))
    (some (xm, .west ⟨μ,p,k,.entrance⟩)) i

def lowerPiece (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x y : Int) : List (Position 3 × PhysicalTile 3
        Tile.Construction.Passes.Delay.Core.Label) :=
  (List.finRange (lowerPoints x y first).length).map fun i =>
    let q := point (lowerPoints x y first) i
    (pos q.1 q.2.1 q.2.2, lowerTile μ p k first x y i)

def westTile (μ : Mode) (p : Parity) (k : DKey)
    (i : Fin 30) : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  fun e => (Tile.Construction.Passes.Delay.West.westTile μ p k i e).map
      Tile.Construction.Passes.Delay.Core.Label.west

def westPiece (μ : Mode) (p : Parity) (k : DKey)
    (x y : Int) : List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  (List.finRange 30).map fun i =>
    (pos (x-2-(i.val : Int)) (y+8) 5, westTile μ p k i)

def middleForkTile (μ : Mode) (p : Parity) (k : DKey) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label := fun e =>
  if e = xp then some (.west ⟨μ,p,k,.arrive⟩)
  else if e = zm then some (.route μ p k (.lowerStart false))
  else if e = zp then some (.route μ p k .upperStart)
  else none

def tailForkTile (μ : Mode) (p : Parity) (k : DKey) :
    PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label := fun e =>
  if e = xp then some (.route μ p k .tailFork)
  else if e = zm then some (.route μ p k (.lowerStart true))
  else if e = zp then some (.route μ p k .upperStart)
  else none

def headTile (μ : Mode) (p : Parity) (k : DKey)
    (nextLaunch : Tile.Construction.Passes.Delay.Core.Label) (x y : Int)
    (i : Fin (headPoints x y).length) : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label :=
  serialTile (headPoints x y) (x,y+8,5)
    (.route μ p k .upperStart)
    (fun n => .route μ p k (.headEdge n))
    (some (zp, nextLaunch)) i

def headPiece (μ : Mode) (p : Parity) (k : DKey)
    (nextLaunch : Tile.Construction.Passes.Delay.Core.Label) (x y : Int) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  (List.finRange (headPoints x y).length).map fun i =>
    let q := point (headPoints x y) i
    (pos q.1 q.2.1 q.2.2, headTile μ p k nextLaunch x y i)

def segmentPiece (μ : Mode) (p : Parity) (k : DKey)
    (first : Bool) (x y : Int) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  lowerPiece μ p k first x y ++ westPiece μ p k x y ++
    [(pos (x-32) (y+8) 5, middleForkTile μ p k)]

/-- Source `next_start` advances the 32-phase clock once.  This uses the
existing semantic driver `startOf`, not a route-row index.  Dormant keys do
not enter a continuing route. -/
def phaseOf : DKey → Nat
  | .idle phase => phase
  | .deposit phase _ _ _ => phase
  | .dormant => 0

def nextState (k : DKey) : DState :=
  startOf ((phaseOf k + 1) % 32) false

def nextLaunch (μ : Mode) (p : Parity) (k : DKey) :
    Tile.Construction.Passes.Delay.Core.Label :=
  .north μ (.lo p.flip (nextState k) 3)

/-- `n` is the actual pass word length.  It determines how many translated
segments are placed, while the physical label grammar stays finite. -/
def continuingPiece (μ : Mode) (p : Parity) (k : DKey)
    (ox y : Int) (n : Nat) :
    List (Position 3 × PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) :=
  let xLast := ox - 1 + 32 * (n : Int)
  prefixPiece μ p k xLast y ++
    [(pos xLast (y+8) 5, tailForkTile μ p k)] ++
    ((List.range n).reverse.flatMap fun i =>
      let j := i + 1
      segmentPiece μ p k (decide (j = n)) (ox - 1 + 32 * (j : Int)) y) ++
    headPiece μ p k (nextLaunch μ p k) (ox-1) y

end Tile.Construction.Passes.Delay.StructuralRouteContinuation

/-!
The source-keyed DELAY route stock has a finite semantic role grammar.
The route word length selects translated occurrences of these roles; it is
absent from the index and from all physical labels.  A final deposit has
only prefix roles, whereas a continuing reset key also has fork, lower,
west, middle-fork and head roles.  Equal six-face types naturally collapse
in `Family.stock`.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.StructuralRouteRoles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Delay.Control
open Tile.Construction.Passes.Delay.West (continuing)
open Tile.Construction.Passes.Delay.StructuralRouteGeometry
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.StructuralRouteContinuation

inductive Role (k : DKey) where
  | prefix (i : Fin (prefixPoints 31 0 k).length)
  | tailFork (h : continuing k = true)
  | lowerFirst (h : continuing k = true)
      (i : Fin (lowerPoints 31 0 true).length)
  | lowerMiddle (h : continuing k = true)
      (i : Fin (lowerPoints 31 0 false).length)
  | west (h : continuing k = true) (i : Fin 30)
  | middleFork (h : continuing k = true)
  | head (h : continuing k = true)
      (i : Fin (headPoints (-1) 0).length)
  deriving Fintype

def roleTile (μ : Mode) (p : Parity) (k : DKey) :
    Role k → PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label
  | .prefix i => prefixTile μ p k 31 0 i
  | .tailFork _ => tailForkTile μ p k
  | .lowerFirst _ i => lowerTile μ p k true 31 0 i
  | .lowerMiddle _ i => lowerTile μ p k false 31 0 i
  | .west _ i => westTile μ p k i
  | .middleFork _ => middleForkTile μ p k
  | .head _ i => headTile μ p k (nextLaunch μ p k) (-1) 0 i

abbrev LiveState := {s : DState // (keyOf s).live = true}
abbrev Params := Mode × Parity × LiveState
abbrev RouteIndex := Sigma fun params : Params => Role (keyOf params.2.2.val)

opaque routeIndexFintype : Fintype RouteIndex := inferInstance

def routeFamily : Tile.Construction.Family.Family Tile.Construction.Passes.Delay.Core.Label where
  Index := RouteIndex
  fintype := routeIndexFintype
  gen := fun i => roleTile i.1.1 i.1.2.1 (keyOf i.1.2.2.val) i.2

end Tile.Construction.Passes.Delay.StructuralRouteRoles
