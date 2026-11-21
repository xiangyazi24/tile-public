/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fan.Spelling

@[expose] public section


/-!
Source `fan.release_route` grammar. The same local tile types appear at every
translated station; the source samples route lengths 1, 2, 3 for its stock.
This file defines the path for arbitrary positive length and the sampled
finite family separately, so later route coverage need not assume length≤3.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Route

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.StructuralStore

def point (xs : List Pt) (i : Fin xs.length) : Pt := xs[i.val]'i.isLt

def prior (xs : List Pt) (producer : Pt) (i : Fin xs.length) : Pt :=
  if i.val = 0 then producer else point xs ⟨i.val - 1, by omega⟩

def following (xs : List Pt) (i : Fin xs.length) : Option Pt :=
  if h : i.val + 1 < xs.length then some (point xs ⟨i.val + 1, h⟩) else none

/-- One serial source row. The final outgoing face is supplied separately;
the head's last row has none. -/
def serialTile (xs : List Pt) (producer : Pt) (incoming : Label)
    (edge : Nat → Label) (finalPort : Option (Direction 3 × Label))
    (i : Fin xs.length) : PhysicalTile 3 Label :=
  let here := point xs i
  let prev := prior xs producer i
  let inLabel := if i.val = 0 then incoming else edge (i.val - 1)
  let outFace :=
    if h : i.val + 1 < xs.length then
      some (toward here (point xs ⟨i.val + 1, h⟩), edge i.val)
    else finalPort
  fun e =>
    if e = toward here prev then some inLabel
    else match outFace with
      | some (d, g) => if e = d then some g else none
      | none => none

def serialPiece (xs : List Pt) (producer : Pt) (incoming : Label)
    (edge : Nat → Label) (finalPort : Option (Direction 3 × Label)) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange xs.length).map fun i =>
    let q := point xs i
    (pos q.1 q.2.1 q.2.2, serialTile xs producer incoming edge finalPort i)

def tailPoints (x : Int) : List Pt :=
  (polyline [(x,2,0), (x,2,5), (x+1,2,5), (x+1,8,5), (x,8,5)]).dropLast

def tailPiece (p : Parity) (x : Int) :
    List (Position 3 × PhysicalTile 3 Label) :=
  serialPiece (tailPoints x) (x,1,0) (.resetStart p .live)
    (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork))

def tailForkTile (p : Parity) : PhysicalTile 3 Label := fun e =>
  if e = xp then some (.route p .tailFork)
  else if e = zm then some (.route p (.lowerStart true))
  else if e = zp then some (.route p .upperStart)
  else none

def lowerCorners (first : Bool) (x : Int) : List Pt :=
  let my : Int := if first then 18 else 19
  let mz : Int := if first then 1 else 0
  let start := [(x,8,4), (x,9,4), (x-1,9,4), (x-1,9,9),
                (x-1,my,9), (x-1,my,mz), (x,my,mz)]
  if first then
    start ++ [(x+1,my,1), (x+1,my,-3), (x-1,my,-3),
      (x-1,my,-20), (x,my,-20), (x+1,my,-20),
      (x+1,my,-24), (x-1,my,-24), (x-1,my,-41),
      (x,my,-41), (x+1,my,-41), (x+1,my,-44),
      (x+1,12,-44), (x+1,12,-2), (x-1,12,-2),
      (x-1,8,-2), (x-1,8,5)]
  else
    start ++ [(x,my,-3), (x-1,my,-3), (x-1,my,-21),
      (x,my,-21), (x,my,-24), (x-1,my,-24),
      (x-1,my,-42), (x,my,-42), (x,my,-44),
      (x,12,-44), (x,12,-2), (x-1,12,-2),
      (x-1,8,-2), (x-1,8,5)]

def lowerPoints (first : Bool) (x : Int) : List Pt :=
  polyline (lowerCorners first x)

def lowerPiece (p : Parity) (first : Bool) (x : Int) :
    List (Position 3 × PhysicalTile 3 Label) :=
  serialPiece (lowerPoints first x) (x,8,5)
    (.route p (.lowerStart first))
    (fun k => .route p (.lowerEdge first k))
    (some (xm, .west p .entrance))

def westRoutePiece (p : Parity) (x : Int) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange 30).map fun i =>
    (pos (x - 2 - (i.val : Int)) 8 5, westTile p i)

def middleForkTile (p : Parity) : PhysicalTile 3 Label := fun e =>
  if e = xp then some (.west p .arrive)
  else if e = zm then some (.route p (.lowerStart false))
  else if e = zp then some (.route p .upperStart)
  else none

def headFirstCorners (x : Int) : List Pt :=
  [(x,8,6), (x-2,8,6), (x-2,8,11), (x-2,24,11),
   (x-2,24,4), (x-2,25,4), (x,25,4), (x+2,25,4),
   (x+2,25,-1), (x,25,-1), (x,18,-1)]

def headBayCorners (x startZ bayZ : Int) : List Pt :=
  [(x,18,startZ-2), (x-2,18,startZ-2),
   (x-2,24,startZ-2), (x-2,24,bayZ+4),
   (x-2,25,bayZ+4), (x,25,bayZ+4),
   (x+2,25,bayZ+4), (x+2,25,bayZ-1),
   (x,25,bayZ-1), (x,18,bayZ-1)]

def headPoints (x : Int) : List Pt :=
  polyline (headFirstCorners x ++ headBayCorners x (-1) (-21) ++
    headBayCorners x (-22) (-42))

def forkBay (x : Int) (q : Pt) : Option Bay :=
  if q = (x,18,-1) then some 0
  else if q = (x,18,-22) then some 1
  else if q = (x,18,-43) then some 2
  else none

def headTile (p : Parity) (x : Int) (i : Fin (headPoints x).length) :
    PhysicalTile 3 Label :=
  let base := serialTile (headPoints x) (x,8,5)
    (.route p .upperStart) (fun k => .route p (.headEdge k)) none i
  let bay := forkBay x (point (headPoints x) i)
  fun e =>
    if e = zp then
      match bay with
      | some k => some (.gateWire p k)
      | none => base e
    else base e

def headPiece (p : Parity) (x : Int) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (List.finRange (headPoints x).length).flatMap fun i =>
    let q := point (headPoints x) i
    let head := (pos q.1 q.2.1 q.2.2, headTile p x i)
    match forkBay x q with
    | some k => [head, (pos q.1 q.2.1 (q.2.2 + 1), gateTile p k)]
    | none => [head]

def routeColumn (j : Nat) : Int := 32 * (j : Int) - 1

def segmentPiece (p : Parity) (first : Bool) (j : Nat) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let x := routeColumn j
  lowerPiece p first x ++ westRoutePiece p x ++
    [(pos (x-32) 8 5, middleForkTile p)]

def routePiece (p : Parity) (length : Nat) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let xLast : Int := 32 * ((length - 1 : Nat) : Int) + 31
  tailPiece p xLast ++ [(pos xLast 8 5, tailForkTile p)] ++
    ((List.range length).reverse.flatMap fun i =>
      let j := i + 1
      segmentPiece p (decide (j = length)) j) ++
    headPiece p (-1)

end Tile.Construction.Passes.Fan.Route

#check @Tile.Construction.Passes.Fan.Route.routePiece

/-!
The structural FAN stock is the union of the native station roles, the
sampled release-route roles, and the two BF0 launcher types.  Family images
identify duplicate physical tiles by their six faces; no role or generated
occurrence is made part of a physical label.

This definition is independent of the external source comparison.  That
comparison still has to establish that its six-face image is the frozen FAN
stock before this family can replace the generated consumer stock.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralInventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.Station
open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralInventory

/-!
Structural classification of the shared BF0 launch port.  The source gate
shows that port on `zp`; the BF0 launcher receives it on `zm`.  The proof
tracks actual source roles, not the indices used to enumerate their image.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralStore
open Tile.Construction.Passes.Fan.Route

def NoLaunch (t : PhysicalTile 3 Label) : Prop :=
  ∀ (e : Direction 3) (q : Parity), t e ≠ some (.bfLaunch q)

def NoLaunchZm (t : PhysicalTile 3 Label) : Prop :=
  ∀ (q : Parity), t zm ≠ some (.bfLaunch q)

theorem noLaunch_to_zm {t : PhysicalTile 3 Label}
    (h : NoLaunch t) : NoLaunchZm t := h zm

theorem noLaunch_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q, g₁ ≠ .bfLaunch q)
    (h₂ : ∀ q, g₂ ≠ .bfLaunch q) :
    NoLaunch (tile2 d₁ g₁ d₂ g₂) := by
  intro e q
  simp only [tile2]
  split_ifs <;> cases q <;> simp_all

theorem noLaunch_gate_zm (p : Parity) (k : Bay) :
    NoLaunchZm (gateTile p k) := by
  intro q
  simp [gateTile, zm]

end Tile.Construction.Passes.Fan.StructuralLaunchFibre

#check @Tile.Construction.Passes.Fan.StructuralLaunchFibre.noLaunch_tile2
#check @Tile.Construction.Passes.Fan.StructuralLaunchFibre.noLaunch_gate_zm
#print axioms Tile.Construction.Passes.Fan.StructuralLaunchFibre.noLaunch_tile2
#print axioms Tile.Construction.Passes.Fan.StructuralLaunchFibre.noLaunch_gate_zm

/-!
Local constructor facts used to classify the BF0 launch receiver.  Each
proof inspects one semantic tile rule; no finite stock or path is evaluated.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralMachine
open Tile.Construction.Passes.Fan.StructuralReader
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.StructuralExcursion
open Tile.Construction.Passes.Fan.StructuralLaunchFibre

theorem noLaunch_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoLaunch (readerTile p s b r) := by
  intro e q
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noLaunch_guideTile (p : Parity) (s : State) (i : Fin 63) :
    NoLaunch (guideTile p s i) := by
  intro e q
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noLaunch_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoLaunch (excursionTile p s b i) := by
  intro e q
  simp only [excursionTile]
  split_ifs <;> simp_all

theorem noLaunch_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoLaunch x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noLaunch_readerTile p s b r

theorem noLaunch_guidePiece (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ guidePiece p s) : NoLaunch x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noLaunch_guideTile p s i

theorem noLaunch_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ excursionPiece p s b) : NoLaunch x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noLaunch_excursionTile p s b i

end Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

/-!
Route-role BF0 launch classification.  Serial path labels are generated from
an incoming port, indexed internal edges, and an optional terminal port.
The only BF0 launch emitter in the route is the separately added gate, on
its `zp` face; its `zm` face is the private gate wire.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralLaunchFibre

private def selectedPort (outPort : Option (Direction 3 × Label))
    (e : Direction 3) : Option Label :=
  match outPort with
  | some (d, g) => if e = d then some g else none
  | none => none

private theorem noLaunch_twoport (din : Direction 3) (gin : Label)
    (outPort : Option (Direction 3 × Label))
    (hin : ∀ q, gin ≠ .bfLaunch q)
    (hout : ∀ d g, outPort = some (d, g) → ∀ q, g ≠ .bfLaunch q) :
    NoLaunch (fun e => if e = din then some gin else selectedPort outPort e) := by
  intro e q h
  by_cases he : e = din
  · simp only [he, ↓reduceIte] at h
    exact hin q (Option.some.inj h)
  · simp only [he, ↓reduceIte] at h
    cases outPort with
    | none => simp [selectedPort] at h
    | some dg =>
      obtain ⟨d, g⟩ := dg
      simp only [selectedPort] at h
      by_cases hed : e = d
      · simp only [hed, ↓reduceIte] at h
        exact hout d g rfl q (Option.some.inj h)
      · simp [hed] at h

theorem noLaunch_serialTile (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hin : ∀ q, incoming ≠ .bfLaunch q)
    (hedge : ∀ k q, edge k ≠ .bfLaunch q)
    (hfinal : ∀ d g, finalPort = some (d, g) → ∀ q, g ≠ .bfLaunch q) :
    NoLaunch (serialTile xs producer incoming edge finalPort i) := by
  have hIn : ∀ q,
      (if i.val = 0 then incoming else edge (i.val - 1)) ≠ .bfLaunch q := by
    intro q
    split_ifs
    · exact hin q
    · exact hedge _ q
  have hOut : ∀ d g,
      (if h : i.val + 1 < xs.length then
        some (toward (point xs i) (point xs ⟨i.val + 1, h⟩), edge i.val)
       else finalPort) = some (d, g) →
      ∀ q, g ≠ .bfLaunch q := by
    intro d g h q
    split_ifs at h with hnext
    · cases h
      exact hedge _ q
    · exact hfinal d g h q
  exact
    (noLaunch_twoport
      (toward (point xs i) (prior xs producer i))
      (if i.val = 0 then incoming else edge (i.val - 1))
      (if h : i.val + 1 < xs.length then
        some (toward (point xs i) (point xs ⟨i.val + 1, h⟩), edge i.val)
       else finalPort) hIn hOut)

theorem noLaunch_serialPiece (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label))
    (hin : ∀ q, incoming ≠ .bfLaunch q)
    (hedge : ∀ k q, edge k ≠ .bfLaunch q)
    (hfinal : ∀ d g, finalPort = some (d, g) → ∀ q, g ≠ .bfLaunch q)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ serialPiece xs producer incoming edge finalPort) :
    NoLaunch x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noLaunch_serialTile xs producer incoming edge finalPort i hin hedge hfinal

theorem noLaunch_tailPiece (p : Parity) (x : Int)
    (a : Position 3 × PhysicalTile 3 Label)
    (ha : a ∈ tailPiece p x) : NoLaunch a.2 := by
  exact noLaunch_serialPiece _ _ _ _ _
    (by intro q; cases q <;> simp)
    (by intro k q; cases q <;> simp)
    (by intro d g h q; cases h; cases q <;> simp)
    a ha

theorem noLaunch_lowerPiece (p : Parity) (first : Bool) (x : Int)
    (a : Position 3 × PhysicalTile 3 Label)
    (ha : a ∈ lowerPiece p first x) : NoLaunch a.2 := by
  exact noLaunch_serialPiece _ _ _ _ _
    (by intro q; cases q <;> simp)
    (by intro k q; cases q <;> simp)
    (by intro d g h q; cases h; cases q <;> simp)
    a ha

theorem noLaunch_westTile (p : Parity) (i : Fin 30) :
    NoLaunch (westTile p i) := by
  intro e q
  simp only [westTile]
  split_ifs <;> cases q <;> simp_all

theorem noLaunch_tailForkTile (p : Parity) :
    NoLaunch (tailForkTile p) := by
  intro e q
  simp only [tailForkTile]
  split_ifs <;> cases q <;> simp_all

theorem noLaunch_middleForkTile (p : Parity) :
    NoLaunch (middleForkTile p) := by
  intro e q
  simp only [middleForkTile]
  split_ifs <;> cases q <;> simp_all

theorem noLaunch_headTile (p : Parity) (x : Int)
    (i : Fin (headPoints x).length) : NoLaunch (headTile p x i) := by
  have hbase : NoLaunch (serialTile (headPoints x) (x, 8, 5)
      (.route p .upperStart) (fun k => .route p (.headEdge k)) none i) :=
    noLaunch_serialTile _ _ _ _ none i
      (by intro q; cases q <;> simp)
      (by intro k q; cases q <;> simp)
      (by intro d g h q; simp at h)
  intro e q h
  by_cases he : e = zp
  · cases hbay : forkBay x (point (headPoints x) i) with
    | none =>
      simp [headTile, he, hbay] at h
      exact hbase zp q h
    | some k => simp [headTile, he, hbay] at h
  · simp [headTile, he] at h
    exact hbase e q h

end Tile.Construction.Passes.Fan.StructuralLaunchRoute

/-!
The release route has no BF0 launch receiver on a `zm` face.  Its three
gate tiles expose that label on `zp`, while their `zm` face receives the
private gate wire.  This follows the recursive source pieces for every
positive route length, without enumerating their generated occurrences.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralLaunchFibre
open Tile.Construction.Passes.Fan.StructuralLaunchRoute


theorem noLaunch_westRoutePiece (p : Parity) (x : Int)
    (a : Position 3 × PhysicalTile 3 Label)
    (ha : a ∈ westRoutePiece p x) : NoLaunch a.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  rw [← hi]
  exact noLaunch_westTile p i

end Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

/-!
Canonical semantic roles of the source FAN release route.  The route word
length changes translations and repeats the middle segment; it does not add
a new tile role.  This finite family indexes each local source rule directly
and lets identical physical types collapse in `Family.stock`.

The full arbitrary-length coverage equation is a separate obligation; this
module does not infer it from a sampled count.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralLaunchFibre
open Tile.Construction.Passes.Fan.StructuralLaunchRoute

inductive Role where
  | tail (i : Fin (tailPoints 31).length)
  | tailFork
  | lowerFirst (i : Fin (lowerPoints true 31).length)
  | lowerMiddle (i : Fin (lowerPoints false 31).length)
  | west (i : Fin 30)
  | middleFork
  | head (i : Fin (headPoints (-1)).length)
  | gate (bay : Bay)
  deriving Fintype

def roleTile (p : Parity) : Role → PhysicalTile 3 Label
  | .tail i => serialTile (tailPoints 31) (31, 1, 0)
      (.resetStart p .live) (fun k => .route p (.tailEdge k))
      (some (xm, .route p .tailFork)) i
  | .tailFork => tailForkTile p
  | .lowerFirst i => serialTile (lowerPoints true 31) (31, 8, 5)
      (.route p (.lowerStart true)) (fun k => .route p (.lowerEdge true k))
      (some (xm, .west p .entrance)) i
  | .lowerMiddle i => serialTile (lowerPoints false 31) (31, 8, 5)
      (.route p (.lowerStart false)) (fun k => .route p (.lowerEdge false k))
      (some (xm, .west p .entrance)) i
  | .west i => westTile p i
  | .middleFork => middleForkTile p
  | .head i => headTile p (-1) i
  | .gate bay => gateTile p bay

def routeRoleFamily : Tile.Construction.Family.Family Label where
  Index := Parity × Role
  gen := fun x => roleTile x.1 x.2

theorem roleTile_noLaunch_zm (p : Parity) (r : Role) :
    NoLaunchZm (roleTile p r) := by
  cases r with
  | tail i =>
      change NoLaunchZm (serialTile (tailPoints 31) (31, 1, 0)
        (.resetStart p .live) (fun k => .route p (.tailEdge k))
        (some (xm, .route p .tailFork)) i)
      apply noLaunch_to_zm
      apply noLaunch_serialTile
      · intro q; cases q <;> simp
      · intro k q; cases q <;> simp
      · intro d g h q; cases h; cases q <;> simp
  | tailFork => exact noLaunch_to_zm (noLaunch_tailForkTile p)
  | lowerFirst i =>
      change NoLaunchZm (serialTile (lowerPoints true 31) (31, 8, 5)
        (.route p (.lowerStart true)) (fun k => .route p (.lowerEdge true k))
        (some (xm, .west p .entrance)) i)
      apply noLaunch_to_zm
      apply noLaunch_serialTile
      · intro q; cases q <;> simp
      · intro k q; cases q <;> simp
      · intro d g h q; cases h; cases q <;> simp
  | lowerMiddle i =>
      change NoLaunchZm (serialTile (lowerPoints false 31) (31, 8, 5)
        (.route p (.lowerStart false)) (fun k => .route p (.lowerEdge false k))
        (some (xm, .west p .entrance)) i)
      apply noLaunch_to_zm
      apply noLaunch_serialTile
      · intro q; cases q <;> simp
      · intro k q; cases q <;> simp
      · intro d g h q; cases h; cases q <;> simp
  | west i => exact noLaunch_to_zm (noLaunch_westTile p i)
  | middleFork => exact noLaunch_to_zm (noLaunch_middleForkTile p)
  | head i => exact noLaunch_to_zm (noLaunch_headTile p (-1) i)
  | gate bay => exact noLaunch_gate_zm p bay

theorem routeRoleFamily_noLaunch_zm (q : Parity)
    (t : PhysicalTile 3 Label) (ht : t ∈ routeRoleFamily.stock) :
    t zm ≠ some (.bfLaunch q) := by
  obtain ⟨⟨p, r⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change roleTile p r = t at hi
  rw [← hi]
  exact roleTile_noLaunch_zm p r q

end Tile.Construction.Passes.Fan.StructuralRouteRoles

/-!
Horizontal translation preserves the source serial-path rule. Release routes
repeat the same lower and west roles in columns spaced by 32; their physical
types therefore do not acquire a word-length or column coordinate. These
lemmas supply the transport needed for arbitrary-length route coverage.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route

/-- Translate only the x coordinate of a source point. -/
def shiftX (d : Int) (p : Pt) : Pt := (p.1 + d, p.2)

/-- An axis segment commutes with horizontal translation: its step count and
orientation depend only on coordinate differences. -/
theorem axisSegment_shiftX (d : Int) (a b : Pt) :
    axisSegment (shiftX d a) (shiftX d b) =
      (axisSegment a b).map (shiftX d) := by
  have hx : b.1 + d - (a.1 + d) = b.1 - a.1 := by omega
  simp only [axisSegment, shiftX, hx, bne_iff_ne]
  split_ifs <;> simp [List.map_map, Function.comp_def, shiftX,
    add_assoc, add_comm]
  all_goals
    intro i hi horder
    omega

/-- Translating the corner list translates the entire source polyline. The
proof follows the list recursion, independently of path length. -/
theorem polyline_shiftX (d : Int) (xs : List Pt) :
    polyline (xs.map (shiftX d)) = (polyline xs).map (shiftX d) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [List.map_cons, polyline, axisSegment_shiftX,
        List.map_append, List.map_cons]
      simp only [List.map_cons] at ih
      rw [ih, List.map_drop]

/-- The source direction selector depends on coordinate differences, so a
common horizontal translation preserves even its fallback direction. -/
theorem toward_shiftX (d : Int) (a b : Pt) :
    toward (shiftX d a) (shiftX d b) = toward a b := by
  have hp : b.1 + d = a.1 + d + 1 ↔ b.1 = a.1 + 1 := by omega
  have hm : b.1 + d = a.1 + d - 1 ↔ b.1 = a.1 - 1 := by omega
  simp only [toward, shiftX, hp, hm]
  rfl

theorem lowerCorners_shiftX (first : Bool) (x d : Int) :
    lowerCorners first (x + d) = (lowerCorners first x).map (shiftX d) := by
  cases first <;> simp [lowerCorners, shiftX, add_assoc, add_sub_assoc] <;> omega

theorem lowerPoints_shiftX (first : Bool) (x d : Int) :
    lowerPoints first (x + d) = (lowerPoints first x).map (shiftX d) := by
  unfold lowerPoints
  rw [lowerCorners_shiftX, polyline_shiftX]

theorem tailPoints_shiftX (x d : Int) :
    tailPoints (x + d) = (tailPoints x).map (shiftX d) := by
  have hc : [(x + d,2,0), (x + d,2,5), (x + d + 1,2,5),
      (x + d + 1,8,5), (x + d,8,5)] =
      ([(x,2,0), (x,2,5), (x+1,2,5), (x+1,8,5), (x,8,5)] : List Pt).map
        (shiftX d) := by simp [shiftX, add_assoc, add_comm, add_left_comm]
  unfold tailPoints
  rw [hc, polyline_shiftX, List.map_dropLast]

/-- A translated path has the same row at each semantic path index. -/
theorem serialTile_shiftX (d : Int) (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length) :
    serialTile (xs.map (shiftX d)) (shiftX d producer) incoming edge finalPort
      ⟨i.val, by simpa using i.isLt⟩ =
    serialTile xs producer incoming edge finalPort i := by
  have hp (j : Fin xs.length) :
      point (xs.map (shiftX d)) ⟨j.val, by simpa using j.isLt⟩ =
        shiftX d (point xs j) := by simp [point]
  have hprior :
      prior (xs.map (shiftX d)) (shiftX d producer)
        ⟨i.val, by simpa using i.isLt⟩ = shiftX d (prior xs producer i) := by
    unfold prior
    split_ifs <;> simp [point]
  funext e
  simp only [serialTile, List.length_map, hp, hprior, toward_shiftX]
  split_ifs <;> simp only [point, List.getElem_map, toward_shiftX]
  rfl

theorem serialTile_cast (xs ys : List Pt) (h : xs = ys) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length) :
    serialTile xs producer incoming edge finalPort i =
    serialTile ys producer incoming edge finalPort
      ⟨i.val, by simpa only [← h] using i.isLt⟩ := by
  subst ys
  rfl

theorem lowerPoints_length (first : Bool) (x : Int) :
    (lowerPoints first x).length = (lowerPoints first 31).length := by
  have h := congrArg List.length (lowerPoints_shiftX first 31 (x - 31))
  simpa using h

theorem tailPoints_length (x : Int) :
    (tailPoints x).length = (tailPoints 31).length := by
  have h := congrArg List.length (tailPoints_shiftX 31 (x - 31))
  simpa using h

/-- A lower-path row is independent of the release column. -/
theorem lowerTile_eq (p : Parity) (first : Bool) (x : Int)
    (i : Fin (lowerPoints first x).length) :
    serialTile (lowerPoints first x) (x,8,5)
      (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
      (some (xm, .west p .entrance)) i =
    serialTile (lowerPoints first 31) (31,8,5)
      (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
      (some (xm, .west p .entrance))
      ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩ := by
  have hp := lowerPoints_shiftX first 31 (x - 31)
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  have h := serialTile_shiftX (x - 31) (lowerPoints first 31) (31,8,5)
    (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
    (some (xm, .west p .entrance))
    ⟨i.val, by simpa only [lowerPoints_length first x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

theorem tailTile_eq (p : Parity) (x : Int)
    (i : Fin (tailPoints x).length) :
    serialTile (tailPoints x) (x,1,0) (.resetStart p .live)
      (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork)) i =
    serialTile (tailPoints 31) (31,1,0) (.resetStart p .live)
      (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork))
      ⟨i.val, by simpa only [tailPoints_length x] using i.isLt⟩ := by
  have hp := tailPoints_shiftX 31 (x - 31)
  have hx : (31 : Int) + (x - 31) = x := by omega
  simp only [hx] at hp
  have h := serialTile_shiftX (x - 31) (tailPoints 31) (31,1,0)
    (.resetStart p .live) (fun k => .route p (.tailEdge k))
    (some (xm, .route p .tailFork))
    ⟨i.val, by simpa only [tailPoints_length x] using i.isLt⟩
  simp only [shiftX, hx] at h
  exact (serialTile_cast _ _ hp.symm _ _ _ _ _).symm.trans h

end Tile.Construction.Passes.Fan.StructuralTranslate

/-!
Every release-route row is a semantic source role, at every word length.
Horizontal translation changes positions only; repeating a segment adds no
tile types. The result supplies stock membership for the FAN route consumer.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.Route
open Tile.Construction.Passes.Fan.StructuralRouteRoles
open Tile.Construction.Passes.Fan.StructuralTranslate

theorem role_mem (p : Parity) (r : Role) :
    roleTile p r ∈ routeRoleFamily.stock :=
  Tile.Construction.Family.Family.gen_mem_stock routeRoleFamily (p,r)

theorem lower_serial_mem (p : Parity) (first : Bool)
    (i : Fin (lowerPoints first 31).length) :
    serialTile (lowerPoints first 31) (31,8,5)
      (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
      (some (xm, .west p .entrance)) i ∈ routeRoleFamily.stock := by
  cases first with
  | false => simpa only [roleTile] using role_mem p (.lowerMiddle i)
  | true => simpa only [roleTile] using role_mem p (.lowerFirst i)

theorem tailPiece_mem (p : Parity) (x : Int)
    (a : Position 3 × PhysicalTile 3 Label) (ha : a ∈ tailPiece p x) :
    a.2 ∈ routeRoleFamily.stock := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  subst a
  change serialTile (tailPoints x) (x,1,0) (.resetStart p .live)
    (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork)) i ∈ _
  rw [tailTile_eq]
  exact role_mem p (.tail _)

theorem lowerPiece_mem (p : Parity) (first : Bool) (x : Int)
    (a : Position 3 × PhysicalTile 3 Label) (ha : a ∈ lowerPiece p first x) :
    a.2 ∈ routeRoleFamily.stock := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  subst a
  change serialTile (lowerPoints first x) (x,8,5)
    (.route p (.lowerStart first)) (fun k => .route p (.lowerEdge first k))
    (some (xm, .west p .entrance)) i ∈ _
  rw [lowerTile_eq]
  exact lower_serial_mem p first _

theorem westPiece_mem (p : Parity) (x : Int)
    (a : Position 3 × PhysicalTile 3 Label) (ha : a ∈ westRoutePiece p x) :
    a.2 ∈ routeRoleFamily.stock := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
  subst a
  exact role_mem p (.west i)

theorem headPiece_mem (p : Parity)
    (a : Position 3 × PhysicalTile 3 Label) (ha : a ∈ headPiece p (-1)) :
    a.2 ∈ routeRoleFamily.stock := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ha
  cases hb : forkBay (-1) (point (headPoints (-1)) i) with
  | none =>
    simp [hb] at hi
    subst a
    exact role_mem p (.head i)
  | some k =>
    simp [hb] at hi
    rcases hi with hhead | hgate
    · subst a; exact role_mem p (.head i)
    · subst a; exact role_mem p (.gate k)

theorem segmentPiece_mem (p : Parity) (first : Bool) (j : Nat)
    (a : Position 3 × PhysicalTile 3 Label) (ha : a ∈ segmentPiece p first j) :
    a.2 ∈ routeRoleFamily.stock := by
  unfold segmentPiece at ha
  rcases List.mem_append.mp ha with hprefix | hlast
  rcases List.mem_append.mp hprefix with hlower | hwest
  · exact lowerPiece_mem p first _ a hlower
  · exact westPiece_mem p _ a hwest
  · simp only [List.mem_singleton] at hlast
    subst a
    exact role_mem p .middleFork

theorem routePiece_mem (p : Parity) (length : Nat)
    (a : Position 3 × PhysicalTile 3 Label) (ha : a ∈ routePiece p length) :
    a.2 ∈ routeRoleFamily.stock := by
  unfold routePiece at ha
  rcases List.mem_append.mp ha with hprefix | hhead
  rcases List.mem_append.mp hprefix with hfirst | hsegments
  rcases List.mem_append.mp hfirst with htail | hfork
  · exact tailPiece_mem p _ a htail
  · simp only [List.mem_singleton] at hfork
    subst a
    exact role_mem p .tailFork
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hsegments
    exact segmentPiece_mem p (decide (i + 1 = length)) (i + 1) a hi
  · exact headPiece_mem p a hhead

#check routePiece_mem
#print axioms routePiece_mem

end Tile.Construction.Passes.Fan.StructuralRouteCoverage

/-! A private serial edge occurs only at its source row or next row.
This symbolic index rule replaces searching a generated route stock. -/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralGuide
open Tile.Construction.Passes.Fan.Route

/-- Face selection cannot introduce a label absent from the source ports. -/
theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (g : Label) (e : Direction 3) (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [hd, ↓reduceIte] at hface
        exact hedge _ (Option.some.inj hface)
      · simp only [hd, ↓reduceIte] at hface
        contradiction
    · simp only [hn, dite_false] at hface
      cases hf : finalPort with
      | none => simp only [hf] at hface; contradiction
      | some dl =>
        obtain ⟨d,l⟩ := dl
        simp only [hf] at hface
        by_cases hd : e = d
        · simp only [hd, ↓reduceIte] at hface
          exact hfinal d l hf hd (Option.some.inj hface)
        · simp only [hd, ↓reduceIte] at hface
          contradiction

theorem serialTile_ne_label (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (g : Label) (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g) :
    ∀ e, serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro e
  exact serialTile_ne_face xs producer incoming edge finalPort i g e hin hedge
    (fun d l hf _ => hfinal d l hf)

theorem serialTile_edge_index (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (k : Nat) (e : Direction 3)
    (hin : incoming ≠ edge k) (hedge : Function.Injective edge)
    (hfinal : ∀ d g, finalPort = some (d,g) → g ≠ edge k)
    (hface : serialTile xs producer incoming edge finalPort i e = some (edge k)) :
    i.val = k + 1 ∨ i.val = k := by
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · simp only [↓reduceIte, dite_false, dite_true, serialTile, he] at hface
    by_cases hz : i.val = 0
    · simp only [↓reduceIte, dite_false, dite_true, hz] at hface
      exact False.elim (hin (Option.some.inj hface))
    · simp only [↓reduceIte, dite_false, dite_true, hz] at hface
      have hk := hedge (Option.some.inj hface)
      left
      omega
  · simp only [↓reduceIte, dite_false, dite_true, serialTile, he] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [↓reduceIte, dite_false, dite_true, hn] at hface
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
        exact Or.inr (hedge (Option.some.inj hface))
      · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
        contradiction
    · simp only [↓reduceIte, dite_false, dite_true, hn] at hface
      cases hf : finalPort with
      | none => simp only [↓reduceIte, dite_false, dite_true, hf] at hface; contradiction
      | some dg =>
        obtain ⟨d,g⟩ := dg
        simp only [↓reduceIte, dite_false, dite_true, hf] at hface
        by_cases hd : e = d
        · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
          exact False.elim (hfinal d g hf (Option.some.inj hface))
        · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
          contradiction

/-- A serial row cannot receive its own outgoing edge from the opposite
direction. This uses the edge grammar and direction involution only. -/
theorem serialTile_no_own_edge (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : i.val + 1 < xs.length) (hin : incoming ≠ edge i.val)
    (hedge : Function.Injective edge) :
    serialTile xs producer incoming edge finalPort i
      (toward (point xs i) (point xs ⟨i.val + 1,hn⟩)).opposite ≠
      some (edge i.val) := by
  intro hface
  let d := toward (point xs i) (point xs ⟨i.val + 1,hn⟩)
  by_cases he : d.opposite = toward (point xs i) (prior xs producer i)
  · change serialTile xs producer incoming edge finalPort i d.opposite = _ at hface
    simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      apply hin
      simpa only [hz] using Option.some.inj hface
    · simp only [hz, ↓reduceIte] at hface
      have h := hedge (Option.some.inj hface)
      omega
  · change serialTile xs producer incoming edge finalPort i d.opposite = _ at hface
    simp only [serialTile, he, hn, ↓reduceIte] at hface
    have hd : d.opposite ≠ d := Direction.opposite_ne_self d
    change (if d.opposite = d then some (edge i.val) else none) = _ at hface
    simp only [hd, ↓reduceIte] at hface
    contradiction

theorem serial_next_receiver (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : i.val + 1 < xs.length)
    (hreverse : toward (point xs ⟨i.val + 1,hn⟩) (point xs i) =
      (toward (point xs i) (point xs ⟨i.val + 1,hn⟩)).opposite) :
    serialTile xs producer incoming edge finalPort ⟨i.val + 1,hn⟩
      (toward (point xs i) (point xs ⟨i.val + 1,hn⟩)).opposite =
        some (edge i.val) := by
  have hz : i.val + 1 ≠ 0 := by omega
  simp only [serialTile, prior, hz, ↓reduceIte, Nat.add_sub_cancel]
  rw [hreverse]
  simp

#print axioms serialTile_edge_index
#print axioms serialTile_no_own_edge
#print axioms serial_next_receiver

end Tile.Construction.Passes.Fan.StructuralSerialReceivers
