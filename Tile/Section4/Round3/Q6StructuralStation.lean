/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6StructuralBackwrite

@[expose] public section


/-!
# Q6SER bit-station source composition

This combines north17's native route, the Q6 tail double store and marker,
the successor guide, and the decision fork. `stationPiece true` also inserts
the pinned odd BACKWRITE detour. The even repair is a separate source object.
No whole-stock or source String equality is asserted by this module.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6StructuralStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralTransition
open Tile.Section4.Round3.Q6StructuralReader
open Tile.Section4.Round3.Q6StructuralStore
open Tile.Section4.Round3.Q6StructuralNativeReturn
open Tile.Section4.Round3.Q6StructuralGuide
open Tile.Section4.Round3.Q6StructuralStationShift
open Tile.Section4.Round3.Q6StructuralTail
open Tile.Section4.Round3.Q6StructuralBackwrite

/-- `raw_station` applies `downlabel` twice to all native faces at tail
stations. The reader's LU input exception is already in `readerTile`. -/
def wrapNative (s : State) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  if hasTail s then fun e => (t e).map .downDown else t

def storeSite (s : State) (b : Bool) : Position 3 :=
  pos 2 (sourceStoreY (step s b).1 + 1) 0

def returnSite (s : State) (b : Bool) : Position 3 :=
  pos 3 (sourceStoreY (step s b).1 + 1) 0

def nativeStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  let original := wrapNative s t
  fun e =>
    if hasTail s && q = storeSite s b && e = xp then none
    else if hasTail s && q = storeSite s b && e = zm then
      some (.doubleIn p s b)
    else original e

def nativeReturnTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  let original := wrapNative s t
  fun e =>
    if hasTail s && q = returnSite s b && e = xm then none
    else if hasTail s && q = returnSite s b && e = zm then
      some (.doubleOut p s b)
    else original e

/-- `private_native` removes LO3's old upward port and gives it the guide
entrance. The tail marker and unique trigger each divert that entrance to
their private downward route. -/
def nativeLoTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  let next := (step s b).2
  let original := wrapNative s t
  fun e =>
    if q = pos 7 1 0 && e = zp then none
    else if q = pos 7 1 0 && e = xp then
      if hasTail s || isTrigger s b then none
      else some (.guide p next .entrance)
    else if q = pos 7 1 0 && e = zm then
      if hasTail s then some (.markIn p next)
      else if isTrigger s b then some .backwriteIn
      else original e
    else original e

def nativePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  readerPiece p s b ++
    (shiftedStorePiece p s b).map (fun (q,t) => (q, nativeStoreTile p s b q t)) ++
    (if hasTail s then doublePiece p s b else []) ++
    (shiftedReturnPiece p s b).map (fun (q,t) => (q, nativeReturnTile p s b q t)) ++
    (shiftedLoTail p s b).map (fun (q,t) => (q, nativeLoTile p s b q t))

def firstGuideTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  let next := (step s b).2
  fun e =>
    if q = pos 8 1 0 && e = xm && (hasTail s || isTrigger s b) then none
    else if q = pos 8 1 0 && e = zm then
      if hasTail s then some (.guide p next .entrance)
      else if isTrigger s b then some .backwriteResume
      else t e
    else t e

def patchedGuidePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  (guidePiece p (step s b).2).map fun (q,t) => (q, firstGuideTile p s b q t)

def resetKey (s : State) : ResetKey :=
  if s = .done then .complete else .dormant s

def forkTile (p : Parity) (s : State) (b : Bool) : PhysicalTile 3 Label :=
  let next := (step s b).2
  fun e =>
    if e = xm then some (.guide p next .fork)
    else if e = zp then some (.north (.lo p next 3))
    else if e = yp then some (.resetStart p (resetKey next))
    else none

/-- Every non-trigger station follows this exact source piece order. At the
single trigger this sequence lacks the BACKWRITE route and is only a partial
station, with both exposed detour ports still present. -/
def stationWithoutDetour (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  nativePiece p s b ++
    (if hasTail s then markerPiece p (step s b).2 else []) ++
    patchedGuidePiece p s b ++
    [(pos 31 1 0, forkTile p s b)]

/-- The odd source bit-station order at `p = true`, including the one
BACKWRITE route when `isTrigger s b` holds. The even source repair, physical
six-face equality, and joint receiver proof remain separate. -/
def stationPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  nativePiece p s b ++
    (if hasTail s then markerPiece p (step s b).2 else []) ++
    (if isTrigger s b then backwritePiece else []) ++
    patchedGuidePiece p s b ++
    [(pos 31 1 0, forkTile p s b)]

theorem stationPiece_no_trigger (p : Parity) (s : State) (b : Bool)
    (h : isTrigger s b = false) :
    stationPiece p s b = stationWithoutDetour p s b := by
  simp [stationPiece, stationWithoutDetour, h]

theorem fork_guide_bond (p : Parity) (s : State) (b : Bool) :
    forkTile p s b xm = some (.guide p (step s b).2 .fork) := by
  simp [forkTile, xm]

end Tile.Section4.Round3.Q6StructuralStation

#check Tile.Section4.Round3.Q6StructuralStation.fork_guide_bond
#print axioms Tile.Section4.Round3.Q6StructuralStation.fork_guide_bond
