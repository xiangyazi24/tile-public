/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module
public import Tile.Construction.Passes.Out.BtermLiftJCell
public import Tile.Construction.Passes.Lift.Lft1Shear
public import Tile.Construction.Passes.Lift.CopyFamily
public import Tile.Construction.Labels.StringReplaceCertificate
public import Tile.Construction.Passes.Lift.Lft1Reader
public import Tile.Construction.Travel.TdnJOneTile

@[expose] public section


/-!
# The typed LIFT_1 station generator (sections 1–7 and 12 of `Tile.Construction.Passes.Lift.Lift1J`)

The local labels `LL`, the mirrored source station, its `+7` shear, the annotated entries
`ents`, the station check `shapeOK`, the global labels `GLab` with their receiving faces
`dirG`, the reference system and its receivers, and the eight kernel-checked shapes
(`allShapes`).  Split out of `Tile.Construction.Passes.Lift.Lift1J` (same namespace and names,
statements verbatim) so that the FUP pass-`0` route checks can read the generator without importing
the FUP checks that `Tile.Construction.Passes.Lift.Lift1J` sits above.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Lift.Lft1Control
open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell
    paritySpell
  resetStartSpell transitionOf)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity
abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt
abbrev SMove := Tile.Construction.Passes.Lift.Lft1Shear.Move

/-! ## 1. Local labels and the context spelling -/

/-- Context-free labels of one LIFT_1 station. -/
inductive LL
  | lo (nxt : Bool) (n : ℕ)
  | ln (e : Fin 2)
  | bi
  | cp
  | branch (b : Bool)
  | q (b : Bool)
  | d (b : Bool)
  | sa (b : Bool)
  | store (e : StoreEdge)
  | northPath (n : ℕ)
  | evenJog (e : Fin 2)
  | evenDrop (e : Fin 2)
  | oddRepair (n : ℕ)
  | returnPath (n : ℕ)
  | bridge (k : Fin 2) (out : Bool)
  | guide (g : GuidePort)
  | reset
  | shear (l : LL) (k : ℕ)
  | missing
  deriving DecidableEq

/-- Base spelling of the non-shear labels in the context `(p, s, b)`. -/
def baseL (p : Parity) (s : State) (b : Bool) : LL → String
  | .lo nxt n => northPortSpell (.lo p (if nxt then step s b else s) n)
  | .ln e => northPortSpell (.ln p s e)
  | .bi => northPortSpell (.bi p s)
  | .cp => northPortSpell (.cp p s)
  | .branch b' => northPortSpell (.branch p s b')
  | .q b' => northPortSpell (.q p s b')
  | .d b' => northPortSpell (.d p s b')
  | .sa b' => northPortSpell (.sa p s b')
  | .store e => northPortSpell (.store (transitionOf p s b) e)
  | .northPath n => northPortSpell (.northPath (transitionOf p s b) n)
  | .evenJog e => northPortSpell (.evenJog (transitionOf p s b) e)
  | .evenDrop e => northPortSpell (.evenDrop (transitionOf p s b) e)
  | .oddRepair n => northPortSpell (.oddRepair (transitionOf p s b) n)
  | .returnPath n => northPortSpell (.returnPath (transitionOf p s b) n)
  | .bridge k o => northPortSpell (.bridge (transitionOf p s b) k o)
  | .guide g => guidePortSpell p (step s b) g
  | .reset => resetStartSpell p (step s b)
  | .shear _ _ => ""
  | .missing => ""

/-- Spelling with the source shear labels (`lift.py:shear`, `fam_tag = "lft"`). -/
def spellW (g : LL → String) : LL → String
  | .shear l k => Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (spellW g l) k
  | .missing => "<missing-crossing>"
  | l => g l

/-- The source spelling of a LIFT_1 local label in context `(p, s, b)`. -/
def spellC (p : Parity) (s : State) (b : Bool) : LL → String := spellW (baseL p s b)

/-- Relabel a tile. -/
def relabel {α β : Type} (g : α → β) (t : PhysicalTile 3 α) : PhysicalTile 3 β :=
  fun e => (t e).map g

/-- Relabel a move. -/
def relabelMove {α β : Type} (g : α → β) (m : Position 3 × PhysicalTile 3 α) :
    Position 3 × PhysicalTile 3 β := (m.1, relabel g m.2)

/-! ## 2. The source station, mirrored with local labels

Each definition below is the source definition of `Tile.Construction.Passes.Lift.Lft1Reader`,
`Tile.Construction.Passes.Lift.Lft1Store`, `Tile.Construction.Passes.Lift.Lft1Return`,
`Tile.Construction.Passes.Lift.Lft1Station`, `Tile.Construction.Passes.Lift.Lft1Guide` with the
`String` spellings replaced by `LL`; positions are the source ones. -/

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

/-- Mirror of `Tile.Construction.Passes.Lift.Lft1Reader.readerTile`. -/
def readerTileL (b : Bool) : Role → PhysicalTile 3 LL
  | .lu => fun e =>
      if e = zm then some (.lo false 3)
      else if e = xp then some (.ln 0) else none
  | .ln => fun e =>
      if e = xm then some (.ln 0)
      else if e = xp then some (.ln 1) else none
  | .pb => fun e =>
      if e = xm then some (.ln 1)
      else if e = zm then some .bi else none
  | .bl => fun e =>
      if e = zp then some .bi
      else if e = xp then some .cp else none
  | .en => fun e =>
      if e = xm then some .cp
      else if e = ym then some (.branch false)
      else if e = yp then some (.branch true) else none
  | .branch => fun e =>
      if e = (if b then ym else yp) then some (.branch b)
      else if e = xm then some (.q b) else none
  | .branchBack => fun e =>
      if e = xp then some (.q b)
      else if e = (if b then yp else ym) then some (.d b) else none
  | .branchLow => fun e =>
      if e = (if b then ym else yp) then some (.d b)
      else if e = xm then some (.sa b) else none

def readerPieceL (b : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  ([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] : List Role).map
    fun role => (readerPos b role, readerTileL b role)

theorem readerTile_eq (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerTile p s b r =
      relabel (spellC p s b) (readerTileL b r) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Passes.Lift.Lft1Reader.readerTile, readerTileL, relabel] <;>
    split_ifs <;> rfl

theorem readerPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Reader.readerPiece p s b =
      (readerPieceL b).map (relabelMove (spellC p s b)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Reader.readerPiece, readerPieceL, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, relabelMove, readerTile_eq]

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

/-- Mirror of `Tile.Construction.Passes.Lift.Lft1Store.tile2`. -/
def tile2L (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3) (g₂ : LL) : PhysicalTile 3 LL :=
  fun e => if e = d₁ then some g₁ else if e = d₂ then some g₂ else none

theorem relabel_tile2 (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Lift.Lft1Store.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Lift.Lft1Store.tile2]
  split_ifs <;> rfl

def startTileL (p : Parity) (b : Bool) : PhysicalTile 3 LL :=
  if p = .odd then tile2L xp (.sa b) xm (.store .saSa2)
  else tile2L xp (.sa b) zp (.store .saSb)

def startSecondTileL : PhysicalTile 3 LL := tile2L xp (.store .saSa2) zp (.store .saSb)
def bridgeStartTileL : PhysicalTile 3 LL := tile2L zm (.store .saSb) zp (.store .sbSc)
def northCornerTileL : PhysicalTile 3 LL := tile2L zm (.store .sbSc) yp (.northPath 0)
def northRunTileL (i : ℕ) : PhysicalTile 3 LL := tile2L ym (.northPath i) yp (.northPath (i + 1))

def evenTerminalL (b w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  let y := sourceStoreY w
  let k := northRunCount b w
  [(pos 0 y 2, tile2L ym (.northPath k) xp (.evenJog 0)),
   (pos 1 y 2, tile2L xm (.evenJog 0) xp (.evenJog 1)),
   (pos 2 y 2, tile2L xm (.evenJog 1) zm (.evenDrop 0)),
   (pos 2 y 1, tile2L zp (.evenDrop 0) zm (.evenDrop 1)),
   (pos 2 y 0, tile2L zp (.evenDrop 1) xp (.returnPath 0))]

def oddTerminalL (b w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  let y := sourceStoreY w
  let k := northRunCount b w
  [(pos (-1) y 2, tile2L ym (.northPath k) zm (.oddRepair 0)),
   (pos (-1) y 1, tile2L zp (.oddRepair 0) xp (.oddRepair 1)),
   (pos 0 y 1, tile2L xm (.oddRepair 1) xp (.oddRepair 2)),
   (pos 1 y 1, tile2L xm (.oddRepair 2) xp (.oddRepair 3)),
   (pos 2 y 1, tile2L xm (.oddRepair 3) zm (.oddRepair 4)),
   (pos 2 y 0, tile2L zp (.oddRepair 4) xp (.returnPath 0))]

def rawStorePieceL (p : Parity) (b w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  let ys := sourceStartY b
  let x := storeX p
  let start :=
    [(pos 0 ys 0, startTileL p b)] ++
    (if p = .odd then [(pos (-1) ys 0, startSecondTileL)] else []) ++
    [(pos x ys 1, bridgeStartTileL),
     (pos x ys 2, northCornerTileL)]
  let run := (List.finRange (northRunCount b w)).map fun i =>
    (pos x (ys + 1 + (i.val : Int)) 2, northRunTileL i.val)
  start ++ run ++ if p = .odd then oddTerminalL b w else evenTerminalL b w

theorem rawStorePiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece p s b =
      (rawStorePieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  cases p <;>
  simp [Tile.Construction.Passes.Lift.Lft1Store.rawStorePiece, rawStorePieceL, relabelMove,
    Tile.Construction.Passes.Lift.Lft1Store.startTile, startTileL,
    Tile.Construction.Passes.Lift.Lft1Store.startSecondTile, startSecondTileL,
    Tile.Construction.Passes.Lift.Lft1Store.bridgeStartTile, bridgeStartTileL,
    Tile.Construction.Passes.Lift.Lft1Store.northCornerTile, northCornerTileL,
    Tile.Construction.Passes.Lift.Lft1Store.northRunTile, northRunTileL,
    Tile.Construction.Passes.Lift.Lft1Store.evenTerminal, evenTerminalL,
    Tile.Construction.Passes.Lift.Lft1Store.oddTerminal, oddTerminalL,
    relabel_tile2, spellC, spellW, baseL, Function.comp_def]

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)
open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)
open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)
open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

def storeBridgeL (p : Parity) (w : Bool) : Position 3 × PhysicalTile 3 LL :=
  (pos (storeX p) (sourceStoreY w) 2, tile2L ym (.bridge 0 false) yp (.bridge 0 true))

def changedStoreTileL (p : Parity) (w : Bool) (q : Position 3) (t : PhysicalTile 3 LL) :
    PhysicalTile 3 LL := fun e =>
  if q = pos (storeX p) (sourceStoreY w - 1) 2 ∧ e = yp then some (.bridge 0 false)
  else if q = pos (storeX p) (sourceStoreY w) 2 ∧ e = ym then some (.bridge 0 true)
  else t e

def nativeStorePieceL (p : Parity) (b w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  (rawStorePieceL p b w).flatMap fun m =>
    let translated := (northShift (sourceStoreY w) m.1, changedStoreTileL p w m.1 m.2)
    if m.1 = pos (storeX p) (sourceStoreY w) 2 then [storeBridgeL p w, translated]
    else [translated]

theorem changedStoreTile_eq (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellC p s b) (changedStoreTileL p (written s b) q t) =
      Tile.Construction.Passes.Lift.Lft1Station.changedStoreTile p s b q
          (relabel (spellC p s b) t) := by
  funext e
  simp only [relabel, changedStoreTileL, Tile.Construction.Passes.Lift.Lft1Station.changedStoreTile]
  split_ifs <;> rfl

theorem storeBridge_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.storeBridge p s b =
      relabelMove (spellC p s b) (storeBridgeL p (written s b)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Station.storeBridge, storeBridgeL, relabelMove,
    relabel_tile2]
  rfl

theorem nativeStorePiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece p s b =
      (nativeStorePieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeStorePiece, rawStorePiece_eq,
      nativeStorePieceL,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs with h <;>
    simp [relabelMove, changedStoreTile_eq, storeBridge_eq] <;> assumption

def returnTileL (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    PhysicalTile 3 LL := fun e =>
  if e = toward (returnPoint p w i) (predecessor p w i) then some (.returnPath i.val)
  else if e = toward (returnPoint p w i) (successor p w i) then
    some (if i.val + 1 < (returnPoints p w).length then .returnPath (i.val + 1) else .lo true 0)
  else none

def returnBridgeL (p : Parity) (w : Bool) : Position 3 × PhysicalTile 3 LL :=
  (pos (if p = .odd then 5 else 3) (sourceStoreY w) 3,
    tile2L yp (.bridge 1 false) ym (.bridge 1 true))

def changedReturnTileL (p : Parity) (w : Bool) (i : Fin (returnPoints p w).length) :
    PhysicalTile 3 LL := fun e =>
  if crossesDown p w i ∧ e = ym then some (.bridge 1 false)
  else if crossesIn p w i ∧ e = yp then some (.bridge 1 true)
  else returnTileL p w i e

def nativeReturnPathL (p : Parity) (w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let translated := (northShift (sourceStoreY w) (pos q.1 q.2.1 q.2.2), changedReturnTileL p w i)
    if crossesDown p w i then [translated, returnBridgeL p w] else [translated]

theorem nativeReturnPath_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPath p s b =
      (nativeReturnPathL p (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPath, nativeReturnPathL,
      List.map_flatMap]
  congr 1
  funext i
  have ht : relabel (spellC p s b) (changedReturnTileL p (written s b) i) =
      Tile.Construction.Passes.Lift.Lft1Station.changedReturnTile p s b i := by
    funext e
    simp only [relabel, changedReturnTileL, returnTileL,
      Tile.Construction.Passes.Lift.Lft1Station.changedReturnTile,
      Tile.Construction.Passes.Lift.Lft1Return.returnTile]
    split_ifs <;> rfl
  split_ifs with h
  · simp only [List.map_cons, List.map_nil, relabelMove, ht, returnBridgeL,
      Tile.Construction.Passes.Lift.Lft1Station.returnBridge, relabel_tile2]
    rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, ht]

def evenLoTailL : List (Position 3 × PhysicalTile 3 LL) :=
  [(pos 5 1 0, tile2L xm (.lo true 0) xp (.lo true 1)),
   (pos 6 1 0, tile2L xm (.lo true 1) xp (.lo true 2)),
   (pos 7 1 0, tile2L xm (.lo true 2) zp (.lo true 3))]

def oddLoTailL : List (Position 3 × PhysicalTile 3 LL) :=
  [(pos 7 1 0, tile2L xm (.lo true 0) zp (.lo true 3))]

def changedLoTileL (q : Position 3) (t : PhysicalTile 3 LL) : PhysicalTile 3 LL := fun e =>
  if q = pos 7 1 0 ∧ e = zp then none
  else if q = pos 7 1 0 ∧ e = xp then some (.guide .entrance)
  else t e

def loPieceL (p : Parity) : List (Position 3 × PhysicalTile 3 LL) :=
  (if p = .odd then oddLoTailL else evenLoTailL).map fun m => (m.1, changedLoTileL m.1 m.2)

def nativeReturnPieceL (p : Parity) (w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  nativeReturnPathL p w ++ loPieceL p

theorem changedLoTile_eq (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellC p s b) (changedLoTileL q t) =
      Tile.Construction.Passes.Lift.Lft1Station.changedLoTile p s b q
          (relabel (spellC p s b) t) := by
  funext e
  simp only [relabel, changedLoTileL, Tile.Construction.Passes.Lift.Lft1Station.changedLoTile]
  split_ifs <;> rfl

theorem loTail_eq (p : Parity) (s : State) (b : Bool) :
    (if p = .odd then Tile.Construction.Passes.Lift.Lft1Return.oddLoTail p s b
      else Tile.Construction.Passes.Lift.Lft1Return.evenLoTail p s b) =
      (if p = .odd then oddLoTailL else evenLoTailL).map (relabelMove (spellC p s b)) := by
  cases p <;>
    simp only [Tile.Construction.Passes.Lift.Lft1Return.oddLoTail, oddLoTailL,
      Tile.Construction.Passes.Lift.Lft1Return.evenLoTail, evenLoTailL, List.map_cons, List.map_nil,
      relabelMove, relabel_tile2, reduceCtorEq, if_true, if_false] <;> rfl

theorem nativeReturnPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPiece p s b =
      (nativeReturnPieceL p (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.nativeReturnPiece, nativeReturnPieceL,
      List.map_append,
    nativeReturnPath_eq, loTail_eq, loPieceL, List.map_map, List.map_map]
  congr 1
  congr 1
  funext m
  simp only [Function.comp_apply, relabelMove, changedLoTile_eq]

def nativeStationPieceL (p : Parity) (b w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  readerPieceL b ++ nativeStorePieceL p b w ++ nativeReturnPieceL p w

def guideTileL (i : Fin 63) : PhysicalTile 3 LL := fun e =>
  if e = toward (thisPoint i) (prevPoint i) then
    some (.guide (Tile.Construction.Passes.Lift.Lft1Guide.incoming i))
  else if e = toward (thisPoint i) (nextPoint i) then
    some (.guide (Tile.Construction.Passes.Lift.Lft1Guide.outgoing i))
  else none

def guidePieceL : List (Position 3 × PhysicalTile 3 LL) :=
  (List.finRange 63).map fun i =>
    let q := thisPoint i
    (pos q.1 q.2.1 q.2.2, guideTileL i)

def forkTileL : PhysicalTile 3 LL := fun e =>
  if e = xm then some (.guide .fork)
  else if e = zp then some (.lo true 3)
  else if e = yp then some .reset
  else none

/-- **The unsheared LIFT_1 station with local labels**, shape `(p, b, w)`. -/
def stationPieceL (p : Parity) (b w : Bool) : List (Position 3 × PhysicalTile 3 LL) :=
  nativeStationPieceL p b w ++ guidePieceL ++ [(pos 31 1 0, forkTileL)]

/-- **Mirror of the unsheared station**: the source station
`Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b` is the local station of shape
`(p, b, written s b)` spelled in the context `(p, s, b)`. -/
theorem stationPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Station.stationPiece p s b =
      (stationPieceL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Station.stationPiece, stationPieceL,
    Tile.Construction.Passes.Lift.Lft1Station.nativeStationPiece, nativeStationPieceL]
  simp only [List.map_append, readerPiece_eq, nativeStorePiece_eq, nativeReturnPiece_eq]
  congr 1
  · congr 1
    simp only [Tile.Construction.Passes.Lift.Lft1Guide.guidePiece, guidePieceL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [relabel, guideTileL, Tile.Construction.Passes.Lift.Lft1Guide.guideTile]
    split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [relabel, forkTileL, Tile.Construction.Passes.Lift.Lft1Station.forkTile]
    split_ifs <;> rfl

end Station

/-! ## 3. The +7 shear, mirrored with local labels -/

section Shear

/-- A local move. -/
abbrev MoveL := Position 3 × PhysicalTile 3 LL

def setFaceL (t : PhysicalTile 3 LL) (d : Direction 3) (g : Option LL) : PhysicalTile 3 LL :=
  fun e => if e = d then g else t e

def shiftedL (m : MoveL) : MoveL :=
  (pos (m.1 0) (m.1 1) (m.1 2 + if 13 ≤ m.1 1 then 7 else 0), m.2)

def crossesUpL (a b : MoveL) : Bool := decide (a.1 1 < 13 ∧ 13 ≤ b.1 1)

def crossesDownL (a b : MoveL) : Bool := decide (13 ≤ a.1 1 ∧ b.1 1 < 13)

def crossedGlueL (a : MoveL) (up : Bool) : LL := (a.2 (if up then yp else ym)).getD .missing

def bridgeTileL (crossed : LL) (up : Bool) (k : Fin 7) : PhysicalTile 3 LL :=
  let incoming := if up then (if k.val = 0 then ym else zm)
                  else (if k.val = 0 then yp else zp)
  let outgoing := if up then zp else zm
  fun d =>
    if d = incoming then some (.shear crossed k.val)
    else if d = outgoing then some (.shear crossed (k.val + 1))
    else none

def bridgeMovesL (a b : MoveL) (crossed : LL) (up : Bool) : List MoveL :=
  (List.finRange 7).map fun k =>
    (pos (b.1 0) (b.1 1) (a.1 2 + if up then (k.val : Int) else -(k.val : Int)),
      bridgeTileL crossed up k)

def beforeBridgeL (a : MoveL) (crossed : LL) (up : Bool) : MoveL :=
  (a.1, setFaceL a.2 (if up then yp else ym) (some (.shear crossed 0)))

def afterBridgeL (b : MoveL) (crossed : LL) (up : Bool) : MoveL :=
  (b.1, setFaceL (setFaceL b.2 (if up then ym else yp) none) (if up then zm else zp)
    (some (.shear crossed 7)))

/-- Mirror of `Tile.Construction.Passes.Lift.Lft1Shear.shearGo`. -/
def shearGoL (oldPrev shiftedPrev : MoveL) : List MoveL → List MoveL
  | [] => [shiftedPrev]
  | cur :: rest =>
      let next := shiftedL cur
      if crossesUpL oldPrev cur then
        let g := crossedGlueL oldPrev true
        beforeBridgeL shiftedPrev g true ::
          bridgeMovesL shiftedPrev next g true ++
          shearGoL cur (afterBridgeL next g true) rest
      else if crossesDownL oldPrev cur then
        let g := crossedGlueL oldPrev false
        beforeBridgeL shiftedPrev g false ::
          bridgeMovesL shiftedPrev next g false ++
          shearGoL cur (afterBridgeL next g false) rest
      else
        shiftedPrev :: shearGoL cur next rest

/-- Mirror of `Tile.Construction.Passes.Lift.Lft1Shear.shearMoves`. -/
def shearMovesL : List MoveL → List MoveL
  | [] => []
  | first :: rest => shearGoL first (shiftedL first) rest

variable (base : LL → String)

theorem crossedGlue_relabel (a : MoveL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue (relabelMove (spellW base) a) up =
      spellW base (crossedGlueL a up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.crossedGlue, crossedGlueL, relabelMove,
      relabel]
  cases a.2 (if up then yp else ym) <;> rfl

theorem beforeBridge_relabel (a : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge (relabelMove (spellW base) a)
        (spellW base c) up = relabelMove (spellW base) (beforeBridgeL a c up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.beforeBridge, beforeBridgeL, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.setFace, setFaceL, relabel]
  split_ifs <;> rfl

theorem afterBridge_relabel (a : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.afterBridge (relabelMove (spellW base) a)
        (spellW base c) up = relabelMove (spellW base) (afterBridgeL a c up) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.afterBridge, afterBridgeL, relabelMove,
    Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.setFace, setFaceL, relabel]
  split_ifs <;> rfl

theorem bridgeMoves_relabel (a b : MoveL) (c : LL) (up : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves (relabelMove (spellW base) a)
        (relabelMove (spellW base) b) (spellW base c) up =
      (bridgeMovesL a b c up).map (relabelMove (spellW base)) := by
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeMoves, bridgeMovesL, List.map_map]
  congr 1
  funext k
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Passes.Lift.Lft1Shear.bridgeTile, bridgeTileL, relabel]
  split_ifs <;> rfl

theorem shearGo_relabel : ∀ (L : List MoveL) (o sp : MoveL),
    Tile.Construction.Passes.Lift.Lft1Shear.shearGo (relabelMove (spellW base) o)
        (relabelMove (spellW base) sp) (L.map (relabelMove (spellW base))) =
      (shearGoL o sp L).map (relabelMove (spellW base))
  | [], _, _ => rfl
  | cur :: rest, o, sp => by
    have hup : Tile.Construction.Passes.Lift.Lft1Shear.crossesUp (relabelMove (spellW base) o)
        (relabelMove (spellW base) cur) = crossesUpL o cur := rfl
    have hdn : Tile.Construction.Passes.Lift.Lft1Shear.crossesDown (relabelMove (spellW base) o)
        (relabelMove (spellW base) cur) = crossesDownL o cur := rfl
    have hsh : Tile.Construction.Passes.Lift.Lft1Shear.shifted (relabelMove (spellW base) cur) =
        relabelMove (spellW base) (shiftedL cur) := rfl
    simp only [List.map_cons, Tile.Construction.Passes.Lift.Lft1Shear.shearGo, shearGoL, hup, hdn,
        hsh,
      crossedGlue_relabel]
    split_ifs
    · rw [beforeBridge_relabel, bridgeMoves_relabel, afterBridge_relabel,
        shearGo_relabel rest cur]
      simp
    · rw [beforeBridge_relabel, bridgeMoves_relabel, afterBridge_relabel,
        shearGo_relabel rest cur]
      simp
    · rw [shearGo_relabel rest cur]
      simp

/-- **The shear commutes with spelling**: shearing the spelled moves is
spelling the sheared local moves (crossed glues and bridge labels included). -/
theorem shearMoves_relabel (L : List MoveL) :
    Tile.Construction.Passes.Lift.Lft1Shear.shearMoves (L.map (relabelMove (spellW base))) =
      (shearMovesL L).map (relabelMove (spellW base)) := by
  cases L with
  | nil => rfl
  | cons first rest =>
    simp only [List.map_cons, Tile.Construction.Passes.Lift.Lft1Shear.shearMoves, shearMovesL]
    exact shearGo_relabel base rest first (shiftedL first)

end Shear

/-- **The sheared local station** of shape `(p, b, w)`. -/
def stationL (p : Parity) (b w : Bool) : List MoveL := shearMovesL (stationPieceL p b w)

/-- **Mirror of the sheared station**: `Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece
p s b` is the sheared local station of shape `(p, b, written s b)`, spelled in
context `(p, s, b)`. -/
theorem shearedStationPiece_eq (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece p s b =
      (stationL p b (written s b)).map (relabelMove (spellC p s b)) := by
  rw [Tile.Construction.Passes.Lift.Lft1Shear.shearedStationPiece, stationPiece_eq, stationL]
  exact shearMoves_relabel (baseL p s b) _

/-! ## 4. The local structure of a sheared station

`ents p b w` annotates every move of the sheared local station with its cell
and its receiving face (towards the cell placed before it; the first LU
receives from the parent fork cell `(-1,1,0)`).  `shapeOK` is the bounded
per-shape check, decided once for each of the eight shapes `(p, b, w)`: it
reads only the faces of the local station and integer cell arithmetic. -/

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)
open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

/-- An annotated station entry: cell, local tile, receiving face. -/
structure Ent where
  c : Pt
  t : PhysicalTile 3 LL
  ind : Direction 3

/-- Integer coordinates of a lattice position. -/
def P3 (q : Position 3) : Pt := (q 0, q 1, q 2)

/-- The face of `a` looking at `b` (when adjacent). -/
def dirTo (a b : Pt) : Direction 3 := (dirs.find? fun d => mv a d = b).getD xp

/-- Annotate a move list behind the cell `pr`. -/
def annotate : Pt → List MoveL → List Ent
  | _, [] => []
  | pr, m :: rest => ⟨P3 m.1, m.2, dirTo (P3 m.1) pr⟩ :: annotate (P3 m.1) rest

/-- The parent fork cell of a station (the previous station's fork). -/
def parentC : Pt := (-1, 1, 0)

/-- The annotated sheared station of shape `(p, b, w)`. -/
def ents (p : Parity) (b w : Bool) : List Ent := annotate parentC (stationL p b w)

/-- The label an entry receives. -/
def inLab (en : Ent) : LL := (en.t en.ind).getD .missing

/-- Labels private to one transition (store, return, bridges, shear). -/
def isPriv : LL → Bool
  | .lo _ _ | .ln _ | .bi | .cp | .branch _ | .q _ | .d _ | .sa _ | .guide _ | .reset => false
  | _ => true

/-- Labels scoped by the current state (reader). -/
def isCur : LL → Bool
  | .lo false _ | .ln _ | .bi | .cp | .branch _ | .q _ | .d _ | .sa _ => true
  | _ => false

/-- Labels scoped by the next state (LO tail, guide, fork). -/
def isNxt : LL → Bool
  | .lo true _ | .guide _ | .reset => true
  | _ => false

/-- The receiving face of the guide ports. -/
def guideInDir : GuidePort → Direction 3
  | .entrance => xm
  | .edge i => toward (thisPoint ⟨i.val + 1, by omega⟩) (prevPoint ⟨i.val + 1, by omega⟩)
  | .fork => xm

/-- The receiving face of a state-scoped label (by formula). -/
def dirF : LL → Direction 3
  | .lo _ n => if n = 3 then zm else xm
  | .ln _ => xm
  | .bi => zp
  | .cp => xm
  | .branch b => if b then ym else yp
  | .q _ => xp
  | .d b => if b then ym else yp
  | .sa _ => xp
  | .guide g => guideInDir g
  | .reset => ym
  | _ => xp

/-- The entry of a station receiving a label. -/
def searchEnt (p : Parity) (b w : Bool) (l : LL) : Option Ent :=
  (ents p b w).find? fun en => inLab en == l

/-- The receiving face of a private label, by search. -/
def searchDir (p : Parity) (b w : Bool) (l : LL) : Direction 3 :=
  ((searchEnt p b w l).map Ent.ind).getD xp

/-- The LO tail tile `n` of parity `p`. -/
def loTileL (p : Parity) (n : ℕ) : Option (PhysicalTile 3 LL) :=
  ((loPieceL p)[n]?).map Prod.snd

/-- The receiving local tile of a state-scoped label, by formula: the
reader roles, the store start, the LO tail, the guide and the fork. -/
def recvF (p : Parity) : LL → Option (PhysicalTile 3 LL)
  | .lo _ n => if n = 3 then some (readerTileL false .lu) else loTileL p n
  | .ln e => if e.val = 0 then some (readerTileL false .ln) else some (readerTileL false .pb)
  | .bi => some (readerTileL false .bl)
  | .cp => some (readerTileL false .en)
  | .branch b => some (readerTileL b .branch)
  | .q b => some (readerTileL b .branchBack)
  | .d b => some (readerTileL b .branchLow)
  | .sa b => some (startTileL p b)
  | .guide .entrance => some (guideTileL 0)
  | .guide (.edge i) => some (guideTileL ⟨i.val + 1, by omega⟩)
  | .guide .fork => some forkTileL
  | _ => none

def tileEqB (t t' : PhysicalTile 3 LL) : Bool := dirs.all fun e => t e == t' e

/-- Every label of a tile satisfies `f`. -/
def allLab (f : LL → Bool) (t : PhysicalTile 3 LL) : Bool :=
  dirs.all fun e => match t e with
    | some l => f l
    | none => true

/-- The receiving label of an entry is admissible: its receiving face is not
blank, and it is private, or a state-scoped label received by its formula
tile on its formula face (the current-state lo label only at level 3, the
next-state ones below 3, the bit-carrying labels with the station's bit). -/
def inOK (p : Parity) (b : Bool) (en : Ent) : Bool :=
  let l := inLab en
  (en.t en.ind).isSome &&
  (isPriv l ||
    ((match l with
      | .lo nxt n => nxt == decide (n ≠ 3)
      | .branch b0 | .q b0 | .d b0 | .sa b0 => b0 == b
      | .reset => false
      | _ => true) &&
     en.ind == dirF l &&
     match recvF p l with
     | some t => tileEqB t en.t
     | none => false))

/-- Every face of an entry: blank, its receiving face, a private label
produced towards the next entry, or a state-scoped label produced against
its formula face. -/
def faceOK (en : Ent) (next : Option Ent) (e : Direction 3) : Bool :=
  match en.t e with
  | none => true
  | some l => e == en.ind ||
      (if isPriv l then
        match next with
        | some n => e == n.ind.opposite && l == inLab n
        | none => false
      else e == (dirF l).opposite)

/-- The read guard: the stored bit occupies the branch cell not taken. -/
def readGuardC (b : Bool) : Pt := if b then (2, 0, 0) else (2, 2, 0)

/-- The exit guard: at the last station the next LU cell, elsewhere the
reset tail's first cell. -/
def exitGuardC (final : Bool) : Pt := if final then (31, 1, 1) else (31, 2, 0)

/-- The exit cell: the reset tail's first cell at the last station, the next
LU elsewhere. -/
def exitCell (final : Bool) : Pt := if final then (31, 2, 0) else (31, 1, 1)
def exitDir (final : Bool) : Direction 3 := if final then yp else zp
def exitLab (final : Bool) : LL := if final then .reset else .lo true 3

/-- One route step: `en` produces `lab` on `out` towards `nextC`; every other
face looks at the predecessor (its receiving face), is blank, or looks at a
blocker. -/
def stepOK (Bl : List Pt) (pred : Pt) (en : Ent) (out : Direction 3) (nextC : Pt)
    (lab : LL) : Bool :=
  mv en.c out == nextC && en.t out == some lab && out != en.ind &&
    dirs.all fun e => e == out || (e == en.ind && mv en.c e == pred) ||
      (e != en.ind && (en.t e).isNone) || Bl.contains (mv en.c e)

/-- **The station check**, one pass: admissible receiving labels, the face
grammar, and the route steps against the blockers (the read guard and the
exit guard of the given finality); the last entry (the fork) steps to the
exit. -/
def stationCk (p : Parity) (b final : Bool) : Pt → List Ent → Bool
  | _, [] => true
  | pred, [en] =>
      inOK p b en && dirs.all (faceOK en none) &&
        stepOK [readGuardC b, exitGuardC final] pred en (exitDir final) (exitCell final)
          (exitLab final)
  | pred, en :: en' :: rest =>
      inOK p b en && dirs.all (faceOK en (some en')) &&
        stepOK [readGuardC b, exitGuardC final] pred en en'.ind.opposite en'.c (inLab en') &&
        stationCk p b final en.c (en' :: rest)

/-- The private receiving labels of a station. -/
def privLabs (l : List Ent) : List LL := (l.map inLab).filter isPriv

/-- First and last entries: the LU at `(-1,1,1)` and the fork at `(31,1,0)`. -/
def endsOK (p : Parity) (b w : Bool) : Bool :=
  (match (ents p b w).head? with
    | some en => en.c == (-1, 1, 1) && tileEqB en.t (readerTileL false .lu)
    | none => false) &&
  (match (ents p b w).getLast? with
    | some en => en.c == (31, 1, 0)
    | none => false)

/-- Slab bounds for the separation of consecutive stations: every cell has
`-1 ≤ x ≤ 31`; cells at `x = -1` are low (`y ≥ 10` or `z ≤ 2`, not the parent
cell); cells at `x = 31` are high (the fork cell, or `z ≥ 6` with `y ≤ 9`). -/
def slabOK (p : Parity) (b w : Bool) : Bool :=
  (ents p b w).all fun en =>
    decide (-1 ≤ en.c.1 ∧ en.c.1 ≤ 31) &&
    (en.c.1 != -1 || (decide (10 ≤ en.c.2.1 ∨ en.c.2.2 ≤ 2) && en.c != parentC)) &&
    (en.c.1 != 31 || (en.c == (31, 1, 0) || decide (6 ≤ en.c.2.2 ∧ en.c.2.1 ≤ 9)))

/-- Distinct cells, off the guards and the parent cell. -/
def cellsOK (p : Parity) (b w : Bool) : Bool :=
  decide ((ents p b w).map Ent.c).Nodup &&
    ((ents p b w).all fun en =>
      en.c != readGuardC b && en.c != (31, 1, 1) && en.c != (31, 2, 0) && en.c != parentC)

/-! ## 5. Reading the station check -/

/-- The face grammar of an entry, as a proposition over the station `L`. -/
def FaceF (L : List Ent) (en : Ent) (e : Direction 3) : Prop :=
  en.t e = none ∨ e = en.ind ∨
    ∃ l, en.t e = some l ∧
      ((isPriv l = true ∧ ∃ n ∈ L, e = n.ind.opposite ∧ l = inLab n) ∨
        (isPriv l = false ∧ e = (dirF l).opposite))

theorem faceF_mono {L L' : List Ent} (h : ∀ x ∈ L, x ∈ L') {en : Ent} {e : Direction 3}
    (hf : FaceF L en e) : FaceF L' en e := by
  rcases hf with h1 | h1 | ⟨l, hl, (⟨hp, n, hn, he⟩ | h2)⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inl ⟨hp, n, h n hn, he⟩⟩)
  · exact Or.inr (Or.inr ⟨l, hl, Or.inr h2⟩)

theorem faceOK_sound {en : Ent} {next : Option Ent} {e : Direction 3} {L : List Ent}
    (hn : ∀ n, next = some n → n ∈ L) (h : faceOK en next e = true) : FaceF L en e := by
  unfold faceOK at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · right; right
      refine ⟨l, ht, ?_⟩
      cases hp : isPriv l
      · rw [hp] at h
        simp only [Bool.false_eq_true, if_false, beq_iff_eq] at h
        exact Or.inr ⟨rfl, h⟩
      · rw [hp] at h
        simp only [if_true] at h
        cases next with
        | none => simp at h
        | some n =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact Or.inl ⟨rfl, n, hn n rfl, h.1, h.2⟩

/-- Every entry of a checked station has an admissible receiving label and
the face grammar. -/
theorem stationCk_ents {p : Parity} {b final : Bool} :
    ∀ (pred : Pt) (L : List Ent), stationCk p b final pred L = true →
      ∀ en ∈ L, inOK p b en = true ∧ ∀ e, FaceF L en e
  | _, [], _ => by simp
  | pred, [en], h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1.1, fun e => faceOK_sound (by simp) (h.1.2 e (mem_dirs e))⟩
  | pred, en :: en' :: rest, h => by
    simp only [stationCk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h1, fun e => faceOK_sound (by simp) (h2 e (mem_dirs e))⟩
    · obtain ⟨a, b'⟩ := stationCk_ents en.c (en' :: rest) h4 x hx
      exact ⟨a, fun e => faceF_mono (fun y hy => List.mem_cons_of_mem _ hy) (b' e)⟩

/-- In a list whose private receiving labels are distinct, the search for an
entry's private label finds that entry. -/
theorem find_inLab {L : List Ent} (hnd : (privLabs L).Nodup) {en : Ent} (hen : en ∈ L)
    (hp : isPriv (inLab en) = true) : L.find? (fun x => inLab x == inLab en) = some en := by
  induction L with
  | nil => simp at hen
  | cons x xs ih =>
    by_cases hx : inLab x = inLab en
    · rw [List.find?_cons_of_pos (by simp [hx])]
      by_cases hxe : x = en
      · rw [hxe]
      · exfalso
        have hen' : en ∈ xs := by
          rcases List.mem_cons.mp hen with h | h
          · exact absurd h.symm hxe
          · exact h
        have hpx : isPriv (inLab x) = true := hx ▸ hp
        simp only [privLabs, List.map_cons, List.filter_cons, hpx, if_true] at hnd
        have hmem : inLab en ∈ (xs.map inLab).filter isPriv :=
          List.mem_filter.mpr ⟨List.mem_map_of_mem hen', hp⟩
        exact (List.nodup_cons.mp hnd).1 (hx ▸ hmem)
    · rw [List.find?_cons_of_neg (by simp [hx])]
      have hen' : en ∈ xs := by
        rcases List.mem_cons.mp hen with h | h
        · exact absurd (congrArg inLab h.symm) hx
        · exact h
      have hnd' : (privLabs xs).Nodup := by
        unfold privLabs at hnd ⊢
        simp only [List.map_cons, List.filter_cons] at hnd
        split_ifs at hnd
        · exact (List.nodup_cons.mp hnd).2
        · exact hnd
      exact ih hnd' hen'

/-! ## 6. The global reference system

Global semantic labels: a state-scoped label `rdr p x l` (reader labels of
the state `x`, LO/guide/fork labels of the next state `x`; `lo` is
normalised to `lo false`), or a transition-private label `prv p s b l`.  This
is exactly the scoping of the source spellings (`northPortSpell` of the
state, of the transition `transitionOf p s b`, `guidePortSpell p next`). -/

/-- Global semantic labels of the LIFT_1 stations. -/
inductive GLab
  | rdr (p : Parity) (x : State) (l : LL)
  | prv (p : Parity) (s : State) (b : Bool) (l : LL)
  deriving DecidableEq

/-- Tag a local label in the context `(p, s, b)` with successor state `q`. -/
def tag' (p : Parity) (s : State) (b : Bool) (q : State) : LL → GLab
  | .lo nxt n => .rdr p (if nxt then q else s) (.lo false n)
  | .ln e => .rdr p s (.ln e)
  | .bi => .rdr p s .bi
  | .cp => .rdr p s .cp
  | .branch b' => .rdr p s (.branch b')
  | .q b' => .rdr p s (.q b')
  | .d b' => .rdr p s (.d b')
  | .sa b' => .rdr p s (.sa b')
  | .guide g => .rdr p q (.guide g)
  | .reset => .rdr p q .reset
  | l => .prv p s b l

/-- Tag a local label in the context `(p, s, b)`. -/
def tag (p : Parity) (s : State) (b : Bool) : LL → GLab := tag' p s b (step s b)

theorem tag'_priv (p : Parity) (s : State) (b : Bool) (q : State) (l : LL)
    (h : isPriv l = true) : tag' p s b q l = .prv p s b l := by
  cases l <;> simp_all [isPriv, tag']

theorem allLab_sound {f : LL → Bool} {t : PhysicalTile 3 LL} (h : allLab f t = true)
    (e : Direction 3) (l : LL) (ht : t e = some l) : f l = true := by
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  rw [ht] at this
  exact this

theorem tag'_cur (p : Parity) (s : State) (b b' : Bool) (q q' : State) (l : LL)
    (h : isCur l = true) : tag' p s b q l = tag' p s b' q' l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isCur, tag']
  | _ => simp_all [isCur, tag']

theorem tag'_nxt (p : Parity) (s s' : State) (b b' : Bool) (q : State) (l : LL)
    (h : isNxt l = true) : tag' p s b q l = tag' p s' b' q l := by
  cases l with
  | lo nxt n => cases nxt <;> simp_all [isNxt, tag']
  | _ => simp_all [isNxt, tag']

/-- Current-state labels are tagged independently of the bit and the successor. -/
theorem relabel_tag'_cur {t : PhysicalTile 3 LL} (h : allLab isCur t = true) (p : Parity)
    (s : State) (b b' : Bool) (q q' : State) :
    relabel (tag' p s b q) t = relabel (tag' p s b' q') t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_cur p s b b' q q' l hl)

/-- Next-state labels are tagged independently of the current state and bit. -/
theorem relabel_tag'_nxt {t : PhysicalTile 3 LL} (h : allLab isNxt t = true) (p : Parity)
    (s s' : State) (b b' : Bool) (q : State) :
    relabel (tag' p s b q) t = relabel (tag' p s' b' q) t := by
  funext e
  simp only [relabel]
  cases ht : t e with
  | none => rfl
  | some l =>
    have hl := allLab_sound h e l ht
    simp only [Option.map_some]
    exact congrArg some (tag'_nxt p s s' b b' q l hl)

theorem loTile_nxt (p : Parity) (n : ℕ) (t : PhysicalTile 3 LL) (h : loTileL p n = some t) :
    allLab isNxt t = true := by
  unfold loTileL at h
  cases p <;> rcases n with _ | _ | _ | n <;>
    simp [loPieceL, evenLoTailL, oddLoTailL] at h <;> subst h <;> decide

theorem guideTile_nxt : ∀ i : Fin 63, allLab isNxt (guideTileL i) = true := by decide

theorem forkTile_nxt : allLab isNxt forkTileL = true := by decide

theorem readerTile_cur : ∀ (b : Bool) (r : Tile.Construction.Passes.Lift.Lft1Reader.Role),
    allLab isCur (readerTileL b r) = true := by decide

/-- The tag used for the receiver of a state-scoped label. -/
def tagFor (p : Parity) (x : State) : LL → LL → GLab
  | .branch b0 => tag p x b0
  | .q b0 => tag p x b0
  | .d b0 => tag p x b0
  | .sa b0 => tag p x b0
  | .lo _ n => if n = 3 then tag p x false else tag' p x false x
  | .ln _ => tag p x false
  | .bi => tag p x false
  | .cp => tag p x false
  | _ => tag' p x false x

/-- The stand-in for the keyed route's first tile (the reset tail), on the
next state `x`: only its receiving face. -/
def t0Tile (p : Parity) (x : State) : PhysicalTile 3 GLab :=
  fun e => if e = ym then some (.rdr p x .reset) else none

/-- **The receiver of a global label**: for a private label the entry of the
transition's station receiving it, for a state-scoped label its formula
tile, for the reset label the route stand-in. -/
def recvTile : GLab → Option (PhysicalTile 3 GLab)
  | .rdr p x .reset => some (t0Tile p x)
  | .rdr p x l => (recvF p l).map (relabel (tagFor p x l))
  | .prv p s b l => (searchEnt p b (written s b) l).map fun en => relabel (tag p s b) en.t

/-- The receiving face of a global label. -/
def dirG : GLab → Direction 3
  | .rdr _ _ l => dirF l
  | .prv p s b l => searchDir p b (written s b) l

/-- The tiles of the station of context `c`. -/
def ctxTiles (c : Parity × State × Bool) : List (PhysicalTile 3 GLab) :=
  (ents c.1 c.2.2 (written c.2.1 c.2.2)).map fun en => relabel (tag c.1 c.2.1 c.2.2) en.t

/-- **The reference stock**: every station tile of every context `(p, s, b)`,
and the route stand-in of every state with a productive final key. -/
def stockG : Finset (PhysicalTile 3 GLab) :=
  (Finset.univ : Finset (Parity × State × Bool)).biUnion (fun c => (ctxTiles c).toFinset) ∪
    ((Finset.univ : Finset (Parity × State)).filter
      fun px => (Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey px.2).isSome).image
      fun px => t0Tile px.1 px.2

attribute [local irreducible] stockG

/-! The reference stock is a union over the concrete `Finset.univ` of `Parity × State × Bool`
(644 contexts). Unifying a lemma whose instance arguments are still pending (`Finset.mem_univ _`,
`Finset.mem_union_left`, `Finset.mem_biUnion.mpr`) against it makes the unifier unfold the concrete
`Fintype` instance and evaluate `Finset.univ`, beyond the default recursion depth (probe
`R5Probe/p8/liftsteps2.lean`: `(p, s, b) ∈ (Finset.univ : Finset (Parity × State × Bool)) :=
Finset.mem_univ _` itself fails at depth 512, `by simp` passes); the constructor-name linter does
the same with `whnf` on any local hypothesis that is a membership in the unfolded stock. So `stockG`
is irreducible right after its definition, the membership lemmas rewrite with the `Finset` simp
lemmas (which match instances without unfolding them) or apply a lemma stated at a variable index
type, and no local hypothesis ever has the unfolded stock in its type. -/

/-- Membership in the image of a filtered `Finset.univ`, at a variable index type. -/
theorem mem_univ_filter_image_of {α β : Type _} {inst : Fintype α} {dec : DecidableEq β}
    {P : α → Prop} {decP : DecidablePred P} {g : α → β} (a : α) (h : P a) :
    g a ∈ ((@Finset.univ α inst).filter P).image g :=
  Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩, rfl⟩

theorem mem_stockG_ctx (p : Parity) (s : State) (b : Bool) (en : Ent)
    (h : en ∈ ents p b (written s b)) : relabel (tag p s b) en.t ∈ stockG := by
  unfold stockG
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact Or.inl ⟨(p, s, b), List.mem_toFinset.mpr (List.mem_map_of_mem h)⟩

theorem mem_stockG_t0 (p : Parity) (x : State)
    (h : (Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey x).isSome = true) :
    t0Tile p x ∈ stockG := by
  unfold stockG
  rw [Finset.mem_union]
  exact Or.inr (mem_univ_filter_image_of (g := fun px => t0Tile px.1 px.2) (p, x) h)

/-- A tile of the reference stock is a station tile of a context or a route stand-in. -/
theorem mem_stockG_cases {u : PhysicalTile 3 GLab} (hu : u ∈ stockG) :
    (∃ c, u ∈ (ctxTiles c).toFinset) ∨
      ∃ px : Parity × State, (Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey px.2).isSome =
          true ∧ t0Tile px.1 px.2 = u := by
  simp only [stockG, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_filter] at hu
  exact hu

/-- Unit-strength glue on the global labels. -/
def refPhG : GluePhysics GLab := ⟨fun _ => 1⟩

/-- The seed state has a productive final key (closed fact, checked by the kernel). -/
theorem t0_live : (Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
    (⟨0, by decide⟩ : State)).isSome = true := by decide +kernel

/-- **The global reference system** (one-tile seed; only its receivers are
used). -/
def globSys : System 3 GLab :=
  Tile.Construction.Travel.TdnJ.oneTileSystem refPhG stockG (t0Tile .even ⟨0, by decide⟩)
    (mem_stockG_t0 _ _ t0_live)

theorem globSys_tileSet : globSys.tileSet = stockG := rfl

theorem globSys_temp : globSys.temperature = 1 := rfl

theorem bondG_pos_iff (a : GluePort GLab) (g : GLab) :
    0 < globSys.glue.interactionLaw.strength a (some g) ↔ a = some g := by
  cases a with
  | none => simp [globSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw]
  | some a =>
    by_cases h : a = g
    · subst h
      simp [globSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, refPhG]
    · simp [globSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, h]

/-- A blank face admits nothing. -/
theorem recvG_blank (t : PhysicalTile 3 GLab) (d : Direction 3) (ht : t d = none) :
    incomingTiles globSys t d = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u _ hb => ?_
  have hb' : 0 < globSys.glue.bond (u d.opposite) (t d) := hb
  rw [ht] at hb'
  simp at hb'

/-- **The per-shape check**: the station check for both finalities, distinct
private labels, distinct cells off the guards, the end entries, the slab. -/
def shapeOK (p : Parity) (b w : Bool) : Bool :=
  stationCk p b false parentC (ents p b w) && stationCk p b true parentC (ents p b w) &&
    decide (privLabs (ents p b w)).Nodup && cellsOK p b w && endsOK p b w && slabOK p b w

/-! ## 7. Receivers of the reference system, by cases on the labels -/

theorem tileEqB_sound {t t' : PhysicalTile 3 LL} (h : tileEqB t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

/-- **The facts of one shape**, read from the per-shape checks. -/
structure ShapeFacts (p : Parity) (b w : Bool) : Prop where
  ck : ∀ final, stationCk p b final parentC (ents p b w) = true
  nodup : (privLabs (ents p b w)).Nodup
  cells : ((ents p b w).map Ent.c).Nodup
  off : ∀ en ∈ ents p b w,
    en.c ≠ readGuardC b ∧ en.c ≠ (31, 1, 1) ∧ en.c ≠ (31, 2, 0) ∧ en.c ≠ parentC
  head : ∃ en, (ents p b w).head? = some en ∧ en.c = (-1, 1, 1) ∧ en.t = readerTileL false .lu
  last : ∃ en, (ents p b w).getLast? = some en ∧ en.c = (31, 1, 0)
  slab : ∀ en ∈ ents p b w, (-1 ≤ en.c.1 ∧ en.c.1 ≤ 31) ∧
    (en.c.1 = -1 → (10 ≤ en.c.2.1 ∨ en.c.2.2 ≤ 2) ∧ en.c ≠ parentC) ∧
    (en.c.1 = 31 → en.c = (31, 1, 0) ∨ (6 ≤ en.c.2.2 ∧ en.c.2.1 ≤ 9))

theorem ShapeFacts.ent {p : Parity} {b w : Bool} (hF : ShapeFacts p b w) :
    ∀ en ∈ ents p b w, inOK p b en = true ∧ ∀ e, FaceF (ents p b w) en e :=
  stationCk_ents parentC _ (hF.ck false)

theorem recvF_eq_of {p : Parity} {l : LL} {en : Ent}
    (h : (match recvF p l with
      | some t => tileEqB t en.t
      | none => false) = true) : recvF p l = some en.t := by
  cases hr : recvF p l with
  | none => rw [hr] at h; exact absurd h (by simp)
  | some t => rw [hr] at h; rw [tileEqB_sound h]

/-- **The receiving face of every station entry.**  In the context
`(p, s, b)`, the global label an entry receives has that entry (tagged) as
its unique receiver, on the entry's receiving face.  By cases on the label:
private labels by the search (distinct private labels); state-scoped labels
by their formula tile, whose tags agree because current-state tiles carry only
current-state labels and next-state tiles only next-state labels. -/
theorem recv_in (p : Parity) (s : State) (b : Bool) (hF : ShapeFacts p b (written s b))
    (en : Ent) (hen : en ∈ ents p b (written s b)) :
    recvTile (tag p s b (inLab en)) = some (relabel (tag p s b) en.t) ∧
      dirG (tag p s b (inLab en)) = en.ind := by
  obtain ⟨hin, -⟩ := hF.ent en hen
  simp only [inOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hin
  obtain ⟨-, hpriv | ⟨⟨hcond, hind⟩, hrec⟩⟩ := hin
  · rw [tag, tag'_priv _ _ _ _ _ hpriv]
    simp only [recvTile, dirG, searchDir, searchEnt]
    rw [find_inLab hF.nodup hen hpriv]
    simp [tag]
  · have hr := recvF_eq_of hrec
    revert hcond hind hr
    generalize inLab en = l
    intro hcond hind hr
    cases l with
    | lo nxt n =>
      by_cases hn : n = 3
      · subst hn
        have hnx : nxt = false := by simpa using hcond
        subst hnx
        simp only [recvF, if_true] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', Bool.false_eq_true, if_false, recvTile, recvF, tagFor, if_true,
          Option.map_some, Option.some.injEq]
        rw [← Option.some.inj hr]
        exact relabel_tag'_cur (readerTile_cur false .lu) _ _ _ _ _ _
      · have hnx : nxt = true := by simpa [hn] using hcond
        subst hnx
        simp only [recvF, hn, if_false] at hr
        refine ⟨?_, hind.symm⟩
        simp only [tag, tag', if_true, recvTile, recvF, tagFor, hn, if_false, hr, Option.map_some]
        rw [relabel_tag'_nxt (loTile_nxt p n en.t hr) p (step s b) s false b]
    | ln e =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF] at hr
      have hc : allLab isCur en.t = true := by
        split_ifs at hr <;> rw [← Option.some.inj hr] <;> exact readerTile_cur _ _
      rw [relabel_tag'_cur hc p s false b (step s false) (step s b)]
    | bi =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | cp =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some, tag]
      simp only [recvF, Option.some.injEq] at hr
      rw [relabel_tag'_cur (hr ▸ readerTile_cur _ _) p s false b (step s false) (step s b)]
    | branch b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | q b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | d b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | sa b0 =>
      have hb : b0 = b := by simpa using hcond
      subst hb
      exact ⟨by simp only [tag, tag', recvTile, tagFor]; rw [hr]; rfl, hind.symm⟩
    | guide g =>
      refine ⟨?_, hind.symm⟩
      simp only [tag, tag', recvTile, tagFor]
      rw [hr]
      simp only [Option.map_some]
      have hn : allLab isNxt en.t = true := by
        cases g with
        | entrance =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | edge i =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact guideTile_nxt _
        | fork =>
          simp only [recvF, Option.some.injEq] at hr; rw [← hr]; exact forkTile_nxt
      rw [relabel_tag'_nxt hn p (step s b) s false b]
    | reset => simp at hcond
    | _ => simp [recvF] at hr

theorem shapeOK_sound {p : Parity} {b w : Bool} (h : shapeOK p b w = true) : ShapeFacts p b w := by
  simp only [shapeOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hf, ht⟩, hnd⟩, hcells⟩, hends⟩, hslab⟩ := h
  simp only [cellsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
    ne_eq] at hcells
  simp only [endsOK, Bool.and_eq_true] at hends
  refine ⟨fun final => by cases final <;> assumption, hnd, hcells.1,
    fun en hen => ?_, ?_, ?_, fun en hen => ?_⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcells.2 en hen
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨h1, -⟩ := hends
    cases hh : (ents p b w).head? with
    | none => rw [hh] at h1; exact absurd h1 (by simp)
    | some en =>
      rw [hh] at h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨en, rfl, h1.1, tileEqB_sound h1.2 ▸ rfl⟩
  · obtain ⟨-, h2⟩ := hends
    cases hh : (ents p b w).getLast? with
    | none => rw [hh] at h2; exact absurd h2 (by simp)
    | some en =>
      rw [hh] at h2
      simp only [beq_iff_eq] at h2
      exact ⟨en, rfl, h2⟩
  · have := (List.all_eq_true.mp hslab) en hen
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    refine ⟨h1, fun hx => ?_, fun hx => ?_⟩
    · rcases h2 with h2 | h2
      · exact absurd hx h2
      · exact h2
    · rcases h3 with h3 | h3
      · exact absurd hx h3
      · exact h3

/-- All eight shapes checked. -/
def AllShapes : Prop := ∀ (p : Parity) (b w : Bool), ShapeFacts p b w

theorem inFace_some {p : Parity} {b : Bool} {en : Ent} (h : inOK p b en = true) :
    en.t en.ind = some (inLab en) := by
  simp only [inOK, Bool.and_eq_true] at h
  have hs := h.1
  unfold inLab
  cases ht : en.t en.ind with
  | none => rw [ht] at hs; exact absurd hs (by simp)
  | some l => rfl

theorem dirG_tag_nonpriv (p : Parity) (s : State) (b : Bool) (q : State) (l : LL)
    (h : isPriv l = false) : dirG (tag' p s b q l) = dirF l := by
  cases l with
  | lo nxt n => simp [tag', dirG, dirF]
  | _ => simp_all [isPriv, tag', dirG]

/-- **Every face of the reference stock** is the receiving face of its label
(the tile being that label's receiver) or points against it. -/
theorem face_spec (hA : AllShapes) (u : PhysicalTile 3 GLab) (hu : u ∈ stockG) (e : Direction 3)
    (γ : GLab) (h : u e = some γ) :
    (recvTile γ = some u ∧ e = dirG γ) ∨ e = (dirG γ).opposite := by
  rcases mem_stockG_cases hu with ⟨⟨p, s, b⟩, hc⟩ | ⟨⟨p, x⟩, -, rfl⟩
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    obtain ⟨hin, hface⟩ := (hA p b (written s b)).ent en hen
    simp only [relabel] at h
    cases ht : en.t e with
    | none => rw [ht] at h; exact absurd h (by simp)
    | some l =>
      rw [ht] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      rcases hface e with hb | hind | ⟨l', hl', hcase⟩
      · rw [ht] at hb; exact absurd hb (by simp)
      · subst hind
        have hl : l = inLab en := by rw [inFace_some hin] at ht; exact (Option.some.inj ht).symm
        subst hl
        obtain ⟨h1, h2⟩ := recv_in p s b (hA p b (written s b)) en hen
        exact Or.inl ⟨h1, h2.symm⟩
      · rw [ht] at hl'
        have hll := Option.some.inj hl'
        subst hll
        rcases hcase with ⟨-, n, hn, he, hln⟩ | ⟨hp, he⟩
        · right
          rw [hln, (recv_in p s b (hA p b (written s b)) n hn).2]
          exact he
        · right
          rw [tag, dirG_tag_nonpriv _ _ _ _ _ hp]
          exact he
  · simp only [t0Tile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, by rw [he]; rfl⟩

/-- **The receivers of a producing face are exactly the label's receiver**
(no stock enumeration: `face_spec` decides every candidate by its face). -/
theorem recv_out (hA : AllShapes) (u : PhysicalTile 3 GLab) (d : Direction 3) (γ : GLab)
    (v : PhysicalTile 3 GLab) (hu : u d = some γ) (hd : d = (dirG γ).opposite)
    (hv : recvTile γ = some v) (hvs : v ∈ stockG) (hvf : v (dirG γ) = some γ) :
    incomingTiles globSys u d = {v} := by
  ext w
  rw [mem_incomingTiles, Finset.mem_singleton, hu, bondG_pos_iff, globSys_tileSet]
  constructor
  · rintro ⟨hw, hf⟩
    rcases face_spec hA w hw _ γ hf with ⟨hr, -⟩ | h
    · rw [hv] at hr; exact (Option.some.inj hr).symm
    · rw [hd, Direction.opposite_opposite] at h
      exact absurd h.symm (Direction.opposite_ne_self _)
  · rintro rfl
    refine ⟨hvs, ?_⟩
    rw [hd, Direction.opposite_opposite]
    exact hvf

/-- The receivers of the next entry of a station. -/
theorem recv_next (hA : AllShapes) (p : Parity) (s : State) (b : Bool) (en en' : Ent)
    (hen' : en' ∈ ents p b (written s b)) (hout : en.t en'.ind.opposite = some (inLab en')) :
    incomingTiles globSys (relabel (tag p s b) en.t) en'.ind.opposite =
      {relabel (tag p s b) en'.t} := by
  obtain ⟨h1, h2⟩ := recv_in p s b (hA p b (written s b)) en' hen'
  refine recv_out hA _ _ (tag p s b (inLab en')) _ ?_ (by rw [h2]) h1
    (mem_stockG_ctx p s b en' hen') ?_
  · simp [relabel, hout]
  · rw [h2]
    simp [relabel, inFace_some ((hA p b (written s b)).ent en' hen').1]

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

/-! ## 12. The eight shapes, kernel-checked

Each check reads the faces of one fixed sheared local station (≤ 146 entries)
and integer cell arithmetic; no stock, no generated table. -/

theorem shape_e_ff : shapeOK .even false false = true := by decide +kernel
theorem shape_e_ft : shapeOK .even false true = true := by decide +kernel
theorem shape_e_tf : shapeOK .even true false = true := by decide +kernel
theorem shape_e_tt : shapeOK .even true true = true := by decide +kernel
theorem shape_o_ff : shapeOK .odd false false = true := by decide +kernel
theorem shape_o_ft : shapeOK .odd false true = true := by decide +kernel
theorem shape_o_tf : shapeOK .odd true false = true := by decide +kernel
theorem shape_o_tt : shapeOK .odd true true = true := by decide +kernel

/-- **All eight station shapes pass the check.** -/
theorem allShapes : AllShapes := by
  intro p b w
  apply shapeOK_sound
  cases p <;> cases b <;> cases w
  · exact shape_e_ff
  · exact shape_e_ft
  · exact shape_e_tf
  · exact shape_e_tt
  · exact shape_o_ff
  · exact shape_o_ft
  · exact shape_o_tf
  · exact shape_o_tt

end Tile.Construction.Passes.Lift.Lift1J
