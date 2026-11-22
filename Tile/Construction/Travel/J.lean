/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Mathlib
public import Tile.Construction.Passes.Lift.Lift1J
public import Tile.Construction.Travel.TrvFamily
public import Tile.Checker.FiniteSingletonRouteRegional
public import Tile.Construction.Passes.Declared
public import Tile.Construction.Probe.Probe
public import Tile.Construction.Passes.Tdn.KSep
public import Tile.Construction.Passes.RegionalCrossBlock
public import Tile.Construction.Probe.WindowRunAppend
public import Tile.Construction.Probe.WindowRunEffect
public import Tile.Construction.Passes.Tdn.KCells
public import Tile.Construction.Passes.Driver
public import Tile.Construction.Passes.Shift
public import Tile.Checker.FiniteSingletonRouteHandoff
public import Tile.Checker.FiniteSingletonRouteTranslation
public import Tile.Checker.FiniteSingletonRouteEffect
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Tile.Checker.FiniteSingletonRoute
public import Tile.Checker.FinitePortIndexSort
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Tile.Checker.FiniteSeedCertificate
public import Tile.Construction.Passes.Tdn.TDNKCellsGenerated
public import Tile.Construction.Passes.Lift.CopyFamily

@[expose] public section


/-!
# The R5 TRAVEL passes in a joint system

The outgoing chains run `LIFT_3 → TRAVEL[1] → … → TDN`.  The old numeric
`Tile.Construction.Travel.Travel` certificate is for the seven-key v2 controller; the R5
structural TRAVEL family (`U4.TravelTrvR5*`) has the 649-state controller
`Tile.Construction.Travel.TrvControl` and eleven route keys (`Tile.Construction.Travel.TrvKey.Key`).
This file certifies that structural family directly, in the pattern of
`Tile.Construction.Passes.Lift.Lift1J` (stations) and `Tile.Construction.Passes.Out.BtermLiftJ`
(keyed return).

## Source data

Tiles come from the structural family only: the stations
`Tile.Construction.Travel.TrvStation.stationPiece p s b` and the keyed routes
`Tile.Construction.Travel.TrvRoute.routePiece p k n0`.  No generated stock
(`PassDriverTRVGenerated*`, `PassDriverTRVRouteGenerated`) is read by any proof.

## Proof architecture (no stock enumeration, no generated-table decide)

1. **Stations = unsheared LIFT_1 local stations** (§1–2).  A TRAVEL station has
   exactly the geometry of the unsheared LIFT_1 station; only the spelling
   differs.  `stationPiece_eqT`: the source station is
   `Tile.Construction.Passes.Lift.Lift1J.stationPieceL` of shape `(p, b, written s b)` spelled by
   `spellT p s b`.
2. **Local check** (§3, §13): `entsT p b w` annotates the unsheared local
   station; `shapeOKT` (the `Tile.Construction.Passes.Lift.Lift1J.stationCk` grammar, distinct
   private labels and cells, ends, slab) is kernel-checked once per shape `(p, b, w)`.
3. **Reference system and receivers** (§4–5): global labels `GLab` scoped as the
   TRAVEL source spellings; `recv_in`, `face_spec`, `recv_out` by cases on the
   label.  The keyed route enters as the stand-in `t0Tile p x` on states `x`
   with a live final key.
4. **Station route and J-form** (§6–8): `routeOK_glob`, `TravelLaw F U`
   (`travelLaw_ref` non-vacuity), `routeOK_J`, the pass driver
   `trvDriver F p v` with `trvDriver_obligations`, and **`trv_pass_forcedJ`**
   (`Tile.Construction.Passes.Driver.Driver.pass_forced`: any word, any state, any offset).
5. **Source identification** (§9): `template_sourceT` — with the source spelling
   the driver's templates are the source stations.
6. **The eleven keyed routes** (§10–11): the source route
   `routePiece p k n0` is mirrored with context-free route labels
   (`routePiece_eqRL`); the mirror is, move for move, the reset-tail head
   followed by the source-primary keyed return of
   `Tile.Construction.Family.SelectKeyedRoute` (the `Tile.Construction.Passes.Out.BtermLiftJ`
   reference route), a local check on the five source lengths (`routeRL_eq_out`).  The
   source defines routes only for 1–5 stations; `trvRoute p k m` is the same
   route for every `m + 1` (`routePiece_eq_trvRoute` on the source range), and
   **`trv_routeJ`** runs it in a joint system for every `m`, by
   `Tile.Construction.Passes.Out.BtermLiftJ.out_bterm_lift1J` (induction over the segments).
7. **Seams** (§12): station → route (`fork_reset_eq_route_in`,
   `station_exit_cell`), route → next TRAVEL pass of the same or the next stage
   (`route_launch_trv`, `route_launch_trv_first`: keys `cont*`, `next*` launch
   the next pass's LU at the header state of the same mode, opposite parity;
   `route_exit_cell`: the exit is the first LU of the frame `(0,17,0)` above),
   LIFT_3 → TRAVEL[1] (`lift3_launch_eq_trv_lu`), TRAVEL → TDN
   (`route_launch_tdn`, `trv_tdn_seam_cell`: the exit cell is the tables'
   next-LU cell used by `TravelSeam.trv_tdn_chain` and `TDN.s`'s first LU at
   `seamBase`).

## Not covered (stopped)

* **Leg induction over passes.**  Which key a pass emits is
  `finalKey (stationRun s w)` of the 649-state Mealy controller on the
  carried word.  That the words of a TRAVEL leg produce `cont` on passes
  `0 … m-1` and the leg's exit key on pass `m` (`m = 2h+1-R`, `h-R+1`, …,
  symbolically in `h, R`) is controller semantics over words of symbolic
  length; no such theorem exists and it cannot be a bounded check.  Every pass
  is certified here for every word; the composition of passes is not.
* **TRAVEL → TDN through `trv_tdn_chain`.**  That theorem is stated for the
  generated route stock `PassDriverTRVRouteGenerated` (`T.prefixTable` …),
  not for the structural spelled tiles.  The structural `tdn0/1/3` routes have
  the same cells and the same face pattern as those tables (checked off-line
  for one and two stations, both parities), but identifying the generated
  rows with the structural tiles is a generated-stock comparison, excluded
  here; the seam is proved at the cell and launch-label level, and
  `trv_tdn_chain` applies once that identification is supplied.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Travel.TrvControl
open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell
  paritySpell resetStartSpell transitionOf)
open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L relabel_tile2
  readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL
  northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL
  nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL
  evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL
  guideTileL guidePieceL forkTileL stationPieceL)

abbrev Parity := Tile.Construction.Passes.Delay.Control.Parity
abbrev Pt := Tile.Construction.Passes.Fan.StructuralGuide.Pt

/-! ## 1. The TRAVEL spelling of the local labels -/

/-- Base spelling of the non-shear local labels in the TRAVEL context
`(p, s, b)` (`Tile.Construction.Travel.TrvSpelling`): reader labels of the state `s`,
transition-private store/return/bridge labels of `transitionOf p s b`, LO tail,
guide and fork labels of the next state `step s b`. -/
def baseT (p : Parity) (s : State) (b : Bool) : LL → String
  | .lo nxt n => northPortSpell (.lo p (if nxt then step s b else s) n)
  | .ln e => northPortSpell (.ln p s e)
  | .bi => northPortSpell (.bi p s)
  | .cp => northPortSpell (.cp p s)
  | .branch b' => northPortSpell (.branch p s b')
  | .q b' => northPortSpell (.q p s b')
  | .d b' => northPortSpell (.d p s b')
  | .sa b' => northPortSpell (.sa p s b')
  | .store e => northPortSpell (.store (transitionOf p s b) (storeEdgeT e))
  | .northPath n => northPortSpell (.northPath (transitionOf p s b) n)
  | .evenJog e => northPortSpell (.evenJog (transitionOf p s b) e)
  | .evenDrop e => northPortSpell (.evenDrop (transitionOf p s b) e)
  | .oddRepair n => northPortSpell (.oddRepair (transitionOf p s b) n)
  | .returnPath n => northPortSpell (.returnPath (transitionOf p s b) n)
  | .bridge k o => northPortSpell (.bridge (transitionOf p s b) k o)
  | .guide g => guidePortSpell p (step s b) (guidePortT g)
  | .reset => resetStartSpell p (step s b)
  | .shear _ _ => ""
  | .missing => ""
where
  /-- The LIFT store edge names, read as TRAVEL store edge names. -/
  storeEdgeT : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge → StoreEdge
    | .saSa2 => .saSa2
    | .saSb => .saSb
    | .sbSc => .sbSc
  /-- The LIFT guide ports, read as TRAVEL guide ports. -/
  guidePortT : Tile.Construction.Passes.Lift.Lft1Spelling.GuidePort → GuidePort
    | .entrance => .entrance
    | .edge i => .edge i
    | .fork => .fork

/-- **The source spelling of a TRAVEL station's local label** in context
`(p, s, b)` (shear labels never occur: TRAVEL is not sheared). -/
def spellT (p : Parity) (s : State) (b : Bool) : LL → String := spellW (baseT p s b)

private theorem spellT_bridge (p : Parity) (s : State) (b : Bool)
    (k : Fin 2) (outgoing : Bool) :
    spellT p s b (.bridge k outgoing) =
      northPortSpell (.bridge (transitionOf p s b) k outgoing) := rfl

private theorem spellT_returnPath (p : Parity) (s : State) (b : Bool) (n : Nat) :
    spellT p s b (.returnPath n) =
      northPortSpell (.returnPath (transitionOf p s b) n) := rfl

private theorem spellT_lo_next_zero (p : Parity) (s : State) (b : Bool) :
    spellT p s b (.lo true 0) = northPortSpell (.lo p (step s b) 0) := rfl

/-! ## 2. The source station is the unsheared LIFT_1 local station

Each source definition of `Tile.Construction.Travel.TrvReader/Store/Return/Station/Guide` is
the `Tile.Construction.Passes.Lift.Lift1J` local mirror (the LIFT_1 geometry) relabelled by
`spellT`.  The geometric helpers of the two families (`storeX`, `returnPoints`, `northShift`,
`crossesDown`, …) have identical definitions; they are unfolded on both
sides. -/

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

/-- The TRAVEL reader roles, read as the LIFT_1 reader roles. -/
def roleL : Role → Tile.Construction.Passes.Lift.Lft1Reader.Role
  | .lu => .lu
  | .ln => .ln
  | .pb => .pb
  | .bl => .bl
  | .en => .en
  | .branch => .branch
  | .branchBack => .branchBack
  | .branchLow => .branchLow

theorem readerTile_eqT (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Travel.TrvReader.readerTile p s b r =
      relabel (spellT p s b) (readerTileL b (roleL r)) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Travel.TrvReader.readerTile, readerTileL, relabel, roleL] <;>
    split_ifs <;> rfl

theorem readerPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvReader.readerPiece p s b =
      (readerPieceL b).map (relabelMove (spellT p s b)) := by
  simp only [Tile.Construction.Travel.TrvReader.readerPiece, readerPieceL, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, relabelMove, readerTile_eqT]
  cases b <;> rfl

theorem relabel_tile2T (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) =
      Tile.Construction.Travel.TrvStore.tile2 d₁ (g g₁) d₂ (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Travel.TrvStore.tile2]
  split_ifs <;> rfl

theorem rawStorePiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStore.rawStorePiece p s b =
      (rawStorePieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  cases p <;>
  simp [Tile.Construction.Travel.TrvStore.rawStorePiece, rawStorePieceL, relabelMove,
    Tile.Construction.Travel.TrvStore.startTile, startTileL,
    Tile.Construction.Travel.TrvStore.startSecondTile, startSecondTileL,
    Tile.Construction.Travel.TrvStore.bridgeStartTile, bridgeStartTileL,
    Tile.Construction.Travel.TrvStore.northCornerTile, northCornerTileL,
    Tile.Construction.Travel.TrvStore.northRunTile, northRunTileL,
    Tile.Construction.Travel.TrvStore.evenTerminal, evenTerminalL,
    Tile.Construction.Travel.TrvStore.oddTerminal, oddTerminalL,
    Tile.Construction.Travel.TrvStore.storeX, Tile.Construction.Passes.Lift.Lft1Store.storeX,
    relabel_tile2T, spellT, spellW, baseT, baseT.storeEdgeT, Function.comp_def]

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

/-! The geometric helpers of the TRAVEL and LIFT_1 sources have the same
definitions. -/

theorem returnPoints_eqT (p : Parity) (w : Bool) :
    Tile.Construction.Travel.TrvReturn.returnPoints p w =
      Tile.Construction.Passes.Lift.Lft1Return.returnPoints p w := rfl

theorem returnPoint_eqT (p : Parity) (w : Bool)
    (i : Fin (Tile.Construction.Travel.TrvReturn.returnPoints p w).length) :
    Tile.Construction.Travel.TrvReturn.returnPoint p w i =
      Tile.Construction.Passes.Lift.Lft1Return.returnPoint p w i := rfl

theorem predecessor_eqT (p : Parity) (w : Bool)
    (i : Fin (Tile.Construction.Travel.TrvReturn.returnPoints p w).length) :
    Tile.Construction.Travel.TrvReturn.predecessor p w i =
      Tile.Construction.Passes.Lift.Lft1Return.predecessor p w i := rfl

theorem successor_eqT (p : Parity) (w : Bool)
    (i : Fin (Tile.Construction.Travel.TrvReturn.returnPoints p w).length) :
    Tile.Construction.Travel.TrvReturn.successor p w i =
      Tile.Construction.Passes.Lift.Lft1Return.successor p w i := rfl

theorem crossesDown_eqT (p : Parity) (w : Bool)
    (i : Fin (Tile.Construction.Travel.TrvReturn.returnPoints p w).length) :
    Tile.Construction.Travel.TrvStation.crossesDown p w i =
      Tile.Construction.Passes.Lift.Lft1Station.crossesDown p w i := rfl

theorem crossesIn_eqT (p : Parity) (w : Bool)
    (i : Fin (Tile.Construction.Travel.TrvReturn.returnPoints p w).length) :
    Tile.Construction.Travel.TrvStation.crossesIn p w i =
      Tile.Construction.Passes.Lift.Lft1Station.crossesIn p w i := rfl

theorem northShift_eqT : Tile.Construction.Travel.TrvStation.northShift =
    Tile.Construction.Passes.Lift.Lft1Station.northShift := rfl

theorem sourceStoreY_eqT : Tile.Construction.Travel.TrvStore.sourceStoreY =
    Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY := rfl

theorem storeX_eqT : Tile.Construction.Travel.TrvStore.storeX =
    Tile.Construction.Passes.Lift.Lft1Store.storeX := rfl

theorem changedStoreTile_eqT (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellT p s b) (changedStoreTileL p (written s b) q t) =
      Tile.Construction.Travel.TrvStation.changedStoreTile p s b q (relabel (spellT p s b) t) := by
  funext e
  simp only [relabel, changedStoreTileL, Tile.Construction.Travel.TrvStation.changedStoreTile,
    Tile.Construction.Travel.TrvStore.storeX, Tile.Construction.Passes.Lift.Lft1Store.storeX]
  split_ifs <;> rfl

theorem storeBridge_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.storeBridge p s b =
      relabelMove (spellT p s b) (storeBridgeL p (written s b)) := by
  simp only [Tile.Construction.Travel.TrvStation.storeBridge, storeBridgeL, relabelMove,
    relabel_tile2T, Tile.Construction.Travel.TrvStore.storeX,
    Tile.Construction.Passes.Lift.Lft1Store.storeX]
  rfl

theorem nativeStorePiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeStorePiece p s b =
      (nativeStorePieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.nativeStorePiece, rawStorePiece_eqT, nativeStorePieceL,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [relabelMove, storeX_eqT, sourceStoreY_eqT, northShift_eqT]
  split_ifs with h <;>
    simp_all [relabelMove, changedStoreTile_eqT, storeBridge_eqT]

/-! Both return-path namespaces index the same `Tile.Construction.Passes.Delay.Return` list.
The private bridges bind over that shared implementation so the proof never
rewrites a dependent `Fin` domain after introducing its index. -/
private theorem returnPoint_eqT_core (p : Parity) (w : Bool)
    (i : Fin (Tile.Construction.Passes.Delay.Return.returnPoints p w).length) :
    Tile.Construction.Travel.TrvReturn.returnPoint p w i =
      Tile.Construction.Passes.Lift.Lft1Return.returnPoint p w i := rfl

private theorem predecessor_eqT_core (p : Parity) (w : Bool)
    (i : Fin (Tile.Construction.Passes.Delay.Return.returnPoints p w).length) :
    Tile.Construction.Travel.TrvReturn.predecessor p w i =
      Tile.Construction.Passes.Lift.Lft1Return.predecessor p w i := rfl

private theorem successor_eqT_core (p : Parity) (w : Bool)
    (i : Fin (Tile.Construction.Passes.Delay.Return.returnPoints p w).length) :
    Tile.Construction.Travel.TrvReturn.successor p w i =
      Tile.Construction.Passes.Lift.Lft1Return.successor p w i := rfl

private theorem crossesDown_eqT_core (p : Parity) (w : Bool)
    (i : Fin (Tile.Construction.Passes.Delay.Return.returnPoints p w).length) :
    Tile.Construction.Travel.TrvStation.crossesDown p w i =
      Tile.Construction.Passes.Lift.Lft1Station.crossesDown p w i := rfl

private theorem crossesIn_eqT_core (p : Parity) (w : Bool)
    (i : Fin (Tile.Construction.Passes.Delay.Return.returnPoints p w).length) :
    Tile.Construction.Travel.TrvStation.crossesIn p w i =
      Tile.Construction.Passes.Lift.Lft1Station.crossesIn p w i := rfl

/-- The TRAVEL changed return tile written over the LIFT_1 return geometry.
Both return namespaces index the same `Tile.Construction.Passes.Delay.Return` list, so this is
the TRAVEL tile up to definitional unfolding of the geometry aliases; stating it
over the LIFT_1 index keeps every later rewrite type-correct without unfolding
a dependent `Fin` domain. -/
private def trvChangedReturnTileL (p : Parity) (s : State) (b : Bool)
    (i : Fin (Tile.Construction.Passes.Lift.Lft1Return.returnPoints p (written s b)).length) :
    PhysicalTile 3 String := fun e =>
  if Tile.Construction.Passes.Lift.Lft1Station.crossesDown p (written s b) i ∧ e = ym then
    some (northPortSpell (.bridge (transitionOf p s b) 1 false))
  else if Tile.Construction.Passes.Lift.Lft1Station.crossesIn p (written s b) i ∧ e = yp then
    some (northPortSpell (.bridge (transitionOf p s b) 1 true))
  else if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Lift.Lft1Return.returnPoint p (written s b) i)
      (Tile.Construction.Passes.Lift.Lft1Return.predecessor p (written s b) i) then
    some (northPortSpell (.returnPath (transitionOf p s b) i.val))
  else if e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Lift.Lft1Return.returnPoint p (written s b) i)
      (Tile.Construction.Passes.Lift.Lft1Return.successor p (written s b) i) then
    some (if i.val + 1 <
        (Tile.Construction.Passes.Lift.Lft1Return.returnPoints p (written s b)).length then
      northPortSpell (.returnPath (transitionOf p s b) (i.val + 1))
    else northPortSpell (.lo p (step s b) 0))
  else none

/-- The TRAVEL return path, re-indexed over the LIFT_1 return geometry.  This
is a definitional restatement: the TRAVEL and LIFT_1 return helpers have the
same bodies over the same `Tile.Construction.Passes.Delay.Return` list. -/
private theorem nativeReturnPath_liftForm (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPath p s b =
      (List.finRange
          (Tile.Construction.Passes.Lift.Lft1Return.returnPoints p (written s b)).length).flatMap
        fun i =>
          let q := Tile.Construction.Passes.Lift.Lft1Return.returnPoint p (written s b) i
          let translated :=
            (Tile.Construction.Travel.TrvStation.northShift
                (Tile.Construction.Travel.TrvStore.sourceStoreY (written s b))
                (pos q.1 q.2.1 q.2.2),
              trvChangedReturnTileL p s b i)
          if Tile.Construction.Passes.Lift.Lft1Station.crossesDown p (written s b) i then
            [translated, Tile.Construction.Travel.TrvStation.returnBridge p s b]
          else [translated] := rfl

theorem nativeReturnPath_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPath p s b =
      (nativeReturnPathL p (written s b)).map (relabelMove (spellT p s b)) := by
  rw [nativeReturnPath_liftForm, nativeReturnPathL, List.map_flatMap]
  congr 1
  funext i
  have ht : relabel (spellT p s b) (changedReturnTileL p (written s b) i) =
      trvChangedReturnTileL p s b i := by
    funext e
    simp only [relabel, changedReturnTileL, returnTileL, trvChangedReturnTileL]
    split_ifs <;> rfl
  simp only [northShift_eqT, sourceStoreY_eqT]
  split_ifs with h
  · simp_all [List.map_cons, List.map_nil, relabelMove, ht, returnBridgeL,
      Tile.Construction.Travel.TrvStation.returnBridge, relabel_tile2T,
      spellT, spellW, baseT]
  · simp_all [List.map_cons, List.map_nil, relabelMove, ht]

theorem changedLoTile_eqT (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellT p s b) (changedLoTileL q t) =
      Tile.Construction.Travel.TrvStation.changedLoTile p s b q (relabel (spellT p s b) t) := by
  funext e
  simp only [relabel, changedLoTileL, Tile.Construction.Travel.TrvStation.changedLoTile]
  split_ifs <;> rfl

theorem loTail_eqT (p : Parity) (s : State) (b : Bool) :
    (if p = .odd then Tile.Construction.Travel.TrvReturn.oddLoTail p s b
      else Tile.Construction.Travel.TrvReturn.evenLoTail p s b) =
      (if p = .odd then oddLoTailL else evenLoTailL).map (relabelMove (spellT p s b)) := by
  cases p <;>
    simp only [Tile.Construction.Travel.TrvReturn.oddLoTail, oddLoTailL,
      Tile.Construction.Travel.TrvReturn.evenLoTail, evenLoTailL, List.map_cons, List.map_nil,
      relabelMove, relabel_tile2T, reduceCtorEq, if_true, if_false] <;> rfl

theorem nativeReturnPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPiece p s b =
      (nativeReturnPieceL p (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.nativeReturnPiece, nativeReturnPieceL, List.map_append,
    nativeReturnPath_eqT, loTail_eqT, loPieceL, List.map_map, List.map_map]
  congr 1
  congr 1
  funext m
  simp only [Function.comp_apply, relabelMove, changedLoTile_eqT]

/-- **The source TRAVEL station is the unsheared LIFT_1 local station**:
`Tile.Construction.Travel.TrvStation.stationPiece p s b` is
`Tile.Construction.Passes.Lift.Lift1J.stationPieceL` of shape `(p, b, written s b)` spelled in the
TRAVEL context `(p, s, b)`. -/
theorem stationPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.stationPiece p s b =
      (stationPieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.stationPiece, stationPieceL,
    Tile.Construction.Travel.TrvStation.nativeStationPiece, nativeStationPieceL]
  simp only [List.map_append, readerPiece_eqT, nativeStorePiece_eqT, nativeReturnPiece_eqT]
  congr 1
  · congr 1
    simp only [Tile.Construction.Travel.TrvGuide.guidePiece, guidePieceL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [relabel, guideTileL, Tile.Construction.Travel.TrvGuide.guideTile]
    split_ifs <;> simp_all [spellT, spellW, baseT, baseT.guidePortT,
      Tile.Construction.Travel.TrvGuide.incoming, Tile.Construction.Travel.TrvGuide.outgoing,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming,
          Tile.Construction.Passes.Lift.Lft1Guide.outgoing] <;>
      split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [relabel, forkTileL, Tile.Construction.Travel.TrvStation.forkTile]
    split_ifs <;> rfl

end Station

/-! ## 3. The local structure of a TRAVEL station

`entsT p b w` annotates every move of the unsheared local station with its
cell and receiving face, behind the parent fork cell `(-1,1,0)`.  `shapeOKT`
is the per-shape check of `Tile.Construction.Passes.Lift.Lift1J` (same grammar `stationCk`, the same
guards), decided once for each of the eight shapes `(p, b, w)` (§13). -/

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P P_injective nbr_P)
open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt
  guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir
  exitLab stepOK stationCk privLabs FaceF faceF_mono faceOK_sound stationCk_ents find_inLab
  allLab_sound tileEqB_sound recvF_eq_of loTile_nxt guideTile_nxt forkTile_nxt readerTile_cur
  inFace_some guardSet good_of_ck)

/-- The annotated unsheared station of shape `(p, b, w)`. -/
def entsT (p : Parity) (b w : Bool) : List Ent := annotate parentC (stationPieceL p b w)

/-- First and last entries: the LU at `(-1,1,1)` and the fork at `(31,1,0)`. -/
def endsOKT (p : Parity) (b w : Bool) : Bool :=
  (match (entsT p b w).head? with
    | some en => en.c == (-1, 1, 1) && tileEqB en.t (readerTileL false .lu)
    | none => false) &&
  (match (entsT p b w).getLast? with
    | some en => en.c == (31, 1, 0)
    | none => false)

/-- Slab bounds for the separation of consecutive stations (as
`Tile.Construction.Passes.Lift.Lift1J`): every cell has `-1 ≤ x ≤ 31`; cells at `x = -1` are low (`y
≥ 10` or `z ≤ 2`, not the parent cell); cells at `x = 31` are high (the fork cell, or `z ≥ 6`
with `y ≤ 9`). -/
def slabOKT (p : Parity) (b w : Bool) : Bool :=
  (entsT p b w).all fun en =>
    decide (-1 ≤ en.c.1 ∧ en.c.1 ≤ 31) &&
    (en.c.1 != -1 || (decide (10 ≤ en.c.2.1 ∨ en.c.2.2 ≤ 2) && en.c != parentC)) &&
    (en.c.1 != 31 || (en.c == (31, 1, 0) || decide (6 ≤ en.c.2.2 ∧ en.c.2.1 ≤ 9)))

/-- Distinct cells, off the guards and the parent cell. -/
def cellsOKT (p : Parity) (b w : Bool) : Bool :=
  decide ((entsT p b w).map Ent.c).Nodup &&
    ((entsT p b w).all fun en =>
      en.c != readGuardC b && en.c != (31, 1, 1) && en.c != (31, 2, 0) && en.c != parentC)

/-- **The per-shape check**: the station check for both finalities, distinct
private labels, distinct cells off the guards, the end entries, the slab. -/
def shapeOKT (p : Parity) (b w : Bool) : Bool :=
  stationCk p b false parentC (entsT p b w) && stationCk p b true parentC (entsT p b w) &&
    decide (privLabs (entsT p b w)).Nodup && cellsOKT p b w && endsOKT p b w && slabOKT p b w

/-- The entry of a station receiving a label. -/
def searchEnt (p : Parity) (b w : Bool) (l : LL) : Option Ent :=
  (entsT p b w).find? fun en => inLab en == l

/-- The receiving face of a private label, by search. -/
def searchDir (p : Parity) (b w : Bool) (l : LL) : Direction 3 :=
  ((searchEnt p b w l).map Ent.ind).getD xp

/-- The live route key of a final state (`finalKey s = some (.live k)`). -/
def liveKey (s : State) : Option Tile.Construction.Travel.TrvKey.Key :=
  match finalKey s with
  | some (.live k) => some k
  | _ => none

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute routeOK_of_good)

/-! ## 4. The global reference system

Global semantic labels: a state-scoped label `rdr p x l` (reader labels of
the state `x`, LO/guide/fork labels of the next state `x`; `lo` is
normalised to `lo false`), or a transition-private label `prv p s b l`.  This
is exactly the scoping of the source spellings (`northPortSpell` of the
state, of the transition `transitionOf p s b`, `guidePortSpell p next`). -/

/-- Global semantic labels of the TRAVEL stations. -/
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
  (entsT c.1 c.2.2 (written c.2.1 c.2.2)).map fun en => relabel (tag c.1 c.2.1 c.2.2) en.t

/-- **The reference stock**: every station tile of every context `(p, s, b)`,
and the route stand-in of every state with a productive final key. -/
def stockG : Finset (PhysicalTile 3 GLab) :=
  (Finset.univ : Finset (Parity × State × Bool)).biUnion (fun c => (ctxTiles c).toFinset) ∪
    ((Finset.univ : Finset (Parity × State)).filter
      fun px => (liveKey px.2).isSome).image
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
lemmas (which match instances without unfolding them), and no local hypothesis ever has the unfolded
stock in its type. -/

theorem mem_stockG_ctx (p : Parity) (s : State) (b : Bool) (en : Ent)
    (h : en ∈ entsT p b (written s b)) : relabel (tag p s b) en.t ∈ stockG := by
  unfold stockG
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact Or.inl ⟨(p, s, b), List.mem_toFinset.mpr (List.mem_map_of_mem h)⟩

theorem mem_stockG_t0 (p : Parity) (x : State)
    (h : (liveKey x).isSome = true) :
    t0Tile p x ∈ stockG := by
  unfold stockG
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨(p, x), h, rfl⟩

/-- A tile of the reference stock is a station tile of a context or a route stand-in. -/
theorem mem_stockG_cases {u : PhysicalTile 3 GLab} (hu : u ∈ stockG) :
    (∃ c, u ∈ (ctxTiles c).toFinset) ∨
      ∃ px : Parity × State, (liveKey px.2).isSome = true ∧ t0Tile px.1 px.2 = u := by
  simp only [stockG, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_filter] at hu
  exact hu

/-- Unit-strength glue on the global labels. -/
def refPhG : GluePhysics GLab := ⟨fun _ => 1⟩

/-- The seed state has a productive final key (closed fact, checked by the kernel). -/
theorem t0_live : (liveKey (⟨0, by decide⟩ : State)).isSome = true := by decide +kernel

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

/-! ## 5. Receivers of the reference system, by cases on the labels -/

theorem tileEqB_sound {t t' : PhysicalTile 3 LL} (h : tileEqB t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

/-- **The facts of one shape**, read from the per-shape checks. -/
structure ShapeFacts (p : Parity) (b w : Bool) : Prop where
  ck : ∀ final, stationCk p b final parentC (entsT p b w) = true
  nodup : (privLabs (entsT p b w)).Nodup
  cells : ((entsT p b w).map Ent.c).Nodup
  off : ∀ en ∈ entsT p b w,
    en.c ≠ readGuardC b ∧ en.c ≠ (31, 1, 1) ∧ en.c ≠ (31, 2, 0) ∧ en.c ≠ parentC
  head : ∃ en, (entsT p b w).head? = some en ∧ en.c = (-1, 1, 1) ∧ en.t = readerTileL false .lu
  last : ∃ en, (entsT p b w).getLast? = some en ∧ en.c = (31, 1, 0)
  slab : ∀ en ∈ entsT p b w, (-1 ≤ en.c.1 ∧ en.c.1 ≤ 31) ∧
    (en.c.1 = -1 → (10 ≤ en.c.2.1 ∨ en.c.2.2 ≤ 2) ∧ en.c ≠ parentC) ∧
    (en.c.1 = 31 → en.c = (31, 1, 0) ∨ (6 ≤ en.c.2.2 ∧ en.c.2.1 ≤ 9))

theorem ShapeFacts.ent {p : Parity} {b w : Bool} (hF : ShapeFacts p b w) :
    ∀ en ∈ entsT p b w, inOK p b en = true ∧ ∀ e, FaceF (entsT p b w) en e :=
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
    (en : Ent) (hen : en ∈ entsT p b (written s b)) :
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

theorem shapeOKT_sound {p : Parity} {b w : Bool} (h : shapeOKT p b w = true) :
    ShapeFacts p b w := by
  simp only [shapeOKT, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hf, ht⟩, hnd⟩, hcells⟩, hends⟩, hslab⟩ := h
  simp only [cellsOKT, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
    ne_eq] at hcells
  simp only [endsOKT, Bool.and_eq_true] at hends
  refine ⟨fun final => by cases final; exact hf; exact ht, hnd, hcells.1,
    fun en hen => ?_, ?_, ?_, fun en hen => ?_⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hcells.2 en hen
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨h1, -⟩ := hends
    cases hh : (entsT p b w).head? with
    | none => rw [hh] at h1; exact absurd h1 (by simp)
    | some en =>
      rw [hh] at h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      exact ⟨en, rfl, h1.1, tileEqB_sound h1.2 ▸ rfl⟩
  · obtain ⟨-, h2⟩ := hends
    cases hh : (entsT p b w).getLast? with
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
    (hen' : en' ∈ entsT p b (written s b)) (hout : en.t en'.ind.opposite = some (inLab en')) :
    incomingTiles globSys (relabel (tag p s b) en.t) en'.ind.opposite =
      {relabel (tag p s b) en'.t} := by
  obtain ⟨h1, h2⟩ := recv_in p s b (hA p b (written s b)) en' hen'
  refine recv_out hA _ _ (tag p s b (inLab en')) _ ?_ (by rw [h2]) h1
    (mem_stockG_ctx p s b en' hen') ?_
  · simp [relabel, hout]
  · rw [h2]
    simp [relabel, inFace_some ((hA p b (written s b)).ent en' hen').1]

/-! ## 8. The station route, in any system with the station receivers -/

/-! ## 6. The station route in the reference system -/

/-- The exit tile of the station `(p, s, b)`: the next station's LU
(non-final), or the keyed route's stand-in (final). -/
def exitTile (p : Parity) (s : State) (b final : Bool) : PhysicalTile 3 GLab :=
  if final then t0Tile p (step s b) else relabel (tag p (step s b) false) (readerTileL false .lu)

/-- **The station route of context `(p, s, b)`** in the reference system:
the tagged station, then its exit. -/
def routeG (p : Parity) (s : State) (b final : Bool) : List (PhysicalMove 3 GLab) :=
  (entsT p b (written s b)).map (fun en => (P en.c, relabel (tag p s b) en.t)) ++
    [(P (exitCell final), exitTile p s b final)]

theorem lu_mem_stock (hA : AllShapes) (p : Parity) (x : State) :
    relabel (tag p x false) (readerTileL false .lu) ∈ stockG := by
  obtain ⟨en, hh, -, ht⟩ := (hA p false (written x false)).head
  rw [← ht]
  exact mem_stockG_ctx p x false en (List.mem_of_mem_head? hh)

/-- The exit face of the fork admits exactly the exit tile. -/
theorem recv_exit (hA : AllShapes) (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true →
      (liveKey (step s b)).isSome = true)
    (en : Ent) (hlab : en.t (exitDir final) = some (exitLab final)) :
    incomingTiles globSys (relabel (tag p s b) en.t) (exitDir final) = {exitTile p s b final} := by
  cases final with
  | false =>
    refine recv_out hA _ zp (.rdr p (step s b) (.lo false 3)) _ ?_ rfl ?_
      (lu_mem_stock hA p (step s b)) ?_
    · simp only [exitDir, exitLab, Bool.false_eq_true, if_false] at hlab
      simp [relabel, hlab, tag, tag']
    · simp [recvTile, recvF, tagFor, exitTile]
    · simp [dirG, dirF, exitTile, relabel, readerTileL, tag, tag']
  | true =>
    refine recv_out hA _ yp (.rdr p (step s b) .reset) _ ?_ rfl rfl
      (mem_stockG_t0 _ _ (hlive rfl)) ?_
    · simp only [exitDir, exitLab, if_true] at hlab
      simp [relabel, hlab, tag, tag']
    · simp [dirG, dirF, exitTile, t0Tile]

/-- **The station route is a good route of the reference system.** -/
theorem good_glob (hA : AllShapes) (p : Parity) (s : State) (b final : Bool)
    (hlive : final = true →
      (liveKey (step s b)).isSome = true) :
    GoodRoute globSys (guardSet b final) (P parentC) (routeG p s b final) :=
  good_of_ck globSys p b final (fun en => relabel (tag p s b) en.t) (exitTile p s b final)
    (entsT p b (written s b))
    (fun en _ en' hen' _ hlab => recv_next hA p s b en en' hen' hlab)
    (fun en _ e _ hb => recvG_blank _ _ (by simp [relabel, hb]))
    (fun en _ _ hlab => recv_exit hA p s b final hlive en hlab)
    parentC _ (fun _ hx => hx) ((hA p b (written s b)).ck final)

/-! ## 7. The J-form: the TRAVEL stations in a joint system

Decision D (`the transport plan` §0a): the stations run directly in
a joint system `U` (in the campaign, `D.simulator`) under a receiver law
relative to the reference system, on the renamed station tiles and their
non-receiving faces, exactly as `Tile.Construction.Passes.Out.BtermLiftJ.BtLaw` does for the keyed
return.  `travelLaw_ref` is its non-vacuity. -/

section Joint

variable {L' : Type} [DecidableEq L']

/-- **The receiver law of the TRAVEL stations in a joint system `U`**:
temperature one, and every non-receiving face of every renamed station tile
(every context `(p, s, b)`) has, in `U`, exactly the renamed reference
receivers.  (Receiving faces are exempt: they look at the cell placed just
before; `F` maps the route stand-in `t0Tile` to the actual keyed route's first
tile.) -/
structure TravelLaw (F : PhysicalTile 3 GLab → PhysicalTile 3 L') (U : System 3 L') : Prop where
  /-- Temperature one. -/
  temp : U.temperature = 1
  /-- The receiver law on the non-receiving faces of the station tiles. -/
  recv : ∀ (p : Parity) (s : State) (b : Bool), ∀ en ∈ entsT p b (written s b), ∀ e, e ≠ en.ind →
    incomingTiles U (F (relabel (tag p s b) en.t)) e =
      (incomingTiles globSys (relabel (tag p s b) en.t) e).image F

end Joint

/-! ## 8. The TRAVEL pass driver in a joint system

The stations of a TRAVEL pass are the driver `trvDriver F p v`: control
`Tile.Construction.Passes.Lift.Lft1Control.step`, station `(s, b)` the renamed station of
shape `(p, b, written s b)`, pitch `-32` along `x`, offset `v`; carried
blockers the stored bit's cell and the exit guard, parent the previous fork.
`trvDriver_obligations` discharges `Tile.Construction.Passes.Driver.Driver.Obligations` in `U`
from the law, and `trv_pass_forcedJ` is `Driver.pass_forced` for it. -/

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

/-- **The TRAVEL pass driver** of parity `p` at offset `v`, tiles renamed by `F`. -/
def trvDriver (F : PhysicalTile 3 GLab → PhysicalTile 3 L') (p : Parity) (v : Position 3) :
    Driver 3 L' where
  State := State
  step := step
  shift := P (-32, 0, 0)
  template s b := ((entsT p b (written s b)).map fun en =>
    (P en.c, F (relabel (tag p s b) en.t))).map (translateMove v)
  first s b := translateMove v (P (-1, 1, 1), F (relabel (tag p s b) (readerTileL false .lu)))
  exit s b final := translateMove v (P (exitCell final), F (exitTile p s b final))
  carried _ b final := (guardSet b final).image (Position.translate v)
  parent _ _ _ := {Position.translate v (P parentC)}
  live s b := (liveKey (step s b)).isSome

theorem P_add (a b : Pt) : Position.translate (P a) (P b) = P (a + b) := by
  funext i
  fin_cases i <;> simp [P, Position.translate]

theorem translate_P_shift (v : Position 3) (c : Pt) :
    Position.translate (P (-32, 0, 0)) (Position.translate v (P c)) =
      Position.translate v (P (c.1 - 32, c.2.1, c.2.2)) := by
  rw [Position.translate_commute, P_add]
  congr 2
  obtain ⟨x, y, z⟩ := c
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The slab of the stations along `x`, for the separation obligations. -/
def trvExtent (hA : AllShapes) (F : PhysicalTile 3 GLab → PhysicalTile 3 L') (p : Parity)
    (v : Position 3) : (trvDriver F p v).Extent where
  axis := 0
  lo := v 0 + -1
  hi := v 0 + 31
  Lo := fun q => ∃ c : Pt, q = Position.translate v (P c) ∧
    (10 ≤ c.2.1 ∨ c.2.2 ≤ 2) ∧ c ≠ parentC
  Hi := fun q => ∃ c : Pt, q = Position.translate v (P c) ∧
    (c = (31, 1, 0) ∨ (6 ≤ c.2.2 ∧ c.2.1 ≤ 9))
  lo_lt_hi := by omega
  shift_axis := by simp [trvDriver, P]
  extent := by
    intro s b q hq
    simp only [trvDriver, List.map_map, List.mem_map, Function.comp_apply] at hq
    obtain ⟨en, hen, rfl⟩ := hq
    have := ((hA p b (written s b)).slab en hen).1
    simp only [translateMove, Position.translate_apply, P]
    simp
    omega
  lo_face := by
    intro s b q hq hlo
    simp only [trvDriver, List.map_map, List.mem_map, Function.comp_apply] at hq
    obtain ⟨en, hen, rfl⟩ := hq
    have hx : en.c.1 = -1 := by
      simp only [translateMove, Position.translate_apply, P] at hlo
      simp at hlo
      omega
    exact ⟨en.c, rfl, ((hA p b (written s b)).slab en hen).2.1 hx⟩
  hi_face := by
    intro s b q hq hhi
    simp only [trvDriver, List.map_map, List.mem_map, Function.comp_apply] at hq
    obtain ⟨en, hen, rfl⟩ := hq
    have hx : en.c.1 = 31 := by
      simp only [translateMove, Position.translate_apply, P] at hhi
      simp at hhi
      omega
    exact ⟨en.c, rfl, ((hA p b (written s b)).slab en hen).2.2 hx⟩
  faces_apart := by
    rintro q ⟨c, rfl, hc⟩ ⟨c', hc', h1, h2⟩
    have hs : (trvDriver F p v).shift = P (-32, 0, 0) := rfl
    rw [hs, translate_P_shift] at hc'
    have he := P_injective ((Position.translate_injective v) hc')
    subst he
    rcases hc with hc | ⟨hz, hy⟩
    · subst hc; exact h2 rfl
    · rcases h1 with h1 | h1 <;> simp at h1 <;> omega
  exit_extent := by
    intro s b _
    simp [trvDriver, translateMove, P, exitCell]
  exit_lo := by
    intro s b _ h
    simp [trvDriver, translateMove, P, exitCell] at h

end Driver

/-! ## 9. The renamed stations are the source stations

With the renaming `relabel spellG` (the TRAVEL source spelling of the global
labels), the driver's station templates are exactly the source stations
`Tile.Construction.Travel.TrvStation.stationPiece p s b`, translated. -/

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map relabel_relabel)

theorem entsT_map (p : Parity) (b w : Bool) :
    (entsT p b w).map (fun en => (P en.c, en.t)) = stationPieceL p b w := annotate_map _ _

/-- **The TRAVEL source spelling of the global labels.** -/
def spellG : GLab → String
  | .rdr p x (.lo _ n) => northPortSpell (.lo p x n)
  | .rdr p x (.guide g) => guidePortSpell p x (baseT.guidePortT g)
  | .rdr p x .reset => resetStartSpell p x
  | .rdr p x l => spellT p x false l
  | .prv p s b l => spellT p s b l

theorem spellG_tag (p : Parity) (s : State) (b : Bool) (l : LL) :
    spellG (tag p s b l) = spellT p s b l := by
  cases l with
  | lo nxt n => cases nxt <;> rfl
  | _ => rfl

theorem spellG_comp_tag (p : Parity) (s : State) (b : Bool) :
    spellG ∘ tag p s b = spellT p s b := funext (spellG_tag p s b)

/-- **The final exit is the keyed route's reset input**: at a final state with
live key `k`, the label the last fork produces on `yp` is the route's
reset-start label `Tile.Construction.Travel.TrvRoute.resetStart p k`. -/
theorem final_reset_spellT (p : Parity) (q : State) (k : Tile.Construction.Travel.TrvKey.Key)
    (hk : liveKey q = some k) :
    spellG (.rdr p q .reset) = Tile.Construction.Travel.TrvRoute.resetStart p k := by
  unfold liveKey at hk
  cases hf : finalKey q with
  | none => rw [hf] at hk; cases hk
  | some f =>
    rw [hf] at hk
    cases f with
    | live k' =>
      cases hk
      change resetStartSpell p q = _
      delta resetStartSpell Tile.Construction.Travel.TrvSpelling.resetTokenSpell
      rw [hf]
      rfl
    | dormantBad => cases hk

/-! ## 13. The eight shapes, kernel-checked

Each check reads the faces of one fixed unsheared local station and integer
cell arithmetic; no stock, no generated table, no control row. -/

theorem shapeT_e_ff : shapeOKT .even false false = true := by decide +kernel
theorem shapeT_e_ft : shapeOKT .even false true = true := by decide +kernel
theorem shapeT_e_tf : shapeOKT .even true false = true := by decide +kernel
theorem shapeT_e_tt : shapeOKT .even true true = true := by decide +kernel
theorem shapeT_o_ff : shapeOKT .odd false false = true := by decide +kernel
theorem shapeT_o_ft : shapeOKT .odd false true = true := by decide +kernel
theorem shapeT_o_tf : shapeOKT .odd true false = true := by decide +kernel
theorem shapeT_o_tt : shapeOKT .odd true true = true := by decide +kernel

/-- **All eight TRAVEL station shapes pass the check.** -/
theorem allShapesT : AllShapes := by
  intro p b w
  apply shapeOKT_sound
  cases p <;> cases b <;> cases w
  · exact shapeT_e_ff
  · exact shapeT_e_ft
  · exact shapeT_e_tf
  · exact shapeT_e_tt
  · exact shapeT_o_ff
  · exact shapeT_o_ft
  · exact shapeT_o_tf
  · exact shapeT_o_tt

/-! ## 10. The eleven keyed routes are the source-primary keyed return

`Tile.Construction.Travel.TrvRoute.routePiece p k n0` (`n0 + 1` stations) is mirrored with
context-free route labels `RL` (`routePieceRL n0`, spelled by `spellRL p k`).
The mirror is, move for move, the keyed return of `Tile.Construction.Passes.Out.BtermLiftJ`
(`Tile.Construction.Family.SelectKeyedRoute.sourceFaces`) preceded by the reset-tail
head `tail0RL`, its ports read by `portRL`: a local check on the five source
lengths (`routeRL_eq_out`).  Hence the route of every key is certified for
every station count by `Tile.Construction.Passes.Out.BtermLiftJ`'s induction over the segments. -/

section Route

open Tile.Construction.Travel.TrvRoute (point prior)
open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)
open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

/-- Context-free labels of a keyed route. -/
inductive RL
  | rst
  | tailE (i : ℕ)
  | tailF
  | lowerS (first : Bool)
  | lowerE (first : Bool) (i : ℕ)
  | westI
  | westE (i : ℕ)
  | westA
  | upperS
  | headE (i : ℕ)
  | launch
  deriving DecidableEq

/-- **The source spelling of the route labels** of key `k` at parity `p`. -/
def spellRL (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) : RL → String
  | .rst => Tile.Construction.Travel.TrvRoute.resetStart p k
  | .tailE i => Tile.Construction.Travel.TrvRoute.tailEdge p k i
  | .tailF => Tile.Construction.Travel.TrvRoute.tailFork p k
  | .lowerS f => Tile.Construction.Travel.TrvRoute.lowerStart p k f
  | .lowerE f i => Tile.Construction.Travel.TrvRoute.lowerEdge p k f i
  | .westI => Tile.Construction.Travel.TrvRoute.westIn p k
  | .westE i => Tile.Construction.Travel.TrvRoute.westEdge p k i
  | .westA => Tile.Construction.Travel.TrvRoute.westArrive p k
  | .upperS => Tile.Construction.Travel.TrvRoute.upperStart p k
  | .headE i => Tile.Construction.Travel.TrvRoute.headEdge p k i
  | .launch => Tile.Construction.Travel.TrvRoute.nextLaunch p k

/-- Mirror of `Tile.Construction.Travel.TrvRoute.serialTile`. -/
def serialTileRL (xs : List Pt) (producer : Pt) (incoming : RL) (edge : ℕ → RL)
    (finalPort : Option (Direction 3 × RL)) (i : Fin xs.length) : PhysicalTile 3 RL :=
  let here := point xs i
  let prev := prior xs producer i
  let inLabel := if i.val = 0 then incoming else edge (i.val - 1)
  let outFace :=
    if h : i.val + 1 < xs.length then
      some (Tile.Construction.Passes.Fan.StructuralGuide.toward here (point xs ⟨i.val + 1, h⟩),
          edge i.val)
    else finalPort
  fun e =>
    if e = Tile.Construction.Passes.Fan.StructuralGuide.toward here prev then some inLabel
    else match outFace with
      | some (d, g) => if e = d then some g else none
      | none => none

/-- Mirror of `Tile.Construction.Travel.TrvRoute.serialPiece`. -/
def serialPieceRL (xs : List Pt) (producer : Pt) (incoming : RL) (edge : ℕ → RL)
    (finalPort : Option (Direction 3 × RL)) : List (Position 3 × PhysicalTile 3 RL) :=
  (List.finRange xs.length).map fun i =>
    let q := point xs i
    (pos q.1 q.2.1 q.2.2, serialTileRL xs producer incoming edge finalPort i)

theorem serialPiece_relabel (g : RL → String) (xs : List Pt) (producer : Pt) (incoming : RL)
    (edge : ℕ → RL) (finalPort : Option (Direction 3 × RL)) :
    Tile.Construction.Travel.TrvRoute.serialPiece xs producer (g incoming) (g ∘ edge)
        (finalPort.map fun x => (x.1, g x.2)) =
      (serialPieceRL xs producer incoming edge finalPort).map (relabelMove g) := by
  simp only [Tile.Construction.Travel.TrvRoute.serialPiece, serialPieceRL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  funext e
  simp only [Tile.Construction.Travel.TrvRoute.serialTile, serialTileRL, relabel]
  split_ifs with h1 h2 h3 <;> try rfl
  all_goals (cases finalPort <;> simp_all <;> split_ifs <;> rfl)

def tailPieceRL (x : Int) : List (Position 3 × PhysicalTile 3 RL) :=
  serialPieceRL (tailPoints x 0 false) (x, 1, 0) .rst RL.tailE (some (xm, .tailF))

def tailForkTileRL : PhysicalTile 3 RL := fun e =>
  if e = xp then some .tailF
  else if e = zm then some (.lowerS true)
  else if e = zp then some .upperS
  else none

def lowerPieceRL (first : Bool) (x : Int) : List (Position 3 × PhysicalTile 3 RL) :=
  serialPieceRL (lowerPoints x 0 first) (x, 8, 5) (.lowerS first) (RL.lowerE first)
    (some (xm, .westI))

def westTileRL (i : Fin 30) : PhysicalTile 3 RL := fun e =>
  let incoming := if i.val = 0 then RL.westI else .westE (i.val - 1)
  let outgoing := if _h : i.val + 1 < 30 then RL.westE i.val else .westA
  if e = xp then some incoming else if e = xm then some outgoing else none

def westPieceRL (x : Int) : List (Position 3 × PhysicalTile 3 RL) :=
  (List.finRange 30).map fun i => (pos (x - 2 - (i.val : Int)) 8 5, westTileRL i)

def middleForkTileRL : PhysicalTile 3 RL := fun e =>
  if e = xp then some .westA
  else if e = zm then some (.lowerS false)
  else if e = zp then some .upperS
  else none

def headPieceRL : List (Position 3 × PhysicalTile 3 RL) :=
  serialPieceRL (headPoints (-1) 0) (-1, 8, 5) .upperS RL.headE (some (zp, .launch))

def segmentPieceRL (first : Bool) (j : Nat) : List (Position 3 × PhysicalTile 3 RL) :=
  let x : Int := 32 * (j : Int) - 1
  lowerPieceRL first x ++ westPieceRL x ++ [(pos (x - 32) 8 5, middleForkTileRL)]

/-- **Mirror of the source route** `Tile.Construction.Travel.TrvRoute.routePiece p k n0`. -/
def routePieceRL (n0 : Fin 5) : List (Position 3 × PhysicalTile 3 RL) :=
  let n := n0.val + 1
  let xLast : Int := 32 * (n : Int) - 1
  tailPieceRL xLast ++ [(pos xLast 8 5, tailForkTileRL)] ++
    ((List.range n).reverse.flatMap fun i =>
      let j := i + 1
      segmentPieceRL (decide (j = n)) j) ++
    headPieceRL

/-- **The source route is the spelled mirror.** -/
theorem routePiece_eqRL (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (n0 : Fin 5) :
    Tile.Construction.Travel.TrvRoute.routePiece p k n0 =
      (routePieceRL n0).map (relabelMove (spellRL p k)) := by
  have hs : ∀ (xs : List Pt) (pr : Pt) (inc : RL) (ed : ℕ → RL) (d : Direction 3) (l : RL),
      Tile.Construction.Travel.TrvRoute.serialPiece xs pr (spellRL p k inc)
        (spellRL p k ∘ ed) (some (d, spellRL p k l)) =
      (serialPieceRL xs pr inc ed (some (d, l))).map (relabelMove (spellRL p k)) :=
    fun xs pr inc ed d l => serialPiece_relabel (spellRL p k) xs pr inc ed (some (d, l))
  have hw : ∀ x, Tile.Construction.Travel.TrvRoute.westPiece p k x =
      (westPieceRL x).map (relabelMove (spellRL p k)) := by
    intro x
    simp only [Tile.Construction.Travel.TrvRoute.westPiece, westPieceRL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [Tile.Construction.Travel.TrvRoute.westTile, westTileRL, relabel]
    split_ifs <;> rfl
  have hseg : ∀ f j, Tile.Construction.Travel.TrvRoute.segmentPiece p k f j =
      (segmentPieceRL f j).map (relabelMove (spellRL p k)) := by
    intro f j
    simp only [Tile.Construction.Travel.TrvRoute.segmentPiece, segmentPieceRL,
      Tile.Construction.Travel.TrvRoute.lowerPiece, lowerPieceRL, List.map_append, hw]
    rw [← hs]
    congr 2
    simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [Tile.Construction.Travel.TrvRoute.middleForkTile, middleForkTileRL, relabel]
    split_ifs <;> rfl
  have hfork : Tile.Construction.Travel.TrvRoute.tailForkTile p k =
      relabel (spellRL p k) tailForkTileRL := by
    funext e
    simp only [Tile.Construction.Travel.TrvRoute.tailForkTile, tailForkTileRL, relabel]
    split_ifs <;> rfl
  simp only [Tile.Construction.Travel.TrvRoute.routePiece, routePieceRL, List.map_append,
    List.map_flatMap, hseg, Tile.Construction.Travel.TrvRoute.tailPiece, tailPieceRL,
    Tile.Construction.Travel.TrvRoute.headPiece, headPieceRL, hfork, List.map_cons,
    List.map_nil, relabelMove]
  rw [← hs, ← hs]
  rfl

/-- The source route ports, read as route labels. -/
def portRL : Port → RL
  | .tailEdge i => .tailE i.val
  | .tailFork => .tailF
  | .resetLower .first => .lowerS true
  | .resetLower .middle => .lowerS false
  | .lowerEdge .first i => .lowerE true i.val
  | .lowerEdge .middle i => .lowerE false i.val
  | .resetWestIn => .westI
  | .westEdge i => .westE i.val
  | .resetArrive => .westA
  | .resetUpper => .upperS
  | .headEdge i => .headE i.val
  | .launch => .launch

/-- The reset-tail head: the route's first tile, receiving the reset start on
`ym` from the last station's fork `(31,1,0)`, producing the tail's edge `0` on
`zp` (in `Tile.Construction.Passes.Out.BtermLiftJ` the stand-in `standTile`). -/
def tail0RL : PhysicalTile 3 RL := fun e =>
  if e = ym then some .rst else if e = zp then some (.tailE 0) else none

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM headCell sh toMove) in
/-- **The keyed return over `m + 1` stations, with route labels**: the
reset-tail head at the station handoff cell, then `Tile.Construction.Passes.Out.BtermLiftJ.bodyM m`
with its ports read by `portRL`. -/
def outRouteRL (m : ℕ) : List (Position 3 × PhysicalTile 3 RL) :=
  (P (headCell m), tail0RL) :: (bodyM m).map (relabelMove portRL)

/-- Bounded equality of move lists (coordinates and the six faces). -/
def moveEqB (a b : Position 3 × PhysicalTile 3 RL) : Bool :=
  a.1 0 == b.1 0 && a.1 1 == b.1 1 && a.1 2 == b.1 2 && dirs.all fun e => a.2 e == b.2 e

def movesEqB : List (Position 3 × PhysicalTile 3 RL) → List (Position 3 × PhysicalTile 3 RL) → Bool
  | [], [] => true
  | a :: A, b :: B => moveEqB a b && movesEqB A B
  | _, _ => false

theorem moveEqB_sound {a b : Position 3 × PhysicalTile 3 RL} (h : moveEqB a b = true) :
    a = b := by
  simp only [moveEqB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  apply Prod.ext
  · funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · funext e
    simpa using h3 e (mem_dirs e)

theorem movesEqB_sound : ∀ {A B : List (Position 3 × PhysicalTile 3 RL)},
    movesEqB A B = true → A = B
  | [], [], _ => rfl
  | a :: A, b :: B, h => by
    simp only [movesEqB, Bool.and_eq_true] at h
    rw [moveEqB_sound h.1, movesEqB_sound h.2]
  | [], _ :: _, h => by simp [movesEqB] at h
  | _ :: _, [], h => by simp [movesEqB] at h

/-! The five source lengths, kernel-checked against the keyed return (each a
fixed local piece of at most `65 + 78·5` moves; no stock). -/

theorem routeRL_0 : movesEqB (routePieceRL 0) (outRouteRL 0) = true := by decide +kernel
theorem routeRL_1 : movesEqB (routePieceRL 1) (outRouteRL 1) = true := by decide +kernel
theorem routeRL_2 : movesEqB (routePieceRL 2) (outRouteRL 2) = true := by decide +kernel
theorem routeRL_3 : movesEqB (routePieceRL 3) (outRouteRL 3) = true := by decide +kernel
theorem routeRL_4 : movesEqB (routePieceRL 4) (outRouteRL 4) = true := by decide +kernel

/-- **The source route mirror is the keyed return** for all five source
lengths. -/
theorem routeRL_eq_out (n0 : Fin 5) : routePieceRL n0 = outRouteRL n0.val := by
  apply movesEqB_sound
  fin_cases n0
  · exact routeRL_0
  · exact routeRL_1
  · exact routeRL_2
  · exact routeRL_3
  · exact routeRL_4

/-- The spelling of the keyed-return ports for key `k` at parity `p`. -/
def portSpell (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) : Port → String :=
  spellRL p k ∘ portRL

/-- **The TRAVEL keyed route over `m + 1` stations** (any `m`): the reset-tail
head and the spelled keyed return, ending with the head's last tile. -/
def trvRoute (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (m : ℕ) :
    List (Position 3 × PhysicalTile 3 String) :=
  (outRouteRL m).map (relabelMove (spellRL p k))

/-- **Every source route is `trvRoute`**: `Tile.Construction.Travel.TrvRoute.routePiece p k n0`
is the keyed return over `n0 + 1` stations, spelled. -/
theorem routePiece_eq_trvRoute (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (n0 : Fin 5) :
    Tile.Construction.Travel.TrvRoute.routePiece p k n0 = trvRoute p k n0.val := by
  rw [routePiece_eqRL, routeRL_eq_out]
  rfl

end Route

/-! ## 11. The keyed route in a joint system, for every station count

The route of key `k` at parity `p` runs in a joint system `U` under the
receiver law `Tile.Construction.Passes.Out.BtermLiftJ.BtLaw f U` of the renaming
`f = F ∘ relabel (portSpell p k)` (non-vacuity:
`Tile.Construction.Passes.Out.BtermLiftJ.btLaw_ref`).
`Tile.Construction.Passes.Out.BtermLiftJ.out_bterm_lift1J` proves the run by induction over the
segments; `trvRoute_moves` identifies its moves with the spelled TRAVEL route, and its exit tile
carries the key's launch `nextLaunch p k`. -/

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)
open Tile.Construction.Passes.Out.BtermLiftJ (BtLaw blockersL cellsM
  luTile luEntry toMove sh bodyM headCell)
open Tile.Construction.Passes.Fan.JointCheckedPieces (LF)
open Tile.Construction.Travel.TdnJ (RRunJ)

variable {L' : Type} [DecidableEq L']

/-- The exit of the route carries the key's launch on `zm`. -/
theorem exit_launch (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    relabel (portSpell p k) luTile Tile.Construction.Family.SelectKeyedRoute.zm =
        some (Tile.Construction.Travel.TrvRoute.nextLaunch p k) := by
  simp [relabel, luTile, portSpell, portRL, spellRL]

end RouteJ

/-! ## 12. Seams

Station → route (the fork's reset start is the route head's input), route →
next TRAVEL pass (keys `cont*`, `next*`: the launch is the next pass's LU at the
header state of the same mode and the opposite parity; the exit cell is the
first LU `(-1,1,1)` of the frame `(0,17,0)` above), LIFT_3 → TRAVEL[1], and
TRAVEL → TDN (the exit cell is `TDN.s`'s launch cell at `TravelSeam.seamBase`,
the launch is the TDN pass-`s` launch). -/

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)
open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

/-- **Station → route, spelled**: at a final state with live key `k`, the last
fork's `yp` label is the reset-tail head's `ym` label. -/
theorem fork_reset_eq_route_in (p : Parity) (s : State) (b : Bool)
    (k : Key) (hk : liveKey (step s b) = some k) :
    Tile.Construction.Travel.TrvStation.forkTile p s b yp =
      relabel (spellRL p k) tail0RL ym := by
  have h := final_reset_spellT p (step s b) k hk
  simp only [spellG] at h
  simp [Tile.Construction.Travel.TrvStation.forkTile, relabel, tail0RL, spellRL, h, xm, yp, ym,
    zp]

/-- **Route → next TRAVEL pass, spelled**: the keys `contD/T`, `nextD/T`
launch exactly the `zm` label of the next pass's reader LU at the header state
`initial μ`, parity `p.flip`. -/
theorem route_launch_trv (p : Parity) (k : Key) (μ : Mode) (hk : receiver k = .trv μ)
    (b : Bool) :
    Tile.Construction.Travel.TrvReader.readerTile p.flip (initial μ) b .lu zm =
      some (nextLaunch p k) := by
  cases k <;> simp [receiver] at hk <;> subst hk <;>
    simp [Tile.Construction.Travel.TrvReader.readerTile, nextLaunch, trvLaunch]

/-- **TRAVEL → TDN, spelled**: the keys `tdn0/1/3` launch the TDN passes
`1, 4, 10` at the opposite parity (`TravelTdnJoint`'s `jOf = ![0,3,9]`,
zero-based). -/
theorem route_launch_tdn (p : Parity) :
    nextLaunch p .tdn0 = tdnLaunch p.flip 1 ∧ nextLaunch p .tdn1 = tdnLaunch p.flip 4 ∧
      nextLaunch p .tdn3 = tdnLaunch p.flip 10 := ⟨rfl, rfl, rfl⟩

end Seams

#print axioms stationPiece_eqT
#print axioms allShapesT
#print axioms final_reset_spellT
#print axioms routePiece_eqRL
#print axioms routeRL_eq_out
#print axioms routePiece_eq_trvRoute
#print axioms fork_reset_eq_route_in
#print axioms route_launch_trv
#print axioms route_launch_tdn
end Tile.Construction.Travel.J
