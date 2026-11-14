/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5TCellSim
import Tile.Section4.Round3.G2TypedDriver
import Tile.Section4.Round3.Q6StructuralProbeStation
import Tile.Section4.Round3.Q6StructuralProbeFamily
import Tile.Section4.U4.Z10BStructuralProbe
import Tile.Section4.U4.P5SeamCatalog
import Tile.Section4.Round3.ResetTailHead
import Tile.Section4.Round3.ResetLowerFirst
import Tile.Section4.Round3.ResetLowerMiddle
import Tile.Section4.Round3.ResetWest
import Tile.Section4.Round3.G1P5ChainStock
import Tile.Section4.Round3.R5IntakeTailConcrete

/-!
# The structural P5 drivers (P5T, step 2)

Route D of the source analysis: the P5 tail actually executed in the installed system is defined from the
structural constructors, not from the numeric PROBE table.  Every tile of this module is the
installed image of a structural source tile:

* `renderS s u = seamRepairAll (FrozenFrames.tile (s + 2) u)` is the installation map of the
  Z10B component in the lane frame `s + 2` of side `s` (`R5Inventory.z10bFamily` framed by
  `FrozenFrames.family`, then `P5SeamRepair.r5InventorySeam`);
* PROBE stations: `Q6StructuralProbeStation.stationPiece`, spelled by
  `Q6StructuralProbeReader.physicalSpell`, terminal forks repaired by
  `Z10BStructuralProbe.repair` (the stock of `Z10BStructuralProbe.stationFamily`);
* PROBE reset: the retained roles `Q6StructuralProbeResetLN.faces` at the source polyline
  points (`ResetTailHead.tailSourceMove`/`headSourceMove`/`forkSourceMove`,
  `ResetLowerFirst.sourceMove`, `ResetLowerMiddle.sourceMove`,
  `ResetWest.sourceMove`);
* CHAIN: the working-reset, periodic-return and seal roles `G1P5ChainStock.roles`,
  spelled by `G1P5ChainStock.faces`;
* the terminal handoff of the last row is the actual first apex tile
  `R5IntakeTailConcrete.apexTile s p 0` (no `oldHead` placeholder).

Positions are canonical (the frame of `refP5`).  Station, reset and probe-row positions are
the structural source positions.  The CHAIN cells are the legacy cell skeleton
`(chainTmpl k).map Entry.cell` (route D keeps `refP5` as the cell specification); only the
cell triple of an entry is read, never its label index.  No definition here reads
`Q6serGen.stock.tileAt` or `Z10BString.labelName`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.P5TDrivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverChain (Entry Cell cellPos addCell col)
open Tile.Section4.Round3.Q6StructuralProbeState (State)

noncomputable section

/-! ## 1. Installed spelling -/

/-- The installed image, in the lane frame of side `s`, of a frame-zero source tile. -/
def renderS (s : Fin 4) (u : PhysicalTile 3 String) : PhysicalTile 3 String :=
  P5SeamRepair.seamRepairAll (FrozenFrames.tile (s + 2) u)

/-- The same on a move (position unchanged). -/
def renderMove (s : Fin 4) (m : PhysicalMove 3 String) : PhysicalMove 3 String :=
  (m.1, renderS s m.2)

/-- The PROBE parity bit (`even ↦ false`, `odd ↦ true`), as in the source grammar. -/
def bitOf : Q6serGen.Parity → Bool
  | .even => false
  | .odd => true

/-! ## 2. The PROBE row driver -/

/-- An installed PROBE station tile: spelled, terminal fork repaired, framed. -/
def stationTileS (s : Fin 4) (t : PhysicalTile 3 Q6StructuralProbeReader.Label) :
    PhysicalTile 3 String :=
  renderS s (Z10BStructuralProbe.repair (Q6StructuralProbeReader.physicalSpell t))

/-- The LU reader tile of the station entered in `q`. -/
def luS (s : Fin 4) (p : Q6serGen.Parity) (q : State) : PhysicalTile 3 String :=
  stationTileS s (Q6StructuralProbeReader.rawTile (bitOf p) q false .lu)

/-- A completed PROBE row: the countdown state is `done`. -/
def isDone : State → Bool
  | .done _ => true
  | _ => false

/-- The handoff tile after a row ending in `q`: the first reset tile for the continue key
(`done false`), the first apex tile for the terminal key (`done true`).  Other states never
end a row (`isDone`); there the next LU is used. -/
def handoffS (s : Fin 4) (p : Q6serGen.Parity) : State → PhysicalTile 3 String
  | .done false => renderS s (ResetTailHead.tailSourceMove p 0).2
  | .done true => R5IntakeTailConcrete.apexTile s (bitOf p) 0
  | q => luS s p q

/-- **The structural PROBE6 row driver** of side `s` at parity `p`: states and transition of
`Q6StructuralProbeState`, the station `stationPiece`, pitch `(-32, 0, 0)`. -/
def probeDriverS (s : Fin 4) (p : Q6serGen.Parity) : Driver 3 String where
  State := State
  step q b := (Q6StructuralProbeState.step q b).2
  shift := pos (-32) 0 0
  template q b := (Q6StructuralProbeStation.stationPiece (bitOf p) q b).map
    fun m => (m.1, stationTileS s m.2)
  first q _ := (pos (-1) 1 1, luS s p q)
  exit q b final :=
    if final then (pos 31 2 0, handoffS s p (Q6StructuralProbeState.step q b).2)
    else (pos 31 1 1, luS s p (Q6StructuralProbeState.step q b).2)
  carried _ b final := {G2TypedDriver.readGuard b, G2TypedDriver.exitGuard final}
  parent _ _ _ := {pos (-1) 1 0}
  live q b := isDone (Q6StructuralProbeState.step q b).2

/-- The structural row driver of generation `k` in the frame of the chain. -/
def rowDriverS (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) : Driver 3 String :=
  (probeDriverS s (ProbeRowFrame.rowParity k)).offset (ProbeRowFrame.rowOffset n m ds k)

/-! ## 3. The PROBE reset -/

/-- A column piece: the lower path (first column or middle column), the west chain, the
middle fork. -/
def colS (s : Fin 4) (p : Q6serGen.Parity) (first : Bool) : List (PhysicalMove 3 String) :=
  ((if first then (List.finRange 47).map (ResetLowerFirst.sourceMove p)
    else (List.finRange 47).map (ResetLowerMiddle.sourceMove p)) ++
    (List.finRange 30).map (ResetWest.sourceMove p) ++
    [ResetTailHead.forkSourceMove p false]).map (renderMove s)

/-- The first move of a column piece. -/
def colFirstS (s : Fin 4) (p : Q6serGen.Parity) (first : Bool) : PhysicalMove 3 String :=
  renderMove s (if first then ResetLowerFirst.sourceMove p 0
    else ResetLowerMiddle.sourceMove p 0)

/-- The exit of a column piece: the next column's lower path one pitch west, or, after the
westmost column, the head path. -/
def colExitS (s : Fin 4) (p : Q6serGen.Parity) (final : Bool) : PhysicalMove 3 String :=
  if final then renderMove s (ResetTailHead.headSourceMove p 0)
  else translateMove (cellPos (col (-1))) (colFirstS s p false)

/-- **The structural column driver** of the reset (two states: first / other columns). -/
def returnDriverS (s : Fin 4) (p : Q6serGen.Parity) : Driver 3 String where
  State := Bool
  step _ _ := false
  shift := cellPos (col 1)
  template q _ := colS s p q
  first q _ := colFirstS s p q
  exit _ _ final := colExitS s p final
  carried _ _ final := {cellPos (PassDriverProbeReset.colGuard final)}
  parent _ _ _ := {cellPos PassDriverProbeReset.colFork}
  live _ _ := true

/-- The column driver placed at the last probe station. -/
def resetDriverS (s : Fin 4) (p : Q6serGen.Parity) (n : ℕ) : Driver 3 String :=
  (returnDriverS s p).offset (cellPos (col (-(n : ℤ))))

/-- The continue tail (thirteen serial tiles and the first fork). -/
def tailMovesS (s : Fin 4) (p : Q6serGen.Parity) : List (PhysicalMove 3 String) :=
  ((List.finRange 13).map (ResetTailHead.tailSourceMove p) ++
    [ResetTailHead.forkSourceMove p true]).map (renderMove s)

/-- The head path at the first station (column `-n`). -/
def headMovesS (s : Fin 4) (p : Q6serGen.Parity) (n : ℕ) : List (PhysicalMove 3 String) :=
  ((List.finRange 51).map (ResetTailHead.headSourceMove p)).map
    fun m => translateMove (cellPos (col (-(n : ℤ)))) (renderMove s m)

/-- **The structural reset** of a row of `n + 1` stations: tail, column pass, head path. -/
def resetScheduleS (S : System 3 String) (s : Fin 4) (p : Q6serGen.Parity) (n : ℕ) :
    List S.Placement :=
  (tailMovesS s p).map (Move.toPlacement S) ++
    (resetDriverS s p n).passSchedule S true (PassDriverProbeReset.resetWord n) ++
    (headMovesS s p n).map (Move.toPlacement S)

/-- The structural reset translated to the origin of its row. -/
def resetScheduleAtS (S : System 3 String) (v : Position 3) (s : Fin 4)
    (p : Q6serGen.Parity) (r : ℕ) : List S.Placement :=
  (resetScheduleS S s p r).map (fun pl => ⟨Position.translate v pl.position, pl.tile⟩)

/-! ## 4. The CHAIN -/

/-- One chain piece at column `x.2`: the legacy cell skeleton of kind `x.1`, carrying the
structural role tiles of that kind in order. -/
def pmS (s : Fin 4) (x : Q6serGen.CKind × ℤ) : List (PhysicalMove 3 String) :=
  List.zipWith (fun (c : Cell) r =>
      (cellPos (addCell (col x.2) c), renderS s (G1P5ChainStock.faces r)))
    ((Q6serGen.chainTmpl x.1).map PassDriverChain.Entry.cell)
    (G1P5ChainStock.roles x.1)

/-- The route of a list of chain pieces. -/
def routeS (s : Fin 4) : List (Q6serGen.CKind × ℤ) → List (PhysicalMove 3 String)
  | [] => []
  | x :: r => pmS s x ++ routeS s r

/-- **The structural chain** (exit excluded), with the piece list of `PassDriverChain`. -/
def walkMovesS (s : Fin 4) (n m : ℕ) : List (PhysicalMove 3 String) :=
  routeS s ((.P, (n : ℤ) + 2) :: (.F, (n : ℤ) + 1) ::
    (PassDriverChain.mtail n ++ (PassDriverChain.qtail 2 n ++ PassDriverChain.wtail n m)))

end

end Tile.Section4.Round3.P5TDrivers

#print axioms Tile.Section4.Round3.P5TDrivers.probeDriverS
#print axioms Tile.Section4.Round3.P5TDrivers.returnDriverS
#print axioms Tile.Section4.Round3.P5TDrivers.walkMovesS
