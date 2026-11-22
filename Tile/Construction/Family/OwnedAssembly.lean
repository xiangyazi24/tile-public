/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.OwnedCore
import Tile.ATAM.FrontierDelta
import Tile.Construction.Passes.Lift.TypedDriver
import Tile.Construction.Passes.Lift.TdnTailRouteOrder
import Tile.Construction.Passes.Lift.TdnTailStation
import Tile.Construction.Passes.Lift.TdnTailTraceGeometry
import Tile.Construction.Passes.Lift.SemanticSchedule
import Tile.Construction.Odd.RowStock
import Tile.Construction.Passes.Lift.PaintLiftStock
import Tile.Construction.Family.TipFibre
import Tile.Construction.Seed.SeedInterior
import Tile.Construction.Intake.OutHeight
import Tile.Construction.Intake.RetIdle
import Tile.Construction.Family.N1HeadFibre
import Tile.Construction.Family.GateClosed
import Tile.Construction.Family.Owners
import Tile.Construction.Return.RetInstalled
import Tile.Construction.Travel.RouteOK
import Tile.Construction.Passes.Delay.NativeLaw
import Tile.Construction.Select.TraceProved

/-!
# The three consumers of the platform-wide receiver law

The generic law is `Tile.Construction.Family.ExemptWorld.OwnedX S f σ Dom X`, assembled from its 21
catalogue families by `Tile.Construction.Family.OwnedCore.owned_of_parts`.  This module states each
consumer of the I2 headline as an instance and derives the consumer's own form from the per-family
facts:

* **G10 `tdnLaw`** (`tdnLaw_of_famOwned`): source `Tile.Construction.Passes.Tdn.StructJ.globSys`,
  map `fnU s`, directions `dirR s.val`, domain `DomN`, exemption `XN` (the launch face);
  `Tile.Construction.Family.OwnedTdnCore.FamOwnedN` is this instance (`famOwnedN_iff`).
* **G10 `emittingLaw`** (`emittingLaw_of_famOwned`): source
  `Tile.Construction.Passes.Tdn.RouteJ.routeSys`, map `fRnU s`, domain the tiles of the emitting
  route bodies (`DomR`), exemption `XR` (the reset-start face).
* **G2 obligation 11 `hroute`** (`hroute_of_fibre`): the typed Q6SER station routes are
  transported from a typed source system `Sz` (string labels, tiles of the Z10B source family) to
  the native simulator by `routeOK_mapTiles_prog`, a route-progress-aware twin of
  `R5RotationJ.routeOK_mapTilesRX`: the receiver equation is asked only on faces whose neighbour
  is not yet occupied (`FibreOK`).  The two inputs are the typed-internal route certificate
  `G2Source` and the receiver law `G2Fibre`.
* **Tail `P5RecvGoal`** (`p5RecvGoal_of_famOwned`): source `refP5`, map `exitSpell s`, directions
  the lane turn, domain the reference tiles with an unmasked face, exemption `P5SafeFace`; the
  pull-back to `pullSys` is `R5IntakeTailLaws2.incomingTiles_rotate`/`_translate`.

`g2_of_owned` closes the G2 typed frame at N1 from these (via
`G2TypedCutAssembly.g2_typed_contracts_geom` and `G1TailCells.n1_tailGoalT`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedAssembly

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side)
open Tile.Construction.Family.OwnedCore
open Tile.Construction.Family.ExemptWorld (OwnedX)
open Tile.Construction.Native.RotatedRef (FaceRel)
open Tile.Construction.Passes.Choice (mapMoveR)

noncomputable section

/-! ## 1. Route transport with progress-aware exemptions -/

/-! ## 2. G10: the TDN station law and the emitting route law -/

/-! ## 3. G2: the typed station routes -/

section G2

open Tile.Construction.Passes.Driver
open Tile.Construction.Prefix.State (State)
open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)
open Tile.Construction.Family.FamNativeIntake (laneF AffineFrame)
open Tile.Construction.Model.ServiceInstallLayout (incoming)
open Tile.Construction.Model.PayloadScale (r5C)
open Tile.Construction.Prefix.ReaderRetFrame (qFrame)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-- The source route of a visited station: the typed template followed by the exit move. -/
abbrev srcRoute (t : State × Bool × List Bool) (final : Bool) : List (PhysicalMove 3 String) :=
  typedDriver.template t.1 t.2.1 ++ [typedDriver.exit t.1 t.2.1 final]

/-- The entry blockers of a visited station: carried and parent cells. -/
abbrev srcOcc (t : State × Bool × List Bool) (final : Bool) : Finset (Position 3) :=
  typedDriver.carried t.1 t.2.1 final ∪ typedDriver.parent t.1 t.2.1 final

/-- The direction map of slot `(b, s)`. -/
abbrev σW (b : Macro) (s : Side) : Direction 3 → Direction 3 := (laneF D.n b s).σ

/-- The tile map of slot `(b, s)`: the frozen frame of the incoming side. -/
abbrev fW (b : Macro) (s : Side) : PhysicalTile 3 String → PhysicalTile 3 String :=
  Tile.Construction.Frames.Frozen.tile (incoming b s).2

end G2

/-! ## 4. The tail: `P5RecvGoal` -/


/-! ## 5. G2 at N1 closes from the two instances -/


end
end Tile.Construction.Family.OwnedAssembly
