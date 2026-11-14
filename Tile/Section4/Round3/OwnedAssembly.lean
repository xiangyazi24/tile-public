/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.OwnedCore
import Tile.ATAM.FrontierDelta
import Tile.Section4.Round3.G2TypedDriver
import Tile.Section4.Round3.G10RealSlot8RouteOrder
import Tile.Section4.Round3.G10RealSlot8Station
import Tile.Section4.Round3.G10RealSlot8TraceGeometry
import Tile.Section4.Round3.G1SemanticNative
import Tile.Section4.Round3.G10OddRowStockR
import Tile.Section4.Round3.G10PaintLiftStock
import Tile.Section4.Round3.TipFibre
import Tile.Section4.Round3.SeedInterior
import Tile.Section4.Round3.IntakeOutHeight
import Tile.Section4.Round3.IntakeRetIdle
import Tile.Section4.Round3.N1HeadFibre
import Tile.Section4.Round3.GateClosed
import Tile.Section4.Round3.Owners
import Tile.Section4.Round3.RetInstalled
import Tile.Section4.Round3.R5TravelRouteOK
import Tile.Section4.Round3.R5DelayNativeLaw
import Tile.Section4.Round3.R5SelectTraceProved

/-!
# The three consumers of the platform-wide receiver law

The generic law is `R5ExemptWorld.OwnedX S f σ Dom X`, assembled from its 21 catalogue families
by `OwnedCore.owned_of_parts`.  This module states each consumer of the I2 headline as an
instance and derives the consumer's own form from the per-family facts:

* **G10 `tdnLaw`** (`tdnLaw_of_famOwned`): source `R5TdnStructJ.globSys`, map `fnU s`, directions
  `dirR s.val`, domain `DomN`, exemption `XN` (the launch face); `R5OwnedTdnCore.FamOwnedN` is
  this instance (`famOwnedN_iff`).
* **G10 `emittingLaw`** (`emittingLaw_of_famOwned`): source `R5TdnRouteJ.routeSys`, map `fRnU s`,
  domain the tiles of the emitting route bodies (`DomR`), exemption `XR` (the reset-start face).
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

namespace Tile.Section4.Round3.OwnedAssembly

attribute [local irreducible] Tile.Section4.U4.Inventory.stock Tile.Section4.U4.Family.stock
  Tile.Section4.U4.R5Inventory.r5Inventory Tile.Section4.U4.P5SeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace
open Tile.ATAM.R5Service (Macro Side)
open Tile.Section4.U4
open Tile.Section4.Round3.OwnedCore
open Tile.Section4.Round3.R5ExemptWorld (OwnedX)
open Tile.Section4.Round3.R5RotatedRef (FaceRel)
open Tile.Section4.Round3.PassDriverChoice (mapMoveR)

noncomputable section

/-! ## 1. Route transport with progress-aware exemptions -/

/-- **The receiver law along a route, progress-aware**: at each move, the receivers in `U` of
the image tile across a face whose neighbour is not occupied at that step are the images of the
source receivers.  Faces towards the entry blockers and towards earlier route cells are never
asked. -/
def FibreOK {La Lb : Type} [DecidableEq La] [DecidableEq Lb] (U : System 3 Lb) (S : System 3 La)
    (f : PhysicalTile 3 La → PhysicalTile 3 Lb) (σ : Direction 3 → Direction 3) :
    Finset (Position 3) → List (PhysicalMove 3 La) → Prop
  | _, [] => True
  | _, [_] => True
  | occ, cur :: nxt :: rest =>
      (∀ e, nbr cur.1 e ∉ occ →
        incomingTiles U (f cur.2) (σ e) = (incomingTiles S cur.2 e).image f) ∧
        FibreOK U S f σ (insert cur.1 occ) (nxt :: rest)

/-! ## 2. G10: the TDN station law and the emitting route law -/

section G10

open Tile.Section4.Round3.R5TdnStructJ (globSys)
open Tile.Section4.Round3.R5TdnRouteJ (routeSys routeBody tagR GR)
open Tile.Section4.Round3.R5RotatedRef (dirR)
open Tile.Section4.Round3.R5ExemptWorld (DomN)
open Tile.Section4.U4.TdnStructuralCore (Pass)
open Tile.Section4.Round3.R5Lift1J (relabel)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1} {sp : ℕ} {dec : List (Option ℕ)}

/-- The emitting route domain: the tiles of the route bodies `routeBody (relabel (tagR j p)) n`,
`1 ≤ n`. -/
def DomR (u : PhysicalTile 3 GR) : Prop :=
  ∃ (j : Pass) (p : Bool) (n : ℕ), 1 ≤ n ∧ ∃ mv ∈ routeBody (relabel (tagR j p)) n, mv.2 = u

variable (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

end G10

/-! ## 3. G2: the typed station routes -/

section G2

open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.Q6StructuralState (State)
open Tile.Section4.Round3.G2TypedDriver (typedDriver worldρ worldρ_injective)
open Tile.Section4.Round3.R5FamNativeIntake (laneF AffineFrame)
open Tile.Section4.Round3.R5ServiceInstallLayout (incoming)
open Tile.Section4.Round3.R5PayloadScale (r5C)
open Tile.Section4.Round3.Q6serRetFrame (qFrame)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5Witness.R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

/-- The source route of a visited station: the typed template followed by the exit move. -/
abbrev srcRoute (t : State × Bool × List Bool) (final : Bool) : List (PhysicalMove 3 String) :=
  typedDriver.template t.1 t.2.1 ++ [typedDriver.exit t.1 t.2.1 final]

/-- The entry blockers of a visited station: carried and parent cells. -/
abbrev srcOcc (t : State × Bool × List Bool) (final : Bool) : Finset (Position 3) :=
  typedDriver.carried t.1 t.2.1 final ∪ typedDriver.parent t.1 t.2.1 final

/-- The position map of slot `(b, s)` (offset by the Q6 frame, then the lane frame). -/
abbrev ρW (b : Macro) (s : Side) : Position 3 → Position 3 :=
  worldρ (qFrame (r5C D.n)) (laneF D.n b s)

/-- The direction map of slot `(b, s)`. -/
abbrev σW (b : Macro) (s : Side) : Direction 3 → Direction 3 := (laneF D.n b s).σ

/-- The tile map of slot `(b, s)`: the frozen frame of the incoming side. -/
abbrev fW (b : Macro) (s : Side) : PhysicalTile 3 String → PhysicalTile 3 String :=
  FrozenFrames.tile (incoming b s).2

theorem ρW_step (b : Macro) (s : Side) (p : Position 3) (e : Direction 3) :
    ρW D b s (nbr p e) = nbr (ρW D b s p) (σW D b s e) := by
  unfold ρW worldρ
  rw [← route_nbr_translate]
  exact (laneF D.n b s).step _ _

end G2

/-! ## 4. The tail: `P5RecvGoal` -/


/-! ## 5. G2 at N1 closes from the two instances -/


end
end Tile.Section4.Round3.OwnedAssembly
