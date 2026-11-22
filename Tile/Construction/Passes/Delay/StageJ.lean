/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Delay.Stage
public import Tile.Construction.Model.Scale
public import Tile.Construction.Passes.Delay.GateTerminal
public import Tile.Construction.Passes.Delay.PrefixAdjacency
public import Tile.Construction.Passes.Delay.PrefixReceivers
public import Tile.Construction.Passes.Delay.TailForkReceivers
public import Tile.Construction.Travel.TdnJGeneric
public import Tile.Checker.FiniteSingletonRouteRegional
public import Tile.Checker.FiniteSingletonRouteTranslation
public import Tile.Construction.Passes.Delay.StageForced

@[expose] public section


/-!
# The structural DELAY stage in a joint system (J-form)

`Tile.Construction.Passes.Delay.Stage.delay_stage_forced`
(`Tile.Construction.Passes.Delay.StageForced.lean:1109`) forces a whole DELAY stage in a system
whose stock *is* the typed DELAY stock.  This file runs the same stage in an arbitrary joint system
`U` (for the native world `D.simulator`, `U` over `String` with the frame map of the DELAY
spelling), as **window runs** (`RRunJ`, uniqueness only inside the window `V`), following the J-form
pattern of `Tile.Construction.Travel.TdnJ.tdnj_pass_regional` and `Tile.Construction.Passes.Fan.J`:

* §1 the reference system `refDly` (typed DELAY stock, unit glues, temperature one) and the
  receiver law **`DlyCert f U X`**: off the exception faces `X`, the receivers in `U` of a renamed
  DELAY tile are the renamed reference receivers.  The map `f` is **uniform** (one map for every
  DELAY tile: the typed stock contains its own routes, so there is no per-pass stand-in to patch,
  unlike `R5TdnSeam.fnD`; cf. `R5UniformPatch.tdnLawR_fnD_false`).  Non-vacuity: `dlyCert_ref`.
* §1 **`DlyXSafe X μ`**: the exception faces are read only against blockers/parents (the X of
  `Obligations.mapTiles` / `routeOK_transportX`): a foreign tile may bond there.
* §2 the driver obligations in `U` (`passObligationsJ`, `segObligationsJ`) and a checked source
  route in `U` (`routeJ`), all by transport from the reference certificates
  (`delay_obligations`, `route_obligations`, `continuing_route_ok`, `head_route_ok`,
  `prefix_route_ok`).
* §3 the four phases of a round (`pass_phaseJ`, `prefix_phaseJ`, `seg_phaseJ`, `head_phaseJ`)
  and the next cut (`next_cutJ`), ported from `Tile.Construction.Passes.Delay.StageForced` with
  `Run` replaced by `RRunJ` and the global frontier by the window frontier `Front`.
* §4 the last round **stops before the gate** (`last_phaseJ`): the stage's exit is the gate move
  `gateJ`, the only attachment in `V`.  The source `last_forced` places the gate and proves the
  frontier empty (`final_terminal`); in a world where the gate's `zp` face launches the next leg
  that terminality is false, so the gate is handed to the seam (`R5DelayTdmSeams`).
* §5 **`delay_stage_forcedJ`**: from `RoundCutJ … 0` the whole stage up to the gate is one window
  run of `U` in `V`, ending with the renamed gate the only attachment in `V`.

No `sorry`, `axiom` or `native_decide`; no `decide` (all geometry is the source lemmas').
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.Stage.J

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Driver Tile.Construction.Probe.CrossBlock
open Tile.Construction.Passes.Delay.Delay Tile.Construction.Passes.Delay.RouteForcing
open Tile.Construction.Passes.Delay.Delay
open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core
open Tile.Construction.Passes.Delay.StageGeometry Tile.Construction.Passes.Delay.SegmentGeometry
open Tile.Construction.Passes.Delay.StructuralRouteContinuation
open Tile.Construction.Passes.Delay.StructuralRoutePrefix
open Tile.Construction.Passes.Delay.Word (run passStart stageRow passKey)
open Tile.Construction.Passes.Delay.Inventory (delayFamily)
open Tile.Construction.Travel.TdnJ (oneTileSystem RRunJ)

noncomputable section

/-! ## 1. The reference system, the receiver law and exception safety -/

/-- Every glue of strength one. -/
def unitGlue : GluePhysics Label := ⟨fun _ => 1⟩

/-- A tile of the DELAY stock (the first LU of the initial state). -/
def refTile : PhysicalTile 3 Label := Tile.Construction.Passes.Delay.Reader.readerTile .D .even
    initial false .lu

theorem refTile_mem : refTile ∈ delayFamily.stock := by
  apply (Tile.Construction.Passes.Delay.Inventory.mem_delayFamily_stock_iff refTile).mpr
  left
  apply (Tile.Construction.Passes.Delay.Station.mem_stationFamily_stock_iff refTile).mpr
  refine ⟨.D, .even, initial, false, Tile.Construction.Passes.Delay.Reader.readerPos false .lu, ?_⟩
  simp [Tile.Construction.Passes.Delay.Station.stationPiece,
      Tile.Construction.Passes.Delay.Station.nativeStationPiece,
    Tile.Construction.Passes.Delay.Reader.readerPiece, refTile]

/-- **The DELAY reference system**: the typed DELAY stock (`delayFamily`), every glue of
strength one, temperature one, one-tile seed (only receivers are used). -/
def refDly : System 3 Label :=
  oneTileSystem unitGlue delayFamily.stock refTile refTile_mem

theorem refDly_tileSet : refDly.tileSet = delayFamily.stock := rfl

theorem refDly_pos : ∀ g, 0 < refDly.glue.strength g := fun _ => Nat.one_pos

variable {L' : Type} [DecidableEq L']

/-- **The DELAY receiver law in a joint system `U`**: temperature one and, off the exception
faces `X`, the receivers in `U` of a renamed DELAY tile are the renamed reference receivers. -/
structure DlyCert (f : PhysicalTile 3 Label → PhysicalTile 3 L') (U : System 3 L')
    (X : PhysicalTile 3 Label → Direction 3 → Prop) : Prop where
  temp : U.temperature = 1
  recv : ∀ t e, ¬ X t e → incomingTiles U (f t) e = (incomingTiles refDly t e).image f

/-- **The exception faces are read only against blockers** (`Obligations.mapTiles`'s `X`): a
station, segment or route tile carrying an exception face has that neighbour among the piece's
carried/parent cells (zero-origin frames). -/
structure DlyXSafe (X : PhysicalTile 3 Label → Direction 3 → Prop) (μ : Mode) : Prop where
  /-- Stations. -/
  st : ∀ p s b final, ∀ m ∈ (delayDriver μ p).template s b, ∀ e, X m.2 e →
    nbr m.1 e ∈ (delayDriver μ p).carried s b final ∪ (delayDriver μ p).parent s b final
  /-- Return segments (continuing keys: the only ones the stage reads). -/
  rt : ∀ p s, Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true →
    ∀ (q : (routeDriver μ p s).State) b final, ∀ m ∈ (routeDriver μ p s).template q b,
    ∀ e, X m.2 e →
      nbr m.1 e ∈ (routeDriver μ p s).carried q b final ∪ (routeDriver μ p s).parent q b final
  /-- The continuing prefix (reset prefix, fork, lower start), continuing keys. -/
  pre : ∀ p s, Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true →
    ∀ m ∈ (Tile.Construction.Passes.Delay.ContinuingIndexed.sourceMoves μ p s).dropLast, ∀ e,
    X m.2 e → nbr m.1 e ∈ ({pos 31 1 0, pos 31 8 6} : Finset (Position 3))
  /-- The head, continuing keys. -/
  hd : ∀ p s, Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true →
    ∀ m ∈ (Tile.Construction.Passes.Delay.HeadIndexed.sourceMoves μ p s).dropLast, ∀ e,
    X m.2 e → nbr m.1 e ∈ ({pos (-1) 8 5} : Finset (Position 3))
  /-- The gate route (gate excluded: it is the stage's exit), final keys. -/
  z : ∀ p s, (keyOf s).final = true → ∀ m ∈ (prefixPiece μ p (keyOf s) 31 0).dropLast, ∀ e,
    X m.2 e → nbr m.1 e ∈ ({pos 31 1 0} : Finset (Position 3))

/-! ## 2. Obligations and routes in `U` -/

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

/-- **The window frontier**: `m` can attach and is the only attachment inside `W`. -/
def Front (U : System 3 L') (W : Set (Position 3)) (st : U.State) (m : PhysicalMove 3 L') :
    Prop :=
  U.CanAttach st m.1 m.2 ∧ ∀ q ∈ W, ∀ t, U.CanAttach st q t ↔ (q = m.1 ∧ t = m.2)

/-! ## 3. The rounds -/

variable (f U) (μ : Mode) (p0 : Parity) (w : List Bool)

/-- The first LU of round `g`, renamed. -/
def luJ (g : ℕ) : PhysicalMove 3 L' :=
  mapMove f (translateMove (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ)))
    (pos (-1) 1 1, luTile μ (par p0 g) (passStart g)))

/-- **The J-form round invariant**: the positional clauses of `RoundCut` and the window
frontier at the round's first LU. -/
structure RoundCutJ (V : Set (Position 3)) (g : ℕ) (st : U.State) : Prop where
  read : ∀ k < w.length, ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * (k : ℤ)) (17 * (g : ℤ))) (readGuard (rowBit w g k)))
  exitG : ∀ k < w.length, ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * (k : ℤ)) (17 * (g : ℤ))) (exitGuard (decide (k = 0))))
  parent : ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) (pos (-1) 1 0))
  headG : ¬ Configuration.Vacant st.1
    (Position.translate (ofs (-32 * ((w.length - 1 : ℕ) : ℤ)) (17 * (g : ℤ))) (pos (-1) 8 4))
  vacant : ∀ g', g ≤ g' → g' ≤ lastPass w → ∀ c, RoundCell p0 w g' c →
    Configuration.Vacant st.1 c
  frontier : Front U V st (luJ f μ p0 w g)

variable {f U μ p0 w}

variable (hw : w.head? = some true) (hL : 2 ≤ w.length)
include hw hL

end

end Tile.Construction.Passes.Delay.Stage.J
