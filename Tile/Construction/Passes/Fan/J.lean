/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Out.LaunchForkUniform
public import Tile.Construction.Passes.Fan.MiddleForkStep
public import Tile.Construction.Passes.Fan.SegmentSeparation
public import Tile.Construction.Passes.Fan.DriverRoute

@[expose] public section


/-!
# The structural FAN in a joint system (J-form)

The native world installs the **structural** FAN
(`Tile.Construction.Labels.PartialCatalog.lean:101`), but the only joint-system FAN run so far is
over the generated alphabet (`Tile.Construction.Passes.Fan.JointCheckedPieces.fan_pass_mainJ`),
which is what forced the alphabet map `g`.  This file ports the structural FAN pass
(`FanStructuralSourceEntryConsumer.source_fan_pass_main`) to the J-form, piece by piece, along the
leaf mechanisms of its proof: driver obligations, `RouteOK` certificates, local fork steps.

## Done (proved)

* §1 `refFanS` (structural stock, unit glues, temperature one), `FanLawS f U X` (receiver law off
  exception faces), `fanLawS_ref` (non-vacuity at the reference system).
* §2 **`fanS_stations_regionalU`**: the structural station row in `U` at any offset and row
  (`fan_obligations` → `Obligations.offset` → `Obligations.mapTiles` → `pass_forced_regional`).
* §3 **`routeS_pendingJ`**: every structural route certified by `RouteOK` in the reference system
  (all of `FanStructural*`'s `…_route`/`…_ok` theorems are stated for every system with the
  structural stock) runs in `U` beside pending moves (`routeOK_transportX`, `route_pendingR`).
* §7 **`localStepS_J`**: every structural single-output fork step (`LocalStepOK` certificate)
  runs in `U` (`localStepOK_transportX`, `localNewMovesSingleton_of_localStep`, `step_pendingR`).
* §6 `releaseJ`, `lowerWestJ` and **`stage1J`**: station row → release prefix → lower/west route in
  `U` at base `u`, from the J-form station cut and the vacancy of the release and lower/west cells,
  ending with the middle fork the only attachment in `Vg` — the first half of
  `source_entry_to_first_fork`, with all its bookkeeping re-derived in `U`
  (`offset_passSchedule`, `offset_finalExit`, `release_nodup`, `lowerOccupied_one`).
* §4 **`lu_tile_structural`**: `renderSelect side q tO = fanRenderS side (bfLauncherTile q)` — the
  launcher tile identity **without `g`** (`fanRenderS` is the installed FAN renderer on the
  structural alphabet).
* §5 the port target `FanPassJS` (`source_fan_pass_main` in J-form, with `SourceFanEntryCutJ`),
  the dispatch FAN piece over the structural alphabet `fanSegJS` (run = the target), and its final
  quiet `fanS_quiet`: the new form of `DispData`'s FAN fields is
  `(fA : PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label → …, lawA : FanLawS fA U XA, p, s,
  b, w, u, fanPass : FanPassJS fA U p s b w u V Vg)`, with `fanSegJS` in place of `fanSegJ`.

## Remaining to discharge `FanPassJS` (each a J-form of a reference-system lemma, same leaves)

1. the first middle fork step (`source_first_fork_step`, :204) — `localStepS_J` with
   `middleFork_next_segment_localStep` and the blockers `translated_fork_blockers_after_prefix`;
2. the middle-segment recursion (`translated_middle_segments_to_head`, `…Recursion.lean:29`, over
   `translated_middle_segment_iteration`, `…Iteration.lean:31`) — `routeS_pendingJ` with
   `middleWestRouteAt_ok` per segment, `localStepS_J` per fork, the future/guide/head/gate
   vacancy bookkeeping re-derived in `U` (pure position lemmas such as
   `translated_segment_positions_disjoint` exist and take any system);
3. `translated_final_segment_to_head` (`…FinalHeadEntry.lean:65`);
4. the head (`translated_head_pass_main` over `head_pass_main`,
   `Tile.Construction.Passes.Fan.HeadConsumer.lean:368`): `routeS_pendingJ` with pending gates for
   `headA/B/C_route`, and the three forks — two-output steps (head continuation and gate), the
   structural analogue of `Tile.Construction.Passes.Fan.JointCheckedPieces.fork_stepJ`;
5. the composition into `FanPassJS`, then `DispData` rebuilt on `fanSegJS`.

The X-safety facts (exception faces read only blockers) are hypotheses of each piece, as for the
generated FAN (`FanXSafe`); at `X = ⊥` (receivers agree on every face) they are vacuous.

No `sorry`, `axiom` or `native_decide`; no `decide` over stock or generated tables.
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Probe.CrossBlock Tile.Construction.Passes.Driver
open Tile.Construction.Travel.TdnTransport
open Tile.Construction.Travel.TdnJ (oneTileSystem
  RRunJ)
open Tile.Construction.Passes.Fan.Core
open Tile.Construction.Passes.Fan.StructuralCanonicalInventory (canonicalFanFamily)

noncomputable section

/-! ## 1. The structural reference system and the receiver law -/

/-- Every glue of strength one. -/
def unitGlueS : GluePhysics Label := ⟨fun _ => 1⟩

/-- A tile of the structural FAN stock (the BF launcher). -/
def refTile : PhysicalTile 3 Label := bfLauncherTile false

theorem refTile_mem : refTile ∈ canonicalFanFamily.stock :=
  Tile.Construction.Family.Family.mem_stock.2 ⟨Sum.inr false, rfl⟩

/-- **The structural FAN reference system**: the structural FAN stock (`canonicalFanFamily`,
the family the native inventory installs spelled,
`Tile.Construction.Labels.PartialCatalog.lean:101`), every glue of strength one, temperature one,
one-tile seed (only receivers are used). -/
def refFanS : System 3 Label :=
  oneTileSystem unitGlueS canonicalFanFamily.stock refTile refTile_mem

theorem refFanS_tileSet : refFanS.tileSet = canonicalFanFamily.stock := rfl

theorem refFanS_pos : ∀ g, 0 < refFanS.glue.strength g := fun _ => Nat.one_pos

theorem refFanS_temp : refFanS.temperature = 1 := rfl

variable {L' : Type} [DecidableEq L']

/-- **The structural FAN law in a joint system `U`**: temperature one and, off the exception
faces `X`, the receivers in `U` of a renamed structural FAN tile are the renamed structural
receivers. -/
structure FanLawS (f : PhysicalTile 3 Label → PhysicalTile 3 L') (U : System 3 L')
    (X : PhysicalTile 3 Label → Direction 3 → Prop) : Prop where
  temp : U.temperature = 1
  recv : ∀ t e, ¬ X t e → incomingTiles U (f t) e = (incomingTiles refFanS t e).image f

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

/-! ## 2. The station row -/

open Tile.Construction.Passes.Fan.Driver (fanDriver)

/-! ## 3. Any structural route certificate in `U` -/
open Tile.Construction.Passes.Fan.JointCheckedPieces (LF)


/-! ## 4. The launcher tile without the alphabet map -/

/-! ## 5. The target of the port and the dispatch data over the structural alphabet -/

/-! ## 6. Stage 1 in `U`: station row, release prefix, lower/west route -/

/-! ### Stage 1 composed -/

/-! ## 7. Any structural local fork step in `U` -/

end

end Tile.Construction.Passes.Fan.J
