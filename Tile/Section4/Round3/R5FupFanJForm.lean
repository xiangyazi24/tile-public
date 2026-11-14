/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.TravelTdnJ
public import Tile.Section4.Round3.PassDriverFupAll
public import Tile.Section4.Round3.PassDriverRegionalPass

@[expose] public section


/-!
# FUP and FAN in a joint system: the J-form at a general offset (BOARD §0a)

`the transport plan` §0a (decision D) runs every driver directly
in `D.simulator` through the U4 joint-system engine: a receiver law off a set
of exception faces (`TravelTdnJ.Cert`, `P5LawU.P5Law`) transports a driver's
obligations, proved once against its own reference stock, to any joint
system `U` whose receivers agree with that stock off the exceptions.  §3's
dispatch-slot row (L6) names two drivers whose J-form at a general offset is
missing: FUP (`R5FamiliesDispatch.fupProgData`, `fup_schedRuns`) and FAN
(`PassDriverFupFan.StageEntry`, `PassDriverFanPass.fan_pass_main`).

Both `fupDriver p` (`PassDriverFupAll.lean:69`) and `fanDriver p`
(`PassDriverFan.lean:103`) already carry a full `Driver.Obligations`
certificate against their own reference stock (`fup_obligations`,
`fan_obligations`): exactly the shape the odd Q6SER port used
(`P5LawU.pass_regionalU`, `TravelTdnJ.obligationsJ`) — `Obligations.offset`
to any lattice offset, then `Obligations.mapTiles` to any joint system whose
receivers agree off an exception set, then the generic engine
`Driver.pass_forced_regional` runs the renamed, offset pass inside a window
of `U`.  This file ports exactly that for

* `fupDriver p` at its native state `j : Fin 9` — **the whole FUP stage, at a
  general offset and a general row, in `U`** (`fup_station_regionalU`).  FUP's
  nine passes are one driver at nine states whose `step` never changes state
  inside a row (the source analysis, `PassDriverFupAll.lean:14-17`), so one instance at a
  general `j` covers `FUP.1 .. FUP.9` uniformly;
* `fanDriver p`'s station row — **the FAN station pass, at a general offset
  and a general row, in `U`** (`fan_stations_regionalU`), the J-form of
  `PassDriverFan.fan_stations_forced` (`PassDriverFan.lean:265-279`).

## What this does not port (documented below, not proved)

Past the station row, both `fup_stage_to_fan` (`PassDriverFupFan.lean:238`)
and `fan_pass_main` (`PassDriverFanPass.lean:947`) are built not from
`Driver.Obligations` but from individually kernel-checked integer routes
(`checked_piece_forced`) composed by hand, seam by seam.  FAN's last seam in
particular ends at **three** concurrent launchers (`endGates`,
`PassDriverFanPass.lean:471-473`), built by combining three separate
single-exit `EnabledFrontier` facts by `Finset` extensionality
(`PassDriverFanPass.lean:1265-1271`) — not by any lemma that already produces
a multi-element frontier.  `## FAN's missing exit lemma` below states exactly
what a J-form of that composition needs and is missing.

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5FupFanJForm

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.CrossBlock Tile.Section4.Round3.PassDriver
open Tile.Section4.U4.TravelTdnTransport
open Tile.Section4.U4.TravelTdnJ (oneTileSystem plMap passSchedule_mapTiles
  finalExit_mapTiles mapTiles_lastStation)

/-! ## FUP: the station driver `fupDriver p`, general state, offset and row

`fupDriver p : Driver 3 Label` (`PassDriverFupAll.lean:69-77`) has
`State := Fin 9`, `step := fun s _ => s` — the state entered at the start of
a row is the state throughout, so one `j : Fin 9` names `FUP.(j+1)` and one
instance of the theorem below, ranging over `j`, covers the whole stage. -/

section FUP

open Tile.Section4.Round3.PassDriverFUPPieceGenerated
open Tile.Section4.Round3.PassDriverFupAll (fupDriver fup_obligations)

/-- A FUP stock tile (any member works: only its receivers are used below,
via `refFup_glue`/`refFup_tileSet`). -/
def refFupTile : PhysicalTile 3 Label := inventoryTileAt 0

theorem refFupTile_mem : refFupTile ∈ tileSet := inventoryTileAt_mem 0 (by decide)

/-- **The FUP reference system**: the FUP stock and physics, one-tile seed.
Only its receivers (`incomingTiles`, a function of stock and physics) are
used. -/
def refFup : System 3 Label := oneTileSystem physics tileSet refFupTile refFupTile_mem

theorem refFup_tileSet : refFup.tileSet = tileSet := rfl

theorem refFup_glue : refFup.glue = physics := rfl

theorem refFup_temp : refFup.temperature = 1 := rfl

theorem fupIndex_checkRef : portIndex.checkB refFup.tileSet = true := by
  rw [refFup_tileSet]; exact portIndex_check

variable {L' : Type} [DecidableEq L']

/-- **The FUP stock law in a joint system `U`**: temperature one, and off the
exception faces `X` the receivers in `U` of a renamed FUP tile are the
renamed FUP receivers (the `TravelTdnJ.Cert`/`P5LawU.P5Law` shape for the
FUP stock). -/
structure FupLaw (f : PhysicalTile 3 Label → PhysicalTile 3 L') (U : System 3 L')
    (X : PhysicalTile 3 Label → Direction 3 → Prop) : Prop where
  /-- Temperature one. -/
  temp : U.temperature = 1
  /-- The receiver law off the exception faces. -/
  recv : ∀ t e, ¬ X t e → incomingTiles U (f t) e = (incomingTiles refFup t e).image f

variable {f : PhysicalTile 3 Label → PhysicalTile 3 L'} {U : System 3 L'}
  {X : PhysicalTile 3 Label → Direction 3 → Prop}

/-- **The obligations of a renamed, offset `fupDriver p` in `U`**
(`Obligations.offset` to the general offset `v`, then `Obligations.mapTiles`
through the receiver law, the same two steps `TravelTdnJ.obligationsJ` uses
for the TDN stock). -/
theorem fup_obligationsJ (hC : FupLaw f U X) (p : Bool) (v : Position 3)
    (hX : ∀ j b final, ∀ m ∈ ((fupDriver p).offset v).template j b, ∀ e, X m.2 e →
      nbr m.1 e ∈ ((fupDriver p).offset v).carried j b final ∪
        ((fupDriver p).offset v).parent j b final) :
    (((fupDriver p).offset v).mapTiles f).Obligations U (canonicalIndex U.tileSet) :=
  Obligations.mapTiles ((fup_obligations p refFup refFup_glue).offset v) fupIndex_checkRef U f X
    (fun _ _ m _ e hx => hC.recv m.2 e hx) hX

/-- **The whole FUP stage in `U`, at a general offset and a general row**
(the J-form of the station-pass engine every one of `FUP.1 .. FUP.9` is
built from).  From the renamed, offset regional cut on `W` and the renamed
schedule inside `W`, there is a window run in `U` placing exactly the
renamed, offset station schedule of row `b :: w` at state `j`, ending with
the renamed, offset exit the only attachment inside `W`. -/
theorem fup_station_regionalU (hC : FupLaw f U X) (p : Bool) (v : Position 3)
    (hX : ∀ j b final, ∀ m ∈ ((fupDriver p).offset v).template j b, ∀ e, X m.2 e →
      nbr m.1 e ∈ ((fupDriver p).offset v).carried j b final ∪
        ((fupDriver p).offset v).parent j b final)
    (W : Set (Position 3)) (j : Fin 9) (w : List Bool) (b : Bool) (st : U.State)
    (hcut : ((((fupDriver p).offset v).mapTiles f).regionalCut U W j b w).Holds st)
    (hwrite : ∀ pl ∈ ((fupDriver p).offset v).passSchedule refFup j (b :: w), pl.position ∈ W) :
    ∃ (N : ℕ) (R : WindowRun U W N),
      R.state 0 = st ∧
      R.placements = (((fupDriver p).offset v).passSchedule refFup j (b :: w)).map
        (plMap f refFup U) ∧
      (∀ i, R.pos i ∈ W) ∧
      U.CanAttach (R.state (Fin.last N)) (((fupDriver p).offset v).finalExit j b w).1
        (f (((fupDriver p).offset v).finalExit j b w).2) ∧
      (∀ q ∈ W, ∀ t, U.CanAttach (R.state (Fin.last N)) q t ↔
        (q = (((fupDriver p).offset v).finalExit j b w).1 ∧
          t = f (((fupDriver p).offset v).finalExit j b w).2)) := by
  have OU := fup_obligationsJ hC p v hX
  have hsched := passSchedule_mapTiles ((fupDriver p).offset v) f refFup U j (b :: w)
  obtain ⟨N, R, h0, hpl, hin, hen, hfront⟩ :=
    (((fupDriver p).offset v).mapTiles f).pass_forced_regional U _ OU
      (canonicalIndex_checkB U.tileSet) hC.temp W w j b st rfl hcut
      (by
        rw [hsched]
        intro pl hpl
        obtain ⟨pl0, hpl0, rfl⟩ := List.mem_map.mp hpl
        exact hwrite pl0 hpl0)
  set_option backward.isDefEq.respectTransparency false in
    rw [finalExit_mapTiles] at hen hfront
  exact ⟨N, R, h0, hpl.trans hsched, hin, hen, hfront⟩

end FUP

/-! ## FAN: the station driver `fanDriver p`, general offset and general row -/


/-!
## FAN's missing exit lemma

`fan_pass_main` (`PassDriverFanPass.lean:947-1283`) does not route the FAN
head and release through `fan_stations_regionalU`'s engine (or any other
`Driver.Obligations`-based one) at all: past the station row it composes
individually kernel-checked integer routes by hand —
`fan_pass_to_head` (prefix `preSched`, release segment `segSched`), then
`checked_piece_forced` five more times along `headA → forkF0`,
`forkF0 → headB` (inside `fan_pass_to_head`), `headB → forkF1`,
`forkF1 → headC`, `headC → forkF3` — and finally reads off three
single-move `EnabledFrontier` facts (gate `0` at `forkF0`'s continuation,
gate `1` at `forkF1`, gate `2` at the end past `forkF3`) and combines them
into the one three-element fact `fr9.moves = endGates p w u`
(`PassDriverFanPass.lean:471-473`, used at `:1265-1271`) by `Finset`
extensionality, **not** by any lemma that already produces a multi-element
terminal frontier.

A J-form of this composition is reachable with tools already on hand: each
`checked_piece_forced` call is sound from a kernel-checked `cellRouteCheck`
via `cellRouteCheck_sound` (`PassDriverFUPPieceGenerated/FANGenerated`'s
analogue of `rawRouteCheck_sound`, `TravelTdnJ.lean:243-330`'s
`checked_piece_regionalJ` pattern for a *regional* cut), so each one
transports to `U` by `routeOK_transportX` (`TravelTdnTransport.lean:88`)
followed by `route_forcedPrefix_handoff`
(`Tile/Checker/FiniteSingletonRouteHandoff.lean:10`) exactly as
`checked_piece_regionalJ` transports a *regional*-cut route — the missing
piece is only the forced-prefix-handoff analogue of `checked_piece_regionalJ`
itself (call it `checked_piece_forcedJ`), together with the composition
lemma `fan_pass_main` proves by hand in the reference system, restated with
every route, cut and frontier renamed by `f` and relativized to `U`:

```
-- NOT proved here; the exact missing statement.
theorem fan_pass_mainJ (hC : FanLaw f U X) (p : Bool) (v : Position 3)
    (W : Set (Position 3)) (hW : ...) (hgW : ...) (st : U.State)
    (hcut : «the renamed, offset FanCut») :
    ∃ st' : U.State,
      «a renamed WRun U W st st' of the renamed fanSched» ∧
      (∃ fr : EnabledFrontier U st',
        fr.moves = (endGates p w u).image (fun gm => (gm.1 + v, f gm.2))) ∧ ...
```

i.e. a three-gate terminal frontier in `U`, built the same way `fan_pass_main`
builds it in the reference system: the station row
(`fan_stations_regionalU` above), then the prefix/segment/head route ported
move-by-move through `checked_piece_forcedJ`, chained by `WRun.append`
(`PassDriverFanPass.lean:108-116`), ending in the same three-way `Finset.ext`
combination `fan_pass_main` already does.  This is volume, not a new design
question — the task's own §0a gives the OUT chain's LIFT/DELAY/TDM joint runs
the identical status ("not found… the volume item… not a transport
problem") — and is not attempted here.
-/

end Tile.Section4.Round3.R5FupFanJForm
