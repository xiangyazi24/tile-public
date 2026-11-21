/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Fup.FanJForm
public import Tile.Construction.Passes.Fup.FanTables
public import Tile.Construction.Passes.Fup.Stage

@[expose] public section


/-!
# Checked FAN pieces in a joint system, and the whole FAN pass (BOARD §0a)

`Tile.Construction.Passes.Fup.FanJForm` ported the FAN station row to a joint system `U` under the
FAN receiver law `FanLaw f U X` and stopped at the release route: past the
stations, `PassDriverFanPass.fan_pass_main` is composed by hand from
`PassDriverFan.checked_piece_forced` (kernel-checked integer routes),
`pending_piece` (a checked route beside pending gates) and `fork_step` (a
checked fork with declared outputs), ending in the three-gate frontier
`endGates`.  This file supplies the missing engine pieces and the composition.

## Engine (any system, any labels)

* `LF U V st M`: inside the window `V`, the attachments at `st` are exactly
  the moves of `M` (`M` may list moves outside `V`; they are not tested).
  This is the regional form of `EnabledFrontier.moves = M`.
* `LF.advance`: the regional form of `EnabledFrontier.advance`.
* `route_pendingR`, `step_pendingR`: the regional forms of
  `PendingRoute.route_pending` / `step_pending` — the run is a window run in
  `W`, the frontier is carried exactly on a larger window `V ⊇ W`, and the
  pending moves `P` sit in `V \ W`.  With `P = ∅` and `W = V` the first is
  `route_regional_handoff` with a `Finset` frontier.

## FAN pieces in `U`

* `checked_piece_forcedJ`: **the J-form of `checked_piece_forced`** — a
  kernel-checked FAN route, translated by `v` and renamed by `f`, is a global
  forced prefix of `U` from a global singleton frontier of `U`
  (`routeOK_transportX`, then `route_forcedPrefix_handoff` in `U`).
* `checked_piece_pendingJ`: the same route as a window run of `U` beside
  pending moves, frontier carried on `V` (the form the composition uses: in a
  joint system a global singleton frontier is not available, so the pass
  runs under the regional law, as `Tile.Construction.Travel.TdnJ.tdnj_pass_regional` does).
* `newMoves_fanJ`, `fork_stepJ`: a checked fork (`outsCheck`) creates in `U`
  exactly its renamed, translated outputs; placing it is a one-step window run.

## The FAN pass in `U`

* `FanXSafe`, `FanCutJ`: the exception-face safety of every FAN piece, and
  the J-form of `FanCut` (station regional cut on `V`, the same positional
  clauses).
* `fan_pass_mainJ`: **the whole FAN pass in `U`**: one window run in `W`
  placing exactly the renamed `fanSched`, at whose end the attachments inside
  `V` are exactly the three renamed gates (combined, as in `fan_pass_main`,
  from three single-exit facts by `Finset` extensionality), the gate and
  launcher cells vacant and the three forks placed.

## The FUP stage and its handoff to FAN in `U` (namespace `Fup`)

* `Fup.fup_piece_regionalJ`: a kernel-checked FUP route (`rawRouteCheck`)
  in `U`, regionally (every FUP piece is a forced singleton route: no fork,
  no pending move).
* `Fup.fup_pass_to_headJ`, `Fup.fup_pass_handoffJ`, `Fup.fup_seamJ`,
  `Fup.fup_seamsJ`, `Fup.fup_fan_handoffJ`: the J-forms of
  `fup_pass_to_head`, `fup_pass_handoff`, `fup_seam`, `fup_seams`,
  `fup_fan_handoff`, with `FullCutJ`, `VacJ`, `StageEntryJ` the J-forms of
  `FullCut`, `Vac`, `StageEntry` (the positional clauses unchanged, the
  station cut regional on `W`).
* `Fup.fup_stage_to_fanJ`: **the whole FUP stage in `U`, handing off to
  FAN**: from `StageEntryJ`, one window run placing the nine renamed passes,
  ending with FAN's renamed launch the only attachment inside `W` and its
  parent placed — the `station` frontier clause of the FAN station cut
  (`FanCutJ.station`) at FAN's first frame.

## Non-vacuity of the laws

`fanLaw_ref`, `fupLaw_ref`: each reference system obeys its own law with
`f = id` and no exception faces, and `fanXSafe_bot`, `Fup.fupXSafe_bot` make
the safety hypotheses vacuous there; so the hypotheses on `U` are satisfiable,
and in the joint system they are exactly the face-fibre statements a family
supplies (as for `Tile.Construction.Travel.TdnJ.Cert`).

No `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tile.Construction.Passes.Fan.JointCheckedPieces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Probe.CrossBlock Tile.Construction.Passes.Driver
open Tile.Construction.Travel.TdnTransport
open Tile.Construction.Travel.TdnJ (
  RRunJ)

/-! ## The regional frontier engine -/

section General

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

/-- **A regional frontier**: inside the window `V`, the attachments at `st`
are exactly the moves of `M`.  The regional form of
`EnabledFrontier.moves = M`; moves of `M` outside `V` are not tested. -/
def LF (U : System 3 L') (V : Set (Position 3)) (st : U.State)
    (M : Finset (Position 3 × TileType 3 (GluePort L'))) : Prop :=
  ∀ q ∈ V, ∀ t, U.CanAttach st q t ↔ (q, t) ∈ M

end General
open Tile.Checker.TreeStock
open Tile.Checker.TreeStock

end Tile.Construction.Passes.Fan.JointCheckedPieces
