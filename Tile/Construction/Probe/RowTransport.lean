/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.RowFrame
public import Tile.ATAM.TranslateFrontier

@[expose] public section


/-!
# Translation of probe cuts and forced resets

The legal-state and local attachment predicates depend on the inventory,
glue law and temperature, which lattice translation preserves. Consequently
an arbitrary-state forced prefix can be translated inside the same system.
This does not assert translation invariance of production from its seed.
Reset cuts are expressed in coordinates relative to the row offset.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.RowTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.ATAM.TranslationDynamics
open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Probe.Probe Tile.Construction.Probe.Reset
open Tile.Construction.Probe.Word Tile.Construction.Probe.RowFrame

/-- Translate a legal assembly inside the same inventory and glue system.
No claim about reachability from the original seed is part of this operation. -/
def shiftState (S : System 3 Label) (v : Position 3) (st : S.State) : S.State :=
  translateState v S st

/-- Moving a legal assembly and then reversing the move returns the state. -/
@[simp] theorem shiftState_neg (S : System 3 Label) (v : Position 3) (st : S.State) :
    shiftState S (-v) (shiftState S v st) = st := by
  apply Subtype.ext
  simp [shiftState, translateState]

/-- Move a globally forced prefix inside the fixed physical system. Its
starting state moves as well; this is a local coordinate operation. -/
def shiftPrefix {S : System 3 Label} {N : ℕ} (v : Position 3)
    (F : ForcedPrefix S N) : ForcedPrefix S N where
  state := (F.translate v).state
  pos := (F.translate v).pos
  tile := (F.translate v).tile
  legal := (F.translate v).legal
  next := (F.translate v).next
  unique := (F.translate v).unique

/-- Every state of the shifted prefix is the corresponding translated state. -/
@[simp] theorem shiftPrefix_state {S : System 3 Label} {N : ℕ} (v : Position 3)
    (F : ForcedPrefix S N) (i : Fin (N + 1)) :
    (shiftPrefix v F).state i = shiftState S v (F.state i) := rfl

/-- Translate one scheduled placement without changing its physical tile. -/
def shiftPlacement (S : System 3 Label) (v : Position 3) (pl : S.Placement) : S.Placement :=
  { position := Position.translate v pl.position, tile := pl.tile }

/-- Template offsets preserve the automaton's indexed station list. -/
theorem offset_stations (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (w : List Bool) :
    (D.offset v).stations s w = D.stations s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
      simpa only [Tile.Construction.Passes.Driver.Driver.stations_cons,
          Tile.Construction.Passes.Driver.Driver.offset] using
        congrArg (fun tail => (s, b, w) :: tail) (ih (D.step s b))

/-- Membership transport with the station element type fixed explicitly.
This avoids simplifying the dependent `Driver.State` projection. -/
theorem mem_offset_stations_iff (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (w : List Bool) (t : D.State × Bool × List Bool) :
    t ∈ (D.offset v).stations s w ↔ t ∈ D.stations s w := by
  exact Iff.of_eq (congrArg (fun xs : List (D.State × Bool × List Bool) => t ∈ xs)
    (offset_stations D v s w))

/-- A pass handoff translates together with its templates. -/
theorem offset_finalExit (D : Driver 3 Label) (v : Position 3)
    (s : D.State) (b : Bool) (w : List Bool) :
    (D.offset v).finalExit s b w = translateMove v (D.finalExit s b w) := by
  unfold Tile.Construction.Passes.Driver.Driver.finalExit
  rw [offset_lastStation]
  rfl

/-- Translating a pass's schedule is the schedule of the offset driver. -/
theorem offset_passSchedule (D : Driver 3 Label) (S : System 3 Label)
    (v : Position 3) (s : D.State) (w : List Bool) :
    (D.offset v).passSchedule S s w =
      (D.passSchedule S s w).map (shiftPlacement S v) := by
  set_option backward.isDefEq.respectTransparency false in
    induction w generalizing s with
    | nil => rfl
    | cons b w ih =>
        rw [Tile.Construction.Passes.Driver.Driver.passSchedule_cons,
            Tile.Construction.Passes.Driver.Driver.passSchedule_cons, List.map_append]
        have htail := ih (D.step s b)
        change (D.offset v).stationSchedule S s b w.length ++
            (D.offset v).passSchedule S (D.step s b) w = _
        rw [htail]
        congr 1
        simp only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
            Tile.Construction.Passes.Driver.Driver.offset_placed, List.map_map]
        rfl

end Tile.Construction.Probe.RowTransport
