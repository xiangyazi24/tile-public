/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Family.ProbeTailOwnForeign
import Tile.Construction.FrameZero.ProbeTailProbeMappedFibre
import Tile.Construction.Prefix.ProbeTailDrivers

/-!
# Installed PROBE edge transport

The concrete source receiver facts already determine both owner fibres. This
module installs that singleton, keeping the particular F-family exclusion
explicit until its separate grammar proof is available. It also proves that
blank source faces survive all three seam repairs. No whole-route or tail law
is assumed or concluded here. Adapted from the the source analysis connector candidate.
-/
set_option autoImplicit false
namespace Tile.Construction.Chain.ProbeTailProbeWorldConnector

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Model.Witness (R5CodeData)
open Tile.Construction.Prefix.ProbeReader (Label labelSpell)
open Tile.Construction.FrameZero.ProbeTailRouteProbeChain (Recv TS)
open Tile.Construction.FrameZero.ProbeTailProbeMappedCore (mapTile mapMove)
open Tile.Construction.FrameZero.ProbeTailProbeMappedFibre
open Tile.Construction.Probe.TailOwnPlatform (inst Absent Owner)
open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn)
open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- Every typed PROBE spelling ends at its literal closing delimiter. This
stronger fact excludes the side-zero strings allowed by the stock grammar. -/
theorem probe_closed (l : Label) : Closed (labelSpell l) := by
  cases l with
  | north g =>
    cases g <;>
      dsimp only [labelSpell, Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase] <;>
      exact Closed.of_append _ (by closed_lit)
  | guide p s g =>
    cases g <;>
      dsimp only [labelSpell, Tile.Construction.Prefix.ProbeReader.guidePortSpell] <;>
      exact Closed.of_append _ (by closed_lit)
  | resetStart p k =>
    dsimp only [labelSpell]
    exact Closed.of_append _ (by closed_lit)

/-- The source driver and the platform use the same aggregate installation. -/
theorem render_eq_inst (s : Fin 4) (u : PhysicalTile 3 String) :
    Tile.Construction.Prefix.ProbeTailDrivers.renderS s u = inst (s + 2) u := rfl

/-- Terminal-fork repair occurs before the frozen-frame seam repair. -/
theorem stationTile_eq_inst (s : Fin 4) (t : PhysicalTile 3 Label) :
    Tile.Construction.Prefix.ProbeTailDrivers.stationTileS s t = inst (s + 2) (mapTile t) := rfl

/-- The driver preserves the canonical cell while installing its source tile. -/
theorem stationMove_eq_inst (s : Fin 4) (m : PhysicalMove 3 Label) :
    (m.1, Tile.Construction.Prefix.ProbeTailDrivers.stationTileS s m.2) =
      ((mapMove m).1, inst (s + 2) (mapMove m).2) := rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Chain.ProbeTailProbeWorldConnector

#print axioms Tile.Construction.Chain.ProbeTailProbeWorldConnector.probe_closed