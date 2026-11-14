/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.P5TOwnForeign
import Tile.Section4.Round3.P5TProbeMappedFibre
import Tile.Section4.Round3.P5TDrivers

/-!
# Installed PROBE edge transport

The concrete source receiver facts already determine both owner fibres. This
module installs that singleton, keeping the particular F-family exclusion
explicit until its separate grammar proof is available. It also proves that
blank source faces survive all three seam repairs. No whole-route or tail law
is assumed or concluded here. Adapted from the the source analysis connector candidate.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.P5TProbeWorldConnector

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.R5Witness (R5CodeData)
open Q6StructuralProbeReader (Label labelSpell)
open P5TRouteProbeChain (Recv TS)
open P5TProbeMappedCore (mapTile mapMove)
open P5TProbeMappedFibre
open P5TOwnPlatform (inst Absent Owner)
open P5TOwnFibre (turn)
open Q6ESourceLabels (Closed)

/-- Every typed PROBE spelling ends at its literal closing delimiter. This
stronger fact excludes the side-zero strings allowed by the stock grammar. -/
theorem probe_closed (l : Label) : Closed (labelSpell l) := by
  cases l with
  | north g =>
    cases g <;>
      dsimp only [labelSpell, Q6StructuralProbeReader.northPortSpell,
        Q6StructuralProbeReader.northBase] <;>
      exact Closed.of_append _ (by closed_lit)
  | guide p s g =>
    cases g <;>
      dsimp only [labelSpell, Q6StructuralProbeReader.guidePortSpell] <;>
      exact Closed.of_append _ (by closed_lit)
  | resetStart p k =>
    dsimp only [labelSpell]
    exact Closed.of_append _ (by closed_lit)

/-- The source driver and the platform use the same aggregate installation. -/
theorem render_eq_inst (s : Fin 4) (u : PhysicalTile 3 String) :
    P5TDrivers.renderS s u = inst (s + 2) u := rfl

/-- Terminal-fork repair occurs before the frozen-frame seam repair. -/
theorem stationTile_eq_inst (s : Fin 4) (t : PhysicalTile 3 Label) :
    P5TDrivers.stationTileS s t = inst (s + 2) (mapTile t) := rfl

/-- The driver preserves the canonical cell while installing its source tile. -/
theorem stationMove_eq_inst (s : Fin 4) (m : PhysicalMove 3 Label) :
    (m.1, P5TDrivers.stationTileS s m.2) =
      ((mapMove m).1, inst (s + 2) (mapMove m).2) := rfl

/-- A seam repair changes a nonblank fork output and preserves every blank
face. The proof uses the source output fact, without enumerating fork faces. -/
theorem seamRepair_none (j : Fin 4) (t : PhysicalTile 3 String)
    (e : Direction 3) (ht : t e = none) :
    P5SeamRepair.seamRepair j t e = none := by
  have fork_none (p : Bool)
      (h : P5ForkReplacementDesign.oldFork j p e = none) :
      P5SeamRepair.seamFork j p e = none := by
    have he : e ≠ P5ForkReplacementDesign.outputDir j := by
      intro heq
      rw [heq, P5TOwnFibre.oldFork_output] at h
      cases h
    rw [P5SeamRepair.seamFork_off_output j p e he]
    exact h
  unfold P5SeamRepair.seamRepair
  split_ifs with htrue hfalse
  · exact fork_none true (by simpa only [htrue] using ht)
  · exact fork_none false (by simpa only [hfalse] using ht)
  · exact ht

/-- All installed seam repairs preserve blank faces. -/
theorem seamRepairAll_none (t : PhysicalTile 3 String) (e : Direction 3)
    (ht : t e = none) : P5SeamRepair.seamRepairAll t e = none := by
  exact seamRepair_none 0 _ e (seamRepair_none 1 _ e (seamRepair_none 3 t e ht))

/-- A blank frame-zero face remains blank in the corresponding physical frame. -/
theorem inst_none (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3)
    (ht : t e = none) : inst j t (turn j e) = none := by
  apply seamRepairAll_none
  rw [P5TOwnFibre.tile_turn, ht]
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData R5Platform.platform R5Platform.tileIndex code hcode)

end Tile.Section4.Round3.P5TProbeWorldConnector

#print axioms Tile.Section4.Round3.P5TProbeWorldConnector.probe_closed
#print axioms Tile.Section4.Round3.P5TProbeWorldConnector.inst_none