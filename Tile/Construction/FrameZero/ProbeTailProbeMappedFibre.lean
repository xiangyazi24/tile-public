/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.FrameZero.ProbeTailProbeMappedCore
public import Tile.Construction.FrameZero.ProbeTailRepairFibre
public import Tile.Construction.Prefix.ProbeTailFrameZeroProbe
public import Tile.Construction.Probe.TailProbeUnion

@[expose] public section


/-!
# Concrete physical receiver translation

The existing symbolic route constructors supply `Recv` and typed stock
membership. Spelling reflection and exact terminal-fork repair transport these
facts to the actual source stocks, without a new route or world assumption.
-/
set_option autoImplicit false
namespace Tile.Construction.FrameZero.ProbeTailProbeMappedFibre
open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeReader
open Tile.Construction.FrameZero.ProbeTailRouteProbeChain (TS Recv)
open Tile.Construction.FrameZero.ProbeTailProbeMappedCore

/-- A decoded typed receiver becomes the complete repaired station fibre. -/
theorem station_decoded_fibre (d : Direction 3) (l : Label)
    (v : PhysicalTile 3 Label) (hR : Recv v d l) (hv : v ∈ TS) :
    Tile.Construction.FrameZero.Probe.stationFamily.fibre d (some (labelSpell l)) =
        {mapTile v} := by
  have hraw := Tile.Construction.Prefix.ProbeTailFrameZeroProbe.probe_string_singleton d l v
    (typed_fibre_of_recv d l v hR hv)
  cases l with
  | north g =>
    rw [Tile.Construction.FrameZero.ProbeTailRepairFibre.north_fibre, hraw, Finset.image_singleton]
    rfl
  | guide p s g =>
    rw [Tile.Construction.FrameZero.ProbeTailRepairFibre.guide_fibre, hraw, Finset.image_singleton]
    rfl
  | resetStart p k =>
    exact False.elim (Tile.Construction.Probe.TailProbeUnion.decoded_resetStart_false d p k v
      (decoded_of_recv v d _ hR))

/-- The existing route receiver facts determine the exact actual Z10B source fibre. -/
theorem base_decoded_fibre (d : Direction 3) (l : Label)
    (v : PhysicalTile 3 Label) (hR : Recv v d l) (hv : v ∈ TS) :
    Z10BStructural.base.fibre d (some (labelSpell l)) = {mapTile v} := by
  rw [Tile.Construction.Probe.TailProbeUnion.base_fibre_eq_station d l v (decoded_of_recv v d l hR)]
  exact station_decoded_fibre d l v hR hv

/-- The same receiver translation holds for the actual Q6E source stock. -/
theorem q6e_decoded_fibre (d : Direction 3) (l : Label)
    (v : PhysicalTile 3 Label) (hR : Recv v d l) (hv : v ∈ TS) :
    Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.fibre d (some (labelSpell l)) =
        {mapTile v} := by
  rw [Tile.Construction.Probe.TailProbeUnion.q6e_fibre_eq_station d l v (decoded_of_recv v d l hR)]
  exact station_decoded_fibre d l v hR hv

end Tile.Construction.FrameZero.ProbeTailProbeMappedFibre
#print axioms Tile.Construction.FrameZero.ProbeTailProbeMappedFibre.base_decoded_fibre
#print axioms Tile.Construction.FrameZero.ProbeTailProbeMappedFibre.q6e_decoded_fibre
