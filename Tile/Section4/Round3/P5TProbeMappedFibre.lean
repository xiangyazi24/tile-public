/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P5TProbeMappedCore
public import Tile.Section4.Round3.P5TRepairFibre
public import Tile.Section4.Round3.P5TFrameZeroProbe
public import Tile.Section4.Round3.P5TProbeUnion

@[expose] public section


/-!
# Concrete physical receiver translation

The existing symbolic route constructors supply `Recv` and typed stock
membership. Spelling reflection and exact terminal-fork repair transport these
facts to the actual source stocks, without a new route or world assumption.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.P5TProbeMappedFibre
open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralProbeReader
open Tile.Section4.Round3.P5TRouteProbeChain (TS Recv)
open Tile.Section4.Round3.P5TProbeMappedCore

/-- Any face carrying a label with a valid decoded receiver survives spelling
and repair. This also applies to the sending tile, without a stock premise. -/
theorem mapTile_face_of_recv (u v : PhysicalTile 3 Label) (e d : Direction 3)
    (l : Label) (hu : u e = some l) (hR : Recv v d l) :
    mapTile u e = some (labelSpell l) := by
  have hs : physicalSpell u e = some (labelSpell l) := by
    simp only [physicalSpell, hu, Option.map_some]
  cases l with
  | north g => exact P5TRepairFibre.north_face _ e g hs
  | guide p s g => exact P5TRepairFibre.guide_face _ e p s g hs
  | resetStart p k =>
    exact False.elim (P5TProbeUnion.decoded_resetStart_false d p k v
      (decoded_of_recv v d _ hR))

/-- A decoded typed receiver becomes the complete repaired station fibre. -/
theorem station_decoded_fibre (d : Direction 3) (l : Label)
    (v : PhysicalTile 3 Label) (hR : Recv v d l) (hv : v ∈ TS) :
    Z10BStructuralProbe.stationFamily.fibre d (some (labelSpell l)) = {mapTile v} := by
  have hraw := P5TFrameZeroProbe.probe_string_singleton d l v
    (typed_fibre_of_recv d l v hR hv)
  cases l with
  | north g =>
    rw [P5TRepairFibre.north_fibre, hraw, Finset.image_singleton]
    rfl
  | guide p s g =>
    rw [P5TRepairFibre.guide_fibre, hraw, Finset.image_singleton]
    rfl
  | resetStart p k =>
    exact False.elim (P5TProbeUnion.decoded_resetStart_false d p k v
      (decoded_of_recv v d _ hR))

/-- The existing route receiver facts determine the exact actual Z10B source fibre. -/
theorem base_decoded_fibre (d : Direction 3) (l : Label)
    (v : PhysicalTile 3 Label) (hR : Recv v d l) (hv : v ∈ TS) :
    Z10BStructural.base.fibre d (some (labelSpell l)) = {mapTile v} := by
  rw [P5TProbeUnion.base_fibre_eq_station d l v (decoded_of_recv v d l hR)]
  exact station_decoded_fibre d l v hR hv

/-- The same receiver translation holds for the actual Q6E source stock. -/
theorem q6e_decoded_fibre (d : Direction 3) (l : Label)
    (v : PhysicalTile 3 Label) (hR : Recv v d l) (hv : v ∈ TS) :
    R5Q6Lo3Q6EStructural.sourceBase.fibre d (some (labelSpell l)) = {mapTile v} := by
  rw [P5TProbeUnion.q6e_fibre_eq_station d l v (decoded_of_recv v d l hR)]
  exact station_decoded_fibre d l v hR hv

end Tile.Section4.Round3.P5TProbeMappedFibre
#print axioms Tile.Section4.Round3.P5TProbeMappedFibre.mapTile_face_of_recv
#print axioms Tile.Section4.Round3.P5TProbeMappedFibre.base_decoded_fibre
#print axioms Tile.Section4.Round3.P5TProbeMappedFibre.q6e_decoded_fibre
