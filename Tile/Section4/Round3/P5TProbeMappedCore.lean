/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P5TRouteProbeChain
public import Tile.Section4.U4.Z10BStructuralProbe

@[expose] public section


/-!
# Structural ingredients for mapped PROBE routes

The map is the actual physical station construction: typed spelling followed
by terminal-fork repair. It preserves positions and blank faces. Existing
`Recv` facts retain the successful decoder query and give exact typed fibres;
these facts are kept explicitly when replaying the symbolic segment builders.
-/
set_option autoImplicit false
namespace Tile.Section4.Round3.P5TProbeMappedCore
open Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.Q6StructuralProbeReader
open Tile.Section4.Round3.P5TRouteProbeDecoder (D D_ok)
open Tile.Section4.Round3.P5TRouteProbeChain (TS Recv)

/-- The physical image used by the actual source station family. -/
def mapTile (t : PhysicalTile 3 Label) : PhysicalTile 3 String :=
  Z10BStructuralProbe.repair (physicalSpell t)

/-- The source geometry is unchanged by spelling and repair. -/
def mapMove (m : PhysicalMove 3 Label) : PhysicalMove 3 String := (m.1, mapTile m.2)

/-- The actual pointwise physical image of a typed route. -/
def mapRoute (route : List (PhysicalMove 3 Label)) : List (PhysicalMove 3 String) :=
  route.map mapMove

/-- Neither typed spelling nor terminal-fork retagging creates a nonblank face. -/
theorem mapTile_none (t : PhysicalTile 3 Label) (e : Direction 3) (h : t e = none) :
    mapTile t e = none := by
  have hs : physicalSpell t e = none := by simp only [physicalSpell, h, Option.map_none]
  unfold mapTile Z10BStructuralProbe.repair
  split_ifs
  · unfold Q6InventoryRepair.sideZeroFork
    split_ifs with he
    · subst he
      rw [hs]
      rfl
    · exact hs
  · exact hs

/-- The original `Recv` fact retains the decoder success consumed by source-union ownership. -/
theorem decoded_of_recv (v : PhysicalTile 3 Label) (d : Direction 3) (l : Label)
    (hR : Recv v d l) : D d l = some v := by
  simp only [D, hR.1, hR.2.1, ↓reduceIte]

/-- A valid decoded receiver in the typed stock is the complete typed fibre.
Both success and stock membership are supplied by the existing segment constructors. -/
theorem typed_fibre_of_recv (d : Direction 3) (l : Label) (v : PhysicalTile 3 Label)
    (hR : Recv v d l) (hv : v ∈ TS) :
    Q6StructuralProbeFamily.stationFamily.fibre d (some l) = {v} := by
  have hdec := decoded_of_recv v d l hR
  ext x
  rw [Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hface⟩
    rcases D_ok x hx d l hface with hn | hx'
    · rw [hdec] at hn
      cases hn
    · rw [hdec] at hx'
      exact (Option.some.inj hx').symm
  · rintro rfl
    exact ⟨hv, hR.2.2⟩

/-- The move image leaves the complete route's position list unchanged. -/
theorem mapRoute_positions (route : List (PhysicalMove 3 Label)) :
    (mapRoute route).map Prod.fst = route.map Prod.fst := by
  simp only [mapRoute, List.map_map]
  rfl

end Tile.Section4.Round3.P5TProbeMappedCore
#print axioms Tile.Section4.Round3.P5TProbeMappedCore.mapTile_none
#print axioms Tile.Section4.Round3.P5TProbeMappedCore.typed_fibre_of_recv
