/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.R5ChainTemplatesGen

@[expose] public section


/-!
# The physical slot of an actual TDN return segment

The route station stores a suffix length. The physical slot is the word
length minus that suffix length. The east segment alone has slot zero;
every west segment has positive physical slot. These are source constraints
from `routeDriver.stations`, not assumptions on the template box.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainCrossTdnPhase

open Tile.Section4.Round3
open Tile.Section4.Round3.PassDriverTdnKPass
open Tile.Section4.Round3.PassDriverTdnKTables

/-- A west route station has positive physical slot, even when its suffix
length happens to be zero. -/
theorem west_slot_pos (j : Fin 12) (p b : Bool) (w : List Bool)
    (t : Bool × Bool × List Bool)
    (ht : t ∈ (routeDriver j p).stations true (b :: w))
    (hwest : t.1 = false) :
    1 ≤ w.length - t.2.2.length := by
  have hlt := (routeDriver j p).stations_length_lt _ _ t ht
  have hne : t.2.2.length ≠ w.length := by
    intro heq
    have heast := (seg_east_iff j p b w t ht).2 heq
    rw [hwest] at heast
    cases heast
  simp only [List.length_cons] at hlt
  omega

/-- An east route station is exactly at physical slot zero. -/
theorem east_slot_zero (j : Fin 12) (p b : Bool) (w : List Bool)
    (t : Bool × Bool × List Bool)
    (ht : t ∈ (routeDriver j p).stations true (b :: w))
    (heast : t.1 = true) :
    w.length - t.2.2.length = 0 := by
  have hsuffix : t.2.2.length = w.length :=
    (seg_east_iff j p b w t ht).1 heast
  omega

/-- The source `segSched` placement exposes both its route-station suffix
length and its different physical slot. West always has positive slot; east
has slot zero. -/
theorem segSched_phase_slot (j : Fin 12)
    (S : Tile.ATAM.System 3 PassDriverTDNPieceGenerated.Label)
    (p b : Bool) (w : List Bool) (u : Tile.Geometry.Position 3) :
    ∀ pl ∈ segSched j S p b w u,
      ∃ t ∈ (routeDriver j p).stations true (b :: w),
        ∃ e ∈ segTable j p t.1,
          pl.position = cAt u (slot e.cell (w.length - t.2.2.length)) ∧
          ((t.1 = true ∧ w.length - t.2.2.length = 0) ∨
            (t.1 = false ∧ 1 ≤ w.length - t.2.2.length)) := by
  intro pl hpl
  obtain ⟨t, ht, -, e, he, hpos⟩ := segSched_cell j pl hpl
  refine ⟨t, ht, e, he, hpos, ?_⟩
  cases hstate : t.1
  · exact Or.inr ⟨rfl, west_slot_pos j p b w t ht hstate⟩
  · exact Or.inl ⟨rfl, east_slot_zero j p b w t ht hstate⟩

end Tile.Section4.Round3.R5ChainCrossTdnPhase

#print axioms Tile.Section4.Round3.R5ChainCrossTdnPhase.west_slot_pos
#print axioms Tile.Section4.Round3.R5ChainCrossTdnPhase.east_slot_zero
#print axioms Tile.Section4.Round3.R5ChainCrossTdnPhase.segSched_phase_slot
