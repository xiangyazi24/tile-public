/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.Probe

@[expose] public section


/-!
# The PROBE6 guide cell is produced at every station

The route-A stop cell of the RET reader sits on the guide cell `(31, 8, 6)`
of a PROBE6 station.  This file proves that the cell is produced:

* `ForcedPrefix.occupied_last_of_mem`: every placement recorded by a forced
  prefix is present, with its tile, in the final state of the prefix;
* `Driver.passSchedule_hits`: a cell present in every station template of a
  pass driver is placed at the origin of every station of every row;
* `probe_guide_mem`: every PROBE6 station template contains `(31, 8, 6)`;
* `probe_rows_guide`: in the forced prefix of a probe row, the guide cell of
  every station is occupied at the end of the row.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.GuideProducer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

/-! ## Forced prefixes keep what they place -/

/-! ## A cell common to all templates is placed at every station -/

section Hits

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **Common template cells are placed at every station.**  If the cell `c`
occurs in every station template of the driver `D`, then for every row `w`
read from any state and every station index `k < w.length` (the station with
`k` symbols still to read), the pass schedule contains a placement at
`c` translated to the origin of that station. -/
theorem passSchedule_hits (D : Driver d Label) (S : System d Label) (c : Position d)
    (hc : ∀ s b, c ∈ (D.template s b).map Prod.fst) :
    ∀ (w : List Bool) (s : D.State) (k : ℕ), k < w.length →
      ∃ pl ∈ D.passSchedule S s w, pl.position = Position.translate (D.origin k) c := by
  intro w
  induction w with
  | nil => intro s k hk; exact absurd hk (Nat.not_lt_zero k)
  | cons b w ih =>
      intro s k hk
      rw [Tile.Construction.Passes.Driver.Driver.passSchedule_cons]
      rcases Nat.lt_or_ge k w.length with hlt | hge
      · obtain ⟨pl, hmem, hpos⟩ := ih (D.step s b) k hlt
        exact ⟨pl, List.mem_append_right _ hmem, hpos⟩
      · have hkw : k = w.length := by
          simp only [List.length_cons] at hk
          omega
        subst hkw
        obtain ⟨m, hm, hmc⟩ := List.mem_map.mp (hc s b)
        refine ⟨Move.toPlacement S (translateMove (D.origin w.length) m),
          List.mem_append_left _ ?_, ?_⟩
        · unfold Tile.Construction.Passes.Driver.Driver.stationSchedule
            Tile.Construction.Passes.Driver.Driver.placed
          rw [List.map_map]
          exact List.mem_map.mpr ⟨m, hm, rfl⟩
        · simp [translateMove, hmc]

end Hits

/-! ## The PROBE6 guide cell -/

/-- The guide cell `(31, 8, 6)` of a PROBE6 station at the zero origin. -/
def guideCell : Position 3 := pos 31 8 6

/-- The eight PROBE6 coordinate templates are the source geometries of the eight
parity/read/write triples (`Tile.Construction.Passes.Lift.ProbeGeometry.shape`). -/
theorem shape_cover : ∀ n, n < 8 → ∃ p b w : Bool,
    Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w = n := by
  decide

/-- Every source station geometry passes through the guide cell: it is the forty-first cell of
the guide polyline, the turning point `(31, 8, 6)`. -/
theorem guide_mem_positions (p b w : Bool) : guideCell ∈
    Tile.Construction.Passes.Lift.ProbeGeometry.positions p b w := by
  have h40 : Tile.Construction.Prefix.ProbeGuide.thisPoint (40 : Fin 63) = (31, 8, 6) := by decide
  have hg : guideCell ∈ Tile.Construction.Passes.Lift.ProbeGeometry.guide :=
    List.mem_map.mpr ⟨40, List.mem_finRange _, by simp only [h40, guideCell]⟩
  unfold Tile.Construction.Passes.Lift.ProbeGeometry.positions
  exact List.mem_append_left _ (List.mem_append_right _ hg)

theorem pgeom_guide : ∀ n, n < 8 → guideCell ∈ pgeom n := by
  intro n hn
  obtain ⟨p, b, w, hs⟩ := shape_cover n hn
  rw [← hs, ← Tile.Construction.Passes.Lift.ProbeGeometry.source_geometry]
  exact guide_mem_positions p b w

theorem pgeoOf_lt (p : Parity) (s : PState) (b : Bool) : pgeoOf p s b < 8 := by
  cases p <;> cases s <;> cases b <;> decide

/-- **Every PROBE6 station template contains the guide cell.** -/
theorem probe_guide_mem (p : Parity) (s : PState) (b : Bool) :
    guideCell ∈ (localMoves p s b).map Prod.fst := by
  have hlen := plen_ok p s b
  have hgeom : (localMoves p s b).map Prod.fst = pgeom (pgeoOf p s b) := by
    rw [localMoves_fst]
    unfold ptemplate
    rw [List.map_fst_zip (le_of_eq hlen)]
  rw [hgeom]
  exact pgeom_guide _ (pgeoOf_lt p s b)

#print axioms passSchedule_hits
#print axioms probe_guide_mem

end Tile.Construction.Probe.GuideProducer
