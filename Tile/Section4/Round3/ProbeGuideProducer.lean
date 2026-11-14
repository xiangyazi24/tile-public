/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverProbe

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

namespace Tile.Section4.Round3.ProbeGuideProducer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverProbe Tile.Section4.Round3.ProbeWord

/-! ## Forced prefixes keep what they place -/

section Occupancy

variable {d : ℕ} {Label : Type*} [DecidableEq Label] {S : System d Label} {N : ℕ}

/-- **A forced prefix keeps each of its placements.**  If the placement
`pl` occurs in the recorded list of a forced prefix, the final state carries
`pl.tile` at `pl.position`: the attachment writes it, and forced-prefix states
only grow. -/
theorem occupied_last_of_mem (P : ForcedPrefix S N) (pl : S.Placement)
    (hpl : pl ∈ List.ofFn (fun i : Fin N =>
      ({ position := P.pos i, tile := P.tile i } : S.Placement))) :
    (P.state (Fin.last N)).1 pl.position = some pl.tile := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hpl
  have hwrite : (P.state i.succ).1 (P.pos i) = some (P.tile i) := by
    rw [P.state_succ_raw i, Configuration.place_same]
  exact P.state_isSubconfiguration_of_le (Fin.le_last _) _ _ hwrite

end Occupancy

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
      rw [Driver.passSchedule_cons]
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
        · unfold Driver.stationSchedule Driver.placed
          rw [List.map_map]
          exact List.mem_map.mpr ⟨m, hm, rfl⟩
        · simp [translateMove, hmc]

end Hits

/-! ## The PROBE6 guide cell -/

/-- The guide cell `(31, 8, 6)` of a PROBE6 station at the zero origin. -/
def guideCell : Position 3 := pos 31 8 6

theorem pgeom_guide : ∀ n, n < 8 → guideCell ∈ pgeom n := by
  intro n hn
  interval_cases n <;> decide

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

/-- **The guide cells of a probe row are produced.**  Under the hypotheses of
`probe_rows_forced`, the forced prefix of row `k` ends in a state where, for
every station index `j` of the row, the guide cell translated to the origin of
station `j` is occupied. -/
theorem probe_rows_guide (S : System 3 Label) (hstock : S.tileSet = tileSet)
    (hphysics : S.glue = physics labelCount) (hτ : S.temperature = 1)
    (p : Parity) (ds : List Bool) (hds : ds ≠ []) (k : Nat) (hk : k ≤ val ds)
    (st : S.State)
    (hcut : (probeDriver p).PassCut S st pInitial true
      (probeWord (rowWord ds k)).tail) :
    ∃ (L : ℕ) (F : ForcedPrefix S L),
      F.state 0 = st ∧
      List.ofFn (fun i : Fin L =>
        ({ position := F.pos i, tile := F.tile i } : S.Placement)) =
        (probeDriver p).passSchedule S pInitial (probeWord (rowWord ds k)) ∧
      ∀ j, j < (probeWord (rowWord ds k)).length →
        ∃ t, (F.state (Fin.last L)).1
          (Position.translate ((probeDriver p).origin j) guideCell) = some t := by
  obtain ⟨-, -, L, F, h0, hsched, -⟩ :=
    probe_rows_forced S hstock hphysics hτ p ds hds k hk st hcut
  refine ⟨L, F, h0, hsched, ?_⟩
  intro j hj
  obtain ⟨pl, hmem, hpos⟩ :=
    passSchedule_hits (probeDriver p) S guideCell (probe_guide_mem p)
      _ pInitial j hj
  rw [← hsched] at hmem
  exact ⟨pl.tile, hpos ▸ occupied_last_of_mem F pl hmem⟩

#print axioms occupied_last_of_mem
#print axioms passSchedule_hits
#print axioms probe_guide_mem
#print axioms probe_rows_guide

end Tile.Section4.Round3.ProbeGuideProducer
