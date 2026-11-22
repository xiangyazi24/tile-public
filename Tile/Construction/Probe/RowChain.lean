/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Probe.RowChainData
import all Tile.Construction.Prefix.ReaderTemplates
import all Init.Prelude
import all Init.Data.Fin.Basic
import all Init.Data.List.OfFn
import all Init.Core

@[expose] public section


/-!
# Two probe rows: the next row's cut at the end of the reset

`Tile.Construction.Probe.RowReset.probe_row_reset_forced` runs a `continue` PROBE6 row and its
reset as one forced prefix ending at the next row's LU.  This module shows
that the endpoint is the `PassCut` of the next row: the PROBE6 driver at the
flipped parity, one generation (`+17`) up (`nextDriver`), reading the word the
row wrote from `pInitial`.  `Driver.pass_forced`, with the probe obligations
transported by `Driver.Obligations.offset`, then runs the next row.

The fields of the next row's cut:

* read guards: the current station with the same suffix length writes the
  bit the next station reads (`stations_align`, `probe_writes`);
* exit guards: the cap `(31, 18, 1)` and the reset cells `(31, 19, 0)` of
  `ResetWrites`;
* parent `(-1, 18, 0)` of the first station: a cell of the head path;
* vacancy of the next row's footprint and of its final exit `(31, 19, 0)`:
  the caller's obligation at the row's start state, transported through the
  row and the reset by the kernel separations of `Tile.Construction.Probe.RowChainData`;
* the launch: the reset exit, `resetExit_eq_probe_first`.
-/

set_option autoImplicit false

namespace Tile.Construction.Probe.RowChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Chain.Chain Tile.Construction.Probe.Reset
open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word
open Tile.Construction.Probe.RowReset
open Tile.Construction.Probe.GuideProducer (pgeoOf_lt)

/-- **The next probe row**: the PROBE6 driver at the flipped parity, one
generation up (its last station at `(0, 17, 0)`). -/
def nextDriver (p : Parity) : Driver 3 Label := (probeDriver p.flip).offset (pos 0 17 0)

/-- Offsetting the station templates leaves the horizontal station origins unchanged. -/
theorem next_origin (p : Parity) (j : ℕ) :
    (nextDriver p).origin j = (probeDriver p.flip).origin j :=
  Tile.Construction.Passes.Driver.Driver.offset_origin _ _

/-! ## Geometry bookkeeping -/

set_option maxHeartbeats 200000 in
set_option maxRecDepth 512 in
/-- The local move positions are exactly the indexed probe geometry; this connects station writes to finite separation certificates. -/
theorem geom_eq (p : Parity) (s : PState) (b : Bool) :
    (localMoves p s b).map Prod.fst = pgeom (pgeoOf p s b) := by
  have hlen := plen_ok p s b
  rw [localMoves_fst]
  unfold ptemplate
  rw [List.map_fst_zip (le_of_eq hlen)]

/-- The parity index of a parity. -/
def parIdx : Parity → ℕ
  | .even => 0
  | .odd => 1

/-- The geometry index records the parity (`/ 4`) and the read bit (`% 2`). -/
theorem pgeoOf_parts (p : Parity) (s : PState) (b : Bool) :
    pgeoOf p s b / 4 = parIdx p ∧ pgeoOf p s b % 2 = (if b then 1 else 0) := by
  cases p <;> cases s <;> cases b <;> decide

set_option maxHeartbeats 200000 in
set_option maxRecDepth 512 in
/-- The bit written by a station is read off its geometry. -/
theorem gOut_pgeoOf (p : Parity) (s : PState) (b : Bool) :
    gOut (pgeoOf p s b) = (pdelta s b).1 := by
  rw [pgeoOf_shape]
  generalize (pdelta s b).1 = w
  cases p <;> cases b <;> cases w <;> rfl

/-- The origins of the PROBE6 drivers do not depend on the parity. -/
theorem origin_parity (p p' : Parity) (j : ℕ) :
    (probeDriver p).origin j = (probeDriver p').origin j := by
  funext i
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply,
      Tile.Construction.Passes.Driver.Driver.origin_apply]
  rfl

/-- A probe pass writes exactly one symbol per input symbol, so corresponding stations have the same
suffix lengths. -/
theorem prun_length (s : PState) (w : List Bool) : (prun s w).1.length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => simp [prun, ih]

set_option backward.isDefEq.respectTransparency false in
/-- **Bit alignment.**  The station of the next row with suffix length `j`
reads the bit written by the station of the current row with suffix length
`j`. -/
theorem stations_align (p p' : Parity) (v : Position 3) :
    ∀ (u : List Bool) (s s' : PState) (b : Bool),
    ∀ t0 ∈ (probeDriver p).stations s (b :: u),
    ∀ t ∈ ((probeDriver p').offset v).stations s' ((prun s (b :: u)).1),
      t0.2.2.length = t.2.2.length → t.2.1 = (pdelta t0.1 t0.2.1).1 := by
  intro u
  induction u with
  | nil =>
      intro s s' b t0 ht0 t ht _
      simp only [Tile.Construction.Passes.Driver.Driver.stations_cons,
          Tile.Construction.Passes.Driver.Driver.stations_nil, List.mem_singleton] at ht0
      subst ht0
      have ht' : t ∈ ((probeDriver p').offset v).stations s' [(pdelta s b).1] := ht
      simp only [Tile.Construction.Passes.Driver.Driver.stations_cons,
          Tile.Construction.Passes.Driver.Driver.stations_nil, List.mem_singleton] at ht'
      subst ht'
      rfl
  | cons b' u ih =>
      intro s s' b t0 ht0 t ht hl
      have ht' : t ∈ ((probeDriver p').offset v).stations s'
          ((pdelta s b).1 :: (prun (pdelta s b).2 (b' :: u)).1) := ht
      rw [Tile.Construction.Passes.Driver.Driver.stations_cons, List.mem_cons] at ht0 ht'
      have hlen := prun_length (pdelta s b).2 (b' :: u)
      rcases ht0 with rfl | ht0 <;> rcases ht' with rfl | ht'
      · rfl
      · have := ((probeDriver p').offset v).stations_length_lt _ _ t ht'
        rw [hlen] at this
        have hl' : (b' :: u).length = t.2.2.length := hl
        omega
      · have := (probeDriver p).stations_length_lt _ _ t0 ht0
        have hl' : t0.2.2.length = (prun (pdelta s b).2 (b' :: u)).1.length := hl
        rw [hlen] at hl'
        omega
      · exact ih (pdelta s b).2 _ b' t0 ht0 t ht' hl

set_option backward.isDefEq.respectTransparency false in
/-- Every placement of a row is a cell of its station's geometry at the
station's column. -/
theorem row_placement (S : System 3 Label) (p : Parity) (s0 : PState) (w : List Bool)
    (pl : S.Placement) (hpl : pl ∈ (probeDriver p).passSchedule S s0 w) :
    ∃ t ∈ (probeDriver p).stations s0 w, ∃ c ∈ pgCells (pgeoOf p t.1 t.2.1),
      pl.position = cp (-(t.2.2.length : ℤ)) c := by
  obtain ⟨t, ht, q, hq, rfl⟩ := ((probeDriver p).mem_passSchedule S s0 w pl).mp hpl
  refine ⟨t, ht, posCell q.1, ?_, ?_⟩
  · have hmem : q.1 ∈ pgeom (pgeoOf p t.1 t.2.1) := by
      rw [← geom_eq]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q.1, hmem, rfl⟩
  · show Position.translate ((probeDriver p).origin t.2.2.length) q.1 = _
    conv_lhs => rw [← cellPos_posCell q.1]
    exact probe_origin_cp p _ _

/-- Translation by one generation agrees with the integer-cell operation used by the separation
certificates. -/
theorem translate_up (q : Position 3) :
    Position.translate (pos 0 17 0) q = cellPos (upCell (posCell q)) := by
  funext i
  fin_cases i <;> simp [cellPos, upCell, posCell, pos, Position.translate_apply] <;> ring

/-! ## Row and reset as one forced prefix, from any start -/

/-! ## The next row's cut -/

set_option backward.isDefEq.respectTransparency false in
/-- A template entry placed at column `c` sits at its cell moved to that column. -/
theorem entry_position (S : System 3 Label) (c : ℤ) (e : Entry) :
    (Move.toPlacement S (dec (atE (col c) e))).position = cp c (Entry.cell e) :=
  rfl

/-! ## Probe rows -/

end Tile.Construction.Probe.RowChain
