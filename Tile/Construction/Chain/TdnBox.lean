/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Chain.TdmBox
import all Tile.Construction.Race.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Init.Data.Bool
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Core

@[expose] public section


/-!
# A `TDN.k` pass lies in the R1 pass box

`Tile.Construction.Chain.Footprint` states the pass template of a chain leg as the R1 pass box
`stdBox`: `x ∈ [-3, 32L]`, `y ∈ [-1, 25]`, `z ∈ [-8, 18]`, `L` the number of
stations, in the leg frame of the generator (`lift.lift_pass`), where the first
station's LU cell (the cell where the pass enters) is `(-1, 1, 1)` and the
stations go east at pitch `32`.

This module proves that box for every position of a `TDN` pass, by position only
(`Tile.Construction.Passes.Tdn.KPass.fullCells`: stations, prefix, return segments and head,
gate included; the same for every pass `TDN.(j+1)`), for every parity `p`, first bit
`b` and word `w`.  It reads no stock row.  The statements about the numeric schedule
`fullSched` (`firstLU_mem`, `legLocal_handoff`, `tdnk_fullSched_box`,
`tdnk_fullSched_stdBox`, same names) are in `R5ChainTableEqs`.

## The frame

In `Tile.Construction.Passes.Tdn.KPass` the pass over `b :: w` (`n = w.length`) at base `u`
places the station template cell `c` of the station with suffix length `m` at
`cAt u (slot c m) = u + c - (32 m, 0, 0)` (`Driver.origin m = m • (-32,0,0)`).
The first station read (bit `b`, suffix `w`) has `m = n`: it is the westmost
one, and its LU (`tdnDriver.first`, the template head `(-1,1,1)`,
`stationTable_head`) sits at `cAt u (slot (-1,1,1) n)`.  Hence the leg-local
frame is

  `legLocal w u q = (q₀ - u₀ + 32 n, q₁ - u₁, q₂ - u₂)`,

and station `m` sits at leg-local offset `32 (n - m)`: the stations go east.

## Results

* `legLocal_firstLU`: the first LU goes to `(-1, 1, 1)`; `firstLU_mem_fullCells`: it
  is a position of the pass.
* **`tdnk_fullCells_box`**: every position of `fullCells` lies in the R1 pass box,
  from the TDM box (`fullCells = tdmSched`, `Tile.Construction.Chain.TdmBox.tdm_pass_box`). The true
  extents are `x ∈ [-3, 32L]`, `y ∈ [-1, 25]`, `z ∈ [-8, 11]`; only `z ≤ 18` is slack.
-/

set_option autoImplicit false

namespace Tile.Construction.Chain.TdnBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Passes.Driver
open Tile.Construction.Passes.Tdn.TDNPieceGenerated
open Tile.Construction.Passes.Tdn.KTables
open Tile.Construction.Passes.Tdn.KPass (cAt slot slot_zero fullCells)

/-! ## The leg-local frame -/

/-- **The leg-local frame of a `TDN.k` pass** over `b :: w` at base `u`: the
generator's `lift_pass` frame, in which the first-read (westmost) station's LU
is `(-1, 1, 1)` and the stations go east at pitch `32`.  It depends only on
the word length and the base (not on `j`, `p`, `b`). -/
def legLocal (w : List Bool) (u : Position 3) (q : Position 3) : Tile.Construction.Model.Scale.Pt :=
  (q 0 - u 0 + 32 * (w.length : ℤ), q 1 - u 1, q 2 - u 2)

/-- A station-frame cell `k` pitches west, in the leg-local frame. -/
theorem legLocal_cAt_slot (w : List Bool) (u : Position 3) (c : Cell) (k : ℕ) :
    legLocal w u (cAt u (slot c k)) =
      (c.1 - 32 * (k : ℤ) + 32 * (w.length : ℤ), c.2.1, c.2.2) := by
  simp only [legLocal, cAt, slot, Position.translate_apply, cellPos_zero, cellPos_one,
    cellPos_two, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ## The `y`/`z` extents of the cell lists (independent of `j`) -/

/-- The `y`/`z` part of the R1 pass box, on a template cell. -/
def YZ (c : Cell) : Prop := -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18

instance (c : Cell) : Decidable (YZ c) := by unfold YZ; infer_instance

/-! ## The whole pass in the box -/

/-- The R1 pass box in the leg-local frame, for `L = w.length + 1` stations. -/
def InBox (w : List Bool) (c : Tile.Construction.Model.Scale.Pt) : Prop :=
  -3 ≤ c.1 ∧ c.1 ≤ 32 * ((w.length : ℤ) + 1) ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧
    -8 ≤ c.2.2 ∧ c.2.2 ≤ 18

/-- **Every position of a `TDN` pass lies in the R1 pass box** of its leg frame
(`fullCells`, row-free): it is the TDM schedule (`tdmSched_eq_fullCells`), whose
exact box `Tile.Construction.Chain.TdmBox.tdm_pass_box` has `z ≤ 11`. -/
theorem tdnk_fullCells_box (p b : Bool) (w : List Bool) (u : Position 3) :
    ∀ q ∈ fullCells p b w u, InBox w (legLocal w u q) := by
  intro q hq
  rw [← Tile.Construction.Chain.TdmBox.tdmSched_eq_fullCells] at hq
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Tile.Construction.Chain.TdmBox.tdm_pass_box p b w u q hq
  have e : legLocal w u q = Tile.Construction.Chain.TdmBox.tdmLocal w u q := rfl
  rw [e]
  exact ⟨h1, h2, h3, h4, h5, by omega⟩

/-- **A `TDN` pass of the R5 word length lies in `Tile.Construction.Chain.Footprint.stdBox`** in its leg
frame (`fullCells`, row-free). -/
theorem tdnk_fullCells_stdBox (n : ℕ) (p b : Bool) (w : List Bool) (u : Position 3)
    (hn : (w.length : ℤ) + 1 = Tile.Construction.Chain.RetentionHome.Lz n) :
    ∀ q ∈ fullCells p b w u, Tile.Construction.Chain.Footprint.stdBox n (legLocal w u q) := by
  intro q hq
  have h := tdnk_fullCells_box p b w u q hq
  unfold Tile.Construction.Chain.Footprint.stdBox
  rw [← hn]
  exact h

end Tile.Construction.Chain.TdnBox

#print axioms Tile.Construction.Chain.TdnBox.tdnk_fullCells_box
#print axioms Tile.Construction.Chain.TdnBox.tdnk_fullCells_stdBox
