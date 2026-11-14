/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.PassDriverTdnKPass
public import Tile.Section4.Round3.ScaleR5
public import Tile.Section4.Round3.R5ChainFootprint
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Init.Data.Bool
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Core

@[expose] public section


/-!
# A `TDN.k` pass lies in the R1 pass box

`R5ChainFootprint` states the pass template of a chain leg as the R1 pass box
`stdBox`: `x ∈ [-3, 32L]`, `y ∈ [-1, 25]`, `z ∈ [-8, 18]`, `L` the number of
stations, in the leg frame of the generator (`lift.lift_pass`), where the first
station's LU cell (the cell where the pass enters) is `(-1, 1, 1)` and the
stations go east at pitch `32`.

This module proves that box for every cell of a concrete `TDN.(j+1)` pass
(`PassDriverTdnKPass.fullSched`: stations, prefix, return segments and head,
gate included), for every `j : Fin 12`, parity `p`, first bit `b` and word `w`.

## The frame

In `PassDriverTdnKPass` the pass over `b :: w` (`n = w.length`) at base `u`
places the station template cell `c` of the station with suffix length `m` at
`cAt u (slot c m) = u + c - (32 m, 0, 0)` (`Driver.origin m = m • (-32,0,0)`).
The first station read (bit `b`, suffix `w`) has `m = n`: it is the westmost
one, and its LU (`tdnDriver.first`, the template head `(-1,1,1)`,
`stationTable_head`) sits at `cAt u (slot (-1,1,1) n)`.  Hence the leg-local
frame is

  `legLocal w u q = (q₀ - u₀ + 32 n, q₁ - u₁, q₂ - u₂)`,

and station `m` sits at leg-local offset `32 (n - m)`: the stations go east.

## Results

* `legLocal_firstLU`: the first LU goes to `(-1, 1, 1)`; `firstLU_mem`: it is
  placed by the pass.
* **`tdnk_fullSched_box`**: every cell of `fullSched` lies in the R1 pass box.
  The true extents (all parities, all `j`) are `x ∈ [-3, 32L]`,
  `y ∈ [-1, 25]`, `z ∈ [-8, 11]`; only `z ≤ 18` is slack.
* `legLocal_handoff`: the handoff (the next pass's LU, `(-1,18,-6)` of the
  head frame) goes to `(-1, 18, -6) = (0, 17, -7) + (-1, 1, 1)`.

The `y`/`z` bounds are decided once per cell list (they do not depend on `j`);
the `x` bounds are the existing `*_x`/`*_extent` lemmas, combined with the
station index by `omega`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5ChainTdnBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.PassDriver
open Tile.Section4.Round3.PassDriverTDNPieceGenerated
open Tile.Section4.Round3.PassDriverTdnKTables
open Tile.Section4.Round3.PassDriverTdnKPass

/-! ## The leg-local frame -/

/-- **The leg-local frame of a `TDN.k` pass** over `b :: w` at base `u`: the
generator's `lift_pass` frame, in which the first-read (westmost) station's LU
is `(-1, 1, 1)` and the stations go east at pitch `32`.  It depends only on
the word length and the base (not on `j`, `p`, `b`). -/
def legLocal (w : List Bool) (u : Position 3) (q : Position 3) : ScaleR5.Pt :=
  (q 0 - u 0 + 32 * (w.length : ℤ), q 1 - u 1, q 2 - u 2)

/-- A station-frame cell `k` pitches west, in the leg-local frame. -/
theorem legLocal_cAt_slot (w : List Bool) (u : Position 3) (c : Cell) (k : ℕ) :
    legLocal w u (cAt u (slot c k)) =
      (c.1 - 32 * (k : ℤ) + 32 * (w.length : ℤ), c.2.1, c.2.2) := by
  simp only [legLocal, cAt, slot, Position.translate_apply, cellPos_zero, cellPos_one,
    cellPos_two, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **The first LU of the pass** is the westmost station's template head
`(-1,1,1)` (`tdnDriver.first`, `stationTable_head`), placed at slot `w.length`;
it goes to `(-1, 1, 1)`. -/
theorem legLocal_firstLU (w : List Bool) (u : Position 3) :
    legLocal w u (cAt u (slot ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) w.length)) = (-1, 1, 1) := by
  rw [legLocal_cAt_slot]; simp

set_option backward.isDefEq.respectTransparency false in
/-- The first LU is a cell the pass places (the first station, reading `b`). -/
theorem firstLU_mem (j : Fin 12) (S : System 3 Label) (p b : Bool) (w : List Bool)
    (u : Position 3) :
    ∃ pl ∈ fullSched j S p b w u,
      pl.position = cAt u (slot ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) w.length) := by
  have hhead := stationTable_head j p b
  have he : ((-1 : ℤ), (1 : ℤ), (1 : ℤ), launchRow j p) ∈ stationTable j p b :=
    List.mem_of_mem_head? (Option.mem_def.mpr hhead)
  obtain ⟨pl, hpl, hpos⟩ := passSched_mem j (S := S) (b := b) (w := w) (u := u) ((), b, w)
    (by rw [Driver.stations_cons]; exact List.mem_cons_self) _ he
  refine ⟨pl, ?_, hpos⟩
  unfold fullSched
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hpl))

/-- **The handoff** (the next pass's LU, cell `(-1,18,-6)` of the head frame at
slot `w.length`) goes to `(-1, 18, -6) = (0, 17, -7) + (-1, 1, 1)`. -/
theorem legLocal_handoff (j : Fin 12) (p : Bool) (w : List Bool) (u : Position 3) :
    legLocal w u (translateMove (Position.translate u (west w.length))
      (decodeEntry (nextLUEntry j p))).1 = (-1, 18, -6) := by
  show legLocal w u (Position.translate (Position.translate u (west w.length))
    (cellPos (nextLUEntry j p).cell)) = _
  rw [hd_pos, nextLUEntry_cell, legLocal_cAt_slot]; simp

/-! ## The `y`/`z` extents of the cell lists (independent of `j`) -/

/-- The `y`/`z` part of the R1 pass box, on a template cell. -/
def YZ (c : Cell) : Prop := -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧ -8 ≤ c.2.2 ∧ c.2.2 ≤ 18

instance (c : Cell) : Decidable (YZ c) := by unfold YZ; infer_instance

theorem stationCells_yz : ∀ (p b : Bool), ∀ c ∈ stationCells p b, YZ c := by
  unfold YZ; decide +kernel

theorem prefixCells_yz : ∀ (p : Bool), ∀ c ∈ prefixCells p, YZ c := by
  unfold YZ; decide +kernel

theorem segCells_yz : ∀ (p east : Bool), ∀ c ∈ segCells p east, YZ c := by
  unfold YZ; decide +kernel

theorem headCells_yz : ∀ (p : Bool), ∀ c ∈ headCells p, YZ c := by
  unfold YZ; decide +kernel

/-! ## The whole pass in the box -/

/-- The R1 pass box in the leg-local frame, for `L = w.length + 1` stations. -/
def InBox (w : List Bool) (c : ScaleR5.Pt) : Prop :=
  -3 ≤ c.1 ∧ c.1 ≤ 32 * ((w.length : ℤ) + 1) ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧
    -8 ≤ c.2.2 ∧ c.2.2 ≤ 18

/-- A template cell at slot `k` lies in the box when its slot-shifted `x` does. -/
theorem inBox_slot (w : List Bool) (u : Position 3) (c : Cell) (k : ℕ) (hyz : YZ c)
    (hx0 : -3 ≤ c.1 - 32 * (k : ℤ) + 32 * (w.length : ℤ))
    (hx1 : c.1 - 32 * (k : ℤ) + 32 * (w.length : ℤ) ≤ 32 * ((w.length : ℤ) + 1)) :
    InBox w (legLocal w u (cAt u (slot c k))) := by
  rw [legLocal_cAt_slot]
  obtain ⟨h1, h2, h3, h4⟩ := hyz
  exact ⟨hx0, hx1, h1, h2, h3, h4⟩

/-- **Every cell of a `TDN.(j+1)` pass lies in the R1 pass box** of its leg
frame: stations (slot `m ≤ n`, template `x ∈ [-1,31]`), prefix (slot `0`,
`x ∈ [31,32]`), segments (slot `n - m`, `x ∈ [-1,32]`) and head, gate included
(slot `n`, `x ∈ [-3,1]`); `y`/`z` from the decided cell lists. -/
theorem tdnk_fullSched_box (j : Fin 12) (S : System 3 Label) (p b : Bool) (w : List Bool)
    (u : Position 3) :
    ∀ pl ∈ fullSched j S p b w u,
      let c := legLocal w u pl.position;
      -3 ≤ c.1 ∧ c.1 ≤ 32 * ((w.length : ℤ) + 1) ∧ -1 ≤ c.2.1 ∧ c.2.1 ≤ 25 ∧
        -8 ≤ c.2.2 ∧ c.2.2 ≤ 18 := by
  intro pl hpl
  show InBox w (legLocal w u pl.position)
  unfold fullSched at hpl
  rcases List.mem_append.mp hpl with hpl | hpl
  · rcases List.mem_append.mp hpl with hpl | hpl
    · rcases List.mem_append.mp hpl with hpl | hpl
      · -- stations
        obtain ⟨t, ht, e, he, hpos⟩ := passSched_cell j pl hpl
        have hlt := (tdnDriver j p).stations_length_lt _ _ t ht
        simp only [List.length_cons] at hlt
        have hx := stationTable_extent j p t.2.1 e he
        rw [hpos]
        apply inBox_slot w u _ _ (stationCells_yz p t.2.1 _ (mem_mkE he)) <;> omega
      · -- prefix
        obtain ⟨e, he, hpos⟩ := preSched_cell j pl hpl
        have hx := prefixCells_x p _ (mem_mkE he)
        rw [hpos, ← slot_zero e.cell]
        apply inBox_slot w u _ _ (prefixCells_yz p _ (mem_mkE he)) <;> omega
    · -- segments
      obtain ⟨t, _, hle, e, he, hpos⟩ := segSched_cell j pl hpl
      have hx := segTable_x j p t.1 e he
      rw [hpos]
      have hc : ((w.length - t.2.2.length : ℕ) : ℤ) = (w.length : ℤ) - t.2.2.length := by
        omega
      apply inBox_slot w u _ _ (segCells_yz p t.1 _ (mem_mkE he)) <;> omega
  · -- head, gate included
    simp only [hdSched, piece, List.map_map, List.mem_map, Function.comp_apply] at hpl
    obtain ⟨e, he, rfl⟩ := hpl
    have hx := headCells_x p _ (mem_mkE he)
    show InBox w (legLocal w u (Position.translate (Position.translate u (west w.length))
      (cellPos e.cell)))
    rw [hd_pos]
    apply inBox_slot w u _ _ (headCells_yz p _ (mem_mkE he)) <;> omega

/-- **A `TDN.(j+1)` pass of the R5 word length lies in `R5ChainFootprint.stdBox`**
in its leg frame. -/
theorem tdnk_fullSched_stdBox (n : ℕ) (j : Fin 12) (S : System 3 Label) (p b : Bool)
    (w : List Bool) (u : Position 3) (hn : (w.length : ℤ) + 1 = RetentionR5Home.Lz n) :
    ∀ pl ∈ fullSched j S p b w u, R5ChainFootprint.stdBox n (legLocal w u pl.position) := by
  intro pl hpl
  have h := tdnk_fullSched_box j S p b w u pl hpl
  unfold R5ChainFootprint.stdBox
  rw [← hn]
  exact h

end Tile.Section4.Round3.R5ChainTdnBox

#print axioms Tile.Section4.Round3.R5ChainTdnBox.tdnk_fullSched_box
#print axioms Tile.Section4.Round3.R5ChainTdnBox.legLocal_firstLU
#print axioms Tile.Section4.Round3.R5ChainTdnBox.firstLU_mem
#print axioms Tile.Section4.Round3.R5ChainTdnBox.legLocal_handoff
#print axioms Tile.Section4.Round3.R5ChainTdnBox.tdnk_fullSched_stdBox
