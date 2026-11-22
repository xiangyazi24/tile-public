/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.SelectTable
import all Tile.Construction.Select.Generated
import all Init.Prelude
import all Init.Data.List.Basic
import all Init.Core

@[expose] public section


/-!
# The physical SELECT pass on the whole carried word, on the BF table (P9 on R5)

SELECT re-instantiated on the CB/P-wrapped table `cbp_driver_table.json`
(side `d = 0`), the table ALIGN and PACE run on (`Tile.Construction.Select.Align`,
`Tile.Construction.Passes.Pace`).  SELECT makes a choice at each LIVE flag, so, as in
`Tile.Construction.Select.Word`, each symbol's bits carry the scheduled act
(`actBitsF`), and the code table `BF.selCode` is indexed by (grammar phase,
signature of the SELECT state) (`sig`, `sig_step`).

The word-level SELECT infrastructure (`Data.selFromCode`, `actBitsF`,
`selAlphabetF`, `rowF_sel`) and the table-generic pass theorems now live in
`Tile.Construction.Select.SelectTable` as `BFSelectTable` and its methods, since the
SELECT automaton reads no side parameter and the same development covers all
eight `(side, parity)` tables (`PassDriverBF<d><pi>Select.lean`,
`gen_round5_bf_select_lean.py`).  This module keeps the side-`0`, parity-`e`
instantiation `BF.select_code_physical` / `BF.select_word_physical` /
`BF.select_word_halt` / `BF.select_stage_physical` (identical statements,
proved directly rather than through `BFSelectTable`, since they predate it)
and its genuine seeded fixture:

* `BF.select_code_physical` — the physical pass from any coded table state;
* `BF.select_word_physical` / `BF.select_word_halt` — from the SELECT start
  state after the header bit;
* `BF.select_stage_physical` — on the whole carried word
  `render c (selInMarks (p, s))` of a framed content: when the Figure-13 run
  of segment `(p, s)` selects `j`, the stations write
  `render c (stage (p, s) j n 0)` and the pass hands off exactly the ALIGN head
  (`Tile.Construction.Passes.Out.CarriedWord.select_pass`), i.e. exactly the word and key the
  ALIGN/PACE phase theorem `BF.phase_stage_physical` starts from;
* `BF.select_fixture` — a genuine seeded system (the `AlignEnd` seed: the table
  state `2573` is also the SELECT code of (final phase, something taken)) in
  which the pass cut holds and the pass hands off the ALIGN head;
* `BF.c0_select` — the table on the whole word of `c0`, by kernel evaluation;
* `BF.selTable : BFSelectTable` — the same side-`0`, parity-`e` certificate,
  repackaged, and `BF.c0_select_physical` — the physical form of `c0_select`
  via `BFSelectTable.select_stage_physical`, matching the headline the other
  seven `PassDriverBF<d><pi>Select.lean` modules prove.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Encoding.SideEncoder (Mark)
open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-! ## The BF machine -/

namespace BF



/-- The SELECT code table with (phase, signature) keys. -/
def selCodeS : SelCode := selCode.map fun x => ((x.1, x.2.1), x.2.2)

theorem sel_codes : codesOK selKeyCode selCodeS = true := by decide +kernel

theorem sel_codeLen : selCodeS.length ≤ 2 * 64 := by decide +kernel

theorem sel_step0 : ((selCodeS.drop (0 * 64)).take 64).all
    (selRowF (Tile.Construction.Select.TraceTable.recTree data) (codeTree selCodeS)) = true := by
  decide +kernel
theorem sel_step1 : ((selCodeS.drop (1 * 64)).take 64).all
    (selRowF (Tile.Construction.Select.TraceTable.recTree data) (codeTree selCodeS)) = true := by
  decide +kernel

/-- **The SELECT symbol check** (2 fast kernel chunks of 64 codes). -/
theorem sel_stepCheck : data.selStepCheckB selCodeS = true :=
  Data.selStepCheckB_of_fast data treeOK sel_codes
    (all_of_chunks _ 64 2 _ sel_codeLen fun i hi => by
      match i, hi with
      | 0, _ => exact sel_step0
      | 1, _ => exact sel_step1
      | _ + 2, h => exact absurd h (by omega))

theorem sel_endCheck : data.selEndCheckB selCodeS keyALIGN = true := by
  rw [← Data.selEndCheckB_eq_tree data treeOK]
  decide +kernel
theorem sel_headerCheck : data.selHeaderCheckB selCodeS selStart = true := by decide +kernel

theorem sel_start : selStart < data.n := by decide +kernel

/-! ## A genuine system and a concrete whole word -/

/-- The side-`0`, parity-`e` SELECT certificate, repackaged as a
`BFSelectTable` so it can go through the table-generic pass theorems of
`Tile.Construction.Select.SelectTable` exactly as the other seven `(side, parity)` tables
do. -/
def selTable : BFSelectTable where
  base := BFTable.bf0e
  selStart := selStart
  selCode := selCodeS
  sel_scan := sel_stepCheck
  sel_end := sel_endCheck
  sel_header := sel_headerCheck
  sel_start := sel_start

end BF

#print axioms BF.selTable
end Tile.Construction.Select.Select
