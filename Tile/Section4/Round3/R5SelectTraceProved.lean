/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.SelectTraceTable
public import Tile.Section4.Round3.R5SelectWordTrace

@[expose] public section


/-!
# `SelTraceFact` of the four even SELECT tables, proved

The U4 side (`SelectTraceTable`, one `decide +kernel` trace check per table
over its record tree) is compiled there.

`R5SelectWorldFacts.facts_of` takes `hT : SelTraceFact (R5SelExhaustion.tab (sideIdx d))`.
`selTraceFact_tab k` proves it for every `k`. `SelectTraceTable.TraceFact D selStart selCode`
is `SelTraceFact T` with `T.base.data`, `T.selStart`, `T.selCode` as parameters, and
`SelectTraceTable.OptPath` is `R5SelectWordTrace.OptPath` verbatim (`optPath_conv`). The tables
are `tab 0 = BF.selTable` (data `BF.data`, start `BF.selStart`, code `BF.selCodeS`) and
`BF1e/BF2e/BF3e.selTable` alike, so each instance is the U4 theorem up to unfolding.

No new premise; no `sorry`, `axiom` or `native_decide`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.R5SelectTraceProved

open Tile.Section4.U4
open Tile.Section4.Round3.PassDriverSelect

/-- The two `OptPath`s agree. -/
theorem optPath_conv {D : Data} {s : ℕ} {bs : List Bool} {t : ℕ}
    (h : R5SelectWordTrace.OptPath D s bs t) : SelectTraceTable.OptPath D s bs t := by
  induction h with
  | nil s => exact SelectTraceTable.OptPath.nil s
  | cons s b bs t r hr hs hb hk _ ih => exact SelectTraceTable.OptPath.cons s b bs t r hr hs hb hk ih

/-- `SelTraceFact T` from the parametric trace fact of its data. -/
theorem selTraceFact_of {T : BFSelectTable}
    (h : SelectTraceTable.TraceFact T.base.data T.selStart T.selCode) :
    R5SelectWordTrace.SelTraceFact T :=
  ⟨fun t ht => h.header t (optPath_conv ht), h.codes,
    fun x hx s hs hb k t hk ht => h.scan x hx s hs hb k t hk (optPath_conv ht),
    fun x hx k t h1 h2 ht => h.final x hx k t h1 h2 (optPath_conv ht), h.start⟩

/-- **`SelTraceFact` for the four even tables.** -/
theorem selTraceFact_tab (k : Fin 4) : R5SelectWordTrace.SelTraceFact (R5SelExhaustion.tab k) :=
  match k with
  | 0 => selTraceFact_of SelectTraceTable.trace_BF
  | 1 => selTraceFact_of SelectTraceTable.trace_BF1e
  | 2 => selTraceFact_of SelectTraceTable.trace_BF2e
  | 3 => selTraceFact_of SelectTraceTable.trace_BF3e

end Tile.Section4.Round3.R5SelectTraceProved

#print axioms Tile.Section4.Round3.R5SelectTraceProved.selTraceFact_tab
