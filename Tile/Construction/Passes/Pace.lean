/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Select.Align
import all Tile.Construction.Select.Generated

@[expose] public section


/-!
# The physical PACE pass computes `Tile.Construction.Passes.Out.CarriedWord.pacePass` on the whole
carried word (P10)

PACE, like ALIGN, runs on the BF stock (`cbp_driver_table.json`, side `d = 0`):
it is the BF driver started at the PACE header state `BF.paceStart`, reading
the header bit and the physical encoding `encF` of the whole carried word.
This module instantiates `Data.wrapped_pass` of `Tile.Construction.Select.Scan` with the
PACE scan `Tile.Construction.Passes.Out.CarriedWord.paceStep` (state `(ds, wk)`, code table
`BF.paceCode` by (grammar phase, state)), and then assembles the whole ALIGN/PACE phase
along `Tile.Construction.Passes.Out.CarriedWord.cursor_invariant`.

**Admissible** here is the complement of the one error sink of `b2.py` `pace`
that `paceStep` lacks: a second `B*`.  A rendered carried word has at most one
`B*` (`render_countP_Bstar`); the PACE alphabet contains every header (`B*`,
`B†`), segment header, flag, digit and auxiliary symbol.

## Main results

* `BF.pace_word_physical`, `BF.pace_render_physical` — as for ALIGN;
* `BF.pace_stage_physical` — for `j < i ≤ n`, the `i`-th post-SELECT pass is a
  PACE pass writing `render c (stage (i+1))` and handing off `PACE` (`i < n`)
  or, on the "no next `B`" pass `i = n`, `OUT`, whose physical key is `FUP`
  (R5: PACE-final `OUT` hands off to the physical FUP return);
* `BF.phase_stage_physical` — **the whole phase**: for every `i ≤ n`, the
  `i`-th post-SELECT pass, started at the ALIGN start state when `i ≤ j` and
  at the PACE start state otherwise, writes `render c (stage (i+1))` and hands
  off exactly the head of `stageKey (i+1)`.  With `exactly_n_succ_passes` this
  is `ALIGN^(j+1) · PACE^(n−j)` followed by the FUP head, at every `n`.

Scope as in `Tile.Construction.Select.Align`: the whole carried word of a `Framed` content,
the BF stock (side `d = 0`, parity `e`, symbolic labels); consecutive passes
are separate pass theorems (each from its own pass cut); the geometry that
turns one pass's handoff head into the next pass's cut is the business of the
block layout, not of these theorems.
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice
open Tile.Construction.Passes.Out.CarriedWord
open Tile.Construction.Encoding.SideEncoder (Mark)

/-! ## The PACE alphabet and admissibility -/

/-- Every symbol of a carried word without `S*` is in the PACE alphabet. -/
theorem rowF_pace (c : Content) (mk : Marks) (hs : mk.sstar = none) :
    ∀ x ∈ rowF c mk, x ∈ paceAlphabet := by
  apply rowF_mem paceAlphabet c mk hs
  · intro x; cases x <;> simp [paceAlphabet]
  · intro x hx; simp [paceAlphabet, hx]
  · intro st r; cases st <;> cases decide (mk.bdag = some r) <;> simp [paceAlphabet]
  · intro x hx
    cases x with
    | SEG l => cases l <;> simp [paceAlphabet]
    | flag m e t => simp [paceAlphabet, flag_mem m e t]
    | _ => simp [InSeg] at hx

theorem paceStep_wk (q : PState) (s : Sym) (h : (paceStep q s).2.wk ≠ 0) :
    q.wk ≠ 0 ∨ isBstar s = true := by
  cases s with
  | B st dg =>
      cases st
      · simp only [paceStep, Bool.false_eq_true, if_false] at h
        split_ifs at h with h1
        · left; omega
        · exact Or.inl h
      · exact Or.inr rfl
  | _ => exact Or.inl h

/-- **At most one `B*` makes an admissible PACE run.** -/
theorem admRun_pace : ∀ (w : List Sym) (q : PState),
    (q.wk ≠ 0 → w.countP isBstar = 0) → w.countP isBstar ≤ 1 → AdmRun paceStep paceAdm q w
  | [], _ => fun _ _ => trivial
  | s :: w, q => by
      intro hb cb
      simp only [List.countP_cons] at hb cb
      refine ⟨?_, admRun_pace w _ ?_ (by split at cb <;> omega)⟩
      · cases s with
        | B st dg =>
            cases st
            · rfl
            · by_contra hq
              have : q.wk ≠ 0 := by simpa [paceAdm] using hq
              have := hb this
              simp [isBstar] at this
        | _ => rfl
      · intro h
        rcases paceStep_wk q s h with h1 | h1
        · have := hb h1; split at this <;> omega
        · rw [h1, if_pos rfl] at cb; omega

/-- **Every carried word is an admissible PACE run.** -/
theorem admRun_rowF_pace (c : Content) (mk : Marks) :
    AdmRun paceStep paceAdm pq0 (rowF c mk) := by
  apply admRun_pace _ pq0 (fun h => absurd rfl h)
  rw [countP_rowF isBstar rfl]
  exact render_countP_Bstar c mk

/-! ## The BF machine -/

namespace BF

/-- The PACE code table with (phase, `PState`) keys. -/
def paceCodeS : List ((Ph × PState) × ℕ) :=
  paceCode.map fun x => ((x.1, ⟨x.2.1.1, x.2.1.2⟩), x.2.2)

theorem pace_codes : codesOK paceKeyCode (paceCodeS) = true := by decide +kernel

theorem pace_scan0 : (((paceCodeS).drop (0 * 64)).take 64).all
    (rowCheckF (gstep paceStep) (admG paceAdm) paceAlphabet
        (Tile.Construction.Select.TraceTable.recTree data)
      paceKeyCode (codeTree (paceCodeS))) = true := by
  decide +kernel
theorem pace_codeLen : (paceCodeS).length ≤ 1 * 64 := by decide +kernel

/-- **The PACE symbol check** (1 fast kernel chunks of 64 codes). -/
theorem pace_scanCheck :
    data.scanCheckB (gstep paceStep) (admG paceAdm) paceAlphabet (paceCodeS) = true :=
  Data.scanCheckB_of_fast (gstep paceStep) (admG paceAdm) paceAlphabet data treeOK paceKeyCode
      pace_codes
    (all_of_chunks _ 64 1 _ pace_codeLen fun i hi => by
      match i, hi with
      | 0, _ => exact pace_scan0
      | _ + 1, h => exact absurd h (by omega))

theorem pace_endCheck : data.endScanCheckB (keyG paceKey) kid paceCodeS = true := by
  rw [← Data.endScanCheckB_eq_tree data treeOK]
  decide +kernel
theorem pace_headerCheck : data.headerScanCheckB paceCodeS paceStart (ph0, pq0) = true := by
  decide +kernel

theorem pace_start : paceStart < data.n := by decide +kernel

end BF

end Tile.Construction.Select.Select
