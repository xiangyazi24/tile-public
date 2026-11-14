/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.OutPrefixEffectBF
public import Tile.Section4.Round3.R5StarOutgoingSource
public import Tile.Section4.Round3.R5SelectSiteIndex
import all Tile.Section4.Round3.PassDriverBF0oGenerated
import all Tile.Section4.Round3.PassDriverBF1eGenerated
import all Tile.Section4.Round3.PassDriverBF1oGenerated
import all Tile.Section4.Round3.PassDriverBF2eGenerated
import all Tile.Section4.Round3.PassDriverBF2oGenerated
import all Tile.Section4.Round3.PassDriverBF3eGenerated
import all Tile.Section4.Round3.PassDriverBF3oGenerated
import all Tile.Section4.Round3.PassDriverBFGenerated
import all Tile.Section4.Round3.PassDriverFUPPieceGenerated
import all Tile.Section4.Round3.PassDriverRaceGenerated
import all Tile.Section4.Round3.PassDriverReturnGenerated
import all Tile.Section4.Round3.PassDriverTDNKGenerated
import all Tile.Section4.Round3.PassDriverTDNPieceGenerated
import all Tile.Section4.Round3.Q6serGenEven.Templates
import all Tile.Section4.Round3.SeedColumnsTdnGenerated
import all Tile.Section4.U4.FamilyOriginEProbeData
import all Tile.Section4.U4.FupSpellingData
import all Tile.Section4.U4.Q6EvenLabelData

@[expose] public section


/-! # W2: the word of every installed OUT exit (transport §1.2, OutPathSemantic)

`docs/r5-transport-proof.md` §1.2. Let `w = true :: bits (render c mk)` with `Framed c`,
`mk.sstar = none`, `mk.bdag = some a`, `1 ≤ a ≤ c.n`. For the installed OUT table
`cbpData side odd` and its exit record `R5StarOutgoingSource.OutExit` (an arbitrary installed
option path from `H.out = 1` over all columns but the last, then an installed row reading the
last bit and reaching key `3`):

* `outExit_output` (W2-out): every exit writes `true :: bits (render c (outMarks side c a))`;
* `outExit_halt` (W2-halt): if the LIVE segment `c.tab a (outSide side (digVal c.dig))` has no
  mark `≠ n`, there is no exit;
* `outExit_live` (W2-live): if it has one, an exit exists.

Route: `OutPrefixEffectBF` (the eight installed OUT tables, deterministic on the active
closure of `H.out`) identifies every exit with the deterministic table scan (`exit_scan`); the
algebraic `BFOutTable.out_table` computes that scan as `outPass side`; `CarriedWord.out_pass`
evaluates `outPass` on the stage word. The source data `cbpData side odd` and the certified
table share their machine (`outTable_machine`; the odd elbow changes only station shapes).

**Change against the paper's Lean map (reported).** The paper's `out_body_split`
(output-tracking analogue of `R5StarSelectExitTake.body_split`) is not needed: the OUT tables
are deterministic on the reachable active states, so no per-symbol split of the option path is
required; the exit is the deterministic scan as a whole (`exit_scan`). The output is stated as
the `bterm`/`outExtra` piece output `exit.trace.writtenPrefix ++ [exit.trace.row.bp]`
(`SourcePiece.output`), which is what the paper's `exit.output` denotes. -/
set_option autoImplicit false

namespace Tile.Section4.Round3.R5StarOutWord

open Tile.Section4.Round3.PassDriverSelect
open Tile.Section4.Round3.CarriedWord
open Tile.Section4.Round3.OutPrefixEffect
open Tile.Section4.Round3.SelectPrefixEffect (OutputPath)
open Tile.Section4.Round3.R5StarOutgoingSource (cbpData OutExit WordVersion SourcePiece)
open Tile.Section4.Round3.R5SelectSiteIndex (bits)
open Tile.Section4.Paper.SideEncoder (Mark)

/-! ## 1. The certified OUT table of each side and parity -/

/-- The certified OUT table of `cbpData side odd`. -/
def outTable : Fin 4 → Bool → BFOutTable
  | 0, false => BF.outTable
  | 0, true => BF0o.outTable
  | 1, false => BF1e.outTable
  | 1, true => BF1o.outTable
  | 2, false => BF2e.outTable
  | 2, true => BF2o.outTable
  | 3, false => BF3e.outTable
  | 3, true => BF3o.outTable

theorem outTable_fact (side : Fin 4) (odd : Bool) : OutPrefixEffectFact (outTable side odd) := by
  fin_cases side <;> cases odd
  exacts [OutPrefixEffectBF.fact_0e, OutPrefixEffectBF.fact_0o, OutPrefixEffectBF.fact_1e,
    OutPrefixEffectBF.fact_1o, OutPrefixEffectBF.fact_2e, OutPrefixEffectBF.fact_2o,
    OutPrefixEffectBF.fact_3e, OutPrefixEffectBF.fact_3o]

theorem outTable_side (side : Fin 4) (odd : Bool) : (outTable side odd).side = side := by
  fin_cases side <;> cases odd <;> rfl

theorem outTable_start (side : Fin 4) (odd : Bool) : (outTable side odd).outStart = 1 := by
  fin_cases side <;> cases odd <;> rfl

theorem outTable_key (side : Fin 4) (odd : Bool) : (outTable side odd).keyBterm = 3 := by
  fin_cases side <;> cases odd <;> rfl

theorem outTable_machine (side : Fin 4) (odd : Bool) :
    SameMachine (cbpData side odd) (outTable side odd).base.data := by
  fin_cases side <;> cases odd <;> exact ⟨rfl, rfl, rfl⟩

/-! ## 2. Paths with a last bit -/

theorem outputPath_snoc_inv {D : Data} :
    ∀ (l : List Bool) (b : Bool) {s t : Nat} {out : List Bool},
      OutputPath D s (l ++ [b]) out t →
        ∃ out' u, ∃ r : Row, OutputPath D s l out' u ∧ r ∈ D.rows ∧ r.s = u ∧ r.b = b ∧
          out = out' ++ [r.bp] ∧ r.t = t
  | [], b, s, t, out, p => by
    cases p with
    | cons _ _ _ out' _ r hr hs hb _ h =>
      cases h
      exact ⟨[], s, r, .nil s, hr, hs, hb, rfl, rfl⟩
  | x :: l, b, s, t, out, p => by
    cases p with
    | cons _ _ _ out1 _ r hr hs hb hk h =>
      obtain ⟨out', u, r', hp, hr', hs', hb', ho, ht⟩ := outputPath_snoc_inv l b h
      exact ⟨r.bp :: out', u, r', .cons s x l out' u r hr hs hb hk hp, hr', hs', hb',
        by rw [ho]; rfl, ht⟩

theorem split_last (W : List Bool) (col : Nat) (h : col + 1 = W.length) :
    W = W.take col ++ [W[col]'(by omega)] := by
  conv_lhs => rw [← List.take_append_drop col W]
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]

/-! ## 3. Every exit is the deterministic scan -/

/-- **Every installed OUT exit is the deterministic table scan** of its whole word, provided
the scan stays active along the word: final row target and written bits. -/
theorem exit_scan {side : Fin 4} {odd : Bool} {w : WordVersion} (exit : OutExit w side odd)
    (hact : ActiveRun (outTable side odd).base.data 1 w.bits) :
    (outTable side odd).base.data.tableScan 1 (lift w.bits) =
      (exit.trace.row.t, exit.trace.writtenPrefix ++ [exit.trace.row.bp]) := by
  set B := outTable side odd
  have M := outTable_machine side odd
  have hps := (outTable_fact side odd).path_scan
  have hrd := (outTable_fact side odd).row_det
  rw [outTable_start] at hps hrd
  have hcol : exit.column.val + 1 = w.bits.length := exit.final
  have hW := split_last w.bits exit.column.val hcol
  have p := M.outputPath exit.trace.path
  have hscan := hps _ _ _ p
  rw [hW, activeRun_append, hscan] at hact
  have hk : 4 ≤ B.base.data.keyOf exit.trace.state := hact.2.1
  have hr : exit.trace.row ∈ B.base.data.rows := M.rows_eq ▸ exit.trace.row_mem
  have hrow := hrd _ _ _ p hk _ hr exit.trace.source_eq
  have hread : exit.trace.row.b = w.bits[exit.column.val]'exit.column.isLt := exit.trace.read_eq
  have hl : lift w.bits = lift (w.bits.take exit.column.val) ++
      lift [w.bits[exit.column.val]'exit.column.isLt] := by
    rw [← lift_append]; exact congrArg lift hW
  have hrow' : B.base.data.pick exit.trace.state (w.bits[exit.column.val]'exit.column.isLt) false =
      (exit.trace.row.bp, exit.trace.row.t) := by
    rw [← hread]; exact hrow.symm
  rw [hl, Data.tableScan_append, hscan]
  simp only [lift_cons, lift_nil, Data.tableScan, hrow']

/-- The deterministic scan of a carried word is active from `H.out`. -/
theorem word_active (side : Fin 4) (odd : Bool) (c : Content) (hc : Framed c) (mk : Marks)
    (hs : mk.sstar = none) :
    ActiveRun (outTable side odd).base.data 1 (true :: bits (render c mk)) := by
  have h := (outTable_fact side odd).word_active c hc mk hs
  rw [outTable_start] at h
  exact h

/-- The deterministic scan of a carried word: `outPass side` and its key. -/
theorem word_table (side : Fin 4) (odd : Bool) (c : Content) (hc : Framed c) (mk : Marks)
    (hs : mk.sstar = none) :
    ((outTable side odd).base.data.tableScan 1 (lift (true :: bits (render c mk)))).2 =
        true :: (outPass side (render c mk)).1.flatMap encF ∧
      (outTable side odd).base.data.keyOK (kidOut 3) (outPass side (render c mk)).2
        ((outTable side odd).base.data.keyOf
          ((outTable side odd).base.data.tableScan 1 (lift (true :: bits (render c mk)))).1) =
        true := by
  obtain ⟨hw, hk⟩ := (outTable side odd).out_table c hc mk hs
  rw [outTable_start, outTable_side, bitsF_eq_lift] at hw
  rw [outTable_start, outTable_side, outTable_key, bitsF_eq_lift] at hk
  rw [← Data.tableScan_fst] at hk
  exact ⟨hw, hk⟩

/-! ## 4. W2 -/

/-- **W2-out.** Every installed OUT exit on the stage word writes the header bit and
`render c (outMarks side c a)`: `LIVE` on segment `outSide side (digVal c.dig)` of record
`a`, no other mark. -/
theorem outExit_output {side : Fin 4} {odd : Bool} (w : WordVersion) (c : Content) (mk : Marks)
    (a : ℕ) (hw : w.bits = true :: bits (render c mk)) (hc : Framed c) (hs : mk.sstar = none)
    (hdag : mk.bdag = some a) (h1 : 1 ≤ a) (han : a ≤ c.n) (exit : OutExit w side odd) :
    exit.trace.writtenPrefix ++ [exit.trace.row.bp] = true :: bits (render c (outMarks side c a)) := by
  have hact := word_active side odd c hc mk hs
  rw [← hw] at hact
  have he := exit_scan exit hact
  have ht := (word_table side odd c hc mk hs).1
  rw [← hw, he, out_pass c side mk a h1 han hdag] at ht
  exact ht

/-- W2-out for the `bterm` piece (`SourcePiece.output`). -/
theorem bterm_output {side : Fin 4} {odd : Bool} (w : WordVersion) (c : Content) (mk : Marks)
    (a : ℕ) (hw : w.bits = true :: bits (render c mk)) (hc : Framed c) (hs : mk.sstar = none)
    (hdag : mk.bdag = some a) (h1 : 1 ≤ a) (han : a ≤ c.n) (exit : OutExit w side odd) :
    (SourcePiece.bterm w side odd exit).output = true :: bits (render c (outMarks side c a)) :=
  outExit_output w c mk a hw hc hs hdag h1 han exit

/-- W2-out for the `outExtra` piece (`SourcePiece.output`). -/
theorem outExtra_output {side : Fin 4} {odd : Bool} (w : WordVersion) (c : Content) (mk : Marks)
    (a : ℕ) (hw : w.bits = true :: bits (render c mk)) (hc : Framed c) (hs : mk.sstar = none)
    (hdag : mk.bdag = some a) (h1 : 1 ≤ a) (han : a ≤ c.n) (exit : OutExit w side odd) :
    (SourcePiece.outExtra w side odd exit).output = true :: bits (render c (outMarks side c a)) :=
  outExit_output w c mk a hw hc hs hdag h1 han exit

/-- **W2-halt.** On a binderless LIVE segment no installed OUT exit exists: `outPass`
exposes `HALT`, whose table state is not a live key, while an exit reaches key `3`. -/
theorem outExit_halt {side : Fin 4} {odd : Bool} (w : WordVersion) (c : Content) (mk : Marks)
    (a : ℕ) (hw : w.bits = true :: bits (render c mk)) (hc : Framed c) (hs : mk.sstar = none)
    (hdag : mk.bdag = some a) (h1 : 1 ≤ a) (han : a ≤ c.n)
    (hseg : (c.tab a (outSide side (digVal c.dig))).any (fun x => decide (x ≠ Mark.n)) = false) :
    IsEmpty (OutExit w side odd) := by
  refine ⟨fun exit => ?_⟩
  have hact := word_active side odd c hc mk hs
  rw [← hw] at hact
  have he := exit_scan exit hact
  have hk := (word_table side odd c hc mk hs).2
  rw [← hw, he, out_pass c side mk a h1 han hdag, hseg] at hk
  have hlive : (cbpData side odd).keyOf exit.trace.row.t = 3 := exit.live
  rw [(outTable_machine side odd).keyOf_eq] at hlive
  have hmem : 3 ∈ (outTable side odd).base.data.liveKeys := by
    have := (outTable side odd).live
    rwa [outTable_key] at this
  simp [Data.keyOK, kidOut, hlive, hmem] at hk

/-- **W2-live.** On a LIVE segment with a mark `≠ n` an installed OUT exit exists: the
deterministic scan is an installed option path and reaches the `bterm` key `3`. -/
theorem outExit_live {side : Fin 4} {odd : Bool} (w : WordVersion) (c : Content) (mk : Marks)
    (a : ℕ) (hw : w.bits = true :: bits (render c mk)) (hc : Framed c) (hs : mk.sstar = none)
    (hdag : mk.bdag = some a) (h1 : 1 ≤ a) (han : a ≤ c.n)
    (hseg : (c.tab a (outSide side (digVal c.dig))).any (fun x => decide (x ≠ Mark.n)) = true) :
    Nonempty (OutExit w side odd) := by
  set B := outTable side odd
  have M := outTable_machine side odd
  have hact := word_active side odd c hc mk hs
  rw [← hw] at hact
  have hpa := (outTable_fact side odd).path_of_active
  rw [outTable_start] at hpa
  have p := M.symm.outputPath (hpa _ hact)
  have hk := (word_table side odd c hc mk hs).2
  rw [← hw, out_pass c side mk a h1 han hdag, hseg] at hk
  simp only [if_true, Data.keyOK, kidOut, beq_iff_eq] at hk
  have hlen : 0 < w.bits.length := by rw [hw]; exact Nat.succ_pos _
  have hcol : w.bits.length - 1 + 1 = w.bits.length := by omega
  have hW := split_last w.bits (w.bits.length - 1) hcol
  set X := (outTable side odd).base.data.tableScan 1 (lift w.bits) with hX
  have p2 : OutputPath (cbpData side odd) 1
      (w.bits.take (w.bits.length - 1) ++ [w.bits[w.bits.length - 1]'(by omega)]) X.2 X.1 := by
    rw [← hW]; exact p
  obtain ⟨out', u, r, hp, hr, hrs, hrb, -, hrt⟩ := outputPath_snoc_inv _ _ p2
  refine ⟨⟨⟨w.bits.length - 1, by omega⟩, hcol, ⟨out', u, hp, r, hr, hrs, hrb⟩, ?_⟩⟩
  show (cbpData side odd).keyOf r.t = 3
  rw [M.keyOf_eq, hrt]
  exact hk

end Tile.Section4.Round3.R5StarOutWord

#print axioms Tile.Section4.Round3.R5StarOutWord.outTable_fact
#print axioms Tile.Section4.Round3.R5StarOutWord.outTable_machine
#print axioms Tile.Section4.Round3.R5StarOutWord.outputPath_snoc_inv
#print axioms Tile.Section4.Round3.R5StarOutWord.exit_scan
#print axioms Tile.Section4.Round3.R5StarOutWord.word_active
#print axioms Tile.Section4.Round3.R5StarOutWord.word_table
#print axioms Tile.Section4.Round3.R5StarOutWord.outExit_output
#print axioms Tile.Section4.Round3.R5StarOutWord.bterm_output
#print axioms Tile.Section4.Round3.R5StarOutWord.outExtra_output
#print axioms Tile.Section4.Round3.R5StarOutWord.outExit_halt
#print axioms Tile.Section4.Round3.R5StarOutWord.outExit_live
