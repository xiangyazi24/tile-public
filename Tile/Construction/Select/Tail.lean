/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.SourceSelection
import Tile.Construction.Select.PrefixStations
import Tile.Construction.Return.Take

/-!
# The column traces of the SELECT continuation (transport proof §2.4, `deliveryMoves` item 1)

The delivery list continues the decoded neighbour's SELECT after its actual TAKE: the rest of
the TAKE station, then one station per later column, then the exit's extra and keyed return
(`docs/r5-transport-proof.md` §2.4, item 1).  The later stations need column traces of the same
word that continue the TAKE's own trace and end at the source selection's exit.  This module
constructs them from the exit's option path and proves the station seams:

* `colTrace exit c`: for every column of an exit's word, a column trace whose written prefix
  is the exit output's prefix and whose written bit is the output's bit `c` (split of the exit
  path; the last column is the exit's own trace);
* `station_next` (the `cbpNext` data): a keyed column trace agreeing with the exit output is
  continued by `colTrace (c+1)` (same control, written prefix extended), by
  `Tile.Construction.Return.Take.outputPath_unique`; `station_last_row`: at the last column its row
  is the exit row; `colTrace_succ`, `colTrace_last_row` are the instances for `colTrace` itself;
* `take_next`, `take_last_row`: the same seams for the actual TAKE trace of a
  `SourceSelection` (its output is a prefix of the exit output).
-/

set_option autoImplicit false

namespace Tile.Construction.Select.Tail

open Tile.ATAM Tile.Geometry Tile.Simulation
open Tile.Construction.Tower.History Tile.Construction.Prefix.Source
open Tile.Construction.Passes.Cbp.Adm0
open Tile.Construction.Select.PrefixEffect (OutputPath)
open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn WordVersion)
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

noncomputable section

section Generic

variable {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}

theorem output_eq (exit : CbpExit word side odd start) :
    exit.output = exit.trace.writtenPrefix ++ [exit.trace.row.bp] := rfl

theorem prefix_length (exit : CbpExit word side odd start) :
    exit.trace.writtenPrefix.length = word.bits.length - 1 := by
  rw [exit.trace.path.length, List.length_take]
  have := exit.final
  omega

theorem output_length (exit : CbpExit word side odd start) :
    exit.output.length = word.bits.length := by
  rw [output_eq, List.length_append, prefix_length]
  have := exit.final
  simp only [List.length_singleton]
  omega

theorem take_split (W : List Bool) (c m : Nat) (hc : c < m) (hm : m ≤ W.length) :
    W.take m = W.take c ++ (W[c]'(by omega) :: (W.drop (c + 1)).take (m - c - 1)) := by
  have h1 : m = c + (m - c) := by omega
  have h2 : m - c = (m - c - 1) + 1 := by omega
  conv_lhs => rw [h1, List.take_add, List.drop_eq_getElem_cons (by omega), h2, List.take_succ_cons]

theorem col_exists (exit : CbpExit word side odd start) (c : Nat) (hc : c < word.bits.length) :
    ∃ tr : CbpColumn side odd start word.bits ⟨c, hc⟩,
      tr.writtenPrefix = exit.output.take c ∧
      tr.row.bp = exit.output[c]'(by rw [output_length]; exact hc) ∧
      (c + 1 < word.bits.length → 4 ≤ (cbpData side odd).keyOf tr.state) := by
  have hfin := exit.final
  by_cases hlast : c + 1 < word.bits.length
  · have hP := exit.trace.path
    rw [take_split word.bits c exit.column.val (by omega) (by omega)] at hP
    obtain ⟨o₁, o₂, u, ho, P₁, P₂⟩ := Tile.Construction.Select.PrefixStations.outputPath_split _ _
        hP
    cases P₂ with
    | cons _ _ _ out _ r hr hs hb hk _ =>
      have hlen : o₁.length = c := by
        rw [P₁.length, List.length_take]; omega
      refine ⟨⟨o₁, u, P₁, r, hr, hs, hb⟩, ?_, ?_, fun _ => hk⟩
      · show o₁ = (exit.trace.writtenPrefix ++ [exit.trace.row.bp]).take c
        rw [ho, List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le
          (by omega)]
      · show r.bp = (exit.trace.writtenPrefix ++ [exit.trace.row.bp])[c]'_
        simp only [ho, List.append_assoc]
        rw [List.getElem_append_right (by omega)]
        simp [hlen]
  · have hcol : (⟨c, hc⟩ : Fin word.bits.length) = exit.column := Fin.ext (by simp only; omega)
    rw [hcol]
    refine ⟨exit.trace, ?_, ?_, fun h => absurd h hlast⟩
    · rw [output_eq, List.take_append_of_le_length (by rw [prefix_length]; omega),
        List.take_of_length_le (by rw [prefix_length]; omega)]
    · simp only [output_eq]
      rw [List.getElem_append_right (by rw [prefix_length]; omega)]
      simp [prefix_length]

/-- **The column trace of column `c` of an exit's word.** -/
def colTrace (exit : CbpExit word side odd start) (c : Nat) (hc : c < word.bits.length) :
    CbpColumn side odd start word.bits ⟨c, hc⟩ :=
  Classical.choose (col_exists exit c hc)

theorem colTrace_prefix (exit : CbpExit word side odd start) (c : Nat) (hc : c < word.bits.length) :
    (colTrace exit c hc).writtenPrefix = exit.output.take c :=
  (Classical.choose_spec (col_exists exit c hc)).1

theorem colTrace_bp (exit : CbpExit word side odd start) (c : Nat) (hc : c < word.bits.length) :
    (colTrace exit c hc).row.bp = exit.output[c]'(by rw [output_length]; exact hc) :=
  (Classical.choose_spec (col_exists exit c hc)).2.1

theorem colTrace_keyed (exit : CbpExit word side odd start) (c : Nat)
    (hc : c + 1 < word.bits.length) :
    4 ≤ (cbpData side odd).keyOf (colTrace exit c (by omega)).state :=
  (Classical.choose_spec (col_exists exit c (by omega))).2.2 hc

variable (hW : (cbpData side odd).WF)
include hW

/-- **Station seam**: a keyed column trace at `c` agreeing with the exit output is continued
by the column trace of `c + 1`. -/
theorem station_next (exit : CbpExit word side odd start) {c : Nat} {hc : c < word.bits.length}
    (tr : CbpColumn side odd start word.bits ⟨c, hc⟩)
    (hk : 4 ≤ (cbpData side odd).keyOf tr.state)
    (hpre : tr.writtenPrefix ++ [tr.row.bp] = exit.output.take (c + 1))
    (hc' : c + 1 < word.bits.length) :
    (colTrace exit (c + 1) hc').state = tr.row.t ∧
      (colTrace exit (c + 1) hc').writtenPrefix = tr.writtenPrefix ++ [tr.row.bp] := by
  have hP : OutputPath (cbpData side odd) start (word.bits.take c ++ [word.bits[c]'hc])
      (tr.writtenPrefix ++ [tr.row.bp]) tr.row.t :=
    tr.path.append (.cons tr.state _ [] [] tr.row.t tr.row tr.row_mem tr.source_eq tr.read_eq hk
      (.nil _))
  rw [← List.take_succ_eq_append_getElem hc] at hP
  have hQ := (colTrace exit (c + 1) hc').path
  have hpre' : (colTrace exit (c + 1) hc').writtenPrefix = tr.writtenPrefix ++ [tr.row.bp] := by
    rw [colTrace_prefix, hpre]
  refine ⟨?_, hpre'⟩
  exact (Tile.Construction.Return.Take.outputPath_unique hW hP hQ hpre'.symm).symm

/-- At the last column a trace agreeing with the exit output has the exit row. -/
theorem station_last_row (exit : CbpExit word side odd start) {c : Nat} {hc : c < word.bits.length}
    (tr : CbpColumn side odd start word.bits ⟨c, hc⟩)
    (hpre : tr.writtenPrefix = exit.output.take c)
    (hbp : tr.row.bp = exit.output[c]'(by rw [output_length]; exact hc))
    (hlast : c + 1 = word.bits.length) : tr.row = exit.trace.row := by
  have hcol : exit.column.val = c := by have := exit.final; omega
  have hQ := exit.trace.path
  rw [hcol] at hQ
  have hwp : exit.trace.writtenPrefix = exit.output.take c := by
    rw [output_eq, List.take_append_of_le_length (by rw [prefix_length]; omega),
      List.take_of_length_le (by rw [prefix_length]; omega)]
  have hst : tr.state = exit.trace.state :=
    Tile.Construction.Return.Take.outputPath_unique hW tr.path hQ (hpre.trans hwp.symm)
  have hb : exit.trace.row.bp = exit.output[c]'(by rw [output_length]; exact hc) := by
    simp only [output_eq]
    rw [List.getElem_append_right (by rw [prefix_length]; omega)]
    simp [prefix_length]
  refine (Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop exit.trace.row
      tr.row
    exit.trace.row_mem tr.row_mem ?_ ?_ (hbp.trans hb.symm))
  · rw [tr.source_eq, exit.trace.source_eq, hst]
  · rw [tr.read_eq, exit.trace.read_eq]
    simp only [hcol]

theorem colTrace_succ (exit : CbpExit word side odd start) (c : Nat)
    (hc : c + 1 < word.bits.length) :
    (colTrace exit (c + 1) hc).state = (colTrace exit c (by omega)).row.t ∧
      (colTrace exit (c + 1) hc).writtenPrefix =
        (colTrace exit c (by omega)).writtenPrefix ++ [(colTrace exit c (by omega)).row.bp] := by
  apply station_next hW exit _ (colTrace_keyed exit c hc)
  rw [colTrace_prefix, colTrace_bp, ← List.take_succ_eq_append_getElem]

theorem colTrace_last_row (exit : CbpExit word side odd start) (c : Nat)
    (hc : c + 1 = word.bits.length) :
    (colTrace exit c (by omega)).row = exit.trace.row :=
  station_last_row hW exit _ (colTrace_prefix exit c _) (colTrace_bp exit c _) hc

end Generic

/-! ## The TAKE of a source selection -/

section Selection

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

theorem sel_wf (sel : SourceSelection cert x u) :
    (cbpData sel.role.side sel.role.odd).WF := by
  rw [sel.even]
  exact Tile.Construction.Select.ExitTake.evenData_wf sel.role.side

theorem take_keyed (sel : SourceSelection cert x u) :
    4 ≤ (cbpData sel.role.side sel.role.odd).keyOf sel.role.trace.state := by
  rw [← sel.role.trace.source_eq]
  exact Tile.Construction.Invariant.StationTake.take_source_keyed sel.role.side sel.role.odd _ _ _ _
      sel.is_take.2

theorem take_prefix (sel : SourceSelection cert x u) :
    sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] =
      sel.exit.output.take (sel.role.column.val + 1) := by
  obtain ⟨tl, htl⟩ := sel.exit_prefix
  have hlen : (sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp]).length =
      sel.role.column.val + 1 := by
    rw [List.length_append, sel.role.trace.path.length, List.length_take]
    simp only [List.length_singleton]
    have := sel.role.column.isLt
    omega
  rw [← htl, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- **The TAKE is continued** by the column trace of the next column. -/
theorem take_next (sel : SourceSelection cert x u)
    (hc : sel.role.column.val + 1 < sel.role.word.bits.length) :
    (colTrace sel.exit (sel.role.column.val + 1) hc).state = sel.role.trace.row.t ∧
      (colTrace sel.exit (sel.role.column.val + 1) hc).writtenPrefix =
        sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] :=
  station_next (sel_wf sel) sel.exit sel.role.trace (take_keyed sel) (take_prefix sel) hc

/-- A TAKE at the last column has the exit row. -/
theorem take_last_row (sel : SourceSelection cert x u)
    (hc : sel.role.column.val + 1 = sel.role.word.bits.length) :
    sel.role.trace.row = sel.exit.trace.row := by
  have hp := take_prefix sel
  have hlen : sel.role.trace.writtenPrefix.length = sel.role.column.val := by
    rw [sel.role.trace.path.length, List.length_take]; have := sel.role.column.isLt; omega
  apply station_last_row (sel_wf sel) sel.exit sel.role.trace
  · have := congrArg (List.take sel.role.column.val) hp
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.take_take, Nat.min_eq_left (by omega)] at this
    exact this
  · have hidx : sel.role.trace.row.bp =
        (sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp])[sel.role.column.val]'(by
          simp [hlen]) := by
      rw [List.getElem_append_right (by omega)]; simp [hlen]
    rw [hidx]
    simp only [hp, List.getElem_take]
  · exact hc

end Selection

end

end Tile.Construction.Select.Tail

#print axioms Tile.Construction.Select.Tail.col_exists
#print axioms Tile.Construction.Select.Tail.colTrace
#print axioms Tile.Construction.Select.Tail.station_next
#print axioms Tile.Construction.Select.Tail.station_last_row
#print axioms Tile.Construction.Select.Tail.colTrace_succ
#print axioms Tile.Construction.Select.Tail.colTrace_last_row
#print axioms Tile.Construction.Select.Tail.take_next
#print axioms Tile.Construction.Select.Tail.take_last_row
