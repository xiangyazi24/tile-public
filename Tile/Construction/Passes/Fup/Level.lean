/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Passes.Cbp.Level
import all Tile.Construction.Select.BF0oGenerated
import all Tile.Construction.Select.BF1eGenerated
import all Tile.Construction.Select.BF1oGenerated
import all Tile.Construction.Select.BF2eGenerated
import all Tile.Construction.Select.BF2oGenerated
import all Tile.Construction.Select.BF3eGenerated
import all Tile.Construction.Select.BF3oGenerated
import all Tile.Construction.Select.Generated
import all Tile.Construction.Passes.Fup.PieceGenerated
import all Tile.Construction.Race.Generated
import all Tile.Construction.Return.Generated
import all Tile.Construction.Passes.Tdn.TDNKCellsGenerated
import all Tile.Construction.Passes.Tdn.KCells
import Tile.Checker.FiniteSeedCertificate
import all Tile.Construction.Prefix.ReaderEvenTemplates
import all Tile.Construction.Seed.ColumnsTdnGenerated
import all Tile.Construction.Family.OriginEProbeData
import all Tile.Construction.Prefix.EvenLabelData

@[expose] public section


/-!
# The FUP passes as grid levels (colored one-step proof §4.6, FUP part)

FUP pass `j` at parity `p` of a word of length `L` is, in its own frame, the level
`fupLevel j p` of `Tile.Construction.Passes.Cbp.GridNodup`:

* station of column `a`: the cells of `Tile.Construction.Passes.Fup.Tables.stationTable j p b` (read
  bit `b`; `stationOrigin` of the FUP driver puts column `a` at `(32 a, 0, 0)`);
* last column: the return prefix `prefixTable j p` and the east segment `segTable j p true`;
* not-last columns: the west segment `segTable j p false`;
* first column: the head `headTable j p`.

`fupLevel_ok`: all checks of one pass.  `fup_fup_ok`: pass `j` and pass `j + 1` (opposite
parity, offset `(0,17,7)`, same read word) pass the pair checks (the template comparison of
`Tile.Construction.Passes.Fup.Seam.seam_apart`, here for the source tables).  `cbp_fup_ok`: the last
CBP phase and the first FUP pass (offset `(0,17,0)`) under written-bit = read-bit coupling (the §5.3
boundary slice).
-/

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Level

open Tile.ATAM Tile.Geometry
open Tile.Construction.Passes.Cbp.GridNodup
open Tile.Construction.Passes.Cbp.Level (toPt cbpLevel writeRead)

/-- The cells of a FUP entry table. -/
def entryPts (t : List Tile.Construction.Passes.Fup.PieceGenerated.Entry) : List Pt :=
  t.map fun e => toPt (Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry e).1

/-- The bits of a FUP column: its read bit. -/
def fupDom : List Bits := [(false, false, 0), (true, false, 0)]

/-- **FUP pass `j` at parity `p` as a level.** -/
def fupLevel (j : Fin 9) (p : Bool) : LevelData where
  dom := fupDom
  S := fun d => entryPts (Tile.Construction.Passes.Fup.Tables.stationTable j p d.1)
  Lst := entryPts (Tile.Construction.Passes.Fup.RouteTables.prefixTable j p) ++
    entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable j p true)
  NL := entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable j p false)
  Fst := entryPts (Tile.Construction.Passes.Fup.RouteTables.headTable j p)

/-- The column coupling of two passes: the same read bit. -/
def readRead (d d' : Bits) : Bool := d.1 == d'.1

/-! ## Passes `1..8` are pass `0` on the grid

A level reads only the cells of the pass tables. The tables of pass `j + 1` are those of pass `1`
with every stock row shifted by `876 j` (`shiftEntries`, generated that way), and a row shift
does not move a cell. So every pass is the same level as pass `0`, and the checks of all passes
reduce to the checks of pass `0`: two level checks and two pair checks instead of thirty-four. -/

/-- A row shift does not move the cells of a table. -/
theorem entryPts_shiftEntries (n : ℕ) (t : List Tile.Construction.Passes.Fup.PieceGenerated.Entry) :
    entryPts (Tile.Construction.Passes.Fup.PieceGenerated.shiftEntries n t) = entryPts t := by
  simp only [entryPts, Tile.Construction.Passes.Fup.PieceGenerated.shiftEntries, List.map_map]
  rfl

/-- Nor does it after a column shift. -/
theorem entryPts_shiftX_shiftEntries (dx : ℤ) (n : ℕ)
    (t : List Tile.Construction.Passes.Fup.PieceGenerated.Entry) :
    entryPts ((Tile.Construction.Passes.Fup.PieceGenerated.shiftEntries n t).map
      (Tile.Construction.Passes.Fup.RouteTables.shiftX dx)) =
      entryPts (t.map (Tile.Construction.Passes.Fup.RouteTables.shiftX dx)) := by
  simp only [entryPts, Tile.Construction.Passes.Fup.PieceGenerated.shiftEntries, List.map_map]
  rfl

/-- The cells of the pass-`0` station table (the representative for every pass). -/
def stationPts0 (p b : Bool) : List Pt := entryPts
    (Tile.Construction.Passes.Fup.Tables.stationTable 0 p b)

/-- The cells of the pass-`0` return prefix. -/
def prefixPts0 (p : Bool) : List Pt :=
    entryPts (Tile.Construction.Passes.Fup.RouteTables.prefixTable 0 p)

/-- The cells of the pass-`0` segments. -/
def segPts0 (p east : Bool) : List Pt := entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable
    0 p east)

/-- The cells of the pass-`0` head. -/
def headPts0 (p : Bool) : List Pt := entryPts (Tile.Construction.Passes.Fup.RouteTables.headTable 0
    p)

theorem stationPts_eq (j : Fin 9) (p b : Bool) :
    entryPts (Tile.Construction.Passes.Fup.Tables.stationTable j p b) = stationPts0 p b := by
  unfold stationPts0
  fin_cases j <;> cases p <;> cases b <;>
    first | exact entryPts_shiftEntries _ _ | rfl

theorem prefixPts_eq (j : Fin 9) (p : Bool) :
    entryPts (Tile.Construction.Passes.Fup.RouteTables.prefixTable j p) = prefixPts0 p := by
  unfold prefixPts0 Tile.Construction.Passes.Fup.RouteTables.prefixTable
  fin_cases j <;> cases p <;>
    first | exact entryPts_shiftX_shiftEntries _ _ _ | rfl

theorem segPts_eq (j : Fin 9) (p east : Bool) :
    entryPts (Tile.Construction.Passes.Fup.RouteTables.segTable j p east) = segPts0 p east := by
  unfold segPts0 Tile.Construction.Passes.Fup.RouteTables.segTable
  fin_cases j <;> cases p <;> cases east <;>
    first | exact entryPts_shiftX_shiftEntries _ _ _ | rfl

theorem headPts_eq (j : Fin 9) (p : Bool) :
    entryPts (Tile.Construction.Passes.Fup.RouteTables.headTable j p) = headPts0 p := by
  unfold headPts0 Tile.Construction.Passes.Fup.RouteTables.headTable
  fin_cases j <;> cases p <;>
    first | exact entryPts_shiftX_shiftEntries _ _ _ | rfl

/-- **Every FUP pass is the pass-`0` level.** -/
theorem fupLevel_eq (j : Fin 9) (p : Bool) : fupLevel j p = fupLevel 0 p := by
  simp only [fupLevel, stationPts_eq, prefixPts_eq, segPts_eq, headPts_eq]

/-! ## The pass-`0` level from the piece covers

The cells of the pass-`0` tables are the cells of the six pieces (`stationTable_cells0`,
`prefixTable_cells0`, `segTable_cells0`, `headTable_cells0`), and every piece is covered by its
boxes (`Tile.Construction.Passes.Fup.Cells.coverSt`, `coverTR`, `coverSeg`, `coverHR`).  A windowed
check `disjB A B v` then follows from the boxes of `A` and of `B` shifted by `v` being apart, a
check on the boxes only; the box condition is read off the slabs, and the nodup facts are the
pieces' own (`Tile.Construction.Passes.Lift.Lift1RouteJ.geo`,
`Tile.Construction.Passes.Lift.Lift1J.allShapes`). -/

section Covers

open Tile.Geometry.Segments (Covers InReg BoxesShiftApart apart_of_covers)

/-- The cells of a FUP entry table are the entries' cells. -/
theorem entryPts_eq (t : List Tile.Construction.Passes.Fup.PieceGenerated.Entry) :
    entryPts t = t.map Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell := by
  unfold entryPts
  refine List.map_congr_left fun e _ => ?_
  simp [toPt, Tile.Construction.Passes.Fup.PieceGenerated.decodeEntry]

/-- `disjB` from apart boxes. -/
theorem disjB_of_covers {A B : List Pt} {SA SB : List (Pt × Pt)} {v : Pt} (hA : Covers A SA)
    (hB : Covers B SB) (h : BoxesShiftApart SA SB v.1 v.2.1 v.2.2) : disjB A B v = true := by
  refine disjB_of_forall fun a ha b hb hab => apart_of_covers hA hB h a ha b hb ?_
  rw [hab]
  obtain ⟨x, y, z⟩ := b
  obtain ⟨u, t, r⟩ := v
  simp

/-- `boxB` from a region inside the box. -/
theorem boxB_of_reg {A : List Pt} {x0 x1 y0 y1 z0 z1 : ℤ} (h : ∀ q ∈ A, InReg x0 x1 y0 y1 z0 z1 q)
    (hx : -3 ≤ x0 ∧ x1 ≤ 32) (hy : -1 ≤ y0 ∧ y1 ≤ 25) (hz : -44 ≤ z0 ∧ z1 ≤ 18) :
    boxB A = true := by
  unfold boxB
  rw [List.all_eq_true]
  intro q hq
  have hq' := h q hq
  simp only [InReg] at hq'
  have hb : InBox q := by
    unfold InBox
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  simpa using hb

/-- The pass-`0` level in piece cells. -/
theorem fupLevel_zero (p : Bool) : fupLevel 0 p =
    { dom := fupDom
      S := fun d => (Tile.Construction.Passes.Lift.Lift1J.stationL (if p then .odd else .even) d.1
                      d.1).map
        Tile.Construction.Passes.Lift.Lift1StationShear.cellL
      Lst := Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
            Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
            Tile.Construction.Passes.Lift.Lift1RouteJ.cellR
      NL := (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR false ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR
      Fst := Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR } := by
  simp only [fupLevel, entryPts_eq, Tile.Construction.Passes.Fup.Tables.stationTable_cells0,
    Tile.Construction.Passes.Fup.RouteTables.prefixTable_cells0,
        Tile.Construction.Passes.Fup.RouteTables.segTable_cells0,
    Tile.Construction.Passes.Fup.RouteTables.headTable_cells0]

/-- FUP level built directly from the station and route rules. -/
def fupGeom (p : Bool) : LevelData :=
    { dom := fupDom
      S := fun d => (Tile.Construction.Passes.Lift.Lift1J.stationL (if p then .odd else .even) d.1
                      d.1).map
        Tile.Construction.Passes.Lift.Lift1StationShear.cellL
      Lst := Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
            Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
            Tile.Construction.Passes.Lift.Lift1RouteJ.cellR
      NL := (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR false ++
          Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR
      Fst := Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
          Tile.Construction.Passes.Lift.Lift1RouteJ.cellR }

/-- Every installed pass has the same rule-origin geometry. -/
theorem fupGeom_eq (j : Fin 9) (p : Bool) : fupGeom p = fupLevel j p := by
  exact ((fupLevel_eq j p).trans (fupLevel_zero p)).symm

theorem fupGeom_dom (p : Bool) : (fupGeom p).dom = fupDom := rfl

theorem covLst : Covers (Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
    Tile.Construction.Passes.Lift.Lift1RouteJ.cellR ++
    (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
        Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR)
    (Tile.Construction.Passes.Lift.Lift1RouteJ.boxT ++
        (Tile.Construction.Passes.Lift.Lift1RouteJ.boxLo true ++
        Tile.Construction.Passes.Lift.Lift1RouteJ.boxW)) :=
  Tile.Construction.Passes.Fup.Cells.coverTR.append (Tile.Construction.Passes.Fup.Cells.coverSeg
      true)

theorem nodupLst : (Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
    Tile.Construction.Passes.Lift.Lift1RouteJ.cellR ++
    (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
        Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR).Nodup := by
  refine List.nodup_append.mpr ⟨(List.nodup_append.mp
      Tile.Construction.Passes.Fup.Cells.TR_exit_nodup).1, ?_, ?_⟩
  · rw [← Tile.Construction.Passes.Fup.Cells.cS_eq]
    exact Tile.Construction.Passes.Lift.Lift1RouteJ.geo.nS true
  · intro a ha b hb hab
    exact Tile.Construction.Passes.Fup.Cells.seg_TR_apart true b hb a ha hab.symm

theorem nodupNL :
    ((Tile.Construction.Passes.Lift.Lift1RouteJ.LoR false ++
        Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR).Nodup := by
  rw [← Tile.Construction.Passes.Fup.Cells.cS_eq]
  exact Tile.Construction.Passes.Lift.Lift1RouteJ.geo.nS false

theorem nodupS (q : Tile.Construction.Passes.Lift.Lift1J.Parity) (b : Bool) :
    ((Tile.Construction.Passes.Lift.Lift1J.stationL q b b).map
        Tile.Construction.Passes.Lift.Lift1StationShear.cellL).Nodup :=
  (List.nodup_append.mp (Tile.Construction.Passes.Fup.Cells.station_exit_nodup q b b
      (c := (31, 1, 1))
    (Or.inl rfl))).1

theorem boxLst : boxB (Tile.Construction.Passes.Lift.Lift1RouteJ.TR.map
    Tile.Construction.Passes.Lift.Lift1RouteJ.cellR ++
    (Tile.Construction.Passes.Lift.Lift1RouteJ.LoR true ++
        Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR) = true := by
  rw [boxB, List.all_append, Bool.and_eq_true]
  exact ⟨boxB_of_reg Tile.Construction.Passes.Fup.Cells.TR_slab (by decide) (by decide) (by decide),
    boxB_of_reg (Tile.Construction.Passes.Fup.Cells.seg_slab true) (by decide) (by decide)
        (by decide)⟩

theorem boxNL :
    boxB ((Tile.Construction.Passes.Lift.Lift1RouteJ.LoR false ++
        Tile.Construction.Passes.Lift.Lift1RouteJ.WR).map
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellR) = true :=
  boxB_of_reg (Tile.Construction.Passes.Fup.Cells.seg_slab false) (by decide) (by decide)
      (by decide)

theorem boxF : boxB (Tile.Construction.Passes.Lift.Lift1RouteJ.HR.map
    Tile.Construction.Passes.Lift.Lift1RouteJ.cellR) = true :=
  boxB_of_reg Tile.Construction.Passes.Fup.Cells.HR_slab (by decide) (by decide) (by decide)

theorem boxS (q : Tile.Construction.Passes.Lift.Lift1J.Parity) (b : Bool) :
    boxB ((Tile.Construction.Passes.Lift.Lift1J.stationL q b b).map
        Tile.Construction.Passes.Lift.Lift1StationShear.cellL) = true :=
  boxB_of_reg (Tile.Construction.Passes.Fup.Cells.station_slab q b b) (by decide) (by decide)
      (by decide)

/-- A box with its corners ordered coordinatewise. -/
def normBox (bx : Pt × Pt) : Pt × Pt :=
  ((min bx.1.1 bx.2.1, min bx.1.2.1 bx.2.2.1, min bx.1.2.2 bx.2.2.2),
    (max bx.1.1 bx.2.1, max bx.1.2.1 bx.2.2.1, max bx.1.2.2 bx.2.2.2))

/-- A segment cover is a straight-run cover with the corners ordered. -/
theorem cover_norm {L : List Pt} {S : List (Pt × Pt)} (h : Covers L S) :
    Tile.Checker.SegmentBoxes.Cover L (S.map normBox) := by
  intro c hc
  obtain ⟨bx, hbx, hin⟩ := h c hc
  refine ⟨normBox bx, List.mem_map_of_mem hbx, (Tile.Checker.SegmentBoxes.inBoxB_iff _ _).2 ?_⟩
  unfold Tile.Geometry.Segments.InBox at hin
  exact ⟨⟨⟨⟨⟨hin.1, hin.2.1⟩, hin.2.2.1⟩, hin.2.2.2.1⟩, hin.2.2.2.2.1⟩, hin.2.2.2.2.2⟩

/-- `disjB` from straight-run covers and apart boxes. -/
theorem disjB_of_cover2 {A B : List Pt} {SA SB : List (Pt × Pt)} {v : Pt}
    (hA : Tile.Checker.SegmentBoxes.Cover A SA) (hB : Tile.Checker.SegmentBoxes.Cover B SB)
    (h : Tile.Checker.SegmentBoxes.apartAllB SA SB v = true) : disjB A B v = true := by
  refine disjB_of_forall fun a ha b hb hab =>
    Tile.Checker.SegmentBoxes.ne_shift_of_covers hA hB h ha hb ?_
  rw [hab]
  obtain ⟨x, y, z⟩ := b
  obtain ⟨u, t, r⟩ := v
  simp [Tile.Checker.SegmentBoxes.shift]

end Covers

open Tile.Construction.Passes.Fup.Cells (coverSeg coverHR coverSt) in
/-- Close one conjunct of a FUP level or pair check from the piece facts: a `disjB` by the piece
boxes (`disjB_of_covers`, then a kernel check on the boxes only), a `boxB` or nodup by the piece
lemmas. The cover lemmas are opened for the macro under short names: a dotted name in a
macro body is resolved again at every use, and `fup_cov` runs twice in every `disjB`
conjunct. -/
macro "fup_cov" : tactic => `(tactic| first
  | with_reducible exact covLst
  | with_reducible exact coverSeg false
  | with_reducible exact coverHR
  | with_reducible exact coverSt _ _ _)

/-- A `disjB` conjunct by the piece boxes of both sides. -/
macro "fup_disj" : tactic => `(tactic| (
  with_reducible apply disjB_of_covers
  · fup_cov
  · fup_cov
  · decide +kernel))

macro "fup_close" : tactic => `(tactic| first
  | with_reducible exact boxLst | with_reducible exact boxNL | with_reducible exact boxF
  | with_reducible exact boxS _ _
  | with_reducible exact nodupLst | with_reducible exact nodupNL
  | with_reducible exact
                      Tile.Construction.Passes.Fup.Cells.HR_nodup | with_reducible exact nodupS _ _
  | fup_disj
  | (left; decide)
  | (right; fup_disj)
  | skip)

/-- Close one conjunct of a FUP pair check. A pair conjunct is a `disjB` or, in the same
column, a coupling disjunction (bits not coupled, or a `disjB`), so only these three
alternatives are tried. -/
macro "fup_pair_close" : tactic => `(tactic| first
  | fup_disj
  | (left; decide)
  | (right; fup_disj))

theorem fupLevel_ok_0_false : (fupLevel 0 false).ok = true := by
  rw [fupLevel_zero]
  simp only [LevelData.ok, fupDom, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
  repeat' apply And.intro
  all_goals fup_close

theorem fupLevel_ok_0_true : (fupLevel 0 true).ok = true := by
  rw [fupLevel_zero]
  simp only [LevelData.ok, fupDom, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, ↓reduceIte]
  repeat' apply And.intro
  all_goals fup_close

theorem fupLevel_ok (j : Fin 9) (p : Bool) : (fupLevel j p).OK := by
  apply LevelData.ok_sound
  rw [fupLevel_eq]
  cases p
  · exact fupLevel_ok_0_false
  · exact fupLevel_ok_0_true

theorem fup_fup_ok_0_false : pairOK (fupLevel 0 false) (fupLevel 1 true) 7 readRead = true := by
  rw [fupLevel_eq 1, fupLevel_zero, fupLevel_zero]
  simp only [pairOK, fupDom, readRead, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, ↓reduceIte]
  repeat' apply And.intro
  all_goals fup_pair_close

theorem fup_fup_ok_0_true : pairOK (fupLevel 0 true) (fupLevel 1 false) 7 readRead = true := by
  rw [fupLevel_eq 1, fupLevel_zero, fupLevel_zero]
  simp only [pairOK, fupDom, readRead, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, ↓reduceIte]
  repeat' apply And.intro
  all_goals fup_pair_close

theorem fup_fup_ok (j : Fin 9) (hj : j.val < 8) (p : Bool) :
    pairOK (fupLevel j p) (fupLevel (j + 1) (!p)) 7 readRead = true := by
  clear hj
  rw [fupLevel_eq j, fupLevel_eq (j + 1)]
  cases p
  · have h := fup_fup_ok_0_false
    rwa [fupLevel_eq 1] at h
  · have h := fup_fup_ok_0_true
    rwa [fupLevel_eq 1] at h

open Tile.Construction.Passes.Cbp.Level.Boxes (cover_S cover_Lst cover_NL cover_Fst) in
/-- Close one conjunct of a CBP-FUP pair check: the CBP side by the corner boxes of its
straight runs (`cover_S`, `cover_Lst`, `cover_NL`, `cover_Fst` of the CBP level, no cell
list decided), the FUP side by its piece boxes. -/
macro "cbp_fup_disj" : tactic => `(tactic| (
  with_reducible apply disjB_of_cover2
  · first
    | with_reducible exact cover_S _ _
    | with_reducible exact cover_Lst _
    | with_reducible exact cover_NL _
    | with_reducible exact cover_Fst _
  · apply cover_norm
    fup_cov
  · decide +kernel))

macro "cbp_fup_close" : tactic => `(tactic| first
  | (left; decide)
  | cbp_fup_disj
  | (right; cbp_fup_disj)
  | skip)

theorem cbp_fup_ok_false : pairOK (cbpLevel false) (fupLevel 0 true) 0 writeRead = true := by
  rw [fupLevel_zero]
  simp only [pairOK, fupDom, writeRead, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Bool.or_eq_true, ↓reduceIte,
    Tile.Construction.Passes.Cbp.Level.cbpLevel_dom,
    Tile.Construction.Passes.Cbp.Level.cbpDom]
  repeat' apply And.intro
  all_goals cbp_fup_close

theorem cbp_fup_ok_true : pairOK (cbpLevel true) (fupLevel 0 false) 0 writeRead = true := by
  rw [fupLevel_zero]
  simp only [pairOK, fupDom, writeRead, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, ↓reduceIte,
    Tile.Construction.Passes.Cbp.Level.cbpLevel_dom,
    Tile.Construction.Passes.Cbp.Level.cbpDom]
  repeat' apply And.intro
  all_goals cbp_fup_close


theorem cbp_fup_ok (odd : Bool) : pairOK (cbpLevel odd) (fupLevel 0 (!odd)) 0 writeRead = true := by
  cases odd
  · exact cbp_fup_ok_false
  · exact cbp_fup_ok_true

end Tile.Construction.Passes.Fup.Level

#print axioms Tile.Construction.Passes.Fup.Level.fupLevel_ok
#print axioms Tile.Construction.Passes.Fup.Level.fup_fup_ok
#print axioms Tile.Construction.Passes.Fup.Level.cbp_fup_ok
