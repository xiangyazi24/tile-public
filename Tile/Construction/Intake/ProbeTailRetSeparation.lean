/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Intake.PrefixRet
import Tile.Construction.Intake.ProbeTailApexWriteSeparation
import Tile.Construction.Probe.RowHistorySeparation

set_option autoImplicit false

namespace Tile.Construction.Intake.ProbeTailRetSeparation

open Tile.ATAM Tile.Geometry
open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Chain.Chain hiding addCell cellPos cellPos_zero cellPos_one cellPos_two
open Tile.Construction.Probe.Reset
open Tile.Construction.Probe.Word
open Tile.Construction.Probe.RowFrame
open Tile.Construction.Probe.RowLedger
open Tile.Construction.Probe.RowsAllCuts
open Tile.Construction.Probe.RowsRegionalComplete
open Tile.Construction.Probe.RowReset (pgCells)
open Tile.Construction.Prefix.ReaderProbeLedgerSeparation (resetClassCells)
open Tile.Construction.Probe.RowHistorySeparation (resetColumn)
open Tile.Construction.Return.Generated
open Tile.Construction.Return.WinnerReturnForced

abbrev RC := Tile.Construction.Return.Generated.Cell

def retClass (k : Fin 7) : List RC :=
  match k.val with
  | 0 => hCells
  | 1 => aPCells
  | 2 => astopCells
  | 3 => binCells
  | 4 => bPCells
  | 5 => bstopCells
  | _ => [cprimeIn.cell]

def retAnchor (m : ℕ) (k : Fin 7) (a : ℤ) : RC :=
  if k.val < 3 then aAnchor m a else bAnchor a

def retRange (n m : ℕ) (k : Fin 7) (a : ℤ) : Prop :=
  match k.val with
  | 0 => a = n
  | 1 => 0 ≤ a ∧ a < n
  | 2 => a = 0
  | 3 => a = m
  | 4 => 0 ≤ a ∧ a < m
  | _ => a = 0

theorem ret_classify {n m : ℕ} {c : RC}
    (hc : c ∈ cellsWA n m ++ cellsWB m) :
    ∃ k : Fin 7, ∃ a : ℤ, ∃ r ∈ retClass k,
      c = addCell (retAnchor m k a) r ∧ retRange n m k a := by
  rcases List.mem_append.mp hc with hA | hB
  · rcases mem_cellsWA hA with
      ⟨a, ha, r, hr, he⟩ | ⟨a, ha, r, hr, he⟩ | ⟨a, ha, r, hr, he⟩
    · exact ⟨0, a, r, hr, he, ha⟩
    · exact ⟨1, a, r, hr, he, ha⟩
    · exact ⟨2, a, r, hr, he, ha⟩
  · rcases mem_cellsWB hB with
      ⟨a, ha, r, hr, he⟩ | ⟨a, ha, r, hr, he⟩ |
      ⟨a, ha, r, hr, he⟩ | ⟨a, ha, r, hr, he⟩
    · exact ⟨3, a, r, hr, he, ha⟩
    · exact ⟨4, a, r, hr, he, ha⟩
    · exact ⟨5, a, r, hr, he, ha⟩
    · exact ⟨6, a, r, hr, he, ha⟩

/-- The necessary equalities of a PROBE/RET contact, with the actual
A-stop and B-column restrictions retained. -/
def ProbeBad (k : Fin 7) (u r : RC) : Prop :=
  u.2.2 = r.2.2 ∧
    (u.1 - r.1) % 32 = 0 ∧ (u.2.1 - r.2.1) % 17 = 0 ∧
      (if k.val < 2 then 0 ≤ u.2.1 - r.2.1
       else if k.val = 2 then
         0 ≤ u.2.1 - r.2.1 ∧ u.1 - r.1 ≤ 0
       else u.1 - r.1 ≤ 0)

instance (k : Fin 7) (u r : RC) : Decidable (ProbeBad k u r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ (if k.val < 2 then _ else if k.val = 2 then _ else _)))

/-- The necessary equalities of a RESET/RET contact. A reset is strictly
below the terminal row, and its head is in the first column. -/
def ResetBad (g : Fin 4) (k : Fin 7) (u r : RC) : Prop :=
  u.2.2 = r.2.2 ∧
    (u.1 - r.1) % 32 = 0 ∧ (u.2.1 - r.2.1) % 17 = 0 ∧
      (if k.val < 3 then
         17 ≤ u.2.1 - r.2.1 ∧ (g.val = 3 → 0 ≤ u.1 - r.1)
       else u.1 - r.1 ≤ 0 ∧
         (k.val = 5 ∨ k.val = 6 → u.2.1 - r.2.1 ≤ 0))

instance (g : Fin 4) (k : Fin 7) (u r : RC) : Decidable (ResetBad g k u r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ (if k.val < 3 then _ else _)))

/-! ## The three checks, on the rule-built cells

The RET classes are the polylines of the return corners
(`Tile.Construction.Return.WinnerReturnForced.hCells_eq` and its siblings), a station geometry is
the polyline of its source waypoints
(`Tile.Construction.Prefix.GeometrySegments.pgeom_shape_segments`), a reset piece is a translated
source path (`Tile.Construction.Prefix.ResetSegments.resetTail_points` and its siblings, the same
for both parities) and a chain template keeps its installed check.  The probe and reset checks are
decided once on these cells, built from their corners. -/

/-- The RET classes, by their corners. -/
def retClassR (k : Fin 7) : List RC :=
  match k.val with
  | 0 => hCellsR
  | 1 => aPCellsR
  | 2 => astopCellsR
  | 3 => binCellsR
  | 4 => bPCellsR
  | 5 => bstopCellsR
  | _ => [cprimeCellR]

theorem retClass_eq : ∀ k : Fin 7, retClass k = retClassR k
  | ⟨0, _⟩ => hCells_eq
  | ⟨1, _⟩ => aPCells_eq
  | ⟨2, _⟩ => astopCells_eq
  | ⟨3, _⟩ => binCells_eq
  | ⟨4, _⟩ => bPCells_eq
  | ⟨5, _⟩ => bstopCells_eq
  | ⟨6, _⟩ => congrArg (fun c => [c]) cprimeIn_cellR
  | ⟨_ + 7, h⟩ => absurd h (by omega)

/-- No cell of a station geometry, read from its source waypoints, meets a RET class in a
PROBE/RET contact. -/
theorem probe_ret_rule : ∀ (p b w : Bool) (k : Fin 7),
    ((probeSegments p b w).flatMap fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1
        ab.2).all
      (fun u => (retClassR k).all (fun r => !decide (ProbeBad k u r))) = true := by
  decide +kernel

theorem probe_ret_checked (g : Fin 8) (k : Fin 7) :
    (pgCells g).all (fun u =>
      (retClass k).all (fun r => !decide (ProbeBad k u r))) = true := by
  rw [retClass_eq]
  refine List.all_eq_true.mpr fun u hu => ?_
  rw [pgCells] at hu
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
  obtain ⟨p, b, w, hq⟩ := pgeom_mem_shape hq
  rw [pgeom_shape_segments] at hq
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
  rw [Tile.Construction.Probe.RowReset.posCell_probePosition]
  exact List.all_eq_true.mp (probe_ret_rule p b w k) v hv

/-- The reset pieces of either parity, by their source paths: the tail, the first and a middle
column (lower path, west run, fork) and the head. -/
def resetCellsR : ℕ → List Tile.Geometry.Segments.Pt
  | 0 => (Tile.Construction.Prefix.Stitch.points .tail).map
          (Tile.Construction.Prefix.Q6serGen.resetShift 31) ++ [(31, 8, 5)]
  | 1 => (Tile.Construction.Prefix.Stitch.points .lowerFirst).map
          (Tile.Construction.Prefix.Q6serGen.resetShift 31) ++
      (Tile.Construction.Prefix.Stitch.points .west).map
          (Tile.Construction.Prefix.Q6serGen.resetShift 31) ++ [(-1, 8, 5)]
  | 2 => (Tile.Construction.Prefix.Stitch.points .lowerMiddle).map
          (Tile.Construction.Prefix.Q6serGen.resetShift 31) ++
      (Tile.Construction.Prefix.Stitch.points .west).map
          (Tile.Construction.Prefix.Q6serGen.resetShift 31) ++ [(-1, 8, 5)]
  | 3 => (Tile.Construction.Prefix.ProbeResetLN.points .head).map
          (Tile.Construction.Prefix.Q6serGen.resetShift (-1))
  | _ => []

theorem resetClassCells_eq (p : Parity) :
    ∀ g : ℕ, g < 4 → resetClassCells p g = resetCellsR g
  | 0, _ => by
    change (resetTail p).map Tile.Construction.Prefix.Q6serGen.resetEntryPt = resetCellsR 0
    simp only [Tile.Construction.Prefix.Q6serGen.resetTail_points, resetCellsR]
  | 1, _ => by
    change (resetLowerFirst p ++ resetWest p ++ resetMfork p).map
        Tile.Construction.Prefix.Q6serGen.resetEntryPt =
      resetCellsR 1
    simp only [List.map_append, Tile.Construction.Prefix.Q6serGen.resetLowerFirst_points,
        Tile.Construction.Prefix.Q6serGen.resetWest_points,
      Tile.Construction.Prefix.Q6serGen.resetMfork_points, resetCellsR]
  | 2, _ => by
    change (resetLowerMid p ++ resetWest p ++ resetMfork p).map
        Tile.Construction.Prefix.Q6serGen.resetEntryPt =
      resetCellsR 2
    simp only [List.map_append, Tile.Construction.Prefix.Q6serGen.resetLowerMid_points,
        Tile.Construction.Prefix.Q6serGen.resetWest_points,
      Tile.Construction.Prefix.Q6serGen.resetMfork_points, resetCellsR]
  | 3, _ => by
    change (resetHead p).map Tile.Construction.Prefix.Q6serGen.resetEntryPt = resetCellsR 3
    simp only [Tile.Construction.Prefix.Q6serGen.resetHead_points, resetCellsR]
  | _ + 4, h => absurd h (by omega)

/-- No cell of a reset piece, read from its source path, meets a RET class in a RESET/RET
contact. -/
theorem reset_ret_rule : ∀ (g : Fin 4) (k : Fin 7),
    (resetCellsR g).all (fun u =>
      (retClassR k).all (fun r => !decide (ResetBad g k u r))) = true := by
  decide +kernel

theorem reset_ret_checked (p : Parity) (g : Fin 4) (k : Fin 7) :
    (resetClassCells p g).all (fun u =>
      (retClass k).all (fun r => !decide (ResetBad g k u r))) = true := by
  rw [retClass_eq, resetClassCells_eq p g g.isLt]
  exact reset_ret_rule g k

/-- The low RET cells as the rule builds them: the B period, BSTOP and the `C'` entry cell,
read off their corner polylines (`Tile.Construction.Return.WinnerReturnForced.bPCells_eq`,
`bstopCells_eq`). -/
theorem lowCells_eq_rule :
    Tile.Construction.Prefix.ReaderRetMiss.lowCells = bPCellsR ++ bstopCellsR ++ [cprimeCellR] := by
  rw [Tile.Construction.Prefix.ReaderRetMiss.lowCells, bPCells_eq, bstopCells_eq, cprimeIn_cellR]

/-- No chain cell, read from the turning points of its template, meets a low RET cell, read
from the RET corners, in a CHAIN/RET contact. -/
theorem chain_ret_rule (k : CKind) :
    (Tile.Geometry.Segments.polyline (chainTurns k)).all (fun u =>
      (bPCellsR ++ bstopCellsR ++ [cprimeCellR]).all (fun r =>
        !decide (u.2.1 = 17 + r.2.1 ∧ u.2.2 = r.2.2 - 14 ∧
          (r.1 - u.1) % 32 = 0))) = true := by
  cases k <;> decide +kernel

theorem chain_ret_checked (k : CKind) :
    (cellsK k).all (fun u => Tile.Construction.Prefix.ReaderRetMiss.lowCells.all (fun r =>
      !decide (u.2.1 = 17 + r.2.1 ∧ u.2.2 = r.2.2 - 14 ∧
        (r.1 - u.1) % 32 = 0))) = true := by
  rw [cellsK_poly, lowCells_eq_rule]
  exact chain_ret_rule k

theorem probe_cell_ne_ret
    (C M m i j : ℕ) (hi : i ≤ m) (hj : j ≤ M + 1)
    (g : Fin 8) (u : RC) (hu : u ∈ pgCells g)
    (q : Position 3)
    (hq0 : q 0 = 32 * ((C : ℤ) + 1) - 32 * j + u.1)
    (hq1 : q 1 = 17 * ((i : ℤ) + 1) + u.2.1)
    (hq2 : q 2 = -14 + u.2.2)
    (c : RC) (hc : c ∈ cellsWA (M + 1) m ++ cellsWB m) :
    q ≠ Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M) (cellPos c) := by
  obtain ⟨k, a, r, hr, rfl, ha⟩ := ret_classify hc
  intro he
  have h0 := congrArg (fun q : Position 3 => q 0) he
  have h1 := congrArg (fun q : Position 3 => q 1) he
  have h2 := congrArg (fun q : Position 3 => q 2) he
  rw [hq0] at h0
  rw [hq1] at h1
  rw [hq2] at h2
  simp only [Position.translate_apply, Tile.Construction.Prefix.ReaderRetFrame.retBase,
    cellPos_zero, cellPos_one, cellPos_two, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons] at h0 h1 h2
  have hs := List.all_eq_true.mp
    (List.all_eq_true.mp (probe_ret_checked g k) u hu) r hr
  have hn : ¬ ProbeBad k u r := by
    intro hb
    simpa [hb] using hs
  apply hn
  have hi' : (i : ℤ) ≤ m := by exact_mod_cast hi
  have hj' : (j : ℤ) ≤ (M : ℤ) + 1 := by exact_mod_cast hj
  fin_cases k <;>
    norm_num [ProbeBad, retRange, retAnchor, addCell, aAnchor, bAnchor]
      at ha h0 h1 h2 ⊢ <;>
    first | omega | (repeat' constructor <;> omega)

theorem reset_cell_ne_ret
    (C M m i : ℕ) (hi : i < m)
    (p : Parity) (g : Fin 4) (a : ℤ) (u : RC)
    (hu : u ∈ resetClassCells p g)
    (hcol : resetColumn (M + 1) g a)
    (q : Position 3)
    (hq0 : q 0 = 32 * ((C : ℤ) + 1) + 32 * a + u.1)
    (hq1 : q 1 = 17 * ((i : ℤ) + 1) + u.2.1)
    (hq2 : q 2 = -14 + u.2.2)
    (c : RC) (hc : c ∈ cellsWA (M + 1) m ++ cellsWB m) :
    q ≠ Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M) (cellPos c) := by
  obtain ⟨k, aR, r, hr, rfl, ha⟩ := ret_classify hc
  intro he
  have h0 := congrArg (fun q : Position 3 => q 0) he
  have h1 := congrArg (fun q : Position 3 => q 1) he
  have h2 := congrArg (fun q : Position 3 => q 2) he
  rw [hq0] at h0
  rw [hq1] at h1
  rw [hq2] at h2
  simp only [Position.translate_apply, Tile.Construction.Prefix.ReaderRetFrame.retBase,
    cellPos_zero, cellPos_one, cellPos_two, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons] at h0 h1 h2
  have hs := List.all_eq_true.mp
    (List.all_eq_true.mp (reset_ret_checked p g k) u hu) r hr
  have hn : ¬ ResetBad g k u r := by
    intro hb
    simpa [hb] using hs
  apply hn
  have hi' : (i : ℤ) < m := by exact_mod_cast hi
  fin_cases k <;> fin_cases g <;>
    norm_num [ResetBad, retRange, retAnchor, resetColumn,
      addCell, aAnchor, bAnchor] at ha hcol h0 h1 h2 ⊢ <;>
    first | omega | (repeat' constructor <;> omega)

theorem chain_ne_ret
    (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C M m : ℕ) (hm : 1 ≤ m)
    (pl : S.Placement) (hpl : pl ∈ (walkMoves C M).map (Move.toPlacement S))
    (c : RC) (hc : c ∈ cellsWA (M + 1) m ++ cellsWB m) :
    pl.position ≠
      Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M) (cellPos c) := by
  have hy := Tile.Construction.Intake.ProbeTailApexWriteSeparation.chain_y S C M pl hpl
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hpl
  have hmem : mv.1 ∈ (walkMoves C M).map Prod.fst := List.mem_map.mpr ⟨mv, hmv, rfl⟩
  obtain ⟨part, _, hp⟩ := mem_route hmem
  rw [pm_fst] at hp
  obtain ⟨u, hu, he⟩ := List.mem_map.mp hp
  intro heq
  change mv.1 = _ at heq
  have h0 := congrArg (fun q : Position 3 => q 0) (he.trans heq)
  have h1 := congrArg (fun q : Position 3 => q 1) (he.trans heq)
  have h2 := congrArg (fun q : Position 3 => q 2) (he.trans heq)
  simp only [cp, Tile.Construction.Chain.Chain.cellPos_zero,
      Tile.Construction.Chain.Chain.cellPos_one,
    Tile.Construction.Chain.Chain.cellPos_two, Tile.Construction.Chain.Chain.addCell, col,
    Position.translate_apply, Tile.Construction.Prefix.ReaderRetFrame.retBase,
    cellPos_zero, cellPos_one, cellPos_two, Tile.Checker.TreeStock.pos, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  rcases Tile.Construction.Prefix.ReaderRetMiss.ret_high_or_low hm hc with hh | hl
  · have hy' : mv.1 1 ≤ 25 := hy
    rw [← he] at hy'
    simp only [cp, Tile.Construction.Chain.Chain.cellPos_one,
      Tile.Construction.Chain.Chain.addCell, col, zero_add, Matrix.tail_cons, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons] at hy'
    omega
  · have hs := List.all_eq_true.mp
      (List.all_eq_true.mp (chain_ret_checked part.1) u hu) c hl
    have hb : u.2.1 = 17 + c.2.1 ∧
        u.2.2 = c.2.2 - 14 ∧ (c.1 - u.1) % 32 = 0 := by omega
    simpa [hb] using hs

theorem probe_row_ne_ret
    (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C M m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (i : ℕ) (hi : i ≤ m)
    (pl : S.Placement)
    (hpl : pl ∈ (rowDriver C M ds i).passSchedule S pInitial
      (probeWord (rowWord ds i)))
    (c : RC) (hc : c ∈ cellsWA (M + 1) m ++ cellsWB m) :
    pl.position ≠
      Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M) (cellPos c) := by
  rw [probeWord_eq_cons_tail] at hpl
  obtain ⟨j, hj, g, u, hu, he⟩ :=
    Tile.Construction.Probe.RowHistorySeparation.probe_schedule_cell S C M ds i pl hpl
  have hlen' := tail_length_of_coupling M ds hlen i
  have hcoords := Tile.Construction.Intake.ProbeTailApexWriteSeparation.row_coords C M ds hlen i
      (-(j : ℤ)) u
  apply probe_cell_ne_ret C M m i j hi (by omega) g u hu pl.position
  · rw [he, hcoords.1]
    ring
  · rw [he]
    exact hcoords.2.1
  · rw [he]
    exact hcoords.2.2
  · exact hc

theorem reset_row_ne_ret
    (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C M m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (i : ℕ) (hi : i < m)
    (pl : S.Placement)
    (hpl : pl ∈ resetScheduleAt S (rowOffset C M ds i)
      (rowParity i) (probeTail ds i).length)
    (c : RC) (hc : c ∈ cellsWA (M + 1) m ++ cellsWB m) :
    pl.position ≠
      Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M) (cellPos c) := by
  obtain ⟨pl0, hp0, rfl⟩ := List.mem_map.mp hpl
  obtain ⟨g, a, u, hu, hcol, he⟩ :=
    Tile.Construction.Probe.RowHistorySeparation.reset_schedule_cell S (rowParity i)
      (probeTail ds i).length pl0 hp0
  have hlen' := tail_length_of_coupling M ds hlen i
  rw [hlen'] at hcol
  have hcoords := Tile.Construction.Intake.ProbeTailApexWriteSeparation.row_coords C M ds hlen i a u
  change Position.translate (rowOffset C M ds i) pl0.position ≠ _
  rw [he]
  exact reset_cell_ne_ret C M m i hi (rowParity i) g a u hu hcol _ 
    hcoords.1 hcoords.2.1 hcoords.2.2 c hc

theorem entry_ne_ret
    (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C M m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (hm : 1 ≤ m)
    (c : RC) (hc : c ∈ cellsWA (M + 1) m ++ cellsWB m) :
    ∀ i : ℕ, i ≤ m → ∀ pl ∈ entrySchedule S C M ds i,
      pl.position ≠
        Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M) (cellPos c)
  | 0, _, pl, hp => chain_ne_ret S C M m hm pl hp c hc
  | i + 1, hi, pl, hp => by
      rcases List.mem_append.mp hp with hp | hr
      · exact entry_ne_ret S C M m ds hlen hm c hc i (by omega) pl hp
      · rcases List.mem_append.mp hr with hp | hr
        · exact probe_row_ne_ret S C M m ds hlen i (by omega) pl hp c hc
        · exact reset_row_ne_ret S C M m ds hlen i (by omega) pl hr c hc

/-- The original complete P5 chronology misses every RET route entry,
including the C-prime entry. All rows and columns remain symbolic. -/
theorem complete_ne_ret
    (S : System 3 Tile.Construction.Prefix.Q6serGen.Label) (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2)
    (hm : 1 ≤ val ds)
    (pl : S.Placement) (hpl : pl ∈ completeSchedule S C M ds)
    (en : Tile.Construction.Return.Generated.Entry)
    (hen : en ∈ walk (M + 1) (val ds) ++ [cprimeIn]) :
    pl.position ≠
      Position.translate (Tile.Construction.Prefix.ReaderRetFrame.retBase C M)
          (cellPos en.cell) := by
  have hc : en.cell ∈ cellsWA (M + 1) (val ds) ++ cellsWB (val ds) := by
    rw [← walk_cells]
    exact List.mem_map.mpr ⟨en, hen, rfl⟩
  rcases List.mem_append.mp hpl with he | hp
  · exact entry_ne_ret S C M (val ds) ds hlen hm en.cell hc
      (val ds) le_rfl pl he
  · exact probe_row_ne_ret S C M (val ds) ds hlen (val ds) le_rfl pl hp en.cell hc

end Tile.Construction.Intake.ProbeTailRetSeparation

#print axioms Tile.Construction.Intake.ProbeTailRetSeparation.ret_classify
#print axioms Tile.Construction.Intake.ProbeTailRetSeparation.probe_ret_checked
#print axioms Tile.Construction.Intake.ProbeTailRetSeparation.reset_ret_checked
#print axioms Tile.Construction.Intake.ProbeTailRetSeparation.chain_ret_checked
#print axioms Tile.Construction.Intake.ProbeTailRetSeparation.complete_ne_ret
