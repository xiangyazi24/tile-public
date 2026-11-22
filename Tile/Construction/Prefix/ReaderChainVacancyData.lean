/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Construction.Prefix.ReaderChainMaterial
public import Tile.Construction.Passes.SepFilter
public import Tile.Construction.Passes.Lift.SemanticGeometry
import all Tile.Construction.Return.Generated
import all Tile.Construction.Prefix.ReaderTemplates
import all Init.Prelude
import all Init.Data.Nat.Lemmas
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.Char.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
import all Init.Data.String.Decode
import all Init.Data.String.Defs
import all Init.Data.String.Extra
import all Init.Data.String.FindPos
import all Init.Data.String.Hashable
import all Init.Data.String.Iter.Basic
import all Init.Data.String.Iter.Intercalate
import all Init.Data.String.Iterate
import all Init.Data.String.Iterator
import all Init.Data.String.Legacy
import all Init.Data.String.Length
import all Init.Data.String.Modify
import all Init.Data.String.OrderInstances
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.Pattern.String
import all Init.Data.String.PosRaw
import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Stream
import all Init.Data.String.Subslice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Termination
import all Init.Data.String.ToSlice
import all Init.Data.Int.DivMod.Basic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Mathlib.Data.Fin.Tuple.Basic
import all Init.WF
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs
import all Init.Data.Cast
import all Mathlib.Data.Fin.VecNotation
import all Init.Data.Fin.Lemmas
import all Mathlib.Data.Set.Defs
import all Init.Data.List.Perm
import all Init.Data.List.FinRange
import all Init.PropLemmas
import all Init.Data.Int.Basic
import all Init.Data.List.OfFn
import all Mathlib.Data.SetLike.Basic
import all Init.Data.Fin.Fold
import all Mathlib.Data.Fintype.Defs
import all Init.Data.Fin.Basic

@[expose] public section


/-!
# Kernel certificates for the Q6SER/CHAIN/PROBE vacancy separation

Constant-size `sepX` checks of the seven Q6SER geometries against every CHAIN
template, every even-parity PROBE geometry, the PROBE handoff and every reset
class, each with the exact list of admitted contact offsets; and the Q6SER
height bound `y ≤ 25`.  The column arithmetic that excludes the admitted
offsets is in `Tile.Construction.Prefix.ReaderChainVacancy`.
-/

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderChainVacancy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared
open Tile.Construction.Prefix.Q6serGen
open Tile.Construction.Prefix.PrefixReader (q6serDriver)
open Tile.Construction.Chain.Chain
open Tile.Construction.Probe.Reset
open Tile.Construction.Prefix.ReaderTriggerWord
open Tile.Construction.Probe.RowTransport (mem_offset_stations_iff)
open Tile.Construction.Probe.RowFrame (rowOffset rowDriver rowParity
  tail_length_of_coupling rowDriver_origin)
open Tile.Construction.Probe.RowLedger (resetNeedAt resetScheduleAt)
open Tile.Construction.Probe.Word (probeWord rowWord val)
open Tile.Construction.Probe.RowReset (posCell pgCells cellPos_posCell)
open Tile.Construction.Probe.LedgerChainSeparation (frameCell row_translate_cp
  row_final_position)
open Tile.Construction.Prefix.ReaderProbeLedgerSeparation (resetClassCells probe_y_bounds
  reset_y_bounds)
open Tile.Construction.Probe.RowsAllCuts (initialVacantReserve)
open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial
open Tile.Construction.Prefix.ReaderChainMaterial

/-! ## Constant-size certificates -/

/-- Column offsets `d = chain column - station column` at which a Q6SER
geometry `g` touches a CHAIN template (read off the certificate below). -/
def qChainAllow (g : ℕ) : CKind → ℤ → Bool
  | .P, d => decide (d = 0)
  | .HE, d => decide (d = 2)
  | .TC, d => decide (g = 4 ∧ -4 ≤ d ∧ d ≤ -1)
  | .W, d => decide (g = 4 ∧ d = -4)
  | .HS, d => decide ((g = 4 ∧ -2 ≤ d ∧ d ≤ 0) ∨ (5 ≤ g ∧ d = 0))
  | _, _ => false

/-- `sepX` splits over a concatenation of its first list: one fact per link. -/
theorem sepX_append_left (bad : ℤ → Bool) (A B L : List Cell) :
    sepX bad (A ++ B) L = (sepX bad A L && sepX bad B L) := by
  unfold sepX
  rw [List.all_append]

/-- The BACKWRITE link is its source polyline, read in order (no indexed lookups). -/
theorem backwrite_points :
    Tile.Construction.Passes.Lift.SemanticGeometry.backwrite =
      Tile.Construction.Prefix.Backwrite.backwritePoints.map fun q => pos q.1 q.2.1 q.2.2 := by
  apply List.ext_getElem
  · simp [Tile.Construction.Passes.Lift.SemanticGeometry.backwrite,
      Tile.Construction.Prefix.Backwrite.backwrite_length]
  · intro i h1 h2
    simp [Tile.Construction.Passes.Lift.SemanticGeometry.backwrite,
        Tile.Construction.Prefix.Backwrite.backwritePoint]

/-- A Q6SER station geometry against one CHAIN template, link by link: the station is the
concatenation of its source links (reader, store, double, return, LO, marker, BACKWRITE, guide,
fork), and each link is checked on its own. -/
theorem q_chain_links (b w tail trigger : Bool) (bad : ℤ → Bool) (L : List Cell)
    (hr : sepX bad ((([.lu, .ln, .pb, .bl, .en, .branch, .branchBack, .branchLow] :
      List Tile.Construction.Prefix.PrefixStructuralReader.Role).map
          (Tile.Construction.Prefix.PrefixStructuralReader.readerPos b)).map posCell) L = true)
    (hs : sepX bad ((Tile.Construction.Passes.Lift.SemanticGeometry.store b w).map posCell) L =
        true)
    (hd : tail = true → sepX bad ((Tile.Construction.Passes.Lift.SemanticGeometry.double w).map
        posCell) L = true)
    (hret : sepX bad ((Tile.Construction.Passes.Lift.SemanticGeometry.returning w).map posCell) L =
        true)
    (hlo : sepX bad ([Tile.Construction.Prefix.StationShift.northShift
        (Tile.Construction.Prefix.Store.sourceStoreY w)
      (pos 7 1 0)].map posCell) L = true)
    (hm : tail = true → sepX bad (Tile.Construction.Passes.Lift.SemanticGeometry.marker.map posCell)
        L = true)
    (hbw : trigger = true → sepX bad ((Tile.Construction.Prefix.Backwrite.backwritePoints.map
      fun q => pos q.1 q.2.1 q.2.2).map posCell) L = true)
    (hg : sepX bad (Tile.Construction.Passes.Lift.SemanticGeometry.guide.map posCell) L = true)
    (hf : sepX bad ([pos 31 1 0].map posCell) L = true) :
    sepX bad ((Tile.Construction.Passes.Lift.SemanticGeometry.positions b w tail trigger).map
        posCell) L = true := by
  have hnil : sepX bad (([] : List (Position 3)).map posCell) L = true := rfl
  unfold Tile.Construction.Passes.Lift.SemanticGeometry.positions
  simp only [List.map_append, sepX_append_left, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hr, hs⟩, ?_⟩, hret⟩, hlo⟩, ?_⟩, ?_⟩, hg⟩, hf⟩
  · cases tail
    · exact hnil
    · exact hd rfl
  · cases tail
    · exact hnil
    · exact hm rfl
  · cases trigger
    · exact hnil
    · rw [backwrite_points]; exact hbw rfl

/-- The BACKWRITE link of the trigger geometry against every CHAIN template, through the
clash filter (`sepX_of_filter`): only cells with a matching key are compared. -/
theorem q_chain_backwrite (k : CKind) :
    sepX (fun d => !qChainAllow 4 k d) ((Tile.Construction.Prefix.Backwrite.backwritePoints.map
      fun q => pos q.1 q.2.1 q.2.2).map posCell) (cellsK k) = true := by
  apply sepX_of_filter
  cases k <;> decide +kernel

/-- Geometry `0` against every CHAIN template, link by link. -/
theorem q_chain_g0 (k : CKind) :
    sepX (fun d => !qChainAllow 0 k d) ((Q6serGen.qgeom 0).map posCell) (cellsK k) = true := by
  have h := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry false false
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [← h]
  cases k <;>
    exact q_chain_links false false false false _ _ (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (fun h => nomatch h)
      (by decide +kernel) (by decide +kernel)

/-- Geometry `1` against every CHAIN template, link by link. -/
theorem q_chain_g1 (k : CKind) :
    sepX (fun d => !qChainAllow 1 k d) ((Q6serGen.qgeom 1).map posCell) (cellsK k) = true := by
  have h := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry true true
  simp only [↓reduceIte] at h
  rw [← h]
  cases k <;>
    exact q_chain_links true true false false _ _ (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (fun h => nomatch h)
      (by decide +kernel) (by decide +kernel)

/-- Geometry `2` against every CHAIN template, link by link. -/
theorem q_chain_g2 (k : CKind) :
    sepX (fun d => !qChainAllow 2 k d) ((Q6serGen.qgeom 2).map posCell) (cellsK k) = true := by
  have h := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry true false
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [← h]
  cases k <;>
    exact q_chain_links true false false false _ _ (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (fun h => nomatch h)
      (by decide +kernel) (by decide +kernel)

/-- Geometry `3` against every CHAIN template, link by link. -/
theorem q_chain_g3 (k : CKind) :
    sepX (fun d => !qChainAllow 3 k d) ((Q6serGen.qgeom 3).map posCell) (cellsK k) = true := by
  have h := Tile.Construction.Passes.Lift.SemanticGeometry.ordinary_geometry false true
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [← h]
  cases k <;>
    exact q_chain_links false true false false _ _ (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (fun h => nomatch h)
      (by decide +kernel) (by decide +kernel)

/-- Geometry `4` against every CHAIN template, link by link. -/
theorem q_chain_g4 (k : CKind) :
    sepX (fun d => !qChainAllow 4 k d) ((Q6serGen.qgeom 4).map posCell) (cellsK k) = true := by
  rw [← Tile.Construction.Passes.Lift.SemanticGeometry.trigger_geometry]
  cases k <;>
    exact q_chain_links false false false true _ _ (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (by decide +kernel) (by decide +kernel)
      (fun h => nomatch h) (fun _ => q_chain_backwrite _)
      (by decide +kernel) (by decide +kernel)

/-- Geometry `5` against every CHAIN template, link by link. -/
theorem q_chain_g5 (k : CKind) :
    sepX (fun d => !qChainAllow 5 k d) ((Q6serGen.qgeom 5).map posCell) (cellsK k) = true := by
  have h := Tile.Construction.Passes.Lift.SemanticGeometry.tail_geometry false
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [← h]
  cases k <;>
    exact q_chain_links false false true false _ _ (by decide +kernel) (by decide +kernel)
      (fun _ => by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun _ => by decide +kernel) (fun h => nomatch h)
      (by decide +kernel) (by decide +kernel)

/-- Geometry `6` against every CHAIN template, link by link. -/
theorem q_chain_g6 (k : CKind) :
    sepX (fun d => !qChainAllow 6 k d) ((Q6serGen.qgeom 6).map posCell) (cellsK k) = true := by
  have h := Tile.Construction.Passes.Lift.SemanticGeometry.tail_geometry true
  simp only [↓reduceIte] at h
  rw [← h]
  cases k <;>
    exact q_chain_links true true true false _ _ (by decide +kernel) (by decide +kernel)
      (fun _ => by decide +kernel) (by decide +kernel) (by decide +kernel)
      (fun _ => by decide +kernel) (fun h => nomatch h)
      (by decide +kernel) (by decide +kernel)

/-- Every Q6SER geometry misses every CHAIN template outside `qChainAllow`: one geometry at a
time (`q_chain_g0` … `q_chain_g6`), each taken apart into its source links. -/
theorem q_chain_checked (g : Fin 7) (k : CKind) :
    sepX (fun d => !qChainAllow g k d) (qgCells g) (cellsK k) = true := by
  fin_cases g
  · exact q_chain_g0 k
  · exact q_chain_g1 k
  · exact q_chain_g2 k
  · exact q_chain_g3 k
  · exact q_chain_g4 k
  · exact q_chain_g5 k
  · exact q_chain_g6 k

/-- Contact offsets `d = probe column - station column` with an even-parity
PROBE geometry `pg`; the parity of `pg` is the bit the probe station reads. -/
def qProbeAllow (g pg : ℕ) (d : ℤ) : Bool :=
  decide ((g = 4 ∧ pg % 2 = 0 ∧ d = -3) ∨ (g = 4 ∧ pg % 2 = 1 ∧ -2 ≤ d ∧ d ≤ 0) ∨
    (g = 5 ∧ pg % 2 = 1 ∧ d = 0) ∨ (g = 6 ∧ pg % 2 = 0 ∧ d = 0))

/-- Every Q6SER geometry misses every row-zero PROBE geometry outside
`qProbeAllow`. -/
theorem q_probe_checked (g : Fin 7) (pg : Fin 4) :
    sepX (fun d => !qProbeAllow g pg d) (qgCells g) ((pgCells pg).map (frameCell 0)) = true := by
  apply sepX_of_filter
  revert g pg
  decide +kernel

/-! ### The row-zero PROBE handoff, link by link -/

/-- A weaker set of bad offsets keeps a cell check. -/
theorem sepCell_mono {bad bad' : ℤ → Bool} (hb : ∀ d, bad d = true → bad' d = true)
    {M : List Cell} {p : Cell} (h : sepCell bad' M p = true) : sepCell bad M p = true := by
  unfold sepCell at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro q hq
  have h2 := h q hq
  cases hbq : bad ((p.1 - q.1) / 32)
  · simp only [Bool.and_false, Bool.not_false]
  · rw [hb _ hbq] at h2
    exact h2

theorem all_sepCell_mono {bad bad' : ℤ → Bool} (hb : ∀ d, bad d = true → bad' d = true)
    {M L : List Cell} (h : L.all (sepCell bad' M) = true) : L.all (sepCell bad M) = true := by
  rw [List.all_eq_true] at h ⊢
  exact fun p hp => sepCell_mono hb (h p hp)

/-- The handoff column check at every offset, cell by cell. -/
abbrev finalFree : Cell → Bool := sepCell (fun _ => true) [frameCell 0 (31, 2, 0)]

theorem final_reader : ∀ b : Bool, ((readerCells b).map posCell).all finalFree = true := by
  decide +kernel

theorem final_store : ∀ b w : Bool,
    ((Tile.Construction.Passes.Lift.SemanticGeometry.store b w).map posCell).all finalFree =
        true := by
  decide +kernel

theorem final_double : ∀ w : Bool,
    ((Tile.Construction.Passes.Lift.SemanticGeometry.double w).map posCell).all finalFree =
        true := by
  decide +kernel

theorem final_returning : ∀ w : Bool,
    ((Tile.Construction.Passes.Lift.SemanticGeometry.returning w).map posCell).all finalFree =
        true := by
  intro w
  cases w <;> decide

theorem final_lo : ∀ w : Bool, finalFree (posCell (loCell w)) = true := by
  decide +kernel

theorem final_marker : (Tile.Construction.Passes.Lift.SemanticGeometry.marker.map posCell).all
    finalFree = true := by
  decide +kernel

theorem final_guide : (Tile.Construction.Passes.Lift.SemanticGeometry.guide.map posCell).all
    finalFree = true := by
  decide +kernel

theorem final_fork : finalFree (posCell (pos 31 1 0)) = true := by
  decide

/-- BACKWRITE meets the handoff column only four columns west: its cells at the handoff's
height and depth with column residue `31` lie in `-98 ≤ x ≤ 8` and are none of
`Tile.Construction.Prefix.Backwrite.offCells`, so they are at `x = -97`. -/
theorem final_backwrite :
    (Tile.Construction.Passes.Lift.SemanticGeometry.backwrite.map posCell).all
      (sepCell (fun d => !decide (d = -4)) [frameCell 0 (31, 2, 0)]) = true := by
  have hfc : frameCell 0 (31, 2, 0) = (31, 19, -14) := by decide
  rw [List.all_map, List.all_eq_true, hfc]
  intro q hq
  obtain ⟨p, hp, he⟩ := Tile.Construction.Prefix.StationGeometryCells.mem_backwrite hq
  subst he
  have hx := Tile.Construction.Prefix.PathGeometry.backwrite_x_le p hp
  have hx' := Tile.Construction.Prefix.PathGeometry.backwrite_x_ge p hp
  have h1 := Tile.Construction.Prefix.PathGeometry.backwrite_off p hp (-65, 19, -14)
    (by simp [Tile.Construction.Prefix.Backwrite.offCells])
  have h2 := Tile.Construction.Prefix.PathGeometry.backwrite_off p hp (-33, 19, -14)
    (by simp [Tile.Construction.Prefix.Backwrite.offCells])
  have h3 := Tile.Construction.Prefix.PathGeometry.backwrite_off p hp (-1, 19, -14)
    (by simp [Tile.Construction.Prefix.Backwrite.offCells])
  obtain ⟨x, y, z⟩ := p
  change x ≤ 8 at hx
  change -98 ≤ x at hx'
  rw [Function.comp_apply, posCell_pos]
  simp only [sepCell, List.all_cons, List.all_nil, Bool.and_true]
  by_cases hy : y = 19
  · by_cases hz : z = -14
    · by_cases hm : (x - 31) % 32 = 0
      · have n1 : x ≠ -65 := fun e => h1 (by rw [e, hy, hz])
        have n2 : x ≠ -33 := fun e => h2 (by rw [e, hy, hz])
        have n3 : x ≠ -1 := fun e => h3 (by rw [e, hy, hz])
        have hx97 : x = -97 := by omega
        subst hx97 hy hz
        decide
      · simp [hm]
    · simp [hz]
  · simp [hy]

/-- Offsets away from the trigger's are among all offsets. -/
theorem final_offsets_mono (g : Fin 7) (d : ℤ) (_ : (!decide (g.val = 4 ∧ d = -4)) = true) :
    (fun _ : ℤ => true) d = true :=
  Eq.refl true

/-- The row-zero PROBE handoff is touched only by the trigger, four columns west. -/
theorem q_final_checked (g : Fin 7) :
    sepX (fun d => !decide (g.val = 4 ∧ d = -4)) (qgCells g) [frameCell 0 (31, 2, 0)] = true := by
  have hb := final_offsets_mono g
  rw [sepX_eq_all_sepCell]
  exact all_qgCells _ g (fun b => all_sepCell_mono hb (final_reader b))
    (fun b w => all_sepCell_mono hb (final_store b w))
    (fun w => all_sepCell_mono hb (final_double w))
    (fun w => all_sepCell_mono hb (final_returning w)) (fun w => sepCell_mono hb (final_lo w))
    (all_sepCell_mono hb final_marker) (all_sepCell_mono hb final_guide)
    (sepCell_mono hb final_fork)
    (fun h4 => all_sepCell_mono (fun d hd => by simpa [h4] using hd) final_backwrite)

/-- Contact offsets with the reset classes of row zero. -/
def qResetAllow (g cls : ℕ) (d : ℤ) : Bool := decide (g = 4 ∧ cls ≤ 2 ∧ d = -4)

/-- Every Q6SER geometry misses every row-zero reset class outside `qResetAllow`. -/
theorem q_reset_checked (g : Fin 7) (cls : Fin 5) :
    sepX (fun d => !qResetAllow g cls d) (qgCells g)
      ((resetClassCells .even cls).map (frameCell 0)) = true := by
  apply sepX_of_filter
  revert g cls
  decide +kernel

/-! ### Heights, link by link -/

/-- The height bound of the next probe generation. -/
abbrev yLow : Cell → Bool := fun c => decide (c.2.1 ≤ 25)

theorem y_reader : ∀ b : Bool, ((readerCells b).map posCell).all yLow = true := by
  decide +kernel

theorem y_store : ∀ b w : Bool, ((Tile.Construction.Passes.Lift.SemanticGeometry.store b w).map
    posCell).all yLow = true := by
  decide +kernel

theorem y_double : ∀ w : Bool, ((Tile.Construction.Passes.Lift.SemanticGeometry.double w).map
    posCell).all yLow = true := by
  decide +kernel

theorem y_returning : ∀ w : Bool,
    ((Tile.Construction.Passes.Lift.SemanticGeometry.returning w).map posCell).all yLow = true := by
  intro w
  cases w <;> decide

theorem y_lo : ∀ w : Bool, yLow (posCell (loCell w)) = true := by
  decide +kernel

theorem y_marker : (Tile.Construction.Passes.Lift.SemanticGeometry.marker.map posCell).all yLow =
    true := by
  decide +kernel

theorem y_guide : (Tile.Construction.Passes.Lift.SemanticGeometry.guide.map posCell).all yLow =
    true := by
  decide +kernel

theorem y_fork : yLow (posCell (pos 31 1 0)) = true := by
  decide

/-- Every BACKWRITE cell is at height at most 25 (`backwrite_y_le`). -/
theorem y_backwrite : (Tile.Construction.Passes.Lift.SemanticGeometry.backwrite.map posCell).all
    yLow = true := by
  rw [List.all_map, List.all_eq_true]
  intro q hq
  obtain ⟨p, hp, he⟩ := Tile.Construction.Prefix.StationGeometryCells.mem_backwrite hq
  subst he
  have hy := Tile.Construction.Prefix.PathGeometry.backwrite_y_le p hp
  simp only [Function.comp_apply, posCell_pos, decide_eq_true_eq]
  exact hy

/-- Every Q6SER cell is at most at height 25. -/
theorem q_y_checked (g : Fin 7) : (qgCells g).all (fun c => decide (c.2.1 ≤ 25)) = true :=
  all_qgCells yLow g y_reader y_store y_double y_returning y_lo y_marker y_guide y_fork
    (fun _ => y_backwrite)

#print axioms q_chain_checked
#print axioms q_probe_checked
#print axioms q_final_checked
#print axioms q_reset_checked
#print axioms q_y_checked

end Tile.Construction.Prefix.ReaderChainVacancy
