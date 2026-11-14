/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.P5ScheduleEntryContacts
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xm.bucketXmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Xp.bucketXpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Ym.bucketYmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Yp.bucketYpT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zm.bucketZmT007
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT000
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT001
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT002
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT003
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT004
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT005
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT006
import all Tile.Section4.Round3.Q6serGen.Ports.Zp.bucketZpT007
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT000
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT001
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT002
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT003
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT004
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT005
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT006
import all Tile.Section4.Round3.Q6serGen.Rows.rowsT007
import all Tile.Section4.Round3.Q6serGen.Templates
import all Init.Data.Repr
import all Init.Prelude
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
import all Init.Data.List.Basic
import all Init.Data.Zero
import all Mathlib.Logic.Function.Basic
import all Init.Data.Cast
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Algebra.Group.Defs
import all Mathlib.Algebra.Group.Int.Defs
import all Init.Data.List.FinRange
import all Mathlib.Algebra.Notation.Pi.Defs
import all Init.Data.Int.Basic
import all Mathlib.Algebra.Group.Basic
import all Init.Data.List.OfFn
import all Init.Data.Fin.Fold
import all Init.Data.Fin.Basic
import all Init.Core

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.Round3.P5NonblankFaces

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.ProbeScheduleIdx
open Tile.Section4.Round3.P5ScheduleEntryFaces
open Tile.Section4.Round3.ProbeSeamStartSafe (forkRows)

/-- Outside the probe stations, every nonblank source face has a reference
receiver, and no entry is a terminal fork row. -/
def regularB (es : List IdxEntry) : Bool :=
  es.all fun u =>
    decide (u.2 ∉ forkRows) &&
      (directions 3).all fun d =>
        decide ((stock.rowAt u.2).code d = 0) || liveB u.2 d

theorem regular_sound {es : List IdxEntry}
    (h : regularB es = true) {u : IdxEntry} (hu : u ∈ es)
    (d : Direction 3) (hn : (stock.rowAt u.2).code d ≠ 0) :
    u.2 ∉ forkRows ∧
      ∃ r, r ∈ stock.receiversIdx (stock.rowAt u.2) d := by
  have hrow := List.all_eq_true.mp h u hu
  rw [Bool.and_eq_true] at hrow
  refine ⟨of_decide_eq_true hrow.1, ?_⟩
  have hf := List.all_eq_true.mp hrow.2 d (mem_directions d)
  have hl : liveB u.2 d = true := by
    simpa only [decide_eq_false hn, Bool.false_or] using hf
  cases hs : stock.receiversIdx (stock.rowAt u.2) d with
  | nil => simp [liveB, hs] at hl
  | cons r rs =>
      exact ⟨r, List.mem_cons_self⟩

theorem chain_regular (k : CKind) : regularB (chainEs k) = true := by
  cases k <;> decide +kernel

theorem tail_regular (p : Parity) : regularB (rtailEs p) = true := by
  cases p <;> decide +kernel

theorem column_regular (p : Parity) (s : Bool) :
    regularB (colEs p s) = true := by
  cases p <;> cases s <;> decide +kernel

theorem head_regular (p : Parity) : regularB (rheadEs p) = true := by
  cases p <;> decide +kernel

/-- The upward fork face is present for every station state, including
states whose upward fork face has no reference-stock receiver. -/
def stationPortsAll (b : Bool) : List (Key × Direction 3) :=
  [((-1, 1, 1), zm), ((31, 1, 0), zp),
    ((2, 1, 0), if b then ym else yp), ((31, 1, 0), yp)]

def nonblankFacesB (es : List IdxEntry)
    (ports : List (Key × Direction 3)) : Bool :=
  es.all fun u => (directions 3).all fun d =>
    decide ((stock.rowAt u.2).code d = 0) ||
      decide (addKey u.1 (stepKey d) ∈ es.map Prod.fst) ||
      decide ((u.1, d) ∈ ports)

theorem nonblankFaces_sound {es : List IdxEntry}
    {ports : List (Key × Direction 3)}
    (h : nonblankFacesB es ports = true)
    {u : IdxEntry} (hu : u ∈ es) (d : Direction 3)
    (hn : (stock.rowAt u.2).code d ≠ 0) :
    addKey u.1 (stepKey d) ∈ es.map Prod.fst ∨ (u.1, d) ∈ ports := by
  have hf := List.all_eq_true.mp
    (List.all_eq_true.mp h u hu) d (mem_directions d)
  simpa only [decide_eq_false hn, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq] using hf

private theorem station_p_BAD (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_BAD b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_DONE_b0_seen1_p (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_DONE_b0_seen1_p b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_DONE_b1_seen1_p (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_DONE_b1_seen1_p b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_E_b0_seen1_p (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_E_b0_seen1_p b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_E_b0_seen1_p0 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_E_b0_seen1_p0 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_E_b0_seen1_p00 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_E_b0_seen1_p00 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_E_b0_seen1_p001 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_E_b0_seen1_p001 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_E_b0_seen1_p0010 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_E_b0_seen1_p0010 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_E_b0_seen1_p00100 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_E_b0_seen1_p00100 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_E_b1_seen1_p (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_E_b1_seen1_p b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_E_b1_seen1_p0 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_E_b1_seen1_p0 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_E_b1_seen1_p00 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_E_b1_seen1_p00 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_E_b1_seen1_p001 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_E_b1_seen1_p001 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_E_b1_seen1_p0010 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_E_b1_seen1_p0010 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_E_b1_seen1_p00100 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_E_b1_seen1_p00100 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_HEAD (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_HEAD b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b0_seen1_p (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b0_seen1_p b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b0_seen1_p0 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b0_seen1_p0 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b0_seen1_p00 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b0_seen1_p00 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b0_seen1_p000 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b0_seen1_p000 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b0_seen1_p0000 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b0_seen1_p0000 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b0_seen1_p00000 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b0_seen1_p00000 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b0_seen1_p00001 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b0_seen1_p00001 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b0_seen1_p0001 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b0_seen1_p0001 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b0_seen1_p00010 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b0_seen1_p00010 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen0_p (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen0_p b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen0_p0 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen0_p0 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen0_p00 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen0_p00 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen0_p000 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen0_p000 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen0_p0000 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen0_p0000 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen0_p00000 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen0_p00000 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen0_p00001 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen0_p00001 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen1_p (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen1_p b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen1_p0 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen1_p0 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen1_p00 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen1_p00 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen1_p000 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen1_p000 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen1_p0000 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen1_p0000 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen1_p00000 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen1_p00000 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen1_p00001 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen1_p00001 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen1_p0001 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen1_p0001 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_P_b1_seen1_p00010 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_P_b1_seen1_p00010 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_S_b1_seen0_p (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_S_b1_seen0_p b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_S_b1_seen0_p0 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_S_b1_seen0_p0 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_S_b1_seen0_p00 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_S_b1_seen0_p00 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_S_b1_seen0_p000 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_S_b1_seen0_p000 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_S_b1_seen0_p0001 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_S_b1_seen0_p0001 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

private theorem station_p_S_b1_seen0_p00010 (p : Parity) (b : Bool) :
    nonblankFacesB (stationEs p .p_S_b1_seen0_p00010 b) (stationPortsAll b) = true := by
  cases p <;> cases b <;> decide +kernel

/-- Complete nonblank-face classification of all 188 literal PROBE
station variants. The check uses only face codes and local geometry. -/
theorem station_nonblank_all (p : Parity) (s : PState) (b : Bool) :
    nonblankFacesB (stationEs p s b) (stationPortsAll b) = true := by
  cases s with
  | p_BAD => exact station_p_BAD p b
  | p_DONE_b0_seen1_p => exact station_p_DONE_b0_seen1_p p b
  | p_DONE_b1_seen1_p => exact station_p_DONE_b1_seen1_p p b
  | p_E_b0_seen1_p => exact station_p_E_b0_seen1_p p b
  | p_E_b0_seen1_p0 => exact station_p_E_b0_seen1_p0 p b
  | p_E_b0_seen1_p00 => exact station_p_E_b0_seen1_p00 p b
  | p_E_b0_seen1_p001 => exact station_p_E_b0_seen1_p001 p b
  | p_E_b0_seen1_p0010 => exact station_p_E_b0_seen1_p0010 p b
  | p_E_b0_seen1_p00100 => exact station_p_E_b0_seen1_p00100 p b
  | p_E_b1_seen1_p => exact station_p_E_b1_seen1_p p b
  | p_E_b1_seen1_p0 => exact station_p_E_b1_seen1_p0 p b
  | p_E_b1_seen1_p00 => exact station_p_E_b1_seen1_p00 p b
  | p_E_b1_seen1_p001 => exact station_p_E_b1_seen1_p001 p b
  | p_E_b1_seen1_p0010 => exact station_p_E_b1_seen1_p0010 p b
  | p_E_b1_seen1_p00100 => exact station_p_E_b1_seen1_p00100 p b
  | p_HEAD => exact station_p_HEAD p b
  | p_P_b0_seen1_p => exact station_p_P_b0_seen1_p p b
  | p_P_b0_seen1_p0 => exact station_p_P_b0_seen1_p0 p b
  | p_P_b0_seen1_p00 => exact station_p_P_b0_seen1_p00 p b
  | p_P_b0_seen1_p000 => exact station_p_P_b0_seen1_p000 p b
  | p_P_b0_seen1_p0000 => exact station_p_P_b0_seen1_p0000 p b
  | p_P_b0_seen1_p00000 => exact station_p_P_b0_seen1_p00000 p b
  | p_P_b0_seen1_p00001 => exact station_p_P_b0_seen1_p00001 p b
  | p_P_b0_seen1_p0001 => exact station_p_P_b0_seen1_p0001 p b
  | p_P_b0_seen1_p00010 => exact station_p_P_b0_seen1_p00010 p b
  | p_P_b1_seen0_p => exact station_p_P_b1_seen0_p p b
  | p_P_b1_seen0_p0 => exact station_p_P_b1_seen0_p0 p b
  | p_P_b1_seen0_p00 => exact station_p_P_b1_seen0_p00 p b
  | p_P_b1_seen0_p000 => exact station_p_P_b1_seen0_p000 p b
  | p_P_b1_seen0_p0000 => exact station_p_P_b1_seen0_p0000 p b
  | p_P_b1_seen0_p00000 => exact station_p_P_b1_seen0_p00000 p b
  | p_P_b1_seen0_p00001 => exact station_p_P_b1_seen0_p00001 p b
  | p_P_b1_seen1_p => exact station_p_P_b1_seen1_p p b
  | p_P_b1_seen1_p0 => exact station_p_P_b1_seen1_p0 p b
  | p_P_b1_seen1_p00 => exact station_p_P_b1_seen1_p00 p b
  | p_P_b1_seen1_p000 => exact station_p_P_b1_seen1_p000 p b
  | p_P_b1_seen1_p0000 => exact station_p_P_b1_seen1_p0000 p b
  | p_P_b1_seen1_p00000 => exact station_p_P_b1_seen1_p00000 p b
  | p_P_b1_seen1_p00001 => exact station_p_P_b1_seen1_p00001 p b
  | p_P_b1_seen1_p0001 => exact station_p_P_b1_seen1_p0001 p b
  | p_P_b1_seen1_p00010 => exact station_p_P_b1_seen1_p00010 p b
  | p_S_b1_seen0_p => exact station_p_S_b1_seen0_p p b
  | p_S_b1_seen0_p0 => exact station_p_S_b1_seen0_p0 p b
  | p_S_b1_seen0_p00 => exact station_p_S_b1_seen0_p00 p b
  | p_S_b1_seen0_p000 => exact station_p_S_b1_seen0_p000 p b
  | p_S_b1_seen0_p0001 => exact station_p_S_b1_seen0_p0001 p b
  | p_S_b1_seen0_p00010 => exact station_p_S_b1_seen0_p00010 p b

end Tile.Section4.Round3.P5NonblankFaces

#print axioms Tile.Section4.Round3.P5NonblankFaces.regular_sound
#print axioms Tile.Section4.Round3.P5NonblankFaces.chain_regular
#print axioms Tile.Section4.Round3.P5NonblankFaces.tail_regular
#print axioms Tile.Section4.Round3.P5NonblankFaces.column_regular
#print axioms Tile.Section4.Round3.P5NonblankFaces.head_regular
#print axioms Tile.Section4.Round3.P5NonblankFaces.nonblankFaces_sound
#print axioms Tile.Section4.Round3.P5NonblankFaces.station_nonblank_all
