/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.Round3.Q6serChainMaterial
public import Tile.Section4.Round3.PassDriverSepFilter
import all Tile.Section4.Round3.PassDriverReturnGenerated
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
offsets is in `Q6serChainVacancy`.
-/

set_option autoImplicit false

namespace Tile.Section4.Round3.Q6serChainVacancy

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.Round3.PassDriver Tile.Section4.Round3.PassDriverDeclared
open Tile.Section4.Round3.Q6serGen
open Tile.Section4.Round3.PassDriverQ6ser (q6serDriver)
open Tile.Section4.Round3.PassDriverChain
open Tile.Section4.Round3.PassDriverProbeReset
open Tile.Section4.Round3.Q6serTriggerWord
open Tile.Section4.Round3.ProbeRowTransport (mem_offset_stations_iff)
open Tile.Section4.Round3.ProbeRowFrame (rowOffset rowDriver rowParity
  tail_length_of_coupling rowDriver_origin)
open Tile.Section4.Round3.ProbeRowLedger (resetNeedAt resetScheduleAt)
open Tile.Section4.Round3.ProbeWord (probeWord rowWord val)
open Tile.Section4.Round3.ProbeRowReset (posCell pgCells cellPos_posCell)
open Tile.Section4.Round3.ProbeLedgerChainSeparation (frameCell row_translate_cp
  row_final_position)
open Tile.Section4.Round3.Q6serGen.ProbeLedgerSeparation (resetClassCells probe_y_bounds
  reset_y_bounds)
open Tile.Section4.Round3.ProbeRowsAllCuts (initialVacantReserve)
open Tile.Section4.Round3.P5DiagnosticInitialMaterial
open Tile.Section4.Round3.Q6serChainMaterial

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

set_option maxHeartbeats 800000 in
/-- Every Q6SER geometry misses every CHAIN template outside `qChainAllow`. -/
theorem q_chain_checked (g : Fin 7) (k : CKind) :
    sepX (fun d => !qChainAllow g k d) (qgCells g) (cellsK k) = true := by
  fin_cases g <;> cases k <;> decide +kernel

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

/-- The row-zero PROBE handoff is touched only by the trigger, four columns west. -/
theorem q_final_checked (g : Fin 7) :
    sepX (fun d => !decide (g.val = 4 ∧ d = -4)) (qgCells g) [frameCell 0 (31, 2, 0)] = true := by
  fin_cases g <;> decide +kernel

/-- Contact offsets with the reset classes of row zero. -/
def qResetAllow (g cls : ℕ) (d : ℤ) : Bool := decide (g = 4 ∧ cls ≤ 2 ∧ d = -4)

/-- Every Q6SER geometry misses every row-zero reset class outside `qResetAllow`. -/
theorem q_reset_checked (g : Fin 7) (cls : Fin 5) :
    sepX (fun d => !qResetAllow g cls d) (qgCells g)
      ((resetClassCells .even cls).map (frameCell 0)) = true := by
  apply sepX_of_filter
  revert g cls
  decide +kernel

/-- Every Q6SER cell is at most at height 25. -/
theorem q_y_checked (g : Fin 7) : (qgCells g).all (fun c => decide (c.2.1 ≤ 25)) = true := by
  fin_cases g <;> decide +kernel

#print axioms q_chain_checked
#print axioms q_probe_checked
#print axioms q_final_checked
#print axioms q_reset_checked
#print axioms q_y_checked

end Tile.Section4.Round3.Q6serChainVacancy
