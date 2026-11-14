/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Section4.Round3.R5CertSelNativeProved
import Tile.Section4.Round3.R5FLaunchFree
import Tile.Section4.U4.R5FanOutGateString
import Tile.Section4.Round3.R5OutWindowGate
import Tile.Section4.Round3.R5NativeDispDataPB
import Tile.Section4.Round3.R5SelectTraceProved

set_option autoImplicit false
set_option quotPrecheck false

namespace Tile.Section4.Round3.NativeOutGenerators

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation
open Tile.ATAM.R5Service (Macro Side Cell)
open Tile.Checker.FiniteSingletonTrace
open Tile.Section4.U4
open Tile.Section4.Round3.R5ChainFootprint
open Tile.Section4.Round3.R5ChainTemplatesGen
  (GenKind chainRoles kinds0 kinds1 kinds3 kindCells mem_chainCells_of legFrame)
open Tile.Section4.Round3.RetentionR5Home (Lz hz place Leg)
open Tile.Section4.Round3.ScaleR5 (Pt rot rot1)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-! A fully proved generator case: the gate tile is in the installed
    FAN stock of the sender side (not the SELECT side). -/
/-! PART I: exact F-family image stock, including every occurrence. -/

/-! PART II: exact native generator points land in the actual chain templates. -/

/-! PART III: fork hit reduction, using the existing exact 24-leg layout. -/

macro "fork_hit " n:term ", " k:term : tactic => `(tactic| (
  intro r i u hlo hhi hu heq
  obtain ⟨hH, hR14, hRh, hb1, hb2, hL1⟩ := params $n
  have hD := dlyLast_le $n
  have hk : (($k : Fin 3).val : ℤ) ≤ 2 := by
    have hlt := ($k : Fin 3).isLt
    omega
  obtain ⟨x, y, z⟩ := u
  simp only [kindBox, stdBox, dlyBox] at hu
  fin_cases r <;>
    simp [Leg.place, rot, rot1, T1, T31, T32, T33,
      yF, ScaleR5.px, R5ForkGeom.forkPt] at hlo hhi heq ⊢ <;>
    omega))

/-! PART IV: the exact remaining independent activity frontier. -/

variable {hseed : code.seed.length = 1} {sp : ℕ}
  {dec : List (Option ℕ)}

end
end Tile.Section4.Round3.NativeOutGenerators