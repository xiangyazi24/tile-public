/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
module
public import Tile.Section4.U4.FanStructuralReleaseTailPrefix

@[expose] public section


/-! The structural station pass hands its unique final frontier move to the
first physical release-tail role. Tail vacancy remains a separate cut fact. -/
set_option autoImplicit false

namespace Tile.Section4.U4.FanStructuralReleasePassHandoff

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock
open Tile.Section4.U4.FanStructuralCore
open Tile.Section4.U4.FanStructuralDriver
open Tile.Section4.U4.FanStructuralCanonicalInventory
open Tile.Section4.U4.FanStructuralReleaseHandoff
open Tile.Section4.U4.FanStructuralReleaseTailPrefix

/-- The final exit of any live structural station pass is the head of the
source release tail, with the same physical tile and source position. -/
theorem finalExit_tail0 (p : Parity) (s : State) (b : Bool) (w : List Bool) :
    (fanDriver p).finalExit s b w = tailMove p (tailIndex0 31) := by
  cases p <;> rfl

#print axioms finalExit_tail0
end Tile.Section4.U4.FanStructuralReleasePassHandoff
