/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
import Tile.Construction.Orientation.SelectKeyedFibre
import Tile.Construction.Passes.Out.BtermLiftJ

/-!
# Structural inversion at an actual keyed tail-zero interface

The spelling argument compares constructor prefixes and cuts the decimal
index at its closing bracket. It never enumerates ports, indices or stock.
The role conclusion uses the existing structural face_spec theorem.

This handles the retained keyed branch. Even/odd station and foreign
receiver branches remain separate obligations of global head contact.
-/
set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedTail

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Orientation.SelectKeyedFibre
open Tile.Construction.Labels.SelExhaustion (σk σk_opp σk_symm)

namespace KR
abbrev Role := Tile.Construction.Family.SelectKeyedRoute.Role
end KR

/-- The source role receiving tailEdge zero from below is exactly tailRest
zero. The impossible producing alternative points upward. -/
theorem tail_zero_role (r : KR.Role)
    (h : Tile.Construction.Family.SelectKeyedRoute.sourceFaces r
      Tile.Construction.Select.Select.zm = some (.tailEdge 0)) :
    r = .tailRest 0 := by
  have hs := Tile.Construction.Passes.Out.BtermLiftJ.face_spec (.role r)
      Tile.Construction.Select.Select.zm (.tailEdge 0) h
  rcases hs with ⟨hr, _⟩ | he
  · change Tile.Construction.Passes.Out.BtermLiftJ.RT.role r =
      Tile.Construction.Passes.Out.BtermLiftJ.RT.role (.tailRest 0) at hr
    exact Tile.Construction.Passes.Out.BtermLiftJ.RT.role.inj hr
  · change Tile.Construction.Select.Select.zm = Tile.Construction.Select.Select.zp at he
    have hsign := congrArg Direction.sign he
    cases hsign

end Tile.Construction.Orientation.SelectKeyedTail
