/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/-
Source-derived private CHAIN query exclusion for Z10B odd stations.
Source pin: xiangyazi24/tile 602169ee54d048f09a847608ecbe0583af7a88be.
No stock enumeration is used.
-/
module
public import Tile.Construction.Odd.StationQueryHeads
public import Tile.Construction.Prefix.Spelling

@[expose] public section


set_option autoImplicit false

namespace Tile.Construction.Odd.StationPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.State
open Tile.Construction.Prefix.PrefixStructuralReader
open Tile.Construction.Prefix.Spelling

#check labelSpell
#check northPortSpell
#check guidePortSpell

/-- Factor the shared northBase literal once, before any semantic case split. -/
theorem northBase_prefix (raw : String) :
    ∃ rest : String, northBase raw = "c43-r1-n" ++ rest := by
  refine ⟨"orth[north17[base," ++ raw ++ "]]", ?_⟩
  change "c43-r1-north[north17[base," ++ raw ++ "]]" = _
  rw [show ("c43-r1-north[north17[base," : String) =
    "c43-r1-n" ++ "orth[north17[base," from rfl]
  simp only [String.append_assoc]

#print axioms northBase_prefix


end Tile.Construction.Odd.StationPrivateExclusion
