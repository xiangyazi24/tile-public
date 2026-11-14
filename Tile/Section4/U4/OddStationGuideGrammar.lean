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
public import Tile.Section4.U4.OddStationQueryHeads
public import Tile.Section4.Round3.Q6StructuralSpelling

@[expose] public section


set_option autoImplicit false

namespace Tile.Section4.U4.OddStationPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Section4.Round3.Q6StructuralState
open Tile.Section4.Round3.Q6StructuralReader
open Tile.Section4.Round3.Q6StructuralSpelling

#check labelSpell
#check northPortSpell
#check guidePortSpell

/-- The three actual GuidePort constructors split into guide and edge heads. -/
theorem guidePortSpell_prefix (p : Parity) (s : State) (g : GuidePort) :
    ∃ (h : SpellingHead) (rest : String), guidePortSpell p s g = h.text ++ rest := by
  cases g with
  | entrance =>
    refine ⟨.guide, "uide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]", ?_⟩
    change "c43-r1-guide-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "]" = _
    rw [show ("c43-r1-guide-in[" : String) = "c43-r1-g" ++ "uide-in[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | edge i =>
    refine ⟨.edge,
      "dge[guide," ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
        toString i.val ++ "]", ?_⟩
    change "c43-r1-edge[guide," ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ toString i.val ++ "]" = _
    rw [show ("c43-r1-edge[guide," : String) = "c43-r1-e" ++ "dge[guide," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | fork =>
    refine ⟨.guide, "uide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]", ?_⟩
    change "c43-r1-guide-fork[" ++ paritySpell p ++ "," ++ sourceName s ++ "]" = _
    rw [show ("c43-r1-guide-fork[" : String) = "c43-r1-g" ++ "uide-fork[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]

#print axioms guidePortSpell_prefix


end Tile.Section4.U4.OddStationPrivateExclusion
