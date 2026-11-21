/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/
/- Complete source-label grammar, assembled from per-constructor facts. -/
module
public import Tile.Construction.Probe.NorthInputGrammar
public import Tile.Construction.Probe.NorthTransitionGrammar

@[expose] public section

set_option autoImplicit false
namespace Tile.Construction.Probe.PrivateExclusion
open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace
open Tile.Construction.Prefix.ProbeState
open Tile.Construction.Prefix.ProbeReader

theorem northPortSpell_prefix (p : NorthPort) :
    ∃ rest : String, northPortSpell p = "c43-r1-n" ++ rest := by
  cases p with
  | lo p s n => exact north_lo_prefix p s n
  | ln p s n => exact north_ln_prefix p s n
  | bi p s => exact north_bi_prefix p s
  | cp p s => exact north_cp_prefix p s
  | branch p s b => exact north_branch_prefix p s b
  | q p s b => exact north_q_prefix p s b
  | d p s b => exact north_d_prefix p s b
  | sa p s b => exact north_sa_prefix p s b
  | store tr edge => exact north_store_prefix tr edge
  | northPath tr edge => exact north_northPath_prefix tr edge
  | evenJog tr edge => exact north_evenJog_prefix tr edge
  | evenDrop tr edge => exact north_evenDrop_prefix tr edge
  | oddRepair tr edge => exact north_oddRepair_prefix tr edge
  | returnPath tr edge => exact north_returnPath_prefix tr edge
  | bridge tr number outgoing => exact north_bridge_prefix tr number outgoing

#print axioms northPortSpell_prefix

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

/-- The complete actual PROBE Label serializer has only north, guide, and
resetStart constructors. Semantic states and all indices remain arbitrary. -/
theorem labelSpell_prefix (g : Label) :
    ∃ (h : SpellingHead) (rest : String), labelSpell g = h.text ++ rest := by
  cases g with
  | north p =>
    obtain ⟨rest, he⟩ := northPortSpell_prefix p
    exact ⟨.north, rest, he⟩
  | guide p s port => exact guidePortSpell_prefix p s port
  | resetStart p key =>
    refine ⟨.reset, "eset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]", ?_⟩
    change "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]" = _
    rw [show ("c43-r1-reset-start[" : String) = "c43-r1-r" ++ "eset-start[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]

/-- An arbitrary extra source suffix includes, in particular, the actual
side-zero repair suffix. Source and query frames are independent. -/
theorem labelSpell_append_ne_q (g : Label) (extra : String)
    (j k : Fin 4) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (labelSpell g ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  obtain ⟨h, rest, he⟩ := labelSpell_prefix g
  obtain ⟨hlen, qlen, hne⟩ := spellingHead_separates h
  rw [he, String.append_assoc]
  exact framed_prefix_ne h.text "c43-r1-Q" (rest ++ extra) tail j k 7
    hlen qlen hne

theorem labelSpell_ne_q (g : Label) (j k : Fin 4) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (labelSpell g) ≠
      Tile.Construction.Frames.Frozen.label k ("c43-r1-Q" ++ tail) := by
  simpa only [String.append_empty] using
    labelSpell_append_ne_q g "" j k tail

#print axioms labelSpell_prefix
#print axioms labelSpell_append_ne_q
#print axioms labelSpell_ne_q

end Tile.Construction.Probe.PrivateExclusion
