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
public import Tile.Construction.Odd.StationNorthGrammar
public import Tile.Construction.Odd.StationGuideGrammar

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

/-- Constructor-derived grammar of the actual recursive Label serializer.
The downDown case keeps its arbitrary nested label without inspecting it. -/
theorem labelSpell_prefix (g : Label) :
    ∃ (h : SpellingHead) (rest : String), labelSpell g = h.text ++ rest := by
  cases g with
  | north p =>
    obtain ⟨rest, he⟩ := northPortSpell_prefix p
    exact ⟨.north, rest, he⟩
  | downDown g =>
    refine ⟨.down, "9-down[z9-down[" ++ labelSpell g ++ "]]", ?_⟩
    change "z9-down[z9-down[" ++ labelSpell g ++ "]]" = _
    rw [show ("z9-down[z9-down[" : String) = "z" ++ "9-down[z9-down[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | entryRoute => exact ⟨.ser, "entry-route]", rfl⟩
  | guide p s port => exact guidePortSpell_prefix p s port
  | resetStart p key =>
    refine ⟨.reset, "eset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]", ?_⟩
    change "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]" = _
    rw [show ("c43-r1-reset-start[" : String) = "c43-r1-r" ++ "eset-start[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | doubleIn p s b =>
    refine ⟨.double, "in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++ bitSpell b ++ "]", ?_⟩
    change "c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ bitSpell b ++ "]" = _
    rw [show ("c43-r1-Q6SER-double-in[" : String) =
      "c43-r1-Q6SER-double-" ++ "in[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | doubleOut p s b =>
    refine ⟨.double, "out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++ bitSpell b ++ "]", ?_⟩
    change "c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ bitSpell b ++ "]" = _
    rw [show ("c43-r1-Q6SER-double-out[" : String) =
      "c43-r1-Q6SER-double-" ++ "out[" from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | doubleEdge p s b i =>
    refine ⟨.edge, "dge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ bitSpell b ++ "," ++ toString i.val ++ "]", ?_⟩
    change "c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++
      "," ++ bitSpell b ++ "," ++ toString i.val ++ "]" = _
    rw [show ("c43-r1-edge[Q6SER,double-store," : String) =
      "c43-r1-e" ++ "dge[Q6SER,double-store," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | markIn p s =>
    refine ⟨.seal, guidePortSpell p s .entrance ++ "]", ?_⟩
    change ("c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s .entrance) ++ "]" =
      "c43-r1-Q6SEAL-mark[" ++ (guidePortSpell p s .entrance ++ "]")
    exact String.append_assoc
  | markEdge p s i =>
    refine ⟨.edge, "dge[Q6SEAL,mark," ++ guidePortSpell p s .entrance ++
      "," ++ toString i ++ "]", ?_⟩
    change "c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s .entrance ++
      "," ++ toString i ++ "]" = _
    rw [show ("c43-r1-edge[Q6SEAL,mark," : String) =
      "c43-r1-e" ++ "dge[Q6SEAL,mark," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | backwriteIn => exact ⟨.ser, "backwrite,o,in]", rfl⟩
  | backwriteEdge i =>
    refine ⟨.edge, "dge[Q6SER,backwrite,o," ++ toString i.val ++ "]", ?_⟩
    change "c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]" = _
    rw [show ("c43-r1-edge[Q6SER,backwrite,o," : String) =
      "c43-r1-e" ++ "dge[Q6SER,backwrite,o," from rfl]
    simp only [SpellingHead.text, String.append_assoc]
  | backwriteResume => exact ⟨.ser, "backwrite,o,resume]", rfl⟩

#print axioms labelSpell_prefix

/-- Every actual typed station label is separated from all four private query
heads. Source/query frames, source suffix, and query suffix are independent. -/
theorem labelSpell_append_ne_private (g : Label) (extra : String)
    (j k : Fin 4) (q : QueryHead) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (labelSpell g ++ extra) ≠
      Tile.Construction.Frames.Frozen.label k (q.text ++ tail) := by
  obtain ⟨h, rest, he⟩ := labelSpell_prefix g
  obtain ⟨hlen, qlen, hne⟩ := spellingHead_separates h q
  rw [he, String.append_assoc]
  exact framed_prefix_ne h.text q.text (rest ++ extra) tail j k (h.cut q)
    hlen qlen hne

theorem labelSpell_ne_private (g : Label) (j k : Fin 4)
    (q : QueryHead) (tail : String) :
    Tile.Construction.Frames.Frozen.label j (labelSpell g) ≠
        Tile.Construction.Frames.Frozen.label k (q.text ++ tail) := by
  simpa only [String.append_empty] using
    labelSpell_append_ne_private g "" j k q tail

#print axioms labelSpell_append_ne_private
#print axioms labelSpell_ne_private


end Tile.Construction.Odd.StationPrivateExclusion
